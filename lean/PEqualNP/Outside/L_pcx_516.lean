import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_516_aux

noncomputable section
open Classical

def graphPerm {n : Nat} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => σ p.1 = p.2)

lemma mem_graphPerm {n : Nat} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ graphPerm σ ↔ σ i = j := by
  simp [graphPerm]

lemma card_graphPerm {n : Nat} (σ : Equiv.Perm (Fin n)) : (graphPerm σ).card = n := by
  have heq : graphPerm σ = Finset.univ.image (fun i : Fin n => (i, σ i)) := by
    ext ⟨i, j⟩
    simp only [mem_graphPerm, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨i, rfl, h⟩
    · rintro ⟨i', rfl, rfl⟩
      rfl
  rw [heq, Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h), Finset.card_univ,
    Fintype.card_fin]

lemma graphPerm_injective {n : Nat} : Function.Injective (@graphPerm n) := by
  intro σ₁ σ₂ h
  apply Equiv.ext
  intro i
  have h1 : (i, σ₁ i) ∈ graphPerm σ₁ := (mem_graphPerm σ₁ i (σ₁ i)).mpr rfl
  rw [h, mem_graphPerm] at h1
  exact h1.symm

structure Cube (n : Nat) (P : Finset (Fin n × Fin n)) where
  fix : Finset (Fin n × Fin n)
  numSw : Nat
  pos : Fin numSw → Finset (Fin n × Fin n)
  neg : Fin numSw → Finset (Fin n × Fin n)
  pos_sub : ∀ t, pos t ⊆ P
  neg_disj : ∀ t, Disjoint (neg t) P
  eval : (Fin numSw → Bool) → Equiv.Perm (Fin n)
  eval_graph : ∀ b : Fin numSw → Bool,
    graphPerm (eval b) = fix ∪ Finset.univ.biUnion (fun t => if b t then pos t else neg t)
  eval_inj : Function.Injective eval
  numSw_le : numSw ≤ n

structure CubePart (n : Nat) (P : Finset (Fin n × Fin n)) where
  size : Nat
  cubes : Fin size → Cube n P
  cover : ∀ σ : Equiv.Perm (Fin n), ∃! j : Fin size, ∃ b, (cubes j).eval b = σ

def blockP (ct : Fin 12 → Bool) : Finset (Fin 12 × Fin 12) :=
  Finset.univ.filter (fun p : Fin 12 × Fin 12 => (p.1.1 % 2 = 0) ↔ ct p.2 = false)

def rowEven (r : Fin 6) : Fin 12 := ⟨2 * r.1, by omega⟩
def rowOdd (r : Fin 6) : Fin 12 := ⟨2 * r.1 + 1, by omega⟩

lemma rowEven_ne_rowOdd (r s : Fin 6) : rowEven r ≠ rowOdd s := by
  intro h
  have := congrArg Fin.val h
  dsimp only [rowEven, rowOdd] at this
  omega

lemma rowEven_inj : Function.Injective rowEven := by
  intro r s h
  have := congrArg Fin.val h
  dsimp only [rowEven] at this
  exact Fin.ext (by omega)

lemma rowOdd_inj : Function.Injective rowOdd := by
  intro r s h
  have := congrArg Fin.val h
  dsimp only [rowOdd] at this
  exact Fin.ext (by omega)

lemma fin12_even_or_odd (i : Fin 12) :
    (∃ r : Fin 6, i = rowEven r) ∨ (∃ r : Fin 6, i = rowOdd r) := by
  by_cases h : i.1 % 2 = 0
  · left
    exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp only [rowEven]; omega)⟩
  · right
    exact ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp only [rowOdd]; omega)⟩

def isBaseRep (ct : Fin 12 → Bool) (τ : Equiv.Perm (Fin 12)) : Prop :=
  ∀ r : Fin 6, ¬(ct (τ (rowEven r)) = true ∧ ct (τ (rowOdd r)) = false)

def isMixed (ct : Fin 12 → Bool) (τ : Equiv.Perm (Fin 12)) (r : Fin 6) : Prop :=
  ct (τ (rowEven r)) = false ∧ ct (τ (rowOdd r)) = true

def flipPair (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 6)) : Equiv.Perm (Fin 12) :=
  { toFun := fun i =>
      if h : i.1 % 2 = 0 then
        let r : Fin 6 := ⟨i.1 / 2, by omega⟩
        if r ∈ S then τ (rowOdd r) else τ (rowEven r)
      else
        let r : Fin 6 := ⟨i.1 / 2, by omega⟩
        if r ∈ S then τ (rowEven r) else τ (rowOdd r)
    invFun := fun j =>
      let i := τ.symm j
      if h : i.1 % 2 = 0 then
        let r : Fin 6 := ⟨i.1 / 2, by omega⟩
        if r ∈ S then rowOdd r else rowEven r
      else
        let r : Fin 6 := ⟨i.1 / 2, by omega⟩
        if r ∈ S then rowEven r else rowOdd r
    left_inv := by
      intro i
      rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        have ho : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have hdo : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        by_cases hr : r ∈ S
        · simp only [he, dite_true, hd, hr, ite_true, Equiv.symm_apply_apply, ho, dite_false, hdo]
        · simp only [he, dite_true, hd, hr, ite_false, Equiv.symm_apply_apply]
      · have ho : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have hdo : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        by_cases hr : r ∈ S
        · simp only [ho, dite_false, hdo, hr, ite_true, Equiv.symm_apply_apply, he, dite_true, hd]
        · simp only [ho, dite_false, hdo, hr, ite_false, Equiv.symm_apply_apply]
    right_inv := by
      intro j
      set i := τ.symm j with hi_def
      have hτi : τ i = j := τ.apply_symm_apply j
      rcases fin12_even_or_odd i with ⟨r, hr_eq⟩ | ⟨r, hr_eq⟩
      · have he : i.1 % 2 = 0 := by rw [hr_eq]; dsimp only [rowEven]; omega
        have hd : (⟨i.1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only; rw [hr_eq]; dsimp only [rowEven]; omega
        have ho : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have hdo : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        have he2 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        by_cases hr : r ∈ S
        · simp only [← hi_def, he, dite_true, hd, hr, ite_true, ho, dite_false, hdo]
          rw [← hr_eq, hτi]
        · simp only [← hi_def, he, dite_true, hd, hr, ite_false, he2, dite_true, hd2]
          rw [← hr_eq, hτi]
      · have ho : i.1 % 2 ≠ 0 := by rw [hr_eq]; dsimp only [rowOdd]; omega
        have hdo : (⟨i.1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only; rw [hr_eq]; dsimp only [rowOdd]; omega
        have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        have ho2 : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have hdo2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        by_cases hr : r ∈ S
        · simp only [← hi_def, ho, dite_false, hdo, hr, ite_true, he, dite_true, hd]
          rw [← hr_eq, hτi]
        · simp only [← hi_def, ho, dite_false, hdo, hr, ite_false, ho2, dite_false, hdo2]
          rw [← hr_eq, hτi] }

lemma flipPair_even (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 6)) (r : Fin 6) :
    flipPair τ S (rowEven r) = if r ∈ S then τ (rowOdd r) else τ (rowEven r) := by
  dsimp only [flipPair, Equiv.coe_fn_mk]
  have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
  have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
    apply Fin.ext; dsimp only [rowEven]; omega
  simp only [he, dite_true, hd]

lemma flipPair_odd (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 6)) (r : Fin 6) :
    flipPair τ S (rowOdd r) = if r ∈ S then τ (rowEven r) else τ (rowOdd r) := by
  dsimp only [flipPair, Equiv.coe_fn_mk]
  have ho : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
  have hd : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
    apply Fin.ext; dsimp only [rowOdd]; omega
  simp only [ho, dite_false, hd]

lemma flipPair_invol (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 6)) :
    flipPair (flipPair τ S) S = τ := by
  apply Equiv.ext
  intro i
  rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · rw [flipPair_even]
    by_cases hr : r ∈ S
    · simp only [hr, ite_true, flipPair_odd]
    · simp only [hr, ite_false, flipPair_even]
  · rw [flipPair_odd]
    by_cases hr : r ∈ S
    · simp only [hr, ite_true, flipPair_even]
    · simp only [hr, ite_false, flipPair_odd]

def baseCube (ct : Fin 12 → Bool) (τ : Equiv.Perm (Fin 12)) : Cube 12 (blockP ct) :=
  let M : Finset (Fin 6) := Finset.univ.filter (fun r => isMixed ct τ r)
  let eM : Fin M.card ≃ {r : Fin 6 // r ∈ M} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  { fix := (Finset.univ.filter (fun r : Fin 6 => r ∉ M)).biUnion
      (fun r => {(rowEven r, τ (rowEven r)), (rowOdd r, τ (rowOdd r))})
    numSw := M.card
    pos := fun t =>
      let r := (eM t).1
      {(rowEven r, τ (rowEven r)), (rowOdd r, τ (rowOdd r))}
    neg := fun t =>
      let r := (eM t).1
      {(rowEven r, τ (rowOdd r)), (rowOdd r, τ (rowEven r))}
    pos_sub := by
      intro t p hp
      have hm : isMixed ct τ (eM t).1 := (Finset.mem_filter.mp (eM t).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with rfl | rfl
      · have h0 : (rowEven (eM t).1).1 % 2 = 0 := by dsimp only [rowEven]; omega
        simp [h0, hm.1]
      · have h1 : (rowOdd (eM t).1).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        simp [h1, hm.2]
    neg_disj := by
      intro t
      rw [Finset.disjoint_left]
      intro p hp hP
      have hm : isMixed ct τ (eM t).1 := (Finset.mem_filter.mp (eM t).2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rcases hp with rfl | rfl
      · have h0 : (rowEven (eM t).1).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have := hP.mp h0
        rw [hm.2] at this
        exact Bool.noConfusion this
      · have h1 : (rowOdd (eM t).1).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        exact h1 (hP.mpr hm.1)
    eval := fun b =>
      flipPair τ (Finset.univ.filter (fun r : Fin 6 => ∃ h : r ∈ M, b (eM.symm ⟨r, h⟩) = false))
    eval_graph := by
      intro b
      set S := Finset.univ.filter (fun r : Fin 6 => ∃ h : r ∈ M, b (eM.symm ⟨r, h⟩) = false)
      ext ⟨i, j⟩
      simp only [mem_graphPerm, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [flipPair_even]
        by_cases hrM : r ∈ M
        · set t := eM.symm ⟨r, hrM⟩
          have ht1 : (eM t).1 = r := congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
          have hrS : r ∈ S ↔ b t = false := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hrM, h⟩⟩
          constructor
          · intro hj
            right
            refine ⟨t, ?_⟩
            by_cases hbt : b t = true
            · have hnotS : r ∉ S := by rw [hrS, hbt]; decide
              simp only [hnotS, ite_false] at hj
              simp only [hbt, ite_true, ht1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                true_and]
              left; exact hj.symm
            · have hbf : b t = false := by cases h : b t <;> simp_all
              have hinS : r ∈ S := hrS.mpr hbf
              simp only [hinS, ite_true] at hj
              simp only [hbf, Bool.false_eq_true, ite_false, ht1, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, true_and]
              left; exact hj.symm
          · rintro (⟨r', hr'not, hmem⟩ | ⟨t', hmem⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact absurd (rowEven_inj heq ▸ hrM) hr'not
              · exact absurd heq (rowEven_ne_rowOdd r r')
            · split_ifs at hmem with hbt'
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, hjeq⟩ | ⟨heq, _⟩
                · have hreq : r = (eM t').1 := rowEven_inj heq
                  have ht'eq : t' = t := by
                    apply eM.injective
                    rw [eM.apply_symm_apply]
                    exact Subtype.ext hreq.symm
                  subst ht'eq
                  have hnotS : r ∉ S := by rw [hrS, hbt']; decide
                  simp only [hnotS, ite_false]
                  rw [← hreq] at hjeq
                  exact hjeq.symm
                · exact absurd heq (rowEven_ne_rowOdd r _)
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, hjeq⟩ | ⟨heq, _⟩
                · have hreq : r = (eM t').1 := rowEven_inj heq
                  have ht'eq : t' = t := by
                    apply eM.injective
                    rw [eM.apply_symm_apply]
                    exact Subtype.ext hreq.symm
                  subst ht'eq
                  have hbf : b t = false := by cases h : b t <;> simp_all
                  have hinS : r ∈ S := hrS.mpr hbf
                  simp only [hinS, ite_true]
                  rw [← hreq] at hjeq
                  exact hjeq.symm
                · exact absurd heq (rowEven_ne_rowOdd r _)
        · have hnotS : r ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨h, _⟩; exact hrM h
          simp only [hnotS, ite_false]
          constructor
          · intro hj
            left
            refine ⟨r, hrM, ?_⟩
            simp [hj]
          · rintro (⟨r', _, hmem⟩ | ⟨t', hmem⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨heq, hjeq⟩ | ⟨heq, _⟩
              · have := rowEven_inj heq; subst this; exact hjeq.symm
              · exact absurd heq (rowEven_ne_rowOdd r r')
            · split_ifs at hmem
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
                · exact absurd (rowEven_inj heq ▸ (eM t').2) hrM
                · exact absurd heq (rowEven_ne_rowOdd r _)
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
                · exact absurd (rowEven_inj heq ▸ (eM t').2) hrM
                · exact absurd heq (rowEven_ne_rowOdd r _)
      · rw [flipPair_odd]
        by_cases hrM : r ∈ M
        · set t := eM.symm ⟨r, hrM⟩
          have ht1 : (eM t).1 = r := congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
          have hrS : r ∈ S ↔ b t = false := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hrM, h⟩⟩
          constructor
          · intro hj
            right
            refine ⟨t, ?_⟩
            by_cases hbt : b t = true
            · have hnotS : r ∉ S := by rw [hrS, hbt]; decide
              simp only [hnotS, ite_false] at hj
              simp only [hbt, ite_true, ht1, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
                true_and]
              right; exact hj.symm
            · have hbf : b t = false := by cases h : b t <;> simp_all
              have hinS : r ∈ S := hrS.mpr hbf
              simp only [hinS, ite_true] at hj
              simp only [hbf, Bool.false_eq_true, ite_false, ht1, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq, true_and]
              right; exact hj.symm
          · rintro (⟨r', hr'not, hmem⟩ | ⟨t', hmem⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
              · exact absurd heq.symm (rowEven_ne_rowOdd r' r)
              · exact absurd (rowOdd_inj heq ▸ hrM) hr'not
            · split_ifs at hmem with hbt'
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, hjeq⟩
                · exact absurd heq.symm (rowEven_ne_rowOdd _ r)
                · have hreq : r = (eM t').1 := rowOdd_inj heq
                  have ht'eq : t' = t := by
                    apply eM.injective
                    rw [eM.apply_symm_apply]
                    exact Subtype.ext hreq.symm
                  subst ht'eq
                  have hnotS : r ∉ S := by rw [hrS, hbt']; decide
                  simp only [hnotS, ite_false]
                  rw [← hreq] at hjeq
                  exact hjeq.symm
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, hjeq⟩
                · exact absurd heq.symm (rowEven_ne_rowOdd _ r)
                · have hreq : r = (eM t').1 := rowOdd_inj heq
                  have ht'eq : t' = t := by
                    apply eM.injective
                    rw [eM.apply_symm_apply]
                    exact Subtype.ext hreq.symm
                  subst ht'eq
                  have hbf : b t = false := by cases h : b t <;> simp_all
                  have hinS : r ∈ S := hrS.mpr hbf
                  simp only [hinS, ite_true]
                  rw [← hreq] at hjeq
                  exact hjeq.symm
        · have hnotS : r ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨h, _⟩; exact hrM h
          simp only [hnotS, ite_false]
          constructor
          · intro hj
            left
            refine ⟨r, hrM, ?_⟩
            simp [hj]
          · rintro (⟨r', _, hmem⟩ | ⟨t', hmem⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
              rcases hmem with ⟨heq, _⟩ | ⟨heq, hjeq⟩
              · exact absurd heq.symm (rowEven_ne_rowOdd r' r)
              · have := rowOdd_inj heq; subst this; exact hjeq.symm
            · split_ifs at hmem
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
                · exact absurd heq.symm (rowEven_ne_rowOdd _ r)
                · exact absurd (rowOdd_inj heq ▸ (eM t').2) hrM
              · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩
                · exact absurd heq.symm (rowEven_ne_rowOdd _ r)
                · exact absurd (rowOdd_inj heq ▸ (eM t').2) hrM
    eval_inj := by
      intro b₁ b₂ h
      funext t
      set r := (eM t).1
      have hrM : r ∈ M := (eM t).2
      have hsymm : eM.symm ⟨r, hrM⟩ = t := eM.symm_apply_apply t
      have heval := congrArg (fun σ : Equiv.Perm (Fin 12) => σ (rowEven r)) h
      rw [flipPair_even, flipPair_even] at heval
      have hne : τ (rowOdd r) ≠ τ (rowEven r) :=
        fun heq => rowEven_ne_rowOdd r r (τ.injective heq).symm
      have h1 : (r ∈ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₁ (eM.symm ⟨r', h⟩) = false)) ↔
          b₁ t = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hb⟩ => by rw [hsymm] at hb; exact hb, fun hb => ⟨hrM, by rw [hsymm]; exact hb⟩⟩
      have h2 : (r ∈ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₂ (eM.symm ⟨r', h⟩) = false)) ↔
          b₂ t = false := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hb⟩ => by rw [hsymm] at hb; exact hb, fun hb => ⟨hrM, by rw [hsymm]; exact hb⟩⟩
      cases hb1 : b₁ t <;> cases hb2 : b₂ t
      · rfl
      · have m1 : r ∈ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₁ (eM.symm ⟨r', h⟩) = false) :=
          h1.mpr hb1
        have m2 : r ∉ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₂ (eM.symm ⟨r', h⟩) = false) := by
          rw [h2, hb2]; decide
        simp only [m1, m2, ite_true, ite_false] at heval
        exact absurd heval hne
      · have m1 : r ∉ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₁ (eM.symm ⟨r', h⟩) = false) := by
          rw [h1, hb1]; decide
        have m2 : r ∈ Finset.univ.filter (fun r' => ∃ h : r' ∈ M, b₂ (eM.symm ⟨r', h⟩) = false) :=
          h2.mpr hb2
        simp only [m1, m2, ite_true, ite_false] at heval
        exact absurd heval.symm hne
      · rfl
    numSw_le := by
      have : M.card ≤ Fintype.card (Fin 6) := Finset.card_le_univ M
      rw [Fintype.card_fin] at this
      omega }

lemma baseCube_cover_unique (ct : Fin 12 → Bool) (σ : Equiv.Perm (Fin 12)) :
    ∃! τ : {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ},
      ∃ b, (baseCube ct τ.1).eval b = σ := by
  let S₀ : Finset (Fin 6) := Finset.univ.filter (fun r =>
    ct (σ (rowEven r)) = true ∧ ct (σ (rowOdd r)) = false)
  let τ₀ := flipPair σ S₀
  have hτ₀_rep : isBaseRep ct τ₀ := by
    intro r
    rw [flipPair_even, flipPair_odd]
    by_cases hr : r ∈ S₀
    · simp only [hr, ite_true]
      have h := (Finset.mem_filter.mp hr).2
      rw [h.2, h.1]
      decide
    · simp only [hr, ite_false]
      intro h
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine ⟨⟨τ₀, hτ₀_rep⟩, ?_, ?_⟩
  · let M := Finset.univ.filter (fun r => isMixed ct τ₀ r)
    let eM : Fin M.card ≃ {r : Fin 6 // r ∈ M} := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun t => decide ((eM t).1 ∉ S₀), ?_⟩
    dsimp only [baseCube]
    have hS : Finset.univ.filter (fun r : Fin 6 =>
        ∃ h : r ∈ M, decide ((eM (eM.symm ⟨r, h⟩)).1 ∉ S₀) = false) = S₀ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hrM, hf⟩
        have heq : (eM (eM.symm ⟨r, hrM⟩)).1 = r :=
          congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
        rw [heq] at hf
        simpa using hf
      · intro hrS
        have hrM : r ∈ M := by
          have h := (Finset.mem_filter.mp hrS).2
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, isMixed, τ₀, flipPair_even,
            flipPair_odd, hrS, ite_true]
          exact ⟨h.2, h.1⟩
        refine ⟨hrM, ?_⟩
        have heq : (eM (eM.symm ⟨r, hrM⟩)).1 = r :=
          congrArg Subtype.val (eM.apply_symm_apply ⟨r, hrM⟩)
        rw [heq]
        simp [hrS]
    rw [hS]
    exact flipPair_invol σ S₀
  · rintro ⟨τ, hτ⟩ ⟨b, hb⟩
    apply Subtype.ext
    dsimp only [baseCube] at hb
    set M := Finset.univ.filter (fun r => isMixed ct τ r)
    let eM : Fin M.card ≃ {r : Fin 6 // r ∈ M} := (Fintype.equivFinOfCardEq (by simp)).symm
    set S := Finset.univ.filter (fun r : Fin 6 => ∃ h : r ∈ M, b (eM.symm ⟨r, h⟩) = false)
    have hS_eq : S = S₀ := by
      ext r
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hb, flipPair_even, flipPair_odd]
      by_cases hrS : r ∈ S
      · simp only [hrS, ite_true, true_iff]
        have hrM : r ∈ M := (Finset.mem_filter.mp hrS).2.1
        have hm := (Finset.mem_filter.mp hrM).2
        exact ⟨hm.2, hm.1⟩
      · simp only [hrS, ite_false, false_iff]
        exact hτ r
    dsimp only [τ₀]; rw [← hb, hS_eq, flipPair_invol]

def baseRepsFinset (ct : Fin 12 → Bool) : Finset (Equiv.Perm (Fin 12)) :=
  Finset.univ.filter (fun τ => isBaseRep ct τ)

lemma sum_baseReps_card :
    Finset.univ.sum (fun ct : Fin 12 → Bool => (baseRepsFinset ct).card) = 729 * (12).factorial := by
  have h1 : Finset.univ.sum (fun ct : Fin 12 → Bool => (baseRepsFinset ct).card) =
      Finset.univ.sum (fun τ : Equiv.Perm (Fin 12) =>
        (Finset.univ.filter (fun ct : Fin 12 → Bool => isBaseRep ct τ)).card) := by
    simp only [baseRepsFinset, Finset.card_filter]
    exact Finset.sum_comm
  rw [h1]
  have hconst : ∀ τ : Equiv.Perm (Fin 12),
      (Finset.univ.filter (fun ct : Fin 12 → Bool => isBaseRep ct τ)).card = 729 := by
    intro τ
    let pairE : Fin 12 ≃ Fin 6 × Bool :=
      { toFun := fun i => (⟨i.1 / 2, by omega⟩, decide (i.1 % 2 = 1))
        invFun := fun p => if p.2 then rowOdd p.1 else rowEven p.1
        left_inv := by
          intro i
          rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
            have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowEven]; omega
            simp [h1, h2]
          · have h1 : (rowOdd r).1 % 2 = 1 := by dsimp only [rowOdd]; omega
            have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowOdd]; omega
            simp [h1, h2]
        right_inv := by
          rintro ⟨r, b⟩
          cases b
          · have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
            have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowEven]; omega
            simp [h1, h2]
          · have h1 : (rowOdd r).1 % 2 = 1 := by dsimp only [rowOdd]; omega
            have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowOdd]; omega
            simp [h1, h2] }
    let GoodPair := {p : Bool × Bool // ¬(p.1 = true ∧ p.2 = false)}
    have hcardGP : Fintype.card GoodPair = 3 := by decide
    have hpair_even : ∀ r : Fin 6, pairE (rowEven r) = (r, false) := by
      intro r; dsimp only [pairE, Equiv.coe_fn_mk]
      have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
      have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r :=
        Fin.ext (by dsimp only [rowEven]; omega)
      simp [h1, h2]
    have hpair_odd : ∀ r : Fin 6, pairE (rowOdd r) = (r, true) := by
      intro r; dsimp only [pairE, Equiv.coe_fn_mk]
      have h1 : (rowOdd r).1 % 2 = 1 := by dsimp only [rowOdd]; omega
      have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r :=
        Fin.ext (by dsimp only [rowOdd]; omega)
      simp [h1, h2]
    let e : {ct : Fin 12 → Bool // isBaseRep ct τ} ≃ (Fin 6 → GoodPair) :=
      { toFun := fun ct r => ⟨(ct.1 (τ (rowEven r)), ct.1 (τ (rowOdd r))), ct.2 r⟩
        invFun := fun g =>
          ⟨fun j => let p := pairE (τ.symm j); if p.2 then (g p.1).1.2 else (g p.1).1.1, by
            intro r
            simp only [τ.symm_apply_apply, hpair_even, hpair_odd, Bool.false_eq_true, ite_false,
              ite_true]
            exact (g r).2⟩
        left_inv := by
          rintro ⟨ct, hct⟩
          apply Subtype.ext
          funext j
          dsimp only
          set i := τ.symm j with hi_def
          have hτi : τ i = j := τ.apply_symm_apply j
          rcases fin12_even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, hpair_even]
            simp only [Bool.false_eq_true, ite_false]
            rw [← hr, hτi]
          · rw [hr, hpair_odd]
            simp only [ite_true]
            rw [← hr, hτi]
        right_inv := by
          intro g
          funext r
          apply Subtype.ext
          dsimp only
          simp only [τ.symm_apply_apply, hpair_even, hpair_odd, Bool.false_eq_true, ite_false,
            ite_true] }
    have hcard : Fintype.card {ct : Fin 12 → Bool // isBaseRep ct τ} = 729 := by
      rw [Fintype.card_congr e, Fintype.card_fun, hcardGP, Fintype.card_fin]
      norm_num
    rw [← Fintype.card_subtype]
    exact hcard
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul, mul_comm]

def leftHalf : Finset (Fin 6) := Finset.univ.filter (fun r : Fin 6 => r.1 < 3)

def e0Set (ct : Fin 12 → Bool) (σ : Equiv.Perm (Fin 12)) : Finset (Fin 6) :=
  Finset.univ.filter (fun r : Fin 6 => ct (σ (rowEven r)) = false)

def o1Set (ct : Fin 12 → Bool) (σ : Equiv.Perm (Fin 12)) : Finset (Fin 6) :=
  Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = true)

def inSplit (ct : Fin 12 → Bool) (σ : Equiv.Perm (Fin 12)) : Prop :=
  (e0Set ct σ ∩ leftHalf).card = (o1Set ct σ ∩ leftHalf).card

lemma inSplit_flipPair (ct : Fin 12 → Bool) (τ : Equiv.Perm (Fin 12)) (S : Finset (Fin 6))
    (hS : ∀ r ∈ S, isMixed ct τ r) :
    inSplit ct (flipPair τ S) ↔ inSplit ct τ := by
  have heq : (e0Set ct (flipPair τ S) ∩ leftHalf).card + (S ∩ leftHalf).card =
      (e0Set ct τ ∩ leftHalf).card ∧
      (o1Set ct (flipPair τ S) ∩ leftHalf).card + (S ∩ leftHalf).card =
      (o1Set ct τ ∩ leftHalf).card := by
    constructor
    · have hsub : S ∩ leftHalf ⊆ e0Set ct τ ∩ leftHalf := by
        intro r hr
        rcases Finset.mem_inter.mp hr with ⟨hrS, hrL⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS r hrS).1⟩, hrL⟩
      have hdiff : e0Set ct (flipPair τ S) ∩ leftHalf = (e0Set ct τ ∩ leftHalf) \ (S ∩ leftHalf) := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_sdiff, e0Set, Finset.mem_filter, Finset.mem_univ,
          true_and, flipPair_even]
        by_cases hrS : r ∈ S
        · simp only [hrS, ite_true, (hS r hrS).2]
          tauto
        · simp only [hrS, ite_false]
          tauto
      rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]
    · have hsub : S ∩ leftHalf ⊆ o1Set ct τ ∩ leftHalf := by
        intro r hr
        rcases Finset.mem_inter.mp hr with ⟨hrS, hrL⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS r hrS).2⟩, hrL⟩
      have hdiff : o1Set ct (flipPair τ S) ∩ leftHalf = (o1Set ct τ ∩ leftHalf) \ (S ∩ leftHalf) := by
        ext r
        simp only [Finset.mem_inter, Finset.mem_sdiff, o1Set, Finset.mem_filter, Finset.mem_univ,
          true_and, flipPair_odd]
        by_cases hrS : r ∈ S
        · simp only [hrS, ite_true, (hS r hrS).1]
          tauto
        · simp only [hrS, ite_false]
          tauto
      rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.sub_add_cancel (Finset.card_le_card hsub)]
  unfold inSplit
  omega

abbrev Pat6 : Type := {t : Fin 6 → Fin 3 //
  (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ t r = 0)).card =
    (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ t r = 1)).card ∧
  (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ t r = 0)).card =
    (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ t r = 1)).card}

abbrev Pat3 : Type := {t : Fin 3 → Fin 3 //
  (Finset.univ.filter (fun r : Fin 3 => t r = 0)).card =
    (Finset.univ.filter (fun r : Fin 3 => t r = 1)).card}

lemma card_Pat3 : Fintype.card Pat3 = 7 := by decide

lemma card_Pat6 : Fintype.card Pat6 = 49 := by
  let ePat : Pat6 ≃ Pat3 × Pat3 :=
    { toFun := fun p =>
        (⟨fun x => p.1 ⟨x.1, by omega⟩, by
           have hmap : ∀ v : Fin 3,
               Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ p.1 r = v) =
               (Finset.univ.filter (fun x : Fin 3 => p.1 ⟨x.1, by omega⟩ = v)).image
                 (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) := by
             intro v; ext r
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
             constructor
             · rintro ⟨hlt, hv⟩; exact ⟨⟨r.1, hlt⟩, hv, rfl⟩
             · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
           have hinj : Function.Injective (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) :=
             fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)
           have h0 := p.2.1
           rw [hmap 0, hmap 1, Finset.card_image_of_injective _ hinj,
             Finset.card_image_of_injective _ hinj] at h0
           exact h0⟩,
         ⟨fun x => p.1 ⟨x.1 + 3, by omega⟩, by
           have hmap : ∀ v : Fin 3,
               Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ p.1 r = v) =
               (Finset.univ.filter (fun x : Fin 3 => p.1 ⟨x.1 + 3, by omega⟩ = v)).image
                 (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6)) := by
             intro v; ext r
             simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
             constructor
             · rintro ⟨hge, hv⟩
               refine ⟨⟨r.1 - 3, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
               have hr : (⟨r.1 - 3 + 3, by omega⟩ : Fin 6) = r := Fin.ext (by dsimp only; omega)
               rw [hr]; exact hv
             · rintro ⟨x, hx, rfl⟩; exact ⟨by dsimp only; omega, hx⟩
           have hinj : Function.Injective (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6)) :=
             fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
           have h0 := p.2.2
           rw [hmap 0, hmap 1, Finset.card_image_of_injective _ hinj,
             Finset.card_image_of_injective _ hinj] at h0
           exact h0⟩)
      invFun := fun ⟨pL, pR⟩ =>
        ⟨fun r => if h : r.1 < 3 then pL.1 ⟨r.1, h⟩ else pR.1 ⟨r.1 - 3, by omega⟩, by
          constructor
          · have hmap : ∀ v : Fin 3,
                Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧
                  (if h : r.1 < 3 then pL.1 ⟨r.1, h⟩ else pR.1 ⟨r.1 - 3, by omega⟩) = v) =
                (Finset.univ.filter (fun x : Fin 3 => pL.1 x = v)).image
                  (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) := by
              intro v; ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨hlt, hv⟩
                simp only [hlt, dite_true] at hv
                exact ⟨⟨r.1, hlt⟩, hv, rfl⟩
              · rintro ⟨x, hx, rfl⟩
                have hlt : x.1 < 3 := x.isLt
                exact ⟨hlt, by simp only [hlt, dite_true]; exact hx⟩
            have hinj : Function.Injective (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) :=
              fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)
            rw [hmap 0, hmap 1, Finset.card_image_of_injective _ hinj,
              Finset.card_image_of_injective _ hinj]
            exact pL.2
          · have hmap : ∀ v : Fin 3,
                Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧
                  (if h : r.1 < 3 then pL.1 ⟨r.1, h⟩ else pR.1 ⟨r.1 - 3, by omega⟩) = v) =
                (Finset.univ.filter (fun x : Fin 3 => pR.1 x = v)).image
                  (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6)) := by
              intro v; ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨hge, hv⟩
                have hnlt : ¬(r.1 < 3) := by omega
                simp only [hnlt, dite_false] at hv
                exact ⟨⟨r.1 - 3, by omega⟩, hv, Fin.ext (by dsimp only; omega)⟩
              · rintro ⟨x, hx, rfl⟩
                have hnlt : ¬(x.1 + 3 < 3) := by omega
                refine ⟨by dsimp only; omega, ?_⟩
                simp only [hnlt, dite_false]
                have hsub : (⟨x.1 + 3 - 3, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; omega)
                rw [hsub]; exact hx
            have hinj : Function.Injective (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6)) :=
              fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
            rw [hmap 0, hmap 1, Finset.card_image_of_injective _ hinj,
              Finset.card_image_of_injective _ hinj]
            exact pR.2⟩
      left_inv := by
        intro p; apply Subtype.ext; funext r
        by_cases h : r.1 < 3
        · simp only [h, dite_true]
        · simp only [h, dite_false]
          exact congrArg p.1 (Fin.ext (by dsimp only; omega))
      right_inv := by
        rintro ⟨pL, pR⟩
        apply Prod.ext <;> (apply Subtype.ext; funext x)
        · have hlt : x.1 < 3 := x.isLt
          simp only [hlt, dite_true]
        · have hnlt : ¬(x.1 + 3 < 3) := by omega
          simp only [hnlt, dite_false]
          exact congrArg pR.1 (Fin.ext (by dsimp only; omega)) }
  rw [Fintype.card_congr ePat, Fintype.card_prod, card_Pat3]

def patOfRep (ct : Fin 12 → Bool)
    (hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6)
    (τ : {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ ∧ inSplit ct τ}) : Pat6 :=
  ⟨fun r =>
    if ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = false then 0
    else if ct (τ.1 (rowEven r)) = true ∧ ct (τ.1 (rowOdd r)) = true then 1
    else 2, by
    have htot0 : (Finset.univ.filter (fun i : Fin 12 => ct (τ.1 i) = false)).card = 6 := by
      let e : {i : Fin 12 // ct (τ.1 i) = false} ≃ {j : Fin 12 // ct j = false} :=
        { toFun := fun x => ⟨τ.1 x.1, x.2⟩
          invFun := fun y => ⟨τ.1.symm y.1, by simp [y.2]⟩
          left_inv := fun x => Subtype.ext (τ.1.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (τ.1.apply_symm_apply y.1) }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype]
      exact hk0
    have hsp := τ.2.2
    have hcount_pair : ∀ (p : Fin 6 → Prop) [DecidablePred p],
        (Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = false)).card +
        (Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = true)).card =
        (Finset.univ.filter (fun r : Fin 6 => p r ∧ ct (τ.1 (rowEven r)) = false)).card := by
      intro p _
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ct (τ.1 (rowOdd r)) <;> tauto
      · rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
    have hcount_pair1 : ∀ (p : Fin 6 → Prop) [DecidablePred p],
        (Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = true ∧ ct (τ.1 (rowOdd r)) = true)).card +
        (Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = true)).card =
        (Finset.univ.filter (fun r : Fin 6 => p r ∧ ct (τ.1 (rowOdd r)) = true)).card := by
      intro p _
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ct (τ.1 (rowEven r)) <;> tauto
      · rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1.2.1] at h2; exact Bool.noConfusion h2.2.1
    have htot_eq : (e0Set ct τ.1).card = (o1Set ct τ.1).card := by
      have hsum_eo : (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowEven r)) = false)).card +
          (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = false)).card = 6 := by
        have hmap : (Finset.univ.filter (fun i : Fin 12 => ct (τ.1 i) = false)) =
            (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowEven r)) = false)).image rowEven ∪
            (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = false)).image rowOdd := by
          ext i
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · constructor
            · intro h; left; exact ⟨r, h, rfl⟩
            · rintro (⟨r', h, heq⟩ | ⟨r', _, heq⟩)
              · rw [← rowEven_inj heq]; exact h
              · exact absurd heq.symm (rowEven_ne_rowOdd r r')
          · constructor
            · intro h; right; exact ⟨r, h, rfl⟩
            · rintro (⟨r', _, heq⟩ | ⟨r', h, heq⟩)
              · exact absurd heq (rowEven_ne_rowOdd r' r)
              · rw [← rowOdd_inj heq]; exact h
        have hdisj : Disjoint
            ((Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowEven r)) = false)).image rowEven)
            ((Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = false)).image rowOdd) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨r2, _, heq⟩
          exact rowEven_ne_rowOdd r1 r2 heq.symm
        rw [hmap, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ rowEven_inj,
          Finset.card_image_of_injective _ rowOdd_inj] at htot0
        exact htot0
      have hodd_compl : (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = false)).card +
          (Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = true)).card = 6 := by
        rw [← Finset.card_union_of_disjoint]
        · have : Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = false) ∪
              Finset.univ.filter (fun r : Fin 6 => ct (τ.1 (rowOdd r)) = true) = Finset.univ := by
            ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases ct (τ.1 (rowOdd r)) <;> simp
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2; exact Bool.noConfusion h2
      unfold e0Set o1Set
      omega
    have hleft_eq : (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ ct (τ.1 (rowEven r)) = false)).card =
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ ct (τ.1 (rowOdd r)) = true)).card := by
      have h1 : Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ ct (τ.1 (rowEven r)) = false) =
          e0Set ct τ.1 ∩ leftHalf := by
        ext r; simp [e0Set, leftHalf, and_comm]
      have h2 : Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ ct (τ.1 (rowOdd r)) = true) =
          o1Set ct τ.1 ∩ leftHalf := by
        ext r; simp [o1Set, leftHalf, and_comm]
      rw [h1, h2]; exact hsp
    have hright_eq : (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ ct (τ.1 (rowEven r)) = false)).card =
        (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ ct (τ.1 (rowOdd r)) = true)).card := by
      have hsplit : ∀ (q : Fin 6 → Prop) [DecidablePred q],
          (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ q r)).card +
          (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ q r)).card =
          (Finset.univ.filter q).card := by
        intro q _
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext r
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          have : r.1 < 3 ∨ 3 ≤ r.1 := by omega
          tauto
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          omega
      have h1 := hsplit (fun r => ct (τ.1 (rowEven r)) = false)
      have h2 := hsplit (fun r => ct (τ.1 (rowOdd r)) = true)
      unfold e0Set o1Set at htot_eq
      omega
    have hf0 : ∀ (p : Fin 6 → Prop) [DecidablePred p],
        Finset.univ.filter (fun r : Fin 6 => p r ∧
          (if ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = false then (0 : Fin 3)
           else if ct (τ.1 (rowEven r)) = true ∧ ct (τ.1 (rowOdd r)) = true then 1 else 2) = 0) =
        Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = false) := by
      intro p _; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
    have hf1 : ∀ (p : Fin 6 → Prop) [DecidablePred p],
        Finset.univ.filter (fun r : Fin 6 => p r ∧
          (if ct (τ.1 (rowEven r)) = false ∧ ct (τ.1 (rowOdd r)) = false then (0 : Fin 3)
           else if ct (τ.1 (rowEven r)) = true ∧ ct (τ.1 (rowOdd r)) = true then 1 else 2) = 1) =
        Finset.univ.filter (fun r : Fin 6 => p r ∧
          ct (τ.1 (rowEven r)) = true ∧ ct (τ.1 (rowOdd r)) = true) := by
      intro p _; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> simp_all
    constructor
    · dsimp only
      rw [hf0 (fun r : Fin 6 => r.1 < 3), hf1 (fun r : Fin 6 => r.1 < 3)]
      have a := hcount_pair (fun r => r.1 < 3)
      have b := hcount_pair1 (fun r => r.1 < 3)
      omega
    · dsimp only
      rw [hf0 (fun r : Fin 6 => 3 ≤ r.1), hf1 (fun r : Fin 6 => 3 ≤ r.1)]
      have a := hcount_pair (fun r => 3 ≤ r.1)
      have b := hcount_pair1 (fun r => 3 ≤ r.1)
      omega⟩

lemma card_baseReps_inSplit_fiber (ct : Fin 12 → Bool)
    (hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6) (P0 : Pat6) :
    (Finset.univ.filter (fun τ : {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ ∧ inSplit ct τ} =>
      patOfRep ct hk0 τ = P0)).card = (6).factorial * (6).factorial := by
  let C0 := {j : Fin 12 // ct j = false}
  let C1 := {j : Fin 12 // ct j = true}
  have hc0 : Fintype.card C0 = 6 := by rw [Fintype.card_subtype]; exact hk0
  have hc1 : Fintype.card C1 = 6 := by
    have hunion : Finset.univ.filter (fun j : Fin 12 => ct j = false) ∪
        Finset.univ.filter (fun j : Fin 12 => ct j = true) = Finset.univ := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases ct j <;> simp
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 12 => ct j = false))
        (Finset.univ.filter (fun j : Fin 12 => ct j = true)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h1] at h2; exact Bool.noConfusion h2
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hk0] at htot
    rw [Fintype.card_subtype]
    omega
  let slot0 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 =>
    let r : Fin 6 := ⟨i.1 / 2, by omega⟩
    if i.1 % 2 = 0 then P0.1 r = 0 ∨ P0.1 r = 2 else P0.1 r = 0)
  let slot1 : Finset (Fin 12) := Finset.univ.filter (fun i : Fin 12 =>
    let r : Fin 6 := ⟨i.1 / 2, by omega⟩
    if i.1 % 2 = 0 then P0.1 r = 1 else P0.1 r = 1 ∨ P0.1 r = 2)
  have hdisj_slot : Disjoint slot0 slot1 := by
    rw [Finset.disjoint_left]; intro i h0 h1
    simp only [slot0, slot1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    generalize hv : P0.1 ⟨i.1 / 2, by omega⟩ = v
    rw [hv] at h0 h1
    split_ifs at h0 h1 <;> fin_cases v <;> simp at h0 h1
  have hunion_slot : slot0 ∪ slot1 = Finset.univ := by
    ext i
    simp only [slot0, slot1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize hv : P0.1 ⟨i.1 / 2, by omega⟩ = v
    split_ifs <;> fin_cases v <;> simp
  have hcard_slot0 : slot0.card = 6 := by
    have hcard_r : ∀ v : Fin 3,
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = v)).card =
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ P0.1 r = v)).card +
        (Finset.univ.filter (fun r : Fin 6 => 3 ≤ r.1 ∧ P0.1 r = v)).card := by
      intro v
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have : r.1 < 3 ∨ 3 ≤ r.1 := by omega
        tauto
      · rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have h01 : (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0)).card =
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 1)).card := by
      rw [hcard_r 0, hcard_r 1, P0.2.1, P0.2.2]
    have hsum3 : (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0)).card +
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 1)).card +
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 2)).card = 6 := by
      have hu : Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0) ∪
          Finset.univ.filter (fun r : Fin 6 => P0.1 r = 1) ∪
          Finset.univ.filter (fun r : Fin 6 => P0.1 r = 2) = Finset.univ := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        generalize hv : P0.1 r = v; fin_cases v <;> simp
      have hd1 : Disjoint (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0))
          (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact absurd h2 (by decide)
      have hd2 : Disjoint (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0) ∪
          Finset.univ.filter (fun r : Fin 6 => P0.1 r = 1))
          (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 2)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1 <;> (rw [h1] at h2; exact absurd h2 (by decide))
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hu,
        Finset.card_univ, Fintype.card_fin]
    have hmap : slot0 =
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0 ∨ P0.1 r = 2)).image rowEven ∪
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0)).image rowOdd := by
      ext i
      simp only [slot0, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        simp only [he, ite_true, hd]
        constructor
        · intro h; left; exact ⟨r, h, rfl⟩
        · rintro (⟨r', h, heq⟩ | ⟨r', _, heq⟩)
          · rw [← rowEven_inj heq]; exact h
          · exact absurd heq.symm (rowEven_ne_rowOdd r r')
      · have ho : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have hd : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        simp only [ho, ite_false, hd]
        constructor
        · intro h; right; exact ⟨r, h, rfl⟩
        · rintro (⟨r', _, heq⟩ | ⟨r', h, heq⟩)
          · exact absurd heq (rowEven_ne_rowOdd r' r)
          · rw [← rowOdd_inj heq]; exact h
    have hdisj2 : Disjoint
        ((Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0 ∨ P0.1 r = 2)).image rowEven)
        ((Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0)).image rowOdd) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r2, _, heq⟩
      exact rowEven_ne_rowOdd r1 r2 heq.symm
    have h02 : (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0 ∨ P0.1 r = 2)).card =
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 0)).card +
        (Finset.univ.filter (fun r : Fin 6 => P0.1 r = 2)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp [Finset.mem_union, Finset.mem_filter]
      · rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact absurd h2 (by decide)
    rw [hmap, Finset.card_union_of_disjoint hdisj2,
      Finset.card_image_of_injective _ rowEven_inj,
      Finset.card_image_of_injective _ rowOdd_inj, h02]
    omega
  have hcard_slot1 : slot1.card = 6 := by
    have h := Finset.card_union_of_disjoint hdisj_slot
    rw [hunion_slot, Finset.card_univ, Fintype.card_fin, hcard_slot0] at h
    omega
  have hslot_iff : ∀ (τ : Equiv.Perm (Fin 12)),
      (∀ i : Fin 12, ct (τ i) = false ↔ i ∈ slot0) →
      isBaseRep ct τ ∧ inSplit ct τ ∧
        (∀ r : Fin 6,
          (if ct (τ (rowEven r)) = false ∧ ct (τ (rowOdd r)) = false then (0 : Fin 3)
           else if ct (τ (rowEven r)) = true ∧ ct (τ (rowOdd r)) = true then 1 else 2) = P0.1 r) := by
    intro τ hiff
    have hval : ∀ r : Fin 6,
        (if ct (τ (rowEven r)) = false ∧ ct (τ (rowOdd r)) = false then (0 : Fin 3)
         else if ct (τ (rowEven r)) = true ∧ ct (τ (rowOdd r)) = true then 1 else 2) = P0.1 r ∧
        ¬(ct (τ (rowEven r)) = true ∧ ct (τ (rowOdd r)) = false) := by
      intro r
      have he : ct (τ (rowEven r)) = false ↔ P0.1 r = 0 ∨ P0.1 r = 2 := by
        rw [hiff]
        simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        simp [h1, h2]
      have ho : ct (τ (rowOdd r)) = false ↔ P0.1 r = 0 := by
        rw [hiff]
        simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowOdd]; omega
        simp [h1, h2]
      generalize hp : P0.1 r = v; fin_cases v
      · have a : ct (τ (rowEven r)) = false := he.mpr (Or.inl hp)
        have b : ct (τ (rowOdd r)) = false := ho.mpr hp
        simp [a, b]
      · have a : ct (τ (rowEven r)) = true := by
          cases h : ct (τ (rowEven r))
          · exfalso; rcases he.mp h with h0 | h2
            · rw [hp] at h0; exact absurd h0 (by decide)
            · rw [hp] at h2; exact absurd h2 (by decide)
          · rfl
        have b : ct (τ (rowOdd r)) = true := by
          cases h : ct (τ (rowOdd r))
          · exfalso; have h0 := ho.mp h; rw [hp] at h0; exact absurd h0 (by decide)
          · rfl
        simp [a, b]
      · have a : ct (τ (rowEven r)) = false := he.mpr (Or.inr hp)
        have b : ct (τ (rowOdd r)) = true := by
          cases h : ct (τ (rowOdd r))
          · exfalso; have h0 := ho.mp h; rw [hp] at h0; exact absurd h0 (by decide)
          · rfl
        simp [a, b]
    refine ⟨fun r => (hval r).2, ?_, fun r => (hval r).1⟩
    unfold inSplit
    have h1 : e0Set ct τ ∩ leftHalf =
        Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ (P0.1 r = 0 ∨ P0.1 r = 2)) := by
      ext r
      simp only [Finset.mem_inter, e0Set, leftHalf, Finset.mem_filter, Finset.mem_univ, true_and]
      have he : ct (τ (rowEven r)) = false ↔ P0.1 r = 0 ∨ P0.1 r = 2 := by
        rw [hiff]
        simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
          apply Fin.ext; dsimp only [rowEven]; omega
        simp [h1, h2]
      tauto
    have h2 : o1Set ct τ ∩ leftHalf =
        Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ (P0.1 r = 1 ∨ P0.1 r = 2)) := by
      ext r
      simp only [Finset.mem_inter, o1Set, leftHalf, Finset.mem_filter, Finset.mem_univ, true_and]
      have ho : ct (τ (rowOdd r)) = true ↔ P0.1 r = 1 ∨ P0.1 r = 2 := by
        have ho' : ct (τ (rowOdd r)) = false ↔ P0.1 r = 0 := by
          rw [hiff]
          simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
          have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
            apply Fin.ext; dsimp only [rowOdd]; omega
          simp [h1, h2]
        generalize hp : P0.1 r = v
        rw [hp] at ho'
        cases h : ct (τ (rowOdd r)) <;> fin_cases v <;> simp_all
      tauto
    rw [h1, h2]
    have hs02 : (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ (P0.1 r = 0 ∨ P0.1 r = 2))).card =
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ P0.1 r = 0)).card +
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ P0.1 r = 2)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro r ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rw [ha.2] at hb; exact absurd hb.2 (by decide)
    have hs12 : (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ (P0.1 r = 1 ∨ P0.1 r = 2))).card =
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ P0.1 r = 1)).card +
        (Finset.univ.filter (fun r : Fin 6 => r.1 < 3 ∧ P0.1 r = 2)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro r ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rw [ha.2] at hb; exact absurd hb.2 (by decide)
    rw [hs02, hs12, P0.2.1]
  let Fib := {τ : {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ ∧ inSplit ct τ} // patOfRep ct hk0 τ = P0}
  let eFib : Fib ≃ ({i : Fin 12 // i ∈ slot0} ≃ C0) × ({i : Fin 12 // i ∈ slot1} ≃ C1) :=
    { toFun := fun x =>
        have hmem0 : ∀ i : Fin 12, ct (x.1.1 i) = false ↔ i ∈ slot0 := by
          intro i
          rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · have hp := congrFun (congrArg Subtype.val x.2) r
            dsimp only [patOfRep] at hp
            have hrep := x.1.2.1 r
            have h1 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
            have h2 : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowEven]; omega
            simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and, h1, ite_true, h2]
            cases he : ct (x.1.1 (rowEven r)) <;> cases ho : ct (x.1.1 (rowOdd r)) <;>
              simp_all
            rw [← hp]; decide
          · have hp := congrFun (congrArg Subtype.val x.2) r
            dsimp only [patOfRep] at hp
            have hrep := x.1.2.1 r
            have h1 : (rowOdd r).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
            have h2 : (⟨(rowOdd r).1 / 2, by omega⟩ : Fin 6) = r := by
              apply Fin.ext; dsimp only [rowOdd]; omega
            simp only [slot0, Finset.mem_filter, Finset.mem_univ, true_and, h1, ite_false, h2]
            cases he : ct (x.1.1 (rowEven r)) <;> cases ho : ct (x.1.1 (rowOdd r)) <;>
              simp_all <;> (rw [← hp]; decide)
        have hmem1 : ∀ i : Fin 12, ct (x.1.1 i) = true ↔ i ∈ slot1 := by
          intro i
          have hi : i ∈ slot0 ∨ i ∈ slot1 := by
            rw [← Finset.mem_union, hunion_slot]; exact Finset.mem_univ i
          have hnot : ¬(i ∈ slot0 ∧ i ∈ slot1) := fun ⟨a, b⟩ => Finset.disjoint_left.mp hdisj_slot a b
          cases hct : ct (x.1.1 i)
          · have := (hmem0 i).mp hct; tauto
          · have : i ∉ slot0 := fun h0 => by have := (hmem0 i).mpr h0; rw [hct] at this; exact Bool.noConfusion this
            tauto
        ( { toFun := fun i => ⟨x.1.1 i.1, (hmem0 i.1).mpr i.2⟩
            invFun := fun j => ⟨x.1.1.symm j.1, (hmem0 _).mp (by simp [j.2])⟩
            left_inv := fun i => Subtype.ext (x.1.1.symm_apply_apply i.1)
            right_inv := fun j => Subtype.ext (x.1.1.apply_symm_apply j.1) },
          { toFun := fun i => ⟨x.1.1 i.1, (hmem1 i.1).mpr i.2⟩
            invFun := fun j => ⟨x.1.1.symm j.1, (hmem1 _).mp (by simp [j.2])⟩
            left_inv := fun i => Subtype.ext (x.1.1.symm_apply_apply i.1)
            right_inv := fun j => Subtype.ext (x.1.1.apply_symm_apply j.1) } )
      invFun := fun ⟨f0, f1⟩ =>
        let τ : Equiv.Perm (Fin 12) :=
          { toFun := fun i =>
              if h : i ∈ slot0 then (f0 ⟨i, h⟩).1
              else (f1 ⟨i, by
                have hi : i ∈ slot0 ∪ slot1 := by rw [hunion_slot]; exact Finset.mem_univ i
                rcases Finset.mem_union.mp hi with h0 | h1
                · exact absurd h0 h
                · exact h1⟩).1
            invFun := fun j =>
              if h : ct j = false then (f0.symm ⟨j, h⟩).1
              else (f1.symm ⟨j, by cases hc : ct j <;> simp_all⟩).1
            left_inv := by
              intro i
              by_cases h : i ∈ slot0
              · simp only [h, dite_true, (f0 ⟨i, h⟩).2]
                exact congrArg Subtype.val (f0.symm_apply_apply ⟨i, h⟩)
              · have h1 : i ∈ slot1 := by
                  have hi : i ∈ slot0 ∪ slot1 := by rw [hunion_slot]; exact Finset.mem_univ i
                  rcases Finset.mem_union.mp hi with h0 | h1
                  · exact absurd h0 h
                  · exact h1
                have ht : ct (f1 ⟨i, h1⟩).1 = true := (f1 ⟨i, h1⟩).2
                simp only [h, dite_false, ht, Bool.true_eq_false]
                exact congrArg Subtype.val (f1.symm_apply_apply ⟨i, h1⟩)
            right_inv := by
              intro j
              by_cases h : ct j = false
              · simp only [h, dite_true, (f0.symm ⟨j, h⟩).2]
                exact congrArg Subtype.val (f0.apply_symm_apply ⟨j, h⟩)
              · have ht : ct j = true := by cases hc : ct j <;> simp_all
                have hn0 : (f1.symm ⟨j, ht⟩).1 ∉ slot0 :=
                  fun h0 => Finset.disjoint_left.mp hdisj_slot h0 (f1.symm ⟨j, ht⟩).2
                simp only [ht, Bool.true_eq_false, dite_false, hn0]
                exact congrArg Subtype.val (f1.apply_symm_apply ⟨j, ht⟩) }
        have hiff : ∀ i : Fin 12, ct (τ i) = false ↔ i ∈ slot0 := by
          intro i
          dsimp only [τ, Equiv.coe_fn_mk]
          by_cases h : i ∈ slot0
          · simp [h, (f0 ⟨i, h⟩).2]
          · have h1 : i ∈ slot1 := by
              have hi : i ∈ slot0 ∪ slot1 := by rw [hunion_slot]; exact Finset.mem_univ i
              rcases Finset.mem_union.mp hi with h0 | h1
              · exact absurd h0 h
              · exact h1
            simp only [h, dite_false, iff_false]
            rw [(f1 ⟨i, h1⟩).2]; decide
        have hspec := hslot_iff τ hiff
        ⟨⟨τ, hspec.1, hspec.2.1⟩, Subtype.ext (funext hspec.2.2)⟩
      left_inv := by
        rintro ⟨⟨τ, hrep, hsp⟩, hpat⟩
        apply Subtype.ext
        apply Subtype.ext
        apply Equiv.ext
        intro i
        dsimp only [Equiv.coe_fn_mk]
        split_ifs <;> rfl
      right_inv := by
        rintro ⟨f0, f1⟩
        apply Prod.ext
        · apply Equiv.ext; intro ⟨i, hi⟩; apply Subtype.ext; simp
        · apply Equiv.ext; intro ⟨i, hi⟩; apply Subtype.ext
          have hn0 : i ∉ slot0 := fun h0 => Finset.disjoint_left.mp hdisj_slot h0 hi
          simp [hn0] }
  have hcard : Fintype.card Fib = (6).factorial * (6).factorial := by
    rw [Fintype.card_congr eFib, Fintype.card_prod]
    have h0 : Fintype.card ({i : Fin 12 // i ∈ slot0} ≃ C0) = (6).factorial := by
      have e0 : {i : Fin 12 // i ∈ slot0} ≃ Fin 6 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_slot0)
      have e1 : C0 ≃ Fin 6 := Fintype.equivFinOfCardEq hc0
      rw [Fintype.card_congr (Equiv.equivCongr e0 e1), Fintype.card_perm, Fintype.card_fin]
    have h1 : Fintype.card ({i : Fin 12 // i ∈ slot1} ≃ C1) = (6).factorial := by
      have e0 : {i : Fin 12 // i ∈ slot1} ≃ Fin 6 :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_slot1)
      have e1 : C1 ≃ Fin 6 := Fintype.equivFinOfCardEq hc1
      rw [Fintype.card_congr (Equiv.equivCongr e0 e1), Fintype.card_perm, Fintype.card_fin]
    rw [h0, h1]
  rw [← Fintype.card_subtype]
  exact hcard

lemma card_baseReps_inSplit (ct : Fin 12 → Bool)
    (hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ inSplit ct τ)).card =
      49 * (6).factorial * (6).factorial := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ ∧ inSplit ct τ}))
    (t := (Finset.univ : Finset Pat6)) (f := patOfRep ct hk0) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at hsum
  rw [← Fintype.card_subtype, hsum]
  simp only [card_baseReps_inSplit_fiber ct hk0, Finset.sum_const, Finset.card_univ, card_Pat6,
    smul_eq_mul, mul_assoc]
def shift3 (k : Fin 3) : Equiv.Perm (Fin 3) :=
  { toFun := fun x => ⟨(x.1 + k.1) % 3, by omega⟩
    invFun := fun x => ⟨(x.1 + 3 - k.1) % 3, by omega⟩
    left_inv := fun x => Fin.ext (by dsimp only; omega)
    right_inv := fun x => Fin.ext (by dsimp only; omega) }

def splitPerm (pL pR : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 6) :=
  { toFun := fun r =>
      if h : r.1 < 3 then ⟨(pL ⟨r.1, h⟩).1, by omega⟩
      else ⟨(pR ⟨r.1 - 3, by omega⟩).1 + 3, by omega⟩
    invFun := fun r =>
      if h : r.1 < 3 then ⟨(pL.symm ⟨r.1, h⟩).1, by omega⟩
      else ⟨(pR.symm ⟨r.1 - 3, by omega⟩).1 + 3, by omega⟩
    left_inv := by
      intro r
      by_cases h : r.1 < 3
      · have h2 : (pL ⟨r.1, h⟩).1 < 3 := (pL ⟨r.1, h⟩).isLt
        simp only [h, dite_true, h2]
        apply Fin.ext; dsimp only
        exact congrArg Fin.val (pL.symm_apply_apply ⟨r.1, h⟩)
      · have h2 : ¬((pR ⟨r.1 - 3, by omega⟩).1 + 3 < 3) := by omega
        simp only [h, dite_false, h2]
        apply Fin.ext; dsimp only
        have hsub : (⟨(pR ⟨r.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin 3) =
            pR ⟨r.1 - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub]
        have := congrArg Fin.val (pR.symm_apply_apply ⟨r.1 - 3, by omega⟩)
        dsimp only at this
        omega
    right_inv := by
      intro r
      by_cases h : r.1 < 3
      · have h2 : (pL.symm ⟨r.1, h⟩).1 < 3 := (pL.symm ⟨r.1, h⟩).isLt
        simp only [h, dite_true, h2]
        apply Fin.ext; dsimp only
        exact congrArg Fin.val (pL.apply_symm_apply ⟨r.1, h⟩)
      · have h2 : ¬((pR.symm ⟨r.1 - 3, by omega⟩).1 + 3 < 3) := by omega
        simp only [h, dite_false, h2]
        apply Fin.ext; dsimp only
        have hsub : (⟨(pR.symm ⟨r.1 - 3, by omega⟩).1 + 3 - 3, by omega⟩ : Fin 3) =
            pR.symm ⟨r.1 - 3, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub]
        have := congrArg Fin.val (pR.apply_symm_apply ⟨r.1 - 3, by omega⟩)
        dsimp only at this
        omega }

def lift3L (s : Finset (Fin 3)) : Finset (Fin 6) :=
  s.image (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6))

def lift3R (s : Finset (Fin 3)) : Finset (Fin 6) :=
  s.image (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6))

def mkPerm12 (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ : Equiv.Perm (Fin 6)) (f0 f1 : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) :
    Equiv.Perm (Fin 12) :=
  { toFun := fun i =>
      if h : i.1 % 2 = 0 then
        let r : Fin 6 := ⟨i.1 / 2, by omega⟩
        if r ∈ A then (e0 (f0 r)).1 else (e1 (f1 r)).1
      else
        let r : Fin 6 := ψ.symm ⟨i.1 / 2, by omega⟩
        if r ∈ A then (e1 (f1 r)).1 else (e0 (f0 r)).1
    invFun := fun j =>
      if h : ct j = false then
        let r := f0.symm (e0.symm ⟨j, h⟩)
        if r ∈ A then rowEven r else rowOdd (ψ r)
      else
        let r := f1.symm (e1.symm ⟨j, by cases hc : ct j <;> simp_all⟩)
        if r ∈ A then rowOdd (ψ r) else rowEven r
    left_inv := by
      intro i; dsimp only
      have h0_back : ∀ (r : Fin 6) (hp : ct (e0 (f0 r)).1 = false),
          f0.symm (e0.symm ⟨(e0 (f0 r)).1, hp⟩) = r := fun r hp => by
        have hsub : (⟨(e0 (f0 r)).1, hp⟩ : {j : Fin 12 // ct j = false}) = e0 (f0 r) := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      have h1_back : ∀ (r : Fin 6) (hp : ct (e1 (f1 r)).1 = true),
          f1.symm (e1.symm ⟨(e1 (f1 r)).1, hp⟩) = r := fun r hp => by
        have hsub : (⟨(e1 (f1 r)).1, hp⟩ : {j : Fin 12 // ct j = true}) = e1 (f1 r) := Subtype.ext rfl
        rw [hsub, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨s, rfl⟩
      · have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r :=
          Fin.ext (by dsimp only [rowEven]; omega)
        simp only [he, dite_true, hd]
        by_cases hr : r ∈ A
        · simp only [hr, ite_true, (e0 (f0 r)).2, dite_true, h0_back]
        · simp only [hr, ite_false, (e1 (f1 r)).2, Bool.true_eq_false, dite_false, h1_back]
      · have ho : ¬((rowOdd s).1 % 2 = 0) := by dsimp only [rowOdd]; omega
        have hd : (⟨(rowOdd s).1 / 2, by omega⟩ : Fin 6) = s :=
          Fin.ext (by dsimp only [rowOdd]; omega)
        simp only [ho, dite_false, hd]
        have hs : ψ (ψ.symm s) = s := ψ.apply_symm_apply s
        by_cases hr : ψ.symm s ∈ A
        · simp only [hr, ite_true, (e1 (f1 (ψ.symm s))).2, Bool.true_eq_false, dite_false,
            h1_back, hs]
        · simp only [hr, ite_false, (e0 (f0 (ψ.symm s))).2, dite_true, h0_back, hs]
    right_inv := by
      intro j; dsimp only
      have he : ∀ r : Fin 6, (rowEven r).1 % 2 = 0 := fun r => by dsimp only [rowEven]; omega
      have hde : ∀ r : Fin 6, (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r :=
        fun r => Fin.ext (by dsimp only [rowEven]; omega)
      have ho : ∀ s : Fin 6, ¬((rowOdd s).1 % 2 = 0) := fun s => by dsimp only [rowOdd]; omega
      have hdo : ∀ s : Fin 6, (⟨(rowOdd s).1 / 2, by omega⟩ : Fin 6) = s :=
        fun s => Fin.ext (by dsimp only [rowOdd]; omega)
      by_cases h : ct j = false
      · simp only [h, dite_true]
        by_cases hr : f0.symm (e0.symm ⟨j, h⟩) ∈ A
        · simp only [hr, ite_true, he, dite_true, hde, Equiv.apply_symm_apply]
        · simp only [hr, ite_false, ho, dite_false, hdo, Equiv.symm_apply_apply,
            Equiv.apply_symm_apply]
      · have ht : ct j = true := by cases hc : ct j <;> simp_all
        simp only [ht, Bool.true_eq_false, dite_false]
        by_cases hr : f1.symm (e1.symm ⟨j, ht⟩) ∈ A
        · simp only [hr, ite_true, ho, dite_false, hdo, Equiv.symm_apply_apply,
            Equiv.apply_symm_apply]
        · simp only [hr, ite_false, he, dite_true, hde, Equiv.apply_symm_apply] }

lemma mkPerm12_even (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ f0 f1 : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) (r : Fin 6) :
    mkPerm12 ct e0 e1 ψ f0 f1 A (rowEven r) =
      if r ∈ A then (e0 (f0 r)).1 else (e1 (f1 r)).1 := by
  dsimp only [mkPerm12, Equiv.coe_fn_mk]
  have he : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
  have hd : (⟨(rowEven r).1 / 2, by omega⟩ : Fin 6) = r :=
    Fin.ext (by dsimp only [rowEven]; omega)
  simp only [he, dite_true, hd]

lemma mkPerm12_odd (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ f0 f1 : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) (r : Fin 6) :
    mkPerm12 ct e0 e1 ψ f0 f1 A (rowOdd (ψ r)) =
      if r ∈ A then (e1 (f1 r)).1 else (e0 (f0 r)).1 := by
  dsimp only [mkPerm12, Equiv.coe_fn_mk]
  have ho : (rowOdd (ψ r)).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
  have hd : (⟨(rowOdd (ψ r)).1 / 2, by omega⟩ : Fin 6) = ψ r :=
    Fin.ext (by dsimp only [rowOdd]; omega)
  simp only [ho, dite_false, hd, Equiv.symm_apply_apply]

lemma e0Set_mkPerm12 (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ f0 f1 : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) :
    e0Set ct (mkPerm12 ct e0 e1 ψ f0 f1 A) = A := by
  ext r
  simp only [e0Set, Finset.mem_filter, Finset.mem_univ, true_and, mkPerm12_even]
  by_cases hr : r ∈ A
  · simp [hr, (e0 (f0 r)).2]
  · simp only [hr, ite_false, iff_false]
    rw [(e1 (f1 r)).2]; decide

lemma o1Set_mkPerm12 (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ f0 f1 : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) :
    o1Set ct (mkPerm12 ct e0 e1 ψ f0 f1 A) = A.image ψ := by
  ext s
  simp only [o1Set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hs : s = ψ (ψ.symm s) := (ψ.apply_symm_apply s).symm
  conv_lhs => rw [hs]
  rw [mkPerm12_odd]
  by_cases hr : ψ.symm s ∈ A
  · simp only [hr, ite_true, (e1 (f1 (ψ.symm s))).2, true_iff]
    exact ⟨ψ.symm s, hr, ψ.apply_symm_apply s⟩
  · simp only [hr, ite_false]
    rw [(e0 (f0 (ψ.symm s))).2]
    constructor
    · intro h; exact Bool.noConfusion h
    · rintro ⟨r, hrA, rfl⟩
      rw [ψ.symm_apply_apply] at hr
      exact absurd hrA hr

lemma exists_unique_mkPerm12 (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (ψ : Equiv.Perm (Fin 6)) (σ : Equiv.Perm (Fin 12)) (A : Finset (Fin 6))
    (hE : e0Set ct σ = A) (hO : o1Set ct σ = A.image ψ) :
    ∃! p : Equiv.Perm (Fin 6) × Equiv.Perm (Fin 6),
      mkPerm12 ct e0 e1 ψ p.1 p.2 A = σ := by
  have hE' : ∀ r : Fin 6, ct (σ (rowEven r)) = false ↔ r ∈ A := by
    intro r
    have := Finset.ext_iff.mp hE r
    simpa only [e0Set, Finset.mem_filter, Finset.mem_univ, true_and] using this
  have hO' : ∀ r : Fin 6, ct (σ (rowOdd (ψ r))) = true ↔ r ∈ A := by
    intro r
    have := Finset.ext_iff.mp hO (ψ r)
    simp only [o1Set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at this
    rw [this]
    exact ⟨fun ⟨r', hr', heq⟩ => ψ.injective heq ▸ hr', fun hr => ⟨r, hr, rfl⟩⟩
  let g0 : Fin 6 → Fin 6 := fun r =>
    if h : r ∈ A then e0.symm ⟨σ (rowEven r), (hE' r).mpr h⟩
    else e0.symm ⟨σ (rowOdd (ψ r)), by
      cases hc : ct (σ (rowOdd (ψ r)))
      · rfl
      · exfalso; exact h ((hO' r).mp hc)⟩
  let g1 : Fin 6 → Fin 6 := fun r =>
    if h : r ∈ A then e1.symm ⟨σ (rowOdd (ψ r)), (hO' r).mpr h⟩
    else e1.symm ⟨σ (rowEven r), by
      cases hc : ct (σ (rowEven r))
      · exfalso; exact h ((hE' r).mp hc)
      · rfl⟩
  have hg0_inj : Function.Injective g0 := by
    intro r₁ r₂ heq
    have hval : (e0 (g0 r₁)).1 = (e0 (g0 r₂)).1 := congrArg (fun x => (e0 x).1) heq
    dsimp only [g0] at hval
    by_cases h1 : r₁ ∈ A <;> by_cases h2 : r₂ ∈ A <;> simp only [h1, h2, dite_true, dite_false,
      Equiv.apply_symm_apply] at hval
    · exact rowEven_inj (σ.injective hval)
    · exact absurd (σ.injective hval) (rowEven_ne_rowOdd r₁ (ψ r₂))
    · exact absurd (σ.injective hval).symm (rowEven_ne_rowOdd r₂ (ψ r₁))
    · exact ψ.injective (rowOdd_inj (σ.injective hval))
  have hg1_inj : Function.Injective g1 := by
    intro r₁ r₂ heq
    have hval : (e1 (g1 r₁)).1 = (e1 (g1 r₂)).1 := congrArg (fun x => (e1 x).1) heq
    dsimp only [g1] at hval
    by_cases h1 : r₁ ∈ A <;> by_cases h2 : r₂ ∈ A <;> simp only [h1, h2, dite_true, dite_false,
      Equiv.apply_symm_apply] at hval
    · exact ψ.injective (rowOdd_inj (σ.injective hval))
    · exact absurd (σ.injective hval).symm (rowEven_ne_rowOdd r₂ (ψ r₁))
    · exact absurd (σ.injective hval) (rowEven_ne_rowOdd r₁ (ψ r₂))
    · exact rowEven_inj (σ.injective hval)
  let f0 : Equiv.Perm (Fin 6) := Equiv.ofBijective g0 (Finite.injective_iff_bijective.mp hg0_inj)
  let f1 : Equiv.Perm (Fin 6) := Equiv.ofBijective g1 (Finite.injective_iff_bijective.mp hg1_inj)
  refine ⟨(f0, f1), ?_, ?_⟩
  · apply Equiv.ext
    intro i
    rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · rw [mkPerm12_even]
      by_cases hr : r ∈ A
      · simp [hr, f0, g0]
      · simp [hr, f1, g1]
    · have hs : s = ψ (ψ.symm s) := (ψ.apply_symm_apply s).symm
      rw [hs, mkPerm12_odd]
      by_cases hr : ψ.symm s ∈ A
      · simp [hr, f1, g1]
      · simp [hr, f0, g0]
  · rintro ⟨f0', f1'⟩ hEq
    refine Prod.ext ?_ ?_
    · apply Equiv.ext; intro r
      apply e0.injective
      apply Subtype.ext
      by_cases hr : r ∈ A
      · have h1 := congrArg (fun τ : Equiv.Perm (Fin 12) => τ (rowEven r)) hEq
        rw [mkPerm12_even] at h1
        simp only [hr, ite_true] at h1
        simp [h1, f0, g0, hr]
      · have h1 := congrArg (fun τ : Equiv.Perm (Fin 12) => τ (rowOdd (ψ r))) hEq
        rw [mkPerm12_odd] at h1
        simp only [hr, ite_false] at h1
        simp [h1, f0, g0, hr]
    · apply Equiv.ext; intro r
      apply e1.injective
      apply Subtype.ext
      by_cases hr : r ∈ A
      · have h1 := congrArg (fun τ : Equiv.Perm (Fin 12) => τ (rowOdd (ψ r))) hEq
        rw [mkPerm12_odd] at h1
        simp only [hr, ite_true] at h1
        simp [h1, f1, g1, hr]
      · have h1 := congrArg (fun τ : Equiv.Perm (Fin 12) => τ (rowEven r)) hEq
        rw [mkPerm12_even] at h1
        simp only [hr, ite_false] at h1
        simp [h1, f1, g1, hr]

structure BlockSpec where
  ψ : Equiv.Perm (Fin 6)
  baseA : Finset (Fin 6)
  numSw : Nat
  swA : Fin numSw → Finset (Fin 6)
  sw_ne : ∀ t, (swA t).Nonempty
  sw_disj_base : ∀ t, Disjoint (swA t) baseA
  sw_pair_disj : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (swA t₁) (swA t₂)
  numSw_le : numSw ≤ 12

def BlockSpec.setAt (B : BlockSpec) (b : Fin B.numSw → Bool) : Finset (Fin 6) :=
  B.baseA ∪ Finset.univ.biUnion (fun t => if b t then B.swA t else ∅)

lemma BlockSpec.mem_setAt (B : BlockSpec) (b : Fin B.numSw → Bool) (r : Fin 6) :
    r ∈ B.setAt b ↔ r ∈ B.baseA ∨ ∃ t : Fin B.numSw, b t = true ∧ r ∈ B.swA t := by
  simp only [BlockSpec.setAt, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨t, ht⟩)
    · exact Or.inl h
    · right; split_ifs at ht with hbt
      · exact ⟨t, hbt, ht⟩
      · exact absurd ht (Finset.notMem_empty r)
  · rintro (h | ⟨t, hbt, ht⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, by simp [hbt, ht]⟩

lemma BlockSpec.setAt_inj (B : BlockSpec) : Function.Injective B.setAt := by
  intro b₁ b₂ h
  funext t
  rcases B.sw_ne t with ⟨r, hr⟩
  have hmem : ∀ b : Fin B.numSw → Bool, r ∈ B.setAt b ↔ b t = true := by
    intro b
    simp only [BlockSpec.setAt, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro (hb | ⟨t', ht'⟩)
      · exact absurd hb (Finset.disjoint_left.mp (B.sw_disj_base t) hr)
      · by_cases hteq : t' = t
        · rw [hteq] at ht'
          cases hbt : b t <;> simp_all
        · split_ifs at ht' with hbt'
          · exact absurd ht' (Finset.disjoint_left.mp (B.sw_pair_disj t t' (Ne.symm hteq)) hr)
          · exact absurd ht' (Finset.notMem_empty r)
    · intro hbt
      right
      exact ⟨t, by simp [hbt, hr]⟩
  have h1 := (hmem b₁).symm.trans ((Finset.ext_iff.mp h r).trans (hmem b₂))
  cases hb1 : b₁ t <;> cases hb2 : b₂ t <;> simp_all

def blockCube (ct : Fin 12 → Bool)
    (e0 : Fin 6 ≃ {j : Fin 12 // ct j = false})
    (e1 : Fin 6 ≃ {j : Fin 12 // ct j = true})
    (B : BlockSpec) (f0 f1 : Equiv.Perm (Fin 6)) : Cube 12 (blockP ct) :=
  let allSw : Finset (Fin 6) := Finset.univ.biUnion B.swA
  let remA : Finset (Fin 6) := Finset.univ \ (B.baseA ∪ allSw)
  { fix := B.baseA.biUnion (fun r => {(rowEven r, (e0 (f0 r)).1), (rowOdd (B.ψ r), (e1 (f1 r)).1)}) ∪
           remA.biUnion (fun r => {(rowEven r, (e1 (f1 r)).1), (rowOdd (B.ψ r), (e0 (f0 r)).1)})
    numSw := B.numSw
    pos := fun t => (B.swA t).biUnion (fun r =>
      {(rowEven r, (e0 (f0 r)).1), (rowOdd (B.ψ r), (e1 (f1 r)).1)})
    neg := fun t => (B.swA t).biUnion (fun r =>
      {(rowEven r, (e1 (f1 r)).1), (rowOdd (B.ψ r), (e0 (f0 r)).1)})
    pos_sub := by
      intro t p hp
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with ⟨r, _, rfl | rfl⟩
      · simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and]
        have h0 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        simp [h0, (e0 (f0 r)).2]
      · simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : (rowOdd (B.ψ r)).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        simp [h1, (e1 (f1 r)).2]
    neg_disj := by
      intro t
      rw [Finset.disjoint_left]
      intro p hp hP
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rcases hp with ⟨r, _, rfl | rfl⟩
      · have h0 : (rowEven r).1 % 2 = 0 := by dsimp only [rowEven]; omega
        have := hP.mp h0
        rw [(e1 (f1 r)).2] at this
        exact Bool.noConfusion this
      · have h1 : (rowOdd (B.ψ r)).1 % 2 ≠ 0 := by dsimp only [rowOdd]; omega
        exact h1 (hP.mpr (e0 (f0 r)).2)
    eval := fun b => mkPerm12 ct e0 e1 B.ψ f0 f1 (B.setAt b)
    eval_graph := by
      intro b
      ext ⟨i, j⟩
      simp only [mem_graphPerm, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      have hpart : ∀ r : Fin 6, r ∈ B.baseA ∨ (∃ t, r ∈ B.swA t) ∨ r ∈ remA := by
        intro r
        by_cases h1 : r ∈ B.baseA
        · exact Or.inl h1
        · by_cases h2 : r ∈ allSw
          · rcases Finset.mem_biUnion.mp h2 with ⟨t, _, ht⟩
            exact Or.inr (Or.inl ⟨t, ht⟩)
          · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1, h2]⟩))
      have hset : ∀ r : Fin 6, r ∈ B.setAt b ↔
          r ∈ B.baseA ∨ ∃ t, r ∈ B.swA t ∧ b t = true := by
        intro r
        simp only [BlockSpec.setAt, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro (h | ⟨t, ht⟩)
          · exact Or.inl h
          · split_ifs at ht with hbt
            · exact Or.inr ⟨t, ht, hbt⟩
            · exact absurd ht (Finset.notMem_empty r)
        · rintro (h | ⟨t, ht, hbt⟩)
          · exact Or.inl h
          · exact Or.inr ⟨t, by simp [hbt, ht]⟩
      rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨s, rfl⟩
      · rw [mkPerm12_even]
        constructor
        · intro hj
          rcases hpart r with hbase | ⟨t, ht⟩ | hrem
          · have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inl hbase)
            simp only [hrA, ite_true] at hj
            left; left; refine ⟨r, hbase, ?_⟩; simp [hj]
          · right; refine ⟨t, ?_⟩
            by_cases hbt : b t = true
            · have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inr ⟨t, ht, hbt⟩)
              simp only [hrA, ite_true] at hj
              simp only [hbt, ite_true, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              exact ⟨r, ht, Or.inl ⟨rfl, hj.symm⟩⟩
            · have hrA : r ∉ B.setAt b := by
                rw [hset]
                rintro (hb | ⟨t', ht', hbt'⟩)
                · exact Finset.disjoint_left.mp (B.sw_disj_base t) ht hb
                · by_cases hteq : t' = t
                  · subst hteq; exact hbt hbt'
                  · exact Finset.disjoint_left.mp (B.sw_pair_disj t t' (Ne.symm hteq)) ht ht'
              simp only [hrA, ite_false] at hj
              have hbf : b t = false := by cases h : b t <;> simp_all
              simp only [hbf, Bool.false_eq_true, ite_false, Finset.mem_biUnion, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              exact ⟨r, ht, Or.inl ⟨rfl, hj.symm⟩⟩
          · have hrA : r ∉ B.setAt b := by
              have hnot := (Finset.mem_sdiff.mp hrem).2
              simp only [Finset.mem_union, allSw, Finset.mem_biUnion, Finset.mem_univ, true_and,
                not_or, not_exists] at hnot
              rw [hset]
              rintro (hb | ⟨t, ht, _⟩)
              · exact hnot.1 hb
              · exact hnot.2 t ht
            simp only [hrA, ite_false] at hj
            left; right; refine ⟨r, hrem, ?_⟩; simp [hj]
        · rintro ((⟨r', hr', hmem⟩ | ⟨r', hr', hmem⟩) | ⟨t, hmem⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨heq, hjeq⟩ | ⟨heq, _⟩
            · have := rowEven_inj heq; subst this
              have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inl hr')
              simp [hrA, hjeq]
            · exact absurd heq (rowEven_ne_rowOdd r _)
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨heq, hjeq⟩ | ⟨heq, _⟩
            · have := rowEven_inj heq; subst this
              have hnot := (Finset.mem_sdiff.mp hr').2
              simp only [Finset.mem_union, allSw, Finset.mem_biUnion, Finset.mem_univ, true_and,
                not_or, not_exists] at hnot
              have hrA : r ∉ B.setAt b := by
                rw [hset]; rintro (hb | ⟨t, ht, _⟩); exact hnot.1 hb; exact hnot.2 t ht
              simp [hrA, hjeq]
            · exact absurd heq (rowEven_ne_rowOdd r _)
          · split_ifs at hmem with hbt
            · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hmem
              rcases hmem with ⟨r', hr', ⟨heq, hjeq⟩ | ⟨heq, _⟩⟩
              · have := rowEven_inj heq; subst this
                have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inr ⟨t, hr', hbt⟩)
                simp [hrA, hjeq]
              · exact absurd heq (rowEven_ne_rowOdd r _)
            · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hmem
              rcases hmem with ⟨r', hr', ⟨heq, hjeq⟩ | ⟨heq, _⟩⟩
              · have := rowEven_inj heq; subst this
                have hrA : r ∉ B.setAt b := by
                  rw [hset]; rintro (hb | ⟨t', ht', hbt'⟩)
                  · exact Finset.disjoint_left.mp (B.sw_disj_base t) hr' hb
                  · by_cases hteq : t' = t
                    · subst hteq; exact hbt hbt'
                    · exact Finset.disjoint_left.mp (B.sw_pair_disj t t' (Ne.symm hteq)) hr' ht'
                simp [hrA, hjeq]
              · exact absurd heq (rowEven_ne_rowOdd r _)
      · set r := B.ψ.symm s
        have hs : s = B.ψ r := (B.ψ.apply_symm_apply s).symm
        rw [hs, mkPerm12_odd]
        constructor
        · intro hj
          rcases hpart r with hbase | ⟨t, ht⟩ | hrem
          · have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inl hbase)
            simp only [hrA, ite_true] at hj
            left; left; refine ⟨r, hbase, ?_⟩; simp [hj]
          · right; refine ⟨t, ?_⟩
            by_cases hbt : b t = true
            · have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inr ⟨t, ht, hbt⟩)
              simp only [hrA, ite_true] at hj
              simp only [hbt, ite_true, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq]
              exact ⟨r, ht, Or.inr ⟨rfl, hj.symm⟩⟩
            · have hrA : r ∉ B.setAt b := by
                rw [hset]
                rintro (hb | ⟨t', ht', hbt'⟩)
                · exact Finset.disjoint_left.mp (B.sw_disj_base t) ht hb
                · by_cases hteq : t' = t
                  · subst hteq; exact hbt hbt'
                  · exact Finset.disjoint_left.mp (B.sw_pair_disj t t' (Ne.symm hteq)) ht ht'
              simp only [hrA, ite_false] at hj
              have hbf : b t = false := by cases h : b t <;> simp_all
              simp only [hbf, Bool.false_eq_true, ite_false, Finset.mem_biUnion, Finset.mem_insert,
                Finset.mem_singleton, Prod.mk.injEq]
              exact ⟨r, ht, Or.inr ⟨rfl, hj.symm⟩⟩
          · have hrA : r ∉ B.setAt b := by
              have hnot := (Finset.mem_sdiff.mp hrem).2
              simp only [Finset.mem_union, allSw, Finset.mem_biUnion, Finset.mem_univ, true_and,
                not_or, not_exists] at hnot
              rw [hset]
              rintro (hb | ⟨t, ht, _⟩)
              · exact hnot.1 hb
              · exact hnot.2 t ht
            simp only [hrA, ite_false] at hj
            left; right; refine ⟨r, hrem, ?_⟩; simp [hj]
        · rintro ((⟨r', hr', hmem⟩ | ⟨r', hr', hmem⟩) | ⟨t, hmem⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨heq, _⟩ | ⟨heq, hjeq⟩
            · exact absurd heq.symm (rowEven_ne_rowOdd r' (B.ψ r))
            · have := B.ψ.injective (rowOdd_inj heq); subst this
              have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inl hr')
              simp [hrA, hjeq]
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨heq, _⟩ | ⟨heq, hjeq⟩
            · exact absurd heq.symm (rowEven_ne_rowOdd r' (B.ψ r))
            · have := B.ψ.injective (rowOdd_inj heq); subst this
              have hnot := (Finset.mem_sdiff.mp hr').2
              simp only [Finset.mem_union, allSw, Finset.mem_biUnion, Finset.mem_univ, true_and,
                not_or, not_exists] at hnot
              have hrA : r ∉ B.setAt b := by
                rw [hset]; rintro (hb | ⟨t, ht, _⟩); exact hnot.1 hb; exact hnot.2 t ht
              simp [hrA, hjeq]
          · split_ifs at hmem with hbt
            · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hmem
              rcases hmem with ⟨r', hr', ⟨heq, _⟩ | ⟨heq, hjeq⟩⟩
              · exact absurd heq.symm (rowEven_ne_rowOdd r' (B.ψ r))
              · have := B.ψ.injective (rowOdd_inj heq); subst this
                have hrA : r ∈ B.setAt b := (hset r).mpr (Or.inr ⟨t, hr', hbt⟩)
                simp [hrA, hjeq]
            · simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
                Prod.mk.injEq] at hmem
              rcases hmem with ⟨r', hr', ⟨heq, _⟩ | ⟨heq, hjeq⟩⟩
              · exact absurd heq.symm (rowEven_ne_rowOdd r' (B.ψ r))
              · have := B.ψ.injective (rowOdd_inj heq); subst this
                have hrA : r ∉ B.setAt b := by
                  rw [hset]; rintro (hb | ⟨t', ht', hbt'⟩)
                  · exact Finset.disjoint_left.mp (B.sw_disj_base t) hr' hb
                  · by_cases hteq : t' = t
                    · subst hteq; exact hbt hbt'
                    · exact Finset.disjoint_left.mp (B.sw_pair_disj t t' (Ne.symm hteq)) hr' ht'
                simp [hrA, hjeq]
    eval_inj := by
      intro b₁ b₂ h
      apply B.setAt_inj
      have h1 := congrArg (e0Set ct) h
      rw [e0Set_mkPerm12, e0Set_mkPerm12] at h1
      exact h1
    numSw_le := B.numSw_le }

inductive Block46Idx where
  | zz : Block46Idx
  | mc : Fin 3 → Fin 3 → Block46Idx
  | cm : Fin 3 → Fin 3 → Block46Idx
  | mm : Fin 3 → Fin 3 → Fin 3 → Block46Idx
  deriving DecidableEq

def equivBlock46 : Block46Idx ≃ Unit ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3 × Fin 3) :=
  { toFun := fun x => match x with
      | .zz => Sum.inl ()
      | .mc k i => Sum.inr (Sum.inl (k, i))
      | .cm k i => Sum.inr (Sum.inr (Sum.inl (k, i)))
      | .mm k i j => Sum.inr (Sum.inr (Sum.inr (k, i, j)))
    invFun := fun y => match y with
      | Sum.inl () => .zz
      | Sum.inr (Sum.inl (k, i)) => .mc k i
      | Sum.inr (Sum.inr (Sum.inl (k, i))) => .cm k i
      | Sum.inr (Sum.inr (Sum.inr (k, i, j))) => .mm k i j
    left_inv := fun x => by cases x <;> rfl
    right_inv := fun y => by
      rcases y with ⟨⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i, j⟩ <;> rfl }

instance : Fintype Block46Idx := Fintype.ofEquiv _ equivBlock46.symm

lemma card_Block46Idx : Fintype.card Block46Idx = 46 := by
  rw [Fintype.card_congr equivBlock46]
  simp

def next3 (k : Fin 3) : Fin 3 := ⟨(k.1 + 1) % 3, by omega⟩

def pred3 (t : Fin 4) : Fin 3 := ⟨t.1 - 1, by omega⟩

def blockSpec46 : Block46Idx → BlockSpec
  | .zz =>
    { ψ := Equiv.refl (Fin 6)
      baseA := ∅
      numSw := 2
      swA := fun t => if t.1 = 0 then lift3L Finset.univ else lift3R Finset.univ
      sw_ne := fun t => by
        by_cases h : t.1 = 0
        · simp only [h, ite_true]; exact ⟨⟨0, by omega⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
        · simp only [h, ite_false]; exact ⟨⟨3, by omega⟩, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      sw_disj_base := fun _ => Finset.disjoint_empty_right _
      sw_pair_disj := fun t₁ t₂ hne => by
        rw [Finset.disjoint_left]; intro r h1 h2
        fin_cases t₁ <;> fin_cases t₂
        · exact hne rfl
        · simp only [ite_true, lift3L, Finset.mem_image] at h1
          simp only [one_ne_zero, ite_false, lift3R, Finset.mem_image] at h2
          rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, heq⟩
          have := congrArg Fin.val heq; dsimp only at this; omega
        · simp only [one_ne_zero, ite_false, lift3R, Finset.mem_image] at h1
          simp only [ite_true, lift3L, Finset.mem_image] at h2
          rcases h1 with ⟨x, _, rfl⟩; rcases h2 with ⟨y, _, heq⟩
          have := congrArg Fin.val heq; dsimp only at this; omega
        · exact hne rfl
      numSw_le := by omega }
  | .mc k i =>
    { ψ := splitPerm (shift3 k) (shift3 (next3 k))
      baseA := lift3L {i}
      numSw := 4
      swA := fun t =>
        if t.1 = 0 then lift3L {next3 i}
        else lift3R {pred3 t}
      sw_ne := fun t => by
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3L, Finset.image_singleton]; exact Finset.singleton_nonempty _
        · simp only [h, ite_false, lift3R, Finset.image_singleton]; exact Finset.singleton_nonempty _
      sw_disj_base := fun t => by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [lift3L, Finset.image_singleton, Finset.mem_singleton] at h2
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only [next3] at this; omega
        · simp only [h, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
      sw_pair_disj := fun t₁ t₂ hne => by
        rw [Finset.disjoint_left]; intro r h1 h2
        by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
        · exact hne (Fin.ext (by omega))
        · simp only [h10, ite_true, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1
          simp only [h20, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [h10, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1
          simp only [h20, ite_true, lift3L, Finset.image_singleton, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [h10, h20, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1 h2
          have hv := congrArg Fin.val (h1.symm.trans h2)
          dsimp only [pred3] at hv
          exact hne (Fin.ext (by omega))
      numSw_le := by omega }
  | .cm k i =>
    { ψ := splitPerm (shift3 (next3 k)) (shift3 k)
      baseA := lift3R {i}
      numSw := 4
      swA := fun t =>
        if t.1 = 0 then lift3R {next3 i}
        else lift3L {pred3 t}
      sw_ne := fun t => by
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3R, Finset.image_singleton]; exact Finset.singleton_nonempty _
        · simp only [h, ite_false, lift3L, Finset.image_singleton]; exact Finset.singleton_nonempty _
      sw_disj_base := fun t => by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [lift3R, Finset.image_singleton, Finset.mem_singleton] at h2
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only [next3] at this; omega
        · simp only [h, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
      sw_pair_disj := fun t₁ t₂ hne => by
        rw [Finset.disjoint_left]; intro r h1 h2
        by_cases h10 : t₁.1 = 0 <;> by_cases h20 : t₂.1 = 0
        · exact hne (Fin.ext (by omega))
        · simp only [h10, ite_true, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1
          simp only [h20, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [h10, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1
          simp only [h20, ite_true, lift3R, Finset.image_singleton, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [h10, h20, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1 h2
          have hv := congrArg Fin.val (h1.symm.trans h2)
          dsimp only [pred3] at hv
          exact hne (Fin.ext (by omega))
      numSw_le := by omega }
  | .mm k i j =>
    { ψ := splitPerm (shift3 k) (shift3 k)
      baseA := lift3L {i} ∪ lift3R {j}
      numSw := 2
      swA := fun t => if t.1 = 0 then lift3L {next3 i} else lift3R {next3 j}
      sw_ne := fun t => by
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3L, Finset.image_singleton]; exact Finset.singleton_nonempty _
        · simp only [h, ite_false, lift3R, Finset.image_singleton]; exact Finset.singleton_nonempty _
      sw_disj_base := fun t => by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [Finset.mem_union, lift3L, lift3R, Finset.image_singleton, Finset.mem_singleton] at h2
        by_cases h : t.1 = 0
        · simp only [h, ite_true, lift3L, Finset.image_singleton, Finset.mem_singleton] at h1
          rcases h2 with h2 | h2
          · have := congrArg Fin.val (h1.symm.trans h2); dsimp only [next3] at this; omega
          · have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [h, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at h1
          rcases h2 with h2 | h2
          · have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
          · have := congrArg Fin.val (h1.symm.trans h2); dsimp only [next3] at this; omega
      sw_pair_disj := fun t₁ t₂ hne => by
        rw [Finset.disjoint_left]; intro r h1 h2
        fin_cases t₁ <;> fin_cases t₂
        · exact hne rfl
        · simp only [ite_true, lift3L, Finset.image_singleton,
            Finset.mem_singleton] at h1
          simp only [one_ne_zero, ite_false, lift3R,
            Finset.image_singleton, Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · simp only [one_ne_zero, ite_false, lift3R,
            Finset.image_singleton, Finset.mem_singleton] at h1
          simp only [ite_true, lift3L, Finset.image_singleton,
            Finset.mem_singleton] at h2
          have := congrArg Fin.val (h1.symm.trans h2); dsimp only at this; omega
        · exact hne rfl
      numSw_le := by omega }

def proj3L (S : Finset (Fin 6)) : Finset (Fin 3) :=
  Finset.univ.filter (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6) ∈ S)

def proj3R (S : Finset (Fin 6)) : Finset (Fin 3) :=
  Finset.univ.filter (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6) ∈ S)

lemma split_eq_iff (A B : Finset (Fin 6)) :
    A = B ↔ proj3L A = proj3L B ∧ proj3R A = proj3R B := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hL, hR⟩
    ext r
    by_cases h : r.1 < 3
    · have := Finset.ext_iff.mp hL ⟨r.1, h⟩
      simpa only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and] using this
    · have := Finset.ext_iff.mp hR ⟨r.1 - 3, by omega⟩
      have hr : (⟨r.1 - 3 + 3, by omega⟩ : Fin 6) = r := Fin.ext (by dsimp only; omega)
      simpa only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, hr] using this

lemma proj3_splitPerm (pL pR : Equiv.Perm (Fin 3)) (A : Finset (Fin 6)) :
    proj3L (A.image (splitPerm pL pR)) = (proj3L A).image pL ∧
    proj3R (A.image (splitPerm pL pR)) = (proj3R A).image pR := by
  constructor
  · ext y
    simp only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨r, hrA, heq⟩
      by_cases h : r.1 < 3
      · refine ⟨⟨r.1, h⟩, hrA, ?_⟩
        dsimp only [splitPerm, Equiv.coe_fn_mk] at heq
        simp only [h, dite_true] at heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · dsimp only [splitPerm, Equiv.coe_fn_mk] at heq
        simp only [h, dite_false] at heq
        have := congrArg Fin.val heq; dsimp only at this; omega
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨⟨x.1, by omega⟩, hxA, ?_⟩
      dsimp only [splitPerm, Equiv.coe_fn_mk]
      have hx : x.1 < 3 := x.isLt
      simp only [hx, dite_true]
  · ext y
    simp only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨r, hrA, heq⟩
      by_cases h : r.1 < 3
      · dsimp only [splitPerm, Equiv.coe_fn_mk] at heq
        simp only [h, dite_true] at heq
        have := congrArg Fin.val heq; dsimp only at this; omega
      · refine ⟨⟨r.1 - 3, by omega⟩, ?_, ?_⟩
        · have hr : (⟨r.1 - 3 + 3, by omega⟩ : Fin 6) = r := Fin.ext (by dsimp only; omega)
          rw [hr]; exact hrA
        · dsimp only [splitPerm, Equiv.coe_fn_mk] at heq
          simp only [h, dite_false] at heq
          have := congrArg Fin.val heq; dsimp only at this
          exact Fin.ext (by omega)
    · rintro ⟨x, hxA, rfl⟩
      refine ⟨⟨x.1 + 3, by omega⟩, hxA, ?_⟩
      dsimp only [splitPerm, Equiv.coe_fn_mk]
      have hx : ¬(x.1 + 3 < 3) := by omega
      simp only [hx, dite_false]
      apply Fin.ext; dsimp only
      have hsub : (⟨x.1 + 3 - 3, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; omega)
      rw [hsub]

lemma omega3_decomp (A B : Finset (Fin 3)) (hcard : A.card = B.card) :
    (A = ∅ ∧ B = ∅) ∨ (A = Finset.univ ∧ B = Finset.univ) ∨
    ∃! p : Fin 3 × Fin 3,
      (A = {p.2} ∨ A = {p.2, next3 p.2}) ∧ B = A.image (shift3 p.1) := by
  by_cases h0 : A.card = 0
  · left
    have hA : A = ∅ := Finset.card_eq_zero.mp h0
    have hB : B = ∅ := Finset.card_eq_zero.mp (hcard.symm.trans h0)
    exact ⟨hA, hB⟩
  · by_cases h3 : A.card = 3
    · right; left
      have hA : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using h3)
      have hB : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard.symm.trans h3)
      exact ⟨hA, hB⟩
    · right; right
      have hA12 : A.card = 1 ∨ A.card = 2 := by
        have hle : A.card ≤ 3 := by simpa using Finset.card_le_univ A
        omega
      rcases hA12 with hc1 | hc2
      · rcases Finset.card_eq_one.mp hc1 with ⟨a, rfl⟩
        rcases Finset.card_eq_one.mp (hcard.symm.trans hc1) with ⟨b, rfl⟩
        let k : Fin 3 := ⟨(b.1 + 3 - a.1) % 3, by omega⟩
        refine ⟨(k, a), ⟨Or.inl rfl, ?_⟩, ?_⟩
        · rw [Finset.image_singleton]
          congr 1
          apply Fin.ext
          dsimp only [shift3, k, Equiv.coe_fn_mk]
          omega
        · rintro ⟨k', a'⟩ ⟨hA, hB⟩
          rcases hA with hA | hA
          · have ha' : a' = a := by
              have := Finset.singleton_injective hA.symm
              exact this
            subst ha'
            rw [Finset.image_singleton] at hB
            have hb : shift3 k' a' = b := (Finset.singleton_injective hB).symm
            have hval := congrArg Fin.val hb
            dsimp only [shift3, Equiv.coe_fn_mk] at hval
            exact Prod.ext (Fin.ext (by dsimp only [k]; omega)) rfl
          · have h2 : ({a} : Finset (Fin 3)).card = ({a', next3 a'} : Finset (Fin 3)).card :=
              congrArg Finset.card hA
            have hne : a' ≠ next3 a' := by
              intro h; have := congrArg Fin.val h; dsimp only [next3] at this; omega
            rw [Finset.card_singleton, Finset.card_pair hne] at h2
            omega
      · have hAc_card : (Finset.univ \ A).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc2]
        have hBc_card : (Finset.univ \ B).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, ← hcard,
            hc2]
        rcases Finset.card_eq_one.mp hAc_card with ⟨x, hx⟩
        rcases Finset.card_eq_one.mp hBc_card with ⟨y, hy⟩
        let a : Fin 3 := next3 x
        have hA_eq : A = {a, next3 a} := by
          ext z
          have hmem : z ∉ A ↔ z = x := by
            have := Finset.ext_iff.mp hx z
            simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] using this
          rw [← not_iff_not, hmem]
          simp only [Finset.mem_insert, Finset.mem_singleton, a]
          fin_cases x <;> fin_cases z <;> decide
        let k : Fin 3 := ⟨(y.1 + 3 - x.1) % 3, by omega⟩
        have hshift_x : shift3 k x = y := by
          apply Fin.ext; dsimp only [shift3, k, Equiv.coe_fn_mk]; omega
        have hB_eq : B = A.image (shift3 k) := by
          ext z
          have hmemB : z ∉ B ↔ z = y := by
            have := Finset.ext_iff.mp hy z
            simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] using this
          have hmemA : (shift3 k).symm z ∉ A ↔ (shift3 k).symm z = x := by
            have := Finset.ext_iff.mp hx ((shift3 k).symm z)
            simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] using this
          have himg : z ∈ A.image (shift3 k) ↔ (shift3 k).symm z ∈ A := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨w, hw, h⟩ => by rw [← h, (shift3 k).symm_apply_apply]; exact hw,
              fun h => ⟨(shift3 k).symm z, h, (shift3 k).apply_symm_apply z⟩⟩
          rw [himg]
          have hxy : (shift3 k).symm z = x ↔ z = y := by
            constructor
            · intro h; rw [← hshift_x, ← h, (shift3 k).apply_symm_apply]
            · intro h; rw [h, ← hshift_x, (shift3 k).symm_apply_apply]
          tauto
        refine ⟨(k, a), ⟨Or.inr hA_eq, hB_eq⟩, ?_⟩
        rintro ⟨k', a'⟩ ⟨hA', hB'⟩
        rcases hA' with hA1 | hA2
        · have h1 := congrArg Finset.card hA1
          rw [hc2, Finset.card_singleton] at h1
          omega
        · have ha' : a' = a := by
            have hnot : next3 (next3 a') ∉ A := by
              rw [hA2]
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              fin_cases a' <;> decide
            have hx_eq : next3 (next3 a') = x := by
              have hmem : next3 (next3 a') ∈ Finset.univ \ A :=
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
              rw [hx, Finset.mem_singleton] at hmem
              exact hmem
            fin_cases a' <;> fin_cases x <;> simp_all [a, next3]
          subst ha'
          have hnotB : shift3 k' x ∉ B := by
            rw [hB', Finset.mem_image]
            rintro ⟨w, hw, heq⟩
            have hwx : w = x := (shift3 k').injective heq
            rw [hwx] at hw
            have hmem : x ∈ Finset.univ \ A := by rw [hx]; exact Finset.mem_singleton_self x
            exact (Finset.mem_sdiff.mp hmem).2 hw
          have hy_eq : shift3 k' x = y := by
            have hmem : shift3 k' x ∈ Finset.univ \ B :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩
            rw [hy, Finset.mem_singleton] at hmem
            exact hmem
          have hval := congrArg Fin.val hy_eq
          dsimp only [shift3, Equiv.coe_fn_mk] at hval
          exact Prod.ext (Fin.ext (by dsimp only [k]; omega)) rfl

lemma blockSpec46_check_zz (A B : Finset (Fin 6)) (b : Fin 2 → Bool) :
    ((blockSpec46 .zz).setAt b = A ∧ A.image (blockSpec46 .zz).ψ = B) ↔
    (proj3L A = if b 0 then Finset.univ else ∅) ∧
    (proj3R A = if b 1 then Finset.univ else ∅) ∧
    proj3L B = proj3L A ∧ proj3R B = proj3R A := by
  rw [split_eq_iff ((blockSpec46 .zz).setAt b) A, split_eq_iff (A.image (blockSpec46 .zz).ψ) B]
  have hψ : A.image (blockSpec46 .zz).ψ = A := by simp [blockSpec46]
  have hL : proj3L ((blockSpec46 .zz).setAt b) = if b 0 then Finset.univ else ∅ := by
    ext x
    simp only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨t, hbt, ht⟩
      by_cases ht0 : t.1 = 0
      · have hteq : t = 0 := Fin.ext ht0; subst hteq; simp [hbt]
      · simp only [ht0, ite_false, lift3R, Finset.mem_image] at ht
        rcases ht with ⟨y, _, heq⟩; have := congrArg Fin.val heq; dsimp only at this; omega
    · intro hx
      cases hb : b 0
      · simp [hb] at hx
      · refine ⟨0, hb, ?_⟩
        simp only [Fin.val_zero, ite_true, lift3L, Finset.mem_image]
        exact ⟨x, Finset.mem_univ _, rfl⟩
  have hR : proj3R ((blockSpec46 .zz).setAt b) = if b 1 then Finset.univ else ∅ := by
    ext x
    simp only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, Finset.notMem_empty, false_or]
    constructor
    · rintro ⟨t, hbt, ht⟩
      by_cases ht0 : t.1 = 0
      · simp only [ht0, ite_true, lift3L, Finset.mem_image] at ht
        rcases ht with ⟨y, _, heq⟩; have := congrArg Fin.val heq; dsimp only at this; omega
      · have hteq : t = 1 := Fin.ext (by omega); subst hteq; simp [hbt]
    · intro hx
      cases hb : b 1
      · simp [hb] at hx
      · refine ⟨1, hb, ?_⟩
        simp only [Fin.val_one, one_ne_zero, ite_false, lift3R, Finset.mem_image]
        exact ⟨x, Finset.mem_univ _, rfl⟩
  rw [hL, hR, hψ]
  tauto

lemma blockSpec46_check_mc (A B : Finset (Fin 6)) (k i : Fin 3) (b : Fin 4 → Bool) :
    ((blockSpec46 (.mc k i)).setAt b = A ∧ A.image (blockSpec46 (.mc k i)).ψ = B) ↔
    (proj3L A = if b 0 then {i, next3 i} else {i}) ∧
    (proj3R A = Finset.univ.filter (fun x : Fin 3 => b ⟨x.1 + 1, by omega⟩ = true)) ∧
    proj3L B = (proj3L A).image (shift3 k) ∧
    proj3R B = (proj3R A).image (shift3 (next3 k)) := by
  rw [split_eq_iff ((blockSpec46 (.mc k i)).setAt b) A,
    split_eq_iff (A.image (blockSpec46 (.mc k i)).ψ) B]
  have hψ := proj3_splitPerm (shift3 k) (shift3 (next3 k)) A
  have hL : proj3L ((blockSpec46 (.mc k i)).setAt b) = if b 0 then {i, next3 i} else {i} := by
    ext x
    simp only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, lift3L, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨t, hbt, ht⟩)
      · have hxi : x = i := Fin.ext (by have hv := congrArg Fin.val h; exact hv)
        subst hxi; split_ifs <;> simp
      · by_cases ht0 : t.1 = 0
        · have ht_eq : t = 0 := Fin.ext ht0
          subst ht_eq
          simp only [Fin.val_zero, ite_true, Finset.mem_singleton] at ht
          have hx : x = next3 i := Fin.ext (by have hv := congrArg Fin.val ht; exact hv)
          simp [hbt, hx]
        · simp only [ht0, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
    · intro hx
      cases hb : b 0
      · simp only [hb, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hx
        subst hx; left; rfl
      · simp only [hb, ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; rfl
        · right; exact ⟨0, hb, by simp⟩
  have hR : proj3R ((blockSpec46 (.mc k i)).setAt b) =
      Finset.univ.filter (fun x : Fin 3 => b ⟨x.1 + 1, by omega⟩ = true) := by
    ext x
    simp only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, lift3L, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨t, hbt, ht⟩)
      · have := congrArg Fin.val h; dsimp only at this; omega
      · by_cases ht0 : t.1 = 0
        · simp only [ht0, ite_true, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
        · simp only [ht0, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton,
            Fin.mk.injEq] at ht
          dsimp only [pred3] at ht
          have hteq : t = ⟨x.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hteq]; exact hbt
    · intro hbx
      right; refine ⟨⟨x.1 + 1, by omega⟩, hbx, ?_⟩
      have hne : (⟨x.1 + 1, by omega⟩ : Fin 4).1 ≠ 0 := by dsimp only; omega
      simp only [hne, ite_false, lift3R, Finset.image_singleton, Finset.mem_singleton]
      exact Fin.ext (by dsimp only [pred3]; omega)
  rw [hL, hR]
  dsimp only [blockSpec46]
  rw [hψ.1, hψ.2]
  tauto

lemma blockSpec46_check_cm (A B : Finset (Fin 6)) (k i : Fin 3) (b : Fin 4 → Bool) :
    ((blockSpec46 (.cm k i)).setAt b = A ∧ A.image (blockSpec46 (.cm k i)).ψ = B) ↔
    (proj3L A = Finset.univ.filter (fun x : Fin 3 => b ⟨x.1 + 1, by omega⟩ = true)) ∧
    (proj3R A = if b 0 then {i, next3 i} else {i}) ∧
    proj3L B = (proj3L A).image (shift3 (next3 k)) ∧
    proj3R B = (proj3R A).image (shift3 k) := by
  rw [split_eq_iff ((blockSpec46 (.cm k i)).setAt b) A,
    split_eq_iff (A.image (blockSpec46 (.cm k i)).ψ) B]
  have hψ := proj3_splitPerm (shift3 (next3 k)) (shift3 k) A
  have hL : proj3L ((blockSpec46 (.cm k i)).setAt b) =
      Finset.univ.filter (fun x : Fin 3 => b ⟨x.1 + 1, by omega⟩ = true) := by
    ext x
    simp only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, lift3R, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨t, hbt, ht⟩)
      · have := congrArg Fin.val h; dsimp only at this; omega
      · by_cases ht0 : t.1 = 0
        · simp only [ht0, ite_true, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
        · simp only [ht0, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton,
            Fin.mk.injEq] at ht
          dsimp only [pred3] at ht
          have hteq : t = ⟨x.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← hteq]; exact hbt
    · intro hbx
      right; refine ⟨⟨x.1 + 1, by omega⟩, hbx, ?_⟩
      have hne : (⟨x.1 + 1, by omega⟩ : Fin 4).1 ≠ 0 := by dsimp only; omega
      simp only [hne, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton]
      exact Fin.ext (by dsimp only [pred3]; omega)
  have hR : proj3R ((blockSpec46 (.cm k i)).setAt b) = if b 0 then {i, next3 i} else {i} := by
    ext x
    simp only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, lift3R, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro (h | ⟨t, hbt, ht⟩)
      · have hxi : x = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        subst hxi; split_ifs <;> simp
      · by_cases ht0 : t.1 = 0
        · have ht_eq : t = 0 := Fin.ext ht0
          subst ht_eq
          simp only [Fin.val_zero, ite_true, Finset.mem_singleton] at ht
          have hx : x = next3 i :=
            Fin.ext (by have := congrArg Fin.val ht; dsimp only at this; omega)
          simp [hbt, hx]
        · simp only [ht0, ite_false, lift3L, Finset.image_singleton, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
    · intro hx
      cases hb : b 0
      · simp only [hb, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hx
        subst hx; left; rfl
      · simp only [hb, ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; rfl
        · right; exact ⟨0, hb, by simp⟩
  rw [hL, hR]
  dsimp only [blockSpec46]
  rw [hψ.1, hψ.2]
  tauto

lemma blockSpec46_check_mm (A B : Finset (Fin 6)) (k i j : Fin 3) (b : Fin 2 → Bool) :
    ((blockSpec46 (.mm k i j)).setAt b = A ∧ A.image (blockSpec46 (.mm k i j)).ψ = B) ↔
    (proj3L A = if b 0 then {i, next3 i} else {i}) ∧
    (proj3R A = if b 1 then {j, next3 j} else {j}) ∧
    proj3L B = (proj3L A).image (shift3 k) ∧
    proj3R B = (proj3R A).image (shift3 k) := by
  rw [split_eq_iff ((blockSpec46 (.mm k i j)).setAt b) A,
    split_eq_iff (A.image (blockSpec46 (.mm k i j)).ψ) B]
  have hψ := proj3_splitPerm (shift3 k) (shift3 k) A
  have hL : proj3L ((blockSpec46 (.mm k i j)).setAt b) = if b 0 then {i, next3 i} else {i} := by
    ext x
    simp only [proj3L, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, Finset.mem_union, lift3L, lift3R, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨t, hbt, ht⟩)
      · have hxi : x = i := Fin.ext (by have hv := congrArg Fin.val h; exact hv)
        subst hxi; split_ifs <;> simp
      · have := congrArg Fin.val h; dsimp only at this; omega
      · by_cases ht0 : t.1 = 0
        · have hteq : t = 0 := Fin.ext ht0; subst hteq
          simp only [Fin.val_zero, ite_true, Finset.mem_singleton] at ht
          have hx : x = next3 i := Fin.ext (by have hv := congrArg Fin.val ht; exact hv)
          simp [hbt, hx]
        · simp only [ht0, ite_false, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
    · intro hx
      cases hb : b 0
      · simp only [hb, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hx
        subst hx; left; left; rfl
      · simp only [hb, ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; left; rfl
        · right; exact ⟨0, hb, by simp⟩
  have hR : proj3R ((blockSpec46 (.mm k i j)).setAt b) = if b 1 then {j, next3 j} else {j} := by
    ext x
    simp only [proj3R, Finset.mem_filter, Finset.mem_univ, true_and, BlockSpec.mem_setAt,
      blockSpec46, Finset.mem_union, lift3L, lift3R, Finset.image_singleton, Finset.mem_singleton]
    constructor
    · rintro ((h | h) | ⟨t, hbt, ht⟩)
      · have := congrArg Fin.val h; dsimp only at this; omega
      · have hxj : x = j := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        subst hxj; split_ifs <;> simp
      · by_cases ht0 : t.1 = 0
        · simp only [ht0, ite_true, Finset.mem_singleton] at ht
          have := congrArg Fin.val ht; dsimp only at this; omega
        · have hteq : t = 1 := Fin.ext (by omega); subst hteq
          simp only [Fin.val_one, one_ne_zero, ite_false, Finset.mem_singleton] at ht
          have hx : x = next3 j :=
            Fin.ext (by have := congrArg Fin.val ht; dsimp only at this; omega)
          simp [hbt, hx]
    · intro hx
      cases hb : b 1
      · simp only [hb, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hx
        subst hx; left; right; rfl
      · simp only [hb, ite_true, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · left; right; rfl
        · right; exact ⟨1, hb, by simp⟩
  rw [hL, hR]
  dsimp only [blockSpec46]
  rw [hψ.1, hψ.2]
  tauto

lemma fin3_edge_not_Z (S : Finset (Fin 3)) (i : Fin 3)
    (hS : S = {i} ∨ S = {i, next3 i}) : S ≠ ∅ ∧ S ≠ Finset.univ := by
  rcases hS with rfl | rfl
  · constructor
    · exact Finset.singleton_ne_empty i
    · intro h; have := congrArg Finset.card h; simp at this
  · constructor
    · exact Finset.insert_ne_empty _ _
    · intro h
      have hne : i ≠ next3 i := by
        intro heq; have := congrArg Fin.val heq; dsimp only [next3] at this; omega
      have := congrArg Finset.card h
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin] at this
      omega

lemma fin3_singleton_ne_pair (i : Fin 3) : ({i} : Finset (Fin 3)) ≠ {i, next3 i} := by
  intro h
  have h1 := congrArg Finset.card h
  have hni : i ≠ next3 i := by
    intro he; have := congrArg Fin.val he; dsimp only [next3] at this; omega
  rw [Finset.card_singleton, Finset.card_pair hni] at h1
  omega

lemma blockSpec46_cover_L0 (A B : Finset (Fin 6))
    (hLA : proj3L A = ∅) (hLB : proj3L B = ∅)
    (hcardR : (proj3R A).card = (proj3R B).card) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  rcases omega3_decomp (proj3R A) (proj3R B) hcardR with
    ⟨hRA, hRB⟩ | ⟨hRA, hRB⟩ | ⟨⟨kR, iR⟩, ⟨hRA, hRB⟩, hRuniq⟩
  · refine ⟨.zz, ⟨(fun _ : Fin 2 => false),
      (blockSpec46_check_zz A B _).mpr (by simp [hLA, hLB, hRA, hRB])⟩, ?_⟩
    rintro idx ⟨b, hb⟩
    cases idx with
    | zz => rfl
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).1
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).1
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).1
  · refine ⟨.zz, ⟨(fun t : Fin 2 => if t.1 = 0 then false else true),
      (blockSpec46_check_zz A B _).mpr (by simp [hLA, hLB, hRA, hRB])⟩, ?_⟩
    rintro idx ⟨b, hb⟩
    cases idx with
    | zz => rfl
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).1
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).2
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).1
  · refine ⟨.cm kR iR, ⟨(fun t : Fin 4 =>
      if t.1 = 0 then decide (proj3R A = {iR, next3 iR}) else false), ?_⟩, ?_⟩
    · rw [blockSpec46_check_cm]
      refine ⟨?_, ?_, ?_, hRB⟩
      · ext x; simp [hLA]
      · rcases hRA with h1 | h2
        · simp [h1, fin3_singleton_ne_pair iR]
        · simp [h2]
      · simp [hLA, hLB]
    · rintro idx ⟨b, hb⟩
      cases idx with
      | zz =>
        change Fin 2 → Bool at b
        have hc := (blockSpec46_check_zz A B b).mp hb
        have : proj3R A = Finset.univ ∨ proj3R A = ∅ := by
          have h0 := hc.2.1
          cases h : b 1
          · simp only [h, Bool.false_eq_true, ite_false] at h0; right; exact h0
          · simp only [h, ite_true] at h0; left; exact h0
        rcases this with h | h
        · exact absurd h (fin3_edge_not_Z _ iR hRA).2
        · exact absurd h (fin3_edge_not_Z _ iR hRA).1
      | mc k i =>
        change Fin 4 → Bool at b
        have hc := (blockSpec46_check_mc A B k i b).mp hb
        have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
        exact absurd hLA (fin3_edge_not_Z _ i this).1
      | cm k i =>
        change Fin 4 → Bool at b
        have hc := (blockSpec46_check_cm A B k i b).mp hb
        have h1 : (proj3R A = {i} ∨ proj3R A = {i, next3 i}) ∧
            proj3R B = (proj3R A).image (shift3 k) := by
          cases h : b 0 <;> simp_all
        rcases Prod.mk.inj (hRuniq (k, i) h1) with ⟨rfl, rfl⟩
        rfl
      | mm k i j =>
        change Fin 2 → Bool at b
        have hc := (blockSpec46_check_mm A B k i j b).mp hb
        have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
        exact absurd hLA (fin3_edge_not_Z _ i this).1

lemma blockSpec46_cover_LU (A B : Finset (Fin 6))
    (hLA : proj3L A = Finset.univ) (hLB : proj3L B = Finset.univ)
    (hcardR : (proj3R A).card = (proj3R B).card) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  rcases omega3_decomp (proj3R A) (proj3R B) hcardR with
    ⟨hRA, hRB⟩ | ⟨hRA, hRB⟩ | ⟨⟨kR, iR⟩, ⟨hRA, hRB⟩, hRuniq⟩
  · refine ⟨.zz, ⟨(fun t : Fin 2 => if t.1 = 0 then true else false),
      (blockSpec46_check_zz A B _).mpr (by simp [hLA, hLB, hRA, hRB])⟩, ?_⟩
    rintro idx ⟨b, hb⟩
    cases idx with
    | zz => rfl
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).2
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).1
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).2
  · refine ⟨.zz, ⟨(fun _ : Fin 2 => true),
      (blockSpec46_check_zz A B _).mpr (by simp [hLA, hLB, hRA, hRB])⟩, ?_⟩
    rintro idx ⟨b, hb⟩
    cases idx with
    | zz => rfl
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).2
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).2
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hLA (fin3_edge_not_Z _ i this).2
  · refine ⟨.cm kR iR, ⟨(fun t : Fin 4 =>
      if t.1 = 0 then decide (proj3R A = {iR, next3 iR}) else true), ?_⟩, ?_⟩
    · rw [blockSpec46_check_cm]
      refine ⟨?_, ?_, ?_, hRB⟩
      · ext x; simp [hLA]
      · rcases hRA with h1 | h2
        · simp [h1, fin3_singleton_ne_pair iR]
        · simp [h2]
      · rw [hLA, hLB]
        ext y
        simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
        exact ⟨(shift3 (next3 kR)).symm y, (shift3 (next3 kR)).apply_symm_apply y⟩
    · rintro idx ⟨b, hb⟩
      cases idx with
      | zz =>
        change Fin 2 → Bool at b
        have hc := (blockSpec46_check_zz A B b).mp hb
        have : proj3R A = Finset.univ ∨ proj3R A = ∅ := by
          have h0 := hc.2.1
          cases h : b 1
          · simp only [h, Bool.false_eq_true, ite_false] at h0; right; exact h0
          · simp only [h, ite_true] at h0; left; exact h0
        rcases this with h | h
        · exact absurd h (fin3_edge_not_Z _ iR hRA).2
        · exact absurd h (fin3_edge_not_Z _ iR hRA).1
      | mc k i =>
        change Fin 4 → Bool at b
        have hc := (blockSpec46_check_mc A B k i b).mp hb
        have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
        exact absurd hLA (fin3_edge_not_Z _ i this).2
      | cm k i =>
        change Fin 4 → Bool at b
        have hc := (blockSpec46_check_cm A B k i b).mp hb
        have h1 : (proj3R A = {i} ∨ proj3R A = {i, next3 i}) ∧
            proj3R B = (proj3R A).image (shift3 k) := by
          cases h : b 0 <;> simp_all
        rcases Prod.mk.inj (hRuniq (k, i) h1) with ⟨rfl, rfl⟩
        rfl
      | mm k i j =>
        change Fin 2 → Bool at b
        have hc := (blockSpec46_check_mm A B k i j b).mp hb
        have : proj3L A = {i} ∨ proj3L A = {i, next3 i} := by cases h : b 0 <;> simp_all
        exact absurd hLA (fin3_edge_not_Z _ i this).2

lemma blockSpec46_cover_LM_R0 (A B : Finset (Fin 6)) (kL iL : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 kL))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (kL, iL))
    (hRA : proj3R A = ∅) (hRB : proj3R B = ∅) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  refine ⟨.mc kL iL, ⟨(fun t : Fin 4 =>
    if t.1 = 0 then decide (proj3L A = {iL, next3 iL}) else false), ?_⟩, ?_⟩
  · rw [blockSpec46_check_mc]
    refine ⟨?_, ?_, hLB, ?_⟩
    · rcases hLA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iL]
      · simp [h2]
    · ext x; simp [hRA]
    · simp [hRA, hRB]
  · rintro idx ⟨b, hb⟩
    cases idx with
    | zz =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_zz A B b).mp hb
      have : proj3L A = Finset.univ ∨ proj3L A = ∅ := by
        have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0]
      rcases this with h | h
      · exact absurd h (fin3_edge_not_Z _ iL hLA).2
      · exact absurd h (fin3_edge_not_Z _ iL hLA).1
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      rcases Prod.mk.inj (hLuniq (k, i) h1) with ⟨rfl, rfl⟩
      rfl
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).1
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3R A = {j} ∨ proj3R A = {j, next3 j} := by cases h : b 1 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ j this).1

lemma blockSpec46_cover_LM_RU (A B : Finset (Fin 6)) (kL iL : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 kL))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (kL, iL))
    (hRA : proj3R A = Finset.univ) (hRB : proj3R B = Finset.univ) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  refine ⟨.mc kL iL, ⟨(fun t : Fin 4 =>
    if t.1 = 0 then decide (proj3L A = {iL, next3 iL}) else true), ?_⟩, ?_⟩
  · rw [blockSpec46_check_mc]
    refine ⟨?_, ?_, hLB, ?_⟩
    · rcases hLA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iL]
      · simp [h2]
    · ext x; simp [hRA]
    · rw [hRA, hRB]
      ext y
      simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨(shift3 (next3 kL)).symm y, (shift3 (next3 kL)).apply_symm_apply y⟩
  · rintro idx ⟨b, hb⟩
    cases idx with
    | zz =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_zz A B b).mp hb
      have : proj3L A = Finset.univ ∨ proj3L A = ∅ := by
        have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0]
      rcases this with h | h
      · exact absurd h (fin3_edge_not_Z _ iL hLA).2
      · exact absurd h (fin3_edge_not_Z _ iL hLA).1
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      rcases Prod.mk.inj (hLuniq (k, i) h1) with ⟨rfl, rfl⟩
      rfl
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have : proj3R A = {i} ∨ proj3R A = {i, next3 i} := by cases h : b 0 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ i this).2
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have : proj3R A = {j} ∨ proj3R A = {j, next3 j} := by cases h : b 1 <;> simp_all
      exact absurd hRA (fin3_edge_not_Z _ j this).2

lemma blockSpec46_cover_LM_RM_eq (A B : Finset (Fin 6)) (kL iL iR : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 kL))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (kL, iL))
    (hRA : proj3R A = {iR} ∨ proj3R A = {iR, next3 iR})
    (hRB : proj3R B = (proj3R A).image (shift3 kL))
    (hRuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3R A = {y.2} ∨ proj3R A = {y.2, next3 y.2}) ∧ proj3R B = (proj3R A).image (shift3 y.1)) →
      y = (kL, iR)) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  refine ⟨.mm kL iL iR, ⟨(fun t : Fin 2 =>
      if t.1 = 0 then decide (proj3L A = {iL, next3 iL})
      else decide (proj3R A = {iR, next3 iR})), ?_⟩, ?_⟩
  · rw [blockSpec46_check_mm]
    refine ⟨?_, ?_, hLB, hRB⟩
    · rcases hLA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iL]
      · simp [h2]
    · rcases hRA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iR]
      · simp [h2]
  · rintro idx ⟨b, hb⟩
    cases idx with
    | zz =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_zz A B b).mp hb
      have : proj3L A = Finset.univ ∨ proj3L A = ∅ := by
        have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0]
      rcases this with h | h
      · exact absurd h (fin3_edge_not_Z _ iL hLA).2
      · exact absurd h (fin3_edge_not_Z _ iL hLA).1
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      have hk_eq := (Prod.mk.inj (hLuniq (k, i) h1)).1
      subst hk_eq
      have h2 := (Prod.mk.inj (hRuniq (next3 k, iR) ⟨hRA, hc.2.2.2⟩)).1
      have := congrArg Fin.val h2; dsimp only [next3] at this; omega
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have h1 : (proj3R A = {i} ∨ proj3R A = {i, next3 i}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      have hk_eq := (Prod.mk.inj (hRuniq (k, i) h1)).1
      subst hk_eq
      have h2 := (Prod.mk.inj (hLuniq (next3 k, iL) ⟨hLA, hc.2.2.1⟩)).1
      have := congrArg Fin.val h2; dsimp only [next3] at this; omega
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      have h2 : (proj3R A = {j} ∨ proj3R A = {j, next3 j}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 1 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      rcases Prod.mk.inj (hLuniq (k, i) h1) with ⟨rfl, rfl⟩
      rcases Prod.mk.inj (hRuniq (k, j) h2) with ⟨_, rfl⟩
      rfl

lemma blockSpec46_cover_LM_RM_mc (A B : Finset (Fin 6)) (kL iL iR : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 kL))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (kL, iL))
    (_hRA : proj3R A = {iR} ∨ proj3R A = {iR, next3 iR})
    (hRB : proj3R B = (proj3R A).image (shift3 (next3 kL)))
    (hRuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3R A = {y.2} ∨ proj3R A = {y.2, next3 y.2}) ∧ proj3R B = (proj3R A).image (shift3 y.1)) →
      y = (next3 kL, iR)) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  refine ⟨.mc kL iL, ⟨(fun t : Fin 4 =>
      if t.1 = 0 then decide (proj3L A = {iL, next3 iL})
      else decide (⟨t.1 - 1, by omega⟩ ∈ proj3R A)), ?_⟩, ?_⟩
  · rw [blockSpec46_check_mc]
    refine ⟨?_, ?_, hLB, hRB⟩
    · rcases hLA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iL]
      · simp [h2]
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (⟨x.1 + 1, by omega⟩ : Fin 4).1 ≠ 0 := by dsimp only; omega
      simp only [hne, ite_false]
      have hx : (⟨x.1 + 1 - 1, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; omega)
      rw [hx]; simp
  · rintro idx ⟨b, hb⟩
    cases idx with
    | zz =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_zz A B b).mp hb
      have : proj3L A = Finset.univ ∨ proj3L A = ∅ := by
        have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0]
      rcases this with h | h
      · exact absurd h (fin3_edge_not_Z _ iL hLA).2
      · exact absurd h (fin3_edge_not_Z _ iL hLA).1
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      rcases Prod.mk.inj (hLuniq (k, i) h1) with ⟨rfl, rfl⟩
      rfl
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have h1 : (proj3R A = {i} ∨ proj3R A = {i, next3 i}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      have hk_eq := (Prod.mk.inj (hRuniq (k, i) h1)).1
      subst hk_eq
      have h2 := (Prod.mk.inj (hLuniq (next3 (next3 kL), iL) ⟨hLA, hc.2.2.1⟩)).1
      have := congrArg Fin.val h2; dsimp only [next3] at this; omega
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      have h2 : (proj3R A = {j} ∨ proj3R A = {j, next3 j}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 1 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      have hk1 := (Prod.mk.inj (hLuniq (k, i) h1)).1
      have hk2 := (Prod.mk.inj (hRuniq (k, j) h2)).1
      rw [hk1] at hk2
      have := congrArg Fin.val hk2; dsimp only [next3] at this; omega

lemma blockSpec46_cover_LM_RM_cm (A B : Finset (Fin 6)) (kR iL iR : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 (next3 kR)))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (next3 kR, iL))
    (hRA : proj3R A = {iR} ∨ proj3R A = {iR, next3 iR})
    (hRB : proj3R B = (proj3R A).image (shift3 kR))
    (hRuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3R A = {y.2} ∨ proj3R A = {y.2, next3 y.2}) ∧ proj3R B = (proj3R A).image (shift3 y.1)) →
      y = (kR, iR)) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  refine ⟨.cm kR iR, ⟨(fun t : Fin 4 =>
      if t.1 = 0 then decide (proj3R A = {iR, next3 iR})
      else decide (⟨t.1 - 1, by omega⟩ ∈ proj3L A)), ?_⟩, ?_⟩
  · rw [blockSpec46_check_cm]
    refine ⟨?_, ?_, hLB, hRB⟩
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hne : (⟨x.1 + 1, by omega⟩ : Fin 4).1 ≠ 0 := by dsimp only; omega
      simp only [hne, ite_false]
      have hx : (⟨x.1 + 1 - 1, by omega⟩ : Fin 3) = x := Fin.ext (by dsimp only; omega)
      rw [hx]; simp
    · rcases hRA with h1 | h2
      · simp [h1, fin3_singleton_ne_pair iR]
      · simp [h2]
  · rintro idx ⟨b, hb⟩
    cases idx with
    | zz =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_zz A B b).mp hb
      have : proj3L A = Finset.univ ∨ proj3L A = ∅ := by
        have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0]
      rcases this with h | h
      · exact absurd h (fin3_edge_not_Z _ iL hLA).2
      · exact absurd h (fin3_edge_not_Z _ iL hLA).1
    | mc k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_mc A B k i b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      have hk_eq := (Prod.mk.inj (hLuniq (k, i) h1)).1
      subst hk_eq
      have h2 := (Prod.mk.inj (hRuniq (next3 (next3 kR), iR) ⟨hRA, hc.2.2.2⟩)).1
      have := congrArg Fin.val h2; dsimp only [next3] at this; omega
    | cm k i =>
      change Fin 4 → Bool at b
      have hc := (blockSpec46_check_cm A B k i b).mp hb
      have h1 : (proj3R A = {i} ∨ proj3R A = {i, next3 i}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      rcases Prod.mk.inj (hRuniq (k, i) h1) with ⟨rfl, rfl⟩
      rfl
    | mm k i j =>
      change Fin 2 → Bool at b
      have hc := (blockSpec46_check_mm A B k i j b).mp hb
      have h1 : (proj3L A = {i} ∨ proj3L A = {i, next3 i}) ∧
          proj3L B = (proj3L A).image (shift3 k) :=
        ⟨by have h0 := hc.1; cases h : b 0 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.1⟩
      have h2 : (proj3R A = {j} ∨ proj3R A = {j, next3 j}) ∧
          proj3R B = (proj3R A).image (shift3 k) :=
        ⟨by have h0 := hc.2.1; cases h : b 1 <;> simp only [h, ite_true, Bool.false_eq_true, ite_false] at h0 <;> simp [h0],
         hc.2.2.2⟩
      have hk1 := (Prod.mk.inj (hLuniq (k, i) h1)).1
      have hk2 := (Prod.mk.inj (hRuniq (k, j) h2)).1
      rw [hk1] at hk2
      have := congrArg Fin.val hk2; dsimp only [next3] at this; omega

lemma blockSpec46_cover_LM (A B : Finset (Fin 6)) (kL iL : Fin 3)
    (hLA : proj3L A = {iL} ∨ proj3L A = {iL, next3 iL})
    (hLB : proj3L B = (proj3L A).image (shift3 kL))
    (hLuniq : ∀ y : Fin 3 × Fin 3,
      ((proj3L A = {y.2} ∨ proj3L A = {y.2, next3 y.2}) ∧ proj3L B = (proj3L A).image (shift3 y.1)) →
      y = (kL, iL))
    (hcardR : (proj3R A).card = (proj3R B).card) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  rcases omega3_decomp (proj3R A) (proj3R B) hcardR with
    ⟨hRA, hRB⟩ | ⟨hRA, hRB⟩ | ⟨⟨kR, iR⟩, ⟨hRA, hRB⟩, hRuniq⟩
  · exact blockSpec46_cover_LM_R0 A B kL iL hLA hLB hLuniq hRA hRB
  · exact blockSpec46_cover_LM_RU A B kL iL hLA hLB hLuniq hRA hRB
  · by_cases hkk : kL = kR
    · subst hkk
      exact blockSpec46_cover_LM_RM_eq A B kL iL iR hLA hLB hLuniq hRA hRB hRuniq
    · by_cases hnxt : kR = next3 kL
      · subst hnxt
        exact blockSpec46_cover_LM_RM_mc A B kL iL iR hLA hLB hLuniq hRA hRB hRuniq
      · have hnxt2 : kL = next3 kR := by
          have h1 : kL.1 ≠ kR.1 := fun h => hkk (Fin.ext h)
          have h2 : kR.1 ≠ (kL.1 + 1) % 3 := fun h => hnxt (Fin.ext h)
          apply Fin.ext; dsimp only [next3]; omega
        subst hnxt2
        exact blockSpec46_cover_LM_RM_cm A B kR iL iR hLA hLB hLuniq hRA hRB hRuniq
lemma blockSpec46_cover (A B : Finset (Fin 6))
    (hcardL : (proj3L A).card = (proj3L B).card)
    (hcardR : (proj3R A).card = (proj3R B).card) :
    ∃! idx : Block46Idx, ∃ b : Fin (blockSpec46 idx).numSw → Bool,
      (blockSpec46 idx).setAt b = A ∧ A.image (blockSpec46 idx).ψ = B := by
  rcases omega3_decomp (proj3L A) (proj3L B) hcardL with
    ⟨hLA, hLB⟩ | ⟨hLA, hLB⟩ | ⟨⟨kL, iL⟩, ⟨hLA, hLB⟩, hLuniq⟩
  · exact blockSpec46_cover_L0 A B hLA hLB hcardR
  · exact blockSpec46_cover_LU A B hLA hLB hcardR
  · exact blockSpec46_cover_LM A B kL iL hLA hLB hLuniq hcardR
def block12Size (ct : Fin 12 → Bool) : Nat :=
  if (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6 then
    (baseRepsFinset ct).card - 3 * (6).factorial * (6).factorial
  else
    (baseRepsFinset ct).card

lemma exists_block12_part (ct : Fin 12 → Bool) :
    ∃ P : CubePart 12 (blockP ct), P.size = block12Size ct := by
  by_cases hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6
  · let Out := {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ ∧ ¬ inSplit ct τ}
    have hc0 : Fintype.card {j : Fin 12 // ct j = false} = 6 := by
      rw [Fintype.card_subtype]; exact hk0
    have hc1 : Fintype.card {j : Fin 12 // ct j = true} = 6 := by
      have hunion : Finset.univ.filter (fun j : Fin 12 => ct j = false) ∪
          Finset.univ.filter (fun j : Fin 12 => ct j = true) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases ct j <;> simp
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin 12 => ct j = false))
          (Finset.univ.filter (fun j : Fin 12 => ct j = true)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1] at h2; exact Bool.noConfusion h2
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hk0] at htot
      rw [Fintype.card_subtype]
      omega
    let e0 : Fin 6 ≃ {j : Fin 12 // ct j = false} := (Fintype.equivFinOfCardEq hc0).symm
    let e1 : Fin 6 ≃ {j : Fin 12 // ct j = true} := (Fintype.equivFinOfCardEq hc1).symm
    let Idx := Out ⊕ (Block46Idx × Equiv.Perm (Fin 6) × Equiv.Perm (Fin 6))
    have hcardOut : Fintype.card Out + 49 * (6).factorial * (6).factorial = (baseRepsFinset ct).card := by
      have h1 : Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ ¬ inSplit ct τ) ∪
          Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ inSplit ct τ) =
          baseRepsFinset ct := by
        ext τ; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          baseRepsFinset]
        tauto
      have hdisj : Disjoint
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ ¬ inSplit ct τ))
          (Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ inSplit ct τ)) := by
        rw [Finset.disjoint_left]; intro τ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact h1.2 h2.2
      rw [← h1, Finset.card_union_of_disjoint hdisj, card_baseReps_inSplit ct hk0,
        ← Fintype.card_subtype]
    have hcardIdx : Fintype.card Idx = block12Size ct := by
      simp only [block12Size, hk0, ite_true, Idx, Fintype.card_sum, Fintype.card_prod,
        card_Block46Idx, Fintype.card_perm, Fintype.card_fin]
      set F := (6).factorial * (6).factorial
      have h49 : 49 * (6).factorial * (6).factorial = 49 * F := by ring
      have h3 : 3 * (6).factorial * (6).factorial = 3 * F := by ring
      rw [h49] at hcardOut
      rw [h3]
      omega
    let eIdx : Fin (block12Size ct) ≃ Idx := (Fintype.equivFinOfCardEq hcardIdx).symm
    let cubes : Fin (block12Size ct) → Cube 12 (blockP ct) := fun i =>
      match eIdx i with
      | Sum.inl τ => baseCube ct τ.1
      | Sum.inr ⟨bidx, f0, f1⟩ => blockCube ct e0 e1 (blockSpec46 bidx) f0 f1
    have hcard_inSplit : ∀ σ : Equiv.Perm (Fin 12), inSplit ct σ →
        (proj3L (e0Set ct σ)).card = (proj3L (o1Set ct σ)).card ∧
        (proj3R (e0Set ct σ)).card = (proj3R (o1Set ct σ)).card := by
      intro σ hsp
      have hL : ∀ S : Finset (Fin 6), (proj3L S).card = (S ∩ leftHalf).card := by
        intro S
        have hmap : S ∩ leftHalf = (proj3L S).image (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) := by
          ext r
          simp only [Finset.mem_inter, leftHalf, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, proj3L]
          constructor
          · rintro ⟨hrS, hlt⟩
            exact ⟨⟨r.1, hlt⟩, hrS, rfl⟩
          · rintro ⟨x, hxS, rfl⟩
            exact ⟨hxS, x.isLt⟩
        rw [hmap, Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv))]
      have hR : ∀ S : Finset (Fin 6), (proj3L S).card + (proj3R S).card = S.card := by
        intro S
        have hmap : S = (proj3L S).image (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)) ∪
            (proj3R S).image (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6)) := by
          ext r
          simp only [Finset.mem_union, Finset.mem_image, proj3L, proj3R, Finset.mem_filter,
            Finset.mem_univ, true_and]
          by_cases h : r.1 < 3
          · constructor
            · intro hr; left; exact ⟨⟨r.1, h⟩, hr, rfl⟩
            · rintro (⟨x, hx, rfl⟩ | ⟨x, _, heq⟩)
              · exact hx
              · have := congrArg Fin.val heq; dsimp only at this; omega
          · constructor
            · intro hr; right
              refine ⟨⟨r.1 - 3, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
              have heq : (⟨r.1 - 3 + 3, by omega⟩ : Fin 6) = r := Fin.ext (by dsimp only; omega)
              rw [heq]; exact hr
            · rintro (⟨x, _, heq⟩ | ⟨x, hx, rfl⟩)
              · have := congrArg Fin.val heq; dsimp only at this; omega
              · exact hx
        have hdisj : Disjoint
            ((proj3L S).image (fun x : Fin 3 => (⟨x.1, by omega⟩ : Fin 6)))
            ((proj3R S).image (fun x : Fin 3 => (⟨x.1 + 3, by omega⟩ : Fin 6))) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
          have := congrArg Fin.val heq; dsimp only at this; omega
        conv_rhs => rw [hmap]
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun x y h => Fin.ext (by have hv := congrArg Fin.val h; exact hv)),
          Finset.card_image_of_injective _ (fun x y h =>
            Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
      have htot_eq : (e0Set ct σ).card = (o1Set ct σ).card := by
        have htot0 : (Finset.univ.filter (fun i : Fin 12 => ct (σ i) = false)).card = 6 := by
          let e : {i : Fin 12 // ct (σ i) = false} ≃ {j : Fin 12 // ct j = false} :=
            { toFun := fun x => ⟨σ x.1, x.2⟩
              invFun := fun y => ⟨σ.symm y.1, by simp [y.2]⟩
              left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
              right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
          rw [← Fintype.card_subtype, Fintype.card_congr e, hc0]
        have hmap : (Finset.univ.filter (fun i : Fin 12 => ct (σ i) = false)) =
            (Finset.univ.filter (fun r : Fin 6 => ct (σ (rowEven r)) = false)).image rowEven ∪
            (Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = false)).image rowOdd := by
          ext i
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          rcases fin12_even_or_odd i with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · constructor
            · intro h; left; exact ⟨r, h, rfl⟩
            · rintro (⟨r', h, heq⟩ | ⟨r', _, heq⟩)
              · rw [← rowEven_inj heq]; exact h
              · exact absurd heq.symm (rowEven_ne_rowOdd r r')
          · constructor
            · intro h; right; exact ⟨r, h, rfl⟩
            · rintro (⟨r', _, heq⟩ | ⟨r', h, heq⟩)
              · exact absurd heq (rowEven_ne_rowOdd r' r)
              · rw [← rowOdd_inj heq]; exact h
        have hdisj : Disjoint
            ((Finset.univ.filter (fun r : Fin 6 => ct (σ (rowEven r)) = false)).image rowEven)
            ((Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = false)).image rowOdd) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨r2, _, heq⟩
          exact rowEven_ne_rowOdd r1 r2 heq.symm
        rw [hmap, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ rowEven_inj,
          Finset.card_image_of_injective _ rowOdd_inj] at htot0
        have hodd_compl : (Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = false)).card +
            (Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = true)).card = 6 := by
          rw [← Finset.card_union_of_disjoint]
          · have : Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = false) ∪
                Finset.univ.filter (fun r : Fin 6 => ct (σ (rowOdd r)) = true) = Finset.univ := by
              ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              cases ct (σ (rowOdd r)) <;> simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · rw [Finset.disjoint_left]; intro r h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h1] at h2; exact Bool.noConfusion h2
        unfold e0Set o1Set
        omega
      have h1 : (proj3L (e0Set ct σ)).card = (proj3L (o1Set ct σ)).card := by
        rw [hL, hL]; exact hsp
      have h2 := hR (e0Set ct σ)
      have h3 := hR (o1Set ct σ)
      exact ⟨h1, by omega⟩
    have hblock_inSplit : ∀ (bidx : Block46Idx) (f0 f1 : Equiv.Perm (Fin 6))
        (b : Fin (blockSpec46 bidx).numSw → Bool),
        inSplit ct ((blockCube ct e0 e1 (blockSpec46 bidx) f0 f1).eval b) := by
      intro bidx f0 f1 b
      dsimp only [blockCube, inSplit]
      rw [e0Set_mkPerm12, o1Set_mkPerm12]
      have hψ_pres : ∀ A : Finset (Fin 6),
          (A.image (blockSpec46 bidx).ψ ∩ leftHalf).card = (A ∩ leftHalf).card := by
        intro A
        have hL_eq : ∀ (pL pR : Equiv.Perm (Fin 3)),
            (A.image (splitPerm pL pR) ∩ leftHalf).card = (A ∩ leftHalf).card := by
          intro pL pR
          have h1 : A.image (splitPerm pL pR) ∩ leftHalf =
              (A ∩ leftHalf).image (splitPerm pL pR) := by
            ext r
            simp only [Finset.mem_inter, leftHalf, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image]
            constructor
            · rintro ⟨⟨x, hxA, rfl⟩, hlt⟩
              refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
              dsimp only [splitPerm, Equiv.coe_fn_mk] at hlt
              by_cases hx : x.1 < 3
              · exact hx
              · simp only [hx, dite_false] at hlt; omega
            · rintro ⟨x, ⟨hxA, hxlt⟩, rfl⟩
              refine ⟨⟨x, hxA, rfl⟩, ?_⟩
              dsimp only [splitPerm, Equiv.coe_fn_mk]
              simp only [hxlt, dite_true]
              exact (pL ⟨x.1, hxlt⟩).isLt
          rw [h1, Finset.card_image_of_injective _ (splitPerm pL pR).injective]
        cases bidx with
        | zz => simp [blockSpec46]
        | mc k i => exact hL_eq (shift3 k) (shift3 (next3 k))
        | cm k i => exact hL_eq (shift3 (next3 k)) (shift3 k)
        | mm k i j => exact hL_eq (shift3 k) (shift3 k)
      exact (hψ_pres _).symm
    have hbase_inSplit : ∀ (τ : Equiv.Perm (Fin 12)) (b : Fin (baseCube ct τ).numSw → Bool),
        inSplit ct ((baseCube ct τ).eval b) ↔ inSplit ct τ := by
      intro τ b
      dsimp only [baseCube]
      apply inSplit_flipPair
      intro r hr
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr).2.1).2
    have hcube_iff : ∀ (i : Fin (block12Size ct)) (σ : Equiv.Perm (Fin 12)),
        (∃ b, (cubes i).eval b = σ) ↔
          match eIdx i with
          | Sum.inl τ => ∃ b, (baseCube ct τ.1).eval b = σ
          | Sum.inr ⟨bidx, f0, f1⟩ =>
              ∃ b, (blockCube ct e0 e1 (blockSpec46 bidx) f0 f1).eval b = σ := by
      intro i σ
      dsimp only [cubes]
      cases eIdx i <;> rfl
    refine ⟨⟨block12Size ct, cubes, ?_⟩, rfl⟩
    intro σ
    by_cases hsp : inSplit ct σ
    · have hcards := hcard_inSplit σ hsp
      rcases blockSpec46_cover (e0Set ct σ) (o1Set ct σ) hcards.1 hcards.2 with
        ⟨bidx, ⟨b, hbA, hbB⟩, hbidx_uniq⟩
      rcases exists_unique_mkPerm12 ct e0 e1 (blockSpec46 bidx).ψ σ (e0Set ct σ) rfl hbB.symm with
        ⟨⟨f0, f1⟩, hmk, hmk_uniq⟩
      refine ⟨eIdx.symm (Sum.inr ⟨bidx, f0, f1⟩), ?_, ?_⟩
      · dsimp only
        rw [hcube_iff, eIdx.apply_symm_apply]
        refine ⟨b, ?_⟩
        dsimp only [blockCube]
        rw [hbA, hmk]
      · intro i hi
        rw [hcube_iff] at hi
        cases he : eIdx i with
        | inl τ =>
          rw [he] at hi
          rcases hi with ⟨b', hb'⟩
          exfalso
          exact τ.2.2 ((hbase_inSplit τ.1 b').mp (hb'.symm ▸ hsp))
        | inr p =>
          rcases p with ⟨bidx', f0', f1'⟩
          rw [he] at hi
          rcases hi with ⟨b', hb'⟩
          dsimp only [blockCube] at hb'
          have hE : (blockSpec46 bidx').setAt b' = e0Set ct σ := by
            rw [← hb', e0Set_mkPerm12]
          have hO : (e0Set ct σ).image (blockSpec46 bidx').ψ = o1Set ct σ := by
            rw [← hb', o1Set_mkPerm12, e0Set_mkPerm12]
          have hbidx_eq : bidx' = bidx := hbidx_uniq bidx' ⟨b', hE, hO⟩
          subst hbidx_eq
          rw [hE] at hb'
          have hf_eq : (f0', f1') = (f0, f1) := hmk_uniq (f0', f1') hb'
          rcases Prod.mk.inj hf_eq with ⟨rfl, rfl⟩
          apply eIdx.injective
          rw [he, eIdx.apply_symm_apply]
    · rcases baseCube_cover_unique ct σ with ⟨⟨τ, hτrep⟩, ⟨b, hb⟩, hτuniq⟩
      have hτout : ¬ inSplit ct τ := fun hτsp =>
        hsp (hb ▸ (hbase_inSplit τ b).mpr hτsp)
      refine ⟨eIdx.symm (Sum.inl ⟨τ, hτrep, hτout⟩), ?_, ?_⟩
      · dsimp only
        rw [hcube_iff, eIdx.apply_symm_apply]
        exact ⟨b, hb⟩
      · intro i hi
        rw [hcube_iff] at hi
        cases he : eIdx i with
        | inl τ' =>
          rw [he] at hi
          rcases hi with ⟨b', hb'⟩
          have hτeq : (⟨τ'.1, τ'.2.1⟩ : {x // isBaseRep ct x}) = ⟨τ, hτrep⟩ :=
            hτuniq ⟨τ'.1, τ'.2.1⟩ ⟨b', hb'⟩
          have hval : τ'.1 = τ := congrArg Subtype.val hτeq
          apply eIdx.injective
          rw [he, eIdx.apply_symm_apply]
          exact congrArg Sum.inl (Subtype.ext hval)
        | inr p =>
          rcases p with ⟨bidx', f0', f1'⟩
          rw [he] at hi
          rcases hi with ⟨b', hb'⟩
          exfalso
          exact hsp (hb' ▸ hblock_inSplit bidx' f0' f1' b')
  · let Rep := {τ : Equiv.Perm (Fin 12) // isBaseRep ct τ}
    have hcard : Fintype.card Rep = block12Size ct := by
      simp only [block12Size, hk0, ite_false, Rep, Fintype.card_subtype, baseRepsFinset]
    let eR : Fin (block12Size ct) ≃ Rep := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨⟨block12Size ct, fun i => baseCube ct (eR i).1, ?_⟩, rfl⟩
    intro σ
    rcases baseCube_cover_unique ct σ with ⟨τ, hτ, huniq⟩
    refine ⟨eR.symm τ, ?_, ?_⟩
    · dsimp only; rw [eR.apply_symm_apply]; exact hτ
    · intro i hi
      have h1 : eR i = τ := huniq (eR i) hi
      apply eR.injective
      rw [eR.apply_symm_apply, h1]

lemma sum_block12Size :
    Finset.univ.sum block12Size = 726 * (12).factorial := by
  let S6 := Finset.univ.filter (fun ct : Fin 12 → Bool =>
    (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6)
  have hS6_card : S6.card = Nat.choose 12 6 := by
    let e : {ct : Fin 12 → Bool // ct ∈ S6} ≃
        {A : Finset (Fin 12) // A ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 12))} :=
      { toFun := fun ct => ⟨Finset.univ.filter (fun j => ct.1 j = false),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ct.2).2⟩⟩
        invFun := fun A => ⟨fun j => decide (j ∉ A.1), by
          simp only [S6, Finset.mem_filter, Finset.mem_univ, true_and]
          have : Finset.univ.filter (fun j : Fin 12 => decide (j ∉ A.1) = false) = A.1 := by
            ext j; simp
          rw [this]
          exact (Finset.mem_powersetCard.mp A.2).2⟩
        left_inv := by
          intro ct; apply Subtype.ext; funext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases ct.1 j <;> simp
        right_inv := by
          intro A; apply Subtype.ext; ext j; simp }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hchoose : Nat.choose 12 6 * ((6).factorial * (6).factorial) = (12).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 6 ≤ 12 by omega)
    simpa [mul_assoc] using h
  have hle_rep : ∀ ct ∈ S6, 3 * (6).factorial * (6).factorial ≤ (baseRepsFinset ct).card := by
    intro ct hct
    have hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6 :=
      (Finset.mem_filter.mp hct).2
    have hsub : Finset.univ.filter (fun τ : Equiv.Perm (Fin 12) => isBaseRep ct τ ∧ inSplit ct τ) ⊆
        baseRepsFinset ct := by
      intro τ hτ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.1⟩
    have h1 := Finset.card_le_card hsub
    rw [card_baseReps_inSplit ct hk0] at h1
    have hle : 3 * (6).factorial * (6).factorial ≤ 49 * (6).factorial * (6).factorial := by
      have : 0 ≤ (6).factorial * (6).factorial := Nat.zero_le _
      nlinarith
    exact le_trans hle h1
  have hadd : ∀ ct : Fin 12 → Bool,
      block12Size ct + (if ct ∈ S6 then 3 * (6).factorial * (6).factorial else 0) =
      (baseRepsFinset ct).card := by
    intro ct
    by_cases hct : ct ∈ S6
    · have hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card = 6 :=
        (Finset.mem_filter.mp hct).2
      simp only [block12Size, hk0, ite_true, hct]
      exact Nat.sub_add_cancel (hle_rep ct hct)
    · have hk0 : (Finset.univ.filter (fun j : Fin 12 => ct j = false)).card ≠ 6 := by
        intro h; exact hct (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [block12Size, hk0, hct]
  have hsum_add : Finset.univ.sum block12Size +
      Finset.univ.sum (fun ct : Fin 12 → Bool =>
        if ct ∈ S6 then 3 * (6).factorial * (6).factorial else 0) =
      Finset.univ.sum (fun ct : Fin 12 → Bool => (baseRepsFinset ct).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun ct _ => hadd ct)
  have hsum_s6 : Finset.univ.sum (fun ct : Fin 12 → Bool =>
      if ct ∈ S6 then 3 * (6).factorial * (6).factorial else 0) =
      3 * (12).factorial := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hS6_card, smul_eq_mul]
    calc Nat.choose 12 6 * (3 * (6).factorial * (6).factorial)
        = 3 * (Nat.choose 12 6 * ((6).factorial * (6).factorial)) := by ring
      _ = 3 * (12).factorial := by rw [hchoose]
  rw [hsum_s6, sum_baseReps_card] at hsum_add
  omega

def boardP {n : Nat} (c : Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1.1 < 12 * (n / 12) ∧ ((p.1.1 % 2 = 0) ↔ c p.2 = false))

def rowB {n : Nat} (b : Fin (n / 12)) (r : Fin 12) : Fin n :=
  ⟨12 * b.1 + r.1, by omega⟩

def rowR {n : Nat} (i : Fin (n % 12)) : Fin n :=
  ⟨12 * (n / 12) + i.1, by omega⟩

lemma rowB_inj {n : Nat} {b₁ b₂ : Fin (n / 12)} {r₁ r₂ : Fin 12}
    (h : rowB b₁ r₁ = rowB b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  have hv := congrArg Fin.val h
  dsimp only [rowB] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

lemma rowR_inj {n : Nat} {i₁ i₂ : Fin (n % 12)} (h : rowR i₁ = rowR i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  dsimp only [rowR] at hv
  exact Fin.ext (by omega)

lemma rowB_ne_rowR {n : Nat} (b : Fin (n / 12)) (r : Fin 12) (i : Fin (n % 12)) :
    rowB b r ≠ rowR i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [rowB, rowR] at hv
  omega

def splitRow (n : Nat) : Fin n ≃ (Fin (n / 12) × Fin 12) ⊕ Fin (n % 12) :=
  { toFun := fun x =>
      if h : x.1 < 12 * (n / 12) then
        Sum.inl (⟨x.1 / 12, by omega⟩, ⟨x.1 % 12, by omega⟩)
      else
        Sum.inr ⟨x.1 - 12 * (n / 12), by omega⟩
    invFun := fun y => match y with
      | Sum.inl (b, r) => rowB b r
      | Sum.inr i => rowR i
    left_inv := by
      intro x
      by_cases h : x.1 < 12 * (n / 12)
      · simp only [h, dite_true]
        apply Fin.ext; dsimp only [rowB]; omega
      · simp only [h, dite_false]
        apply Fin.ext; dsimp only [rowR]; omega
    right_inv := by
      rintro (⟨b, r⟩ | i)
      · have h : (rowB b r).1 < 12 * (n / 12) := by dsimp only [rowB]; omega
        simp only [h, dite_true, Sum.inl.injEq, Prod.mk.injEq]
        exact ⟨Fin.ext (by dsimp only [rowB]; omega), Fin.ext (by dsimp only [rowB]; omega)⟩
      · have h : ¬((rowR i).1 < 12 * (n / 12)) := by dsimp only [rowR]; omega
        simp only [h, dite_false, Sum.inr.injEq]
        exact Fin.ext (by dsimp only [rowR]; omega) }

def sigOf {n : Nat} (σ : Equiv.Perm (Fin n)) :
    (Fin (n / 12) → Finset (Fin n)) × (Fin (n % 12) → Fin n) :=
  (fun b => Finset.univ.image (fun r : Fin 12 => σ (rowB b r)),
   fun i => σ (rowR i))

def allSigs (n : Nat) : Finset ((Fin (n / 12) → Finset (Fin n)) × (Fin (n % 12) → Fin n)) :=
  Finset.univ.image (@sigOf n)

lemma sig_props {n : Nat} {s : (Fin (n / 12) → Finset (Fin n)) × (Fin (n % 12) → Fin n)}
    (hs : s ∈ allSigs n) :
    (∀ b, (s.1 b).card = 12) ∧
    (∀ b₁ b₂, b₁ ≠ b₂ → Disjoint (s.1 b₁) (s.1 b₂)) ∧
    Function.Injective s.2 ∧
    (∀ b i, s.2 i ∉ s.1 b) ∧
    (∀ j : Fin n, (∃ b, j ∈ s.1 b) ∨ (∃ i, s.2 i = j)) := by
  rcases Finset.mem_image.mp hs with ⟨σ, _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    dsimp only [sigOf]
    rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => (rowB_inj (σ.injective h)).2),
      Finset.card_univ, Fintype.card_fin]
  · intro b₁ b₂ hne
    rw [Finset.disjoint_left]
    intro j h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r₂, _, heq⟩
    exact hne (rowB_inj (σ.injective heq)).1.symm
  · intro i₁ i₂ h
    exact rowR_inj (σ.injective h)
  · intro b i hmem
    rcases Finset.mem_image.mp hmem with ⟨r, _, heq⟩
    exact rowB_ne_rowR b r i (σ.injective heq)
  · intro j
    cases h : splitRow n (σ.symm j) with
    | inl p =>
      left
      refine ⟨p.1, Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, ?_⟩⟩
      have h1 : (splitRow n).symm (Sum.inl p) = σ.symm j := by
        rw [← h, (splitRow n).symm_apply_apply]
      dsimp only [splitRow, Equiv.symm_mk, Equiv.coe_fn_mk] at h1
      rw [h1, σ.apply_symm_apply]
    | inr i =>
      right
      refine ⟨i, ?_⟩
      have h1 : (splitRow n).symm (Sum.inr i) = σ.symm j := by
        rw [← h, (splitRow n).symm_apply_apply]
      dsimp only [splitRow, Equiv.symm_mk, Equiv.coe_fn_mk] at h1
      dsimp only [sigOf]
      rw [h1, σ.apply_symm_apply]

def sigBlockEquiv {n : Nat} {s : (Fin (n / 12) → Finset (Fin n)) × (Fin (n % 12) → Fin n)}
    (hs : s ∈ allSigs n) (b : Fin (n / 12)) : Fin 12 ≃ {j : Fin n // j ∈ s.1 b} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {j : Fin n // j ∈ s.1 b} = 12 by
    rw [Fintype.card_coe]; exact (sig_props hs).1 b)).symm

def sigColEquiv {n : Nat} {s : (Fin (n / 12) → Finset (Fin n)) × (Fin (n % 12) → Fin n)}
    (hs : s ∈ allSigs n) :
    ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) ≃ Fin n :=
  let hp := sig_props hs
  let eB := sigBlockEquiv hs
  let toF : ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) → Fin n := fun y => match y with
    | Sum.inl (b, r) => (eB b r).1
    | Sum.inr i => s.2 i
  have hinj : Function.Injective toF := by
    rintro (⟨b₁, r₁⟩ | i₁) (⟨b₂, r₂⟩ | i₂) h
    · dsimp only [toF] at h
      by_cases hbeq : b₁ = b₂
      · subst hbeq
        have : eB b₁ r₁ = eB b₁ r₂ := Subtype.ext h
        rw [(eB b₁).injective this]
      · exfalso
        exact Finset.disjoint_left.mp (hp.2.1 b₁ b₂ hbeq) (eB b₁ r₁).2 (h ▸ (eB b₂ r₂).2)
    · dsimp only [toF] at h
      exfalso; exact hp.2.2.2.1 b₁ i₂ (h ▸ (eB b₁ r₁).2)
    · dsimp only [toF] at h
      exfalso; exact hp.2.2.2.1 b₂ i₁ (h.symm ▸ (eB b₂ r₂).2)
    · dsimp only [toF] at h
      rw [hp.2.2.1 h]
  have hsurj : Function.Surjective toF := by
    intro j
    rcases hp.2.2.2.2 j with ⟨b, hj⟩ | ⟨i, rfl⟩
    · exact ⟨Sum.inl (b, (eB b).symm ⟨j, hj⟩), congrArg Subtype.val ((eB b).apply_symm_apply ⟨j, hj⟩)⟩
    · exact ⟨Sum.inr i, rfl⟩
  Equiv.ofBijective toF ⟨hinj, hsurj⟩

lemma card_allSigs (n : Nat) :
    (allSigs n).card * ((12).factorial) ^ (n / 12) = n.factorial := by
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := allSigs n) (f := @sigOf n)
    (fun σ _ => Finset.mem_image_of_mem sigOf (Finset.mem_univ σ))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
  have hfib : ∀ s ∈ allSigs n,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => sigOf σ = s)).card =
      ((12).factorial) ^ (n / 12) := by
    intro s hs
    let eC := sigColEquiv hs
    let eF : {σ : Equiv.Perm (Fin n) // sigOf σ = s} ≃ (Fin (n / 12) → Equiv.Perm (Fin 12)) :=
      { toFun := fun σ b =>
          let to12 : Fin 12 → Fin 12 := fun r =>
            match eC.symm (σ.1 (rowB b r)) with
            | Sum.inl (_, r') => r'
            | Sum.inr _ => 0
          have hmem : ∀ r : Fin 12, ∃ r' : Fin 12, eC (Sum.inl (b, r')) = σ.1 (rowB b r) := by
            intro r
            have h1 : σ.1 (rowB b r) ∈ s.1 b := by
              have hs1 : (sigOf σ.1).1 b = s.1 b := congrFun (congrArg Prod.fst σ.2) b
              rw [← hs1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have h2 : eC.symm (σ.1 (rowB b r)) =
                Sum.inl (b, (sigBlockEquiv hs b).symm ⟨σ.1 (rowB b r), h1⟩) := by
              apply eC.injective
              rw [eC.apply_symm_apply]
              dsimp only [eC, sigColEquiv, Equiv.ofBijective_apply]
              exact (congrArg Subtype.val ((sigBlockEquiv hs b).apply_symm_apply ⟨σ.1 (rowB b r), h1⟩)).symm
            exact ⟨_, by rw [← h2, eC.apply_symm_apply]⟩
          have hspec : ∀ r : Fin 12, eC (Sum.inl (b, to12 r)) = σ.1 (rowB b r) := by
            intro r
            rcases hmem r with ⟨r', hr'⟩
            have hsym : eC.symm (σ.1 (rowB b r)) = Sum.inl (b, r') := by
              rw [← hr', eC.symm_apply_apply]
            dsimp only [to12]
            rw [hsym]
            exact hr'
          have hinj : Function.Injective to12 := by
            intro r₁ r₂ h
            have h1 : σ.1 (rowB b r₁) = σ.1 (rowB b r₂) := by
              rw [← hspec r₁, ← hspec r₂, h]
            exact (rowB_inj (σ.1.injective h1)).2
          Equiv.ofBijective to12 (Finite.injective_iff_bijective.mp hinj)
        invFun := fun g =>
          let perm : ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) ≃
              ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) :=
            { toFun := fun y => match y with
                | Sum.inl (b, r) => Sum.inl (b, g b r)
                | Sum.inr i => Sum.inr i
              invFun := fun y => match y with
                | Sum.inl (b, r) => Sum.inl (b, (g b).symm r)
                | Sum.inr i => Sum.inr i
              left_inv := by rintro (⟨b, r⟩ | i) <;> simp
              right_inv := by rintro (⟨b, r⟩ | i) <;> simp }
          let σ : Equiv.Perm (Fin n) := ((splitRow n).trans perm).trans eC
          ⟨σ, by
            apply Prod.ext
            · funext b
              ext j
              simp only [sigOf, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, rfl⟩
                have hsp : splitRow n (rowB b r) = Sum.inl (b, r) := by
                  have h := (splitRow n).apply_symm_apply (Sum.inl (b, r))
                  exact h
                dsimp only [σ, Equiv.trans_apply]
                rw [hsp]
                dsimp only [perm, Equiv.coe_fn_mk, eC, sigColEquiv, Equiv.ofBijective_apply]
                exact (sigBlockEquiv hs b (g b r)).2
              · intro hj
                let eB := sigBlockEquiv hs b
                let r := (g b).symm (eB.symm ⟨j, hj⟩)
                refine ⟨r, ?_⟩
                have hsp : splitRow n (rowB b r) = Sum.inl (b, r) :=
                  (splitRow n).apply_symm_apply (Sum.inl (b, r))
                dsimp only [σ, Equiv.trans_apply]
                rw [hsp]
                dsimp only [perm, Equiv.coe_fn_mk, eC, sigColEquiv, Equiv.ofBijective_apply]
                rw [show g b r = eB.symm ⟨j, hj⟩ from (g b).apply_symm_apply _]
                exact congrArg Subtype.val (eB.apply_symm_apply ⟨j, hj⟩)
            · funext i
              dsimp only [sigOf, σ, Equiv.trans_apply]
              have hsp : splitRow n (rowR i) = Sum.inr i :=
                (splitRow n).apply_symm_apply (Sum.inr i)
              rw [hsp]
              rfl⟩
        left_inv := by
          intro σ
          apply Subtype.ext
          apply Equiv.ext
          intro x
          dsimp only [Equiv.trans_apply]
          cases hx : splitRow n x with
          | inl p =>
            rcases p with ⟨b, r⟩
            have hxr : x = rowB b r := by
              have := (splitRow n).symm_apply_apply x
              rw [hx] at this; exact this.symm
            subst hxr
            dsimp only [Equiv.coe_fn_mk, Equiv.ofBijective_apply]
            have h1 : σ.1 (rowB b r) ∈ s.1 b := by
              have hs1 : (sigOf σ.1).1 b = s.1 b := congrFun (congrArg Prod.fst σ.2) b
              rw [← hs1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
            have h2 : eC.symm (σ.1 (rowB b r)) =
                Sum.inl (b, (sigBlockEquiv hs b).symm ⟨σ.1 (rowB b r), h1⟩) := by
              apply eC.injective
              rw [eC.apply_symm_apply]
              dsimp only [eC, sigColEquiv, Equiv.ofBijective_apply]
              exact (congrArg Subtype.val ((sigBlockEquiv hs b).apply_symm_apply ⟨σ.1 (rowB b r), h1⟩)).symm
            rw [h2]
            dsimp only [eC, sigColEquiv, Equiv.ofBijective_apply]
            exact congrArg Subtype.val ((sigBlockEquiv hs b).apply_symm_apply ⟨σ.1 (rowB b r), h1⟩)
          | inr i =>
            have hxr : x = rowR i := by
              have := (splitRow n).symm_apply_apply x
              rw [hx] at this; exact this.symm
            subst hxr
            have hi := congrFun (congrArg Prod.snd σ.2) i
            dsimp only [sigOf] at hi
            rw [hi]
            rfl
        right_inv := by
          intro g
          funext b
          apply Equiv.ext
          intro r
          rw [Equiv.ofBijective_apply]
          dsimp only [Equiv.trans_apply]
          have hsp : splitRow n (rowB b r) = Sum.inl (b, r) :=
            (splitRow n).apply_symm_apply (Sum.inl (b, r))
          rw [hsp]
          dsimp only [Equiv.coe_fn_mk]
          rw [eC.symm_apply_apply] }
    rw [← Fintype.card_subtype, Fintype.card_congr eF, Fintype.card_fun, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin]
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

def tensorBoardSize {n : Nat} (c : Fin n → Bool) : Nat :=
  (allSigs n).attach.sum (fun s =>
    Finset.univ.prod (fun b : Fin (n / 12) =>
      block12Size (fun r : Fin 12 => c (sigColEquiv s.2 (Sum.inl (b, r))))))

lemma exists_tensor_part {n : Nat} (c : Fin n → Bool) :
    ∃ P : CubePart n (boardP c), P.size = tensorBoardSize c := by
  let sigT := {s // s ∈ allSigs n}
  let cB : sigT → Fin (n / 12) → Fin 12 → Bool :=
    fun s b r => c (sigColEquiv s.2 (Sum.inl (b, r)))
  let part12 : ∀ (s : sigT) (b : Fin (n / 12)), CubePart 12 (blockP (cB s b)) :=
    fun s b => Classical.choose (exists_block12_part (cB s b))
  have hpart12_size : ∀ (s : sigT) (b : Fin (n / 12)), (part12 s b).size = block12Size (cB s b) :=
    fun s b => Classical.choose_spec (exists_block12_part (cB s b))
  let Idx := Σ s : sigT, ∀ b : Fin (n / 12), Fin (part12 s b).size
  have hcardIdx : Fintype.card Idx = tensorBoardSize c := by
    simp only [Idx, Fintype.card_sigma, Fintype.card_pi, Fintype.card_fin, hpart12_size,
      tensorBoardSize, sigT]
    rw [Finset.univ_eq_attach]
  let eIdx : Fin (tensorBoardSize c) ≃ Idx := (Fintype.equivFinOfCardEq hcardIdx).symm
  let liftSet : ∀ (s : sigT) (b : Fin (n / 12)), Finset (Fin 12 × Fin 12) → Finset (Fin n × Fin n) :=
    fun s b X => X.image (fun p => (rowB b p.1, sigColEquiv s.2 (Sum.inl (b, p.2))))
  let mkCube : Idx → Cube n (boardP c) := fun ⟨s, idxB⟩ =>
    let cub : ∀ b : Fin (n / 12), Cube 12 (blockP (cB s b)) :=
      fun b => (part12 s b).cubes (idxB b)
    let swIdx := Σ b : Fin (n / 12), Fin (cub b).numSw
    let totalSw := Fintype.card swIdx
    let eSw : Fin totalSw ≃ swIdx := (Fintype.equivFinOfCardEq (rfl : Fintype.card swIdx = totalSw)).symm
    let eC := sigColEquiv s.2
    let liftPerm : (Fin (n / 12) → Equiv.Perm (Fin 12)) → Equiv.Perm (Fin n) := fun g =>
      let perm : ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) ≃
          ((Fin (n / 12) × Fin 12) ⊕ Fin (n % 12)) :=
        { toFun := fun y => match y with
            | Sum.inl (b, r) => Sum.inl (b, g b r)
            | Sum.inr i => Sum.inr i
          invFun := fun y => match y with
            | Sum.inl (b, r) => Sum.inl (b, (g b).symm r)
            | Sum.inr i => Sum.inr i
          left_inv := by rintro (⟨b, r⟩ | i) <;> simp
          right_inv := by rintro (⟨b, r⟩ | i) <;> simp }
      ((splitRow n).trans perm).trans eC
    { fix := Finset.univ.biUnion (fun b : Fin (n / 12) => liftSet s b (cub b).fix) ∪
             Finset.univ.image (fun i : Fin (n % 12) => (rowR i, s.1.2 i))
      numSw := totalSw
      pos := fun t => liftSet s (eSw t).1 ((cub (eSw t).1).pos (eSw t).2)
      neg := fun t => liftSet s (eSw t).1 ((cub (eSw t).1).neg (eSw t).2)
      pos_sub := by
        intro t p hp
        rcases Finset.mem_image.mp hp with ⟨⟨r, col⟩, hmem, rfl⟩
        have hP := (cub (eSw t).1).pos_sub (eSw t).2 hmem
        simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        simp only [boardP, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by dsimp only [rowB]; omega, ?_⟩
        have hmod : (rowB (eSw t).1 r).1 % 2 = r.1 % 2 := by dsimp only [rowB]; omega
        rw [hmod]
        exact hP
      neg_disj := by
        intro t
        rw [Finset.disjoint_left]
        intro p hp hP
        rcases Finset.mem_image.mp hp with ⟨⟨r, col⟩, hmem, rfl⟩
        simp only [boardP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
        have hmod : (rowB (eSw t).1 r).1 % 2 = r.1 % 2 := by dsimp only [rowB]; omega
        have hP12 : (r, col) ∈ blockP (cB s (eSw t).1) := by
          simp only [blockP, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hmod]; exact hP.2
        exact Finset.disjoint_left.mp ((cub (eSw t).1).neg_disj (eSw t).2) hmem hP12
      eval := fun bits => liftPerm (fun b => (cub b).eval (fun u => bits (eSw.symm ⟨b, u⟩)))
      eval_graph := by
        intro bits
        let g : Fin (n / 12) → Equiv.Perm (Fin 12) :=
          fun b => (cub b).eval (fun u => bits (eSw.symm ⟨b, u⟩))
        ext ⟨x, j⟩
        simp only [mem_graphPerm, Finset.mem_union, Finset.mem_biUnion, liftSet, Finset.mem_image,
          Finset.mem_univ, true_and]
        cases hx : splitRow n x with
        | inl p =>
          rcases p with ⟨b, r⟩
          have hxr : x = rowB b r := by
            have := (splitRow n).symm_apply_apply x; rw [hx] at this; exact this.symm
          subst hxr
          have hlhs : liftPerm g (rowB b r) = eC (Sum.inl (b, g b r)) := by
            dsimp only [liftPerm, Equiv.trans_apply]
            rw [hx]
            rfl
          rw [hlhs]
          have hgr := Finset.ext_iff.mp ((cub b).eval_graph (fun u => bits (eSw.symm ⟨b, u⟩)))
          constructor
          · intro hj
            subst hj
            have hmem : (r, g b r) ∈ graphPerm (g b) := (mem_graphPerm (g b) r (g b r)).mpr rfl
            rw [hgr] at hmem
            simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
            rcases hmem with hfix | ⟨u, hu⟩
            · left; left
              exact ⟨b, (r, g b r), hfix, rfl⟩
            · right
              refine ⟨eSw.symm ⟨b, u⟩, ?_⟩
              have heq : eSw (eSw.symm ⟨b, u⟩) = ⟨b, u⟩ := eSw.apply_symm_apply ⟨b, u⟩
              have hmem' : (rowB b r, eC (Sum.inl (b, g b r))) ∈
                  if bits (eSw.symm ⟨b, u⟩) = true then liftSet s b ((cub b).pos u)
                  else liftSet s b ((cub b).neg u) := by
                split_ifs at hu ⊢
                · exact Finset.mem_image.mpr ⟨(r, g b r), hu, rfl⟩
                · exact Finset.mem_image.mpr ⟨(r, g b r), hu, rfl⟩
              rw [heq]
              exact hmem'
          · rintro ((⟨b', ⟨r', col'⟩, hfix, hpeq⟩ | ⟨i, hpeq⟩) | ⟨t, ht⟩)
            · rcases Prod.mk.inj hpeq with ⟨hr_eq, rfl⟩
              rcases rowB_inj hr_eq with ⟨rfl, rfl⟩
              have hmem : (r', col') ∈ graphPerm (g b') := by
                rw [hgr]; exact Finset.mem_union_left _ hfix
              rw [mem_graphPerm] at hmem
              rw [hmem]
            · rcases Prod.mk.inj hpeq with ⟨hr_eq, _⟩
              exact absurd hr_eq.symm (rowB_ne_rowR b r i)
            · split_ifs at ht with hbt
              · rcases Finset.mem_image.mp ht with ⟨⟨r', col'⟩, hmem, hpeq⟩
                rcases Prod.mk.inj hpeq with ⟨hr_eq, rfl⟩
                rcases rowB_inj hr_eq with ⟨hb_eq, hr'_eq⟩
                subst hr'_eq
                cases hsw : eSw t with
                | mk b' u =>
                  rw [hsw] at hb_eq hmem
                  dsimp only at hb_eq hmem
                  subst hb_eq
                  have ht_eq : eSw.symm ⟨b', u⟩ = t := by
                    rw [← hsw, eSw.symm_apply_apply]
                  have hmemg : (r', col') ∈ graphPerm (g b') := by
                    rw [hgr]
                    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩)
                    rw [ht_eq, hbt]; exact hmem
                  rw [mem_graphPerm] at hmemg
                  rw [hmemg]
              · rcases Finset.mem_image.mp ht with ⟨⟨r', col'⟩, hmem, hpeq⟩
                rcases Prod.mk.inj hpeq with ⟨hr_eq, rfl⟩
                rcases rowB_inj hr_eq with ⟨hb_eq, hr'_eq⟩
                subst hr'_eq
                cases hsw : eSw t with
                | mk b' u =>
                  rw [hsw] at hb_eq hmem
                  dsimp only at hb_eq hmem
                  subst hb_eq
                  have ht_eq : eSw.symm ⟨b', u⟩ = t := by
                    rw [← hsw, eSw.symm_apply_apply]
                  have hmemg : (r', col') ∈ graphPerm (g b') := by
                    rw [hgr]
                    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩)
                    rw [ht_eq]; simp [hbt, hmem]
                  rw [mem_graphPerm] at hmemg
                  rw [hmemg]
        | inr i =>
          have hxr : x = rowR i := by
            have := (splitRow n).symm_apply_apply x; rw [hx] at this; exact this.symm
          subst hxr
          have hlhs : liftPerm g (rowR i) = s.1.2 i := by
            dsimp only [liftPerm, Equiv.trans_apply]
            rw [hx]
            rfl
          rw [hlhs]
          constructor
          · intro hj; subst hj; left; right; exact ⟨i, rfl⟩
          · rintro ((⟨b', ⟨r', col'⟩, _, hpeq⟩ | ⟨i', hpeq⟩) | ⟨t, ht⟩)
            · rcases Prod.mk.inj hpeq with ⟨hr_eq, _⟩
              exact absurd hr_eq (rowB_ne_rowR b' r' i)
            · rcases Prod.mk.inj hpeq with ⟨hr_eq, rfl⟩
              rw [rowR_inj hr_eq]
            · split_ifs at ht
              · rcases Finset.mem_image.mp ht with ⟨⟨r', _⟩, _, hpeq⟩
                exact absurd (Prod.mk.inj hpeq).1 (rowB_ne_rowR _ r' i)
              · rcases Finset.mem_image.mp ht with ⟨⟨r', _⟩, _, hpeq⟩
                exact absurd (Prod.mk.inj hpeq).1 (rowB_ne_rowR _ r' i)
      eval_inj := by
        intro bits₁ bits₂ h
        funext t
        cases hsw : eSw t with
        | mk b u =>
          have hgb : (cub b).eval (fun u' => bits₁ (eSw.symm ⟨b, u'⟩)) =
              (cub b).eval (fun u' => bits₂ (eSw.symm ⟨b, u'⟩)) := by
            apply Equiv.ext; intro r
            have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ (rowB b r)) h
            have hsp : splitRow n (rowB b r) = Sum.inl (b, r) :=
              (splitRow n).apply_symm_apply (Sum.inl (b, r))
            dsimp only [liftPerm, Equiv.trans_apply] at h1
            rw [hsp] at h1
            dsimp only [Equiv.coe_fn_mk] at h1
            have h2 := eC.injective h1
            exact (Prod.mk.inj (Sum.inl.inj h2)).2
          have hu := congrFun ((cub b).eval_inj hgb) u
          have ht_eq : eSw.symm ⟨b, u⟩ = t := by rw [← hsw, eSw.symm_apply_apply]
          rw [ht_eq] at hu
          exact hu
      numSw_le := by
        have h1 : totalSw = Finset.univ.sum (fun b : Fin (n / 12) => (cub b).numSw) := by
          simp only [totalSw, swIdx, Fintype.card_sigma, Fintype.card_fin]
        have h2 : Finset.univ.sum (fun b : Fin (n / 12) => (cub b).numSw) ≤
            Finset.univ.sum (fun _ : Fin (n / 12) => 12) :=
          Finset.sum_le_sum (fun b _ => (cub b).numSw_le)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
        omega }
  refine ⟨⟨tensorBoardSize c, fun i => mkCube (eIdx i), ?_⟩, rfl⟩
  intro σ
  let s : sigT := ⟨sigOf σ, Finset.mem_image_of_mem sigOf (Finset.mem_univ σ)⟩
  let eC := sigColEquiv s.2
  have hmem_s : ∀ (b : Fin (n / 12)) (r : Fin 12),
      ∃ r' : Fin 12, eC (Sum.inl (b, r')) = σ (rowB b r) := by
    intro b r
    have h1 : σ (rowB b r) ∈ s.1.1 b := Finset.mem_image_of_mem _ (Finset.mem_univ r)
    let eB := sigBlockEquiv s.2 b
    exact ⟨eB.symm ⟨σ (rowB b r), h1⟩, congrArg Subtype.val (eB.apply_symm_apply ⟨σ (rowB b r), h1⟩)⟩
  let gB : Fin (n / 12) → Equiv.Perm (Fin 12) := fun b =>
    let f : Fin 12 → Fin 12 := fun r => Classical.choose (hmem_s b r)
    have hf : ∀ r, eC (Sum.inl (b, f r)) = σ (rowB b r) := fun r => Classical.choose_spec (hmem_s b r)
    have hinj : Function.Injective f := by
      intro r₁ r₂ h
      exact (rowB_inj (σ.injective ((hf r₁).symm.trans (h ▸ hf r₂)))).2
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hgB : ∀ b r, eC (Sum.inl (b, gB b r)) = σ (rowB b r) :=
    fun b r => Classical.choose_spec (hmem_s b r)
  have hcov : ∀ b : Fin (n / 12), ∃! j : Fin (part12 s b).size,
      ∃ bits, ((part12 s b).cubes j).eval bits = gB b :=
    fun b => (part12 s b).cover (gB b)
  let idxB : ∀ b : Fin (n / 12), Fin (part12 s b).size := fun b => Classical.choose (hcov b)
  have hidxB : ∀ b, (∃ bits, ((part12 s b).cubes (idxB b)).eval bits = gB b) ∧
      ∀ j, (∃ bits, ((part12 s b).cubes j).eval bits = gB b) → j = idxB b :=
    fun b => Classical.choose_spec (hcov b)
  let bitsB : ∀ b : Fin (n / 12), Fin ((part12 s b).cubes (idxB b)).numSw → Bool :=
    fun b => Classical.choose (hidxB b).1
  have hbitsB : ∀ b, ((part12 s b).cubes (idxB b)).eval (bitsB b) = gB b :=
    fun b => Classical.choose_spec (hidxB b).1
  refine ⟨eIdx.symm ⟨s, idxB⟩, ?_, ?_⟩
  · dsimp only
    rw [eIdx.apply_symm_apply]
    let swIdx := Σ b : Fin (n / 12), Fin ((part12 s b).cubes (idxB b)).numSw
    let eSw : Fin (Fintype.card swIdx) ≃ swIdx := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun t => bitsB (eSw t).1 (eSw t).2, ?_⟩
    apply Equiv.ext
    intro x
    dsimp only [mkCube, Equiv.trans_apply]
    cases hx : splitRow n x with
    | inl p =>
      rcases p with ⟨b, r⟩
      have hxr : x = rowB b r := by
        have := (splitRow n).symm_apply_apply x; rw [hx] at this; exact this.symm
      subst hxr
      dsimp only [Equiv.coe_fn_mk]
      have hfn : (fun u => bitsB (eSw (eSw.symm ⟨b, u⟩)).1 (eSw (eSw.symm ⟨b, u⟩)).2) = bitsB b := by
        funext u
        have heq : eSw (eSw.symm ⟨b, u⟩) = ⟨b, u⟩ := eSw.apply_symm_apply ⟨b, u⟩
        rw [heq]
      rw [hfn, hbitsB b, hgB b r]
    | inr i =>
      have hxr : x = rowR i := by
        have := (splitRow n).symm_apply_apply x; rw [hx] at this; exact this.symm
      subst hxr
      rfl
  · intro i hi
    have hmk_iff : ∀ x y : Idx, x = y →
        (∃ bits, (mkCube x).eval bits = σ) → ∃ bits, (mkCube y).eval bits = σ := by
      rintro x _ rfl h; exact h
    cases he : eIdx i with
    | mk s' idxB' =>
      rcases hmk_iff (eIdx i) ⟨s', idxB'⟩ he hi with ⟨bits, hbits⟩
      have hs_eq : s' = s := by
        apply Subtype.ext
        dsimp only [s]
        rw [← hbits]
        apply Prod.ext
        · funext b
          ext j
          simp only [sigOf, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro hj
            let eB := sigBlockEquiv s'.2 b
            let cub' := (part12 s' b).cubes (idxB' b)
            let swIdx' := Σ b' : Fin (n / 12), Fin ((part12 s' b').cubes (idxB' b')).numSw
            let eSw' : Fin (Fintype.card swIdx') ≃ swIdx' := (Fintype.equivFinOfCardEq (by simp)).symm
            let p12 := cub'.eval (fun u => bits (eSw'.symm ⟨b, u⟩))
            refine ⟨p12.symm (eB.symm ⟨j, hj⟩), ?_⟩
            have hsp : splitRow n (rowB b (p12.symm (eB.symm ⟨j, hj⟩))) =
                Sum.inl (b, p12.symm (eB.symm ⟨j, hj⟩)) :=
              (splitRow n).apply_symm_apply (Sum.inl (b, p12.symm (eB.symm ⟨j, hj⟩)))
            dsimp only [mkCube, Equiv.trans_apply]
            rw [hsp]
            dsimp only [Equiv.coe_fn_mk, sigColEquiv, Equiv.ofBijective_apply]
            change (eB (p12 (p12.symm (eB.symm ⟨j, hj⟩)))).1 = j
            rw [p12.apply_symm_apply]
            exact congrArg Subtype.val (eB.apply_symm_apply ⟨j, hj⟩)
          · rintro ⟨r, rfl⟩
            have hsp : splitRow n (rowB b r) = Sum.inl (b, r) :=
              (splitRow n).apply_symm_apply (Sum.inl (b, r))
            dsimp only [mkCube, Equiv.trans_apply]
            rw [hsp]
            dsimp only [Equiv.coe_fn_mk, sigColEquiv, Equiv.ofBijective_apply]
            exact (sigBlockEquiv s'.2 b _).2
        · funext i'
          dsimp only [sigOf, mkCube, Equiv.trans_apply]
          have hsp : splitRow n (rowR i') = Sum.inr i' :=
            (splitRow n).apply_symm_apply (Sum.inr i')
          rw [hsp]
          rfl
      subst hs_eq
      have hidx_eq : idxB' = idxB := by
        funext b
        apply (hidxB b).2
        let swIdx' := Σ b' : Fin (n / 12), Fin ((part12 s b').cubes (idxB' b')).numSw
        let eSw' : Fin (Fintype.card swIdx') ≃ swIdx' := (Fintype.equivFinOfCardEq (by simp)).symm
        refine ⟨fun u => bits (eSw'.symm ⟨b, u⟩), ?_⟩
        apply Equiv.ext; intro r
        have h1 := congrArg (fun τ : Equiv.Perm (Fin n) => τ (rowB b r)) hbits
        have hsp : splitRow n (rowB b r) = Sum.inl (b, r) :=
          (splitRow n).apply_symm_apply (Sum.inl (b, r))
        dsimp only [mkCube, Equiv.trans_apply] at h1
        rw [hsp] at h1
        dsimp only [Equiv.coe_fn_mk] at h1
        rw [← hgB b r] at h1
        exact (Prod.mk.inj (Sum.inl.inj (eC.injective h1))).2
      subst hidx_eq
      apply eIdx.injective
      rw [he, eIdx.apply_symm_apply]

lemma exists_good_board (n : Nat) :
    ∃ (c : Fin n → Bool) (P : CubePart n (boardP c)),
      P.size * 4096 ^ (n / 12) ≤ n.factorial * 727 ^ (n / 12) := by
  have hsum_single : ∀ s : {s // s ∈ allSigs n},
      Finset.univ.sum (fun c : Fin n → Bool =>
        Finset.univ.prod (fun b : Fin (n / 12) =>
          block12Size (fun r : Fin 12 => c (sigColEquiv s.2 (Sum.inl (b, r)))))) =
      2 ^ (n % 12) * (726 * (12).factorial) ^ (n / 12) := by
    intro s
    let eC := sigColEquiv s.2
    let eBool : (Fin n → Bool) ≃ (Fin (n / 12) → (Fin 12 → Bool)) × (Fin (n % 12) → Bool) :=
      { toFun := fun c => (fun b r => c (eC (Sum.inl (b, r))), fun i => c (eC (Sum.inr i)))
        invFun := fun p j => match eC.symm j with
          | Sum.inl (b, r) => p.1 b r
          | Sum.inr i => p.2 i
        left_inv := by
          intro c; funext j; dsimp only
          cases h : eC.symm j with
          | inl br =>
            rcases br with ⟨b, r⟩
            dsimp only
            have h1 : eC (Sum.inl (b, r)) = j := by rw [← h, eC.apply_symm_apply]
            rw [h1]
          | inr i =>
            dsimp only
            have h1 : eC (Sum.inr i) = j := by rw [← h, eC.apply_symm_apply]
            rw [h1]
        right_inv := by
          rintro ⟨f, g⟩
          refine Prod.ext ?_ ?_
          · funext b r; dsimp only; rw [eC.symm_apply_apply]
          · funext i; dsimp only; rw [eC.symm_apply_apply] }
    rw [Fintype.sum_equiv eBool
      (fun c : Fin n → Bool =>
        Finset.univ.prod (fun b : Fin (n / 12) =>
          block12Size (fun r : Fin 12 => c (sigColEquiv s.2 (Sum.inl (b, r))))))
      (fun p => Finset.univ.prod (fun b : Fin (n / 12) => block12Size (p.1 b)))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ f : Fin (n / 12) → (Fin 12 → Bool),
        Finset.univ.sum (fun _ : Fin (n % 12) → Bool =>
          Finset.univ.prod (fun b : Fin (n / 12) => block12Size (f b))) =
        2 ^ (n % 12) * Finset.univ.prod (fun b : Fin (n / 12) => block12Size (f b)) := by
      intro f
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, smul_eq_mul]
    simp only [hconst, ← Finset.mul_sum]
    congr 1
    have hps := (Fintype.prod_sum (fun (_ : Fin (n / 12)) (ct : Fin 12 → Bool) => block12Size ct)).symm
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_block12Size]
  have hsum_all : Finset.univ.sum (fun c : Fin n → Bool => tensorBoardSize c) =
      (allSigs n).card * (2 ^ (n % 12) * (726 * (12).factorial) ^ (n / 12)) := by
    unfold tensorBoardSize
    rw [Finset.sum_comm]
    simp only [hsum_single, Finset.sum_const, Finset.card_attach, smul_eq_mul]
  have hmul : 4096 ^ (n / 12) * Finset.univ.sum (fun c : Fin n → Bool => tensorBoardSize c) =
      2 ^ n * (n.factorial * 726 ^ (n / 12)) := by
    rw [hsum_all]
    have h4096 : 2 ^ (n % 12) * 4096 ^ (n / 12) = 2 ^ n := by
      have h1 : 4096 = 2 ^ 12 := by norm_num
      rw [h1, ← pow_mul, ← pow_add, show n % 12 + 12 * (n / 12) = n by omega]
    calc 4096 ^ (n / 12) * ((allSigs n).card * (2 ^ (n % 12) * (726 * (12).factorial) ^ (n / 12)))
        = (2 ^ (n % 12) * 4096 ^ (n / 12)) *
            (((allSigs n).card * ((12).factorial) ^ (n / 12)) * 726 ^ (n / 12)) := by
          rw [mul_pow]; ring
      _ = 2 ^ n * (n.factorial * 726 ^ (n / 12)) := by
          rw [h4096, card_allSigs n]
  have hex : ∃ c : Fin n → Bool,
      tensorBoardSize c * 4096 ^ (n / 12) ≤ n.factorial * 726 ^ (n / 12) := by
    by_contra hcontra
    push Not at hcontra
    have hlt : ∀ c : Fin n → Bool,
        n.factorial * 726 ^ (n / 12) + 1 ≤ 4096 ^ (n / 12) * tensorBoardSize c := by
      intro c
      have := hcontra c
      linarith
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
      (fun c _ => hlt c)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul, hmul] at hsum_le
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
    nlinarith
  rcases hex with ⟨c, hc⟩
  rcases exists_tensor_part c with ⟨P, hPsize⟩
  refine ⟨c, P, ?_⟩
  rw [hPsize]
  have h726 : 726 ^ (n / 12) ≤ 727 ^ (n / 12) := Nat.pow_le_pow_left (by omega) _
  exact le_trans hc (Nat.mul_le_mul_left _ h726)

inductive Vert (n d K : Nat) (c : Fin K → Nat) where
  | port : Fin n × Fin n → Vert n d K c
  | del : Fin d → Vert n d K c
  | barL : Fin d → Vert n d K c
  | barR : Fin d → Vert n d K c
  | indA : Fin K → Vert n d K c
  | indB : Fin K → Vert n d K c
  | swY : (j : Fin K) → Fin (c j) → Vert n d K c
  | swZ : (j : Fin K) → Fin (c j) → Vert n d K c
  deriving DecidableEq

def equivVert (n d K : Nat) (c : Fin K → Nat) :
    Vert n d K c ≃
      (Fin n × Fin n) ⊕ Fin d ⊕ Fin d ⊕ Fin d ⊕ Fin K ⊕ Fin K ⊕
        (Σ j : Fin K, Fin (c j)) ⊕ (Σ j : Fin K, Fin (c j)) :=
  { toFun := fun v => match v with
      | .port e => Sum.inl e
      | .del r => Sum.inr (Sum.inl r)
      | .barL r => Sum.inr (Sum.inr (Sum.inl r))
      | .barR r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
      | .indA j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      | .indB j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
      | .swY j t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, t⟩))))))
      | .swZ j t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, t⟩))))))
    invFun := fun y => match y with
      | Sum.inl e => .port e
      | Sum.inr (Sum.inl r) => .del r
      | Sum.inr (Sum.inr (Sum.inl r)) => .barL r
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .barR r
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .indA j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) => .indB j
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨j, t⟩)))))) => .swY j t
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨j, t⟩)))))) => .swZ j t
    left_inv := fun v => by cases v <;> rfl
    right_inv := fun y => by
      rcases y with e | r | r | r | j | j | ⟨j, t⟩ | ⟨j, t⟩ <;> rfl }

instance (n d K : Nat) (c : Fin K → Nat) : Fintype (Vert n d K c) :=
  Fintype.ofEquiv _ (equivVert n d K c).symm

lemma sum_vert {n d K : Nat} {c : Fin K → Nat} (f : Vert n d K c → Nat)
    (C : Finset (Vert n d K c)) :
    C.sum f =
      Finset.univ.sum (fun e : Fin n × Fin n => if Vert.port e ∈ C then f (.port e) else 0) +
      Finset.univ.sum (fun r : Fin d =>
        (if Vert.del r ∈ C then f (.del r) else 0) +
        (if Vert.barL r ∈ C then f (.barL r) else 0) +
        (if Vert.barR r ∈ C then f (.barR r) else 0)) +
      Finset.univ.sum (fun j : Fin K =>
        (if Vert.indA j ∈ C then f (.indA j) else 0) +
        (if Vert.indB j ∈ C then f (.indB j) else 0) +
        Finset.univ.sum (fun t : Fin (c j) =>
          (if Vert.swY j t ∈ C then f (.swY j t) else 0) +
          (if Vert.swZ j t ∈ C then f (.swZ j t) else 0))) := by
  have h1 : C.sum f = Finset.univ.sum (fun v : Vert n d K c => if v ∈ C then f v else 0) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1, Fintype.sum_equiv (equivVert n d K c) _
    (fun y => if (equivVert n d K c).symm y ∈ C then f ((equivVert n d K c).symm y) else 0)
    (fun v => by rw [(equivVert n d K c).symm_apply_apply])]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, equivVert, Equiv.symm_mk, Equiv.coe_fn_mk,
    Finset.sum_add_distrib, add_assoc]
  rfl

lemma realize_cubePart {n d : Nat} {P : Finset (Fin n × Fin n)}
    (CP : CubePart n P) (hK : CP.size ≤ 2 ^ d) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : (Fin n × Fin n) ↪ Fin N) (D S : Finset (Fin N)),
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let opt := fun (C : Finset (Fin N)) =>
        cov C ∧ ∀ B : Finset (Fin N), cov B → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
        ∀ i j, p (i, j) ∈ C ↔ σ i = j
      D.card = d ∧ (∀ x, 0 < w x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e, p e ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      ∀ σ, let W := Finset.univ.filter (fun C => opt C ∧ reads C σ)
           0 < W.card ∧ W.card ≤ 16 * (n + 1) ^ 2 ∧
           ∀ C ∈ W, ∀ B ∈ W, C ∩ D = B ∩ D → C = B := by
  set K := CP.size
  let c : Fin K → Nat := fun j => (CP.cubes j).numSw
  have hK_pos : 0 < K := by
    rcases CP.cover (Equiv.refl (Fin n)) with ⟨j₀, _, _⟩
    have := j₀.isLt
    omega
  let eBool : (Fin d → Bool) ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_bool, Fintype.card_fin])
  let code : Fin K → (Fin d → Bool) := fun j => eBool.symm ⟨j.1, Nat.lt_of_lt_of_le j.isLt hK⟩
  have hcode_inj : Function.Injective code := by
    intro j₁ j₂ h
    have h1 := eBool.symm.injective h
    have hv := congrArg Fin.val h1
    exact Fin.ext hv
  let V := Vert n d K c
  set W_sw : Nat := n + 2
  set W_save : Nat := (n + 1) * W_sw + 2 * (n + 2)
  set W_rail : Nat := K * W_save + n + 10
  let wV : V → Nat := fun v => match v with
    | .port _ => 1
    | .del _ => 2 * W_rail
    | .barL _ => W_rail
    | .barR _ => W_rail
    | .indA j => (n + 1 - c j) * W_sw + (n + 2)
    | .indB _ => n + 2
    | .swY _ _ => W_sw
    | .swZ _ _ => W_sw
  have hwV_pos : ∀ v : V, 0 < wV v := by
    intro v
    cases v <;> dsimp only [wV, W_sw, W_save, W_rail] <;> omega
  let inS : V → Prop := fun v => match v with
    | .port e => e ∈ P
    | .del _ => False
    | .barL _ => True
    | .barR _ => False
    | .indA _ => True
    | .indB _ => False
    | .swY _ _ => True
    | .swZ _ _ => False
  let isD : V → Prop := fun v => match v with
    | .del _ => True
    | _ => False
  let rawE : V → V → Prop := fun u v =>
    (∃ r : Fin d, u = .del r ∧ (v = .barL r ∨ v = .barR r)) ∨
    (∃ (j : Fin K) (r : Fin d),
      (code j r = true ∧ u = .del r ∧ (v = .indA j ∨ v = .indB j)) ∨
      (code j r = false ∧ ((u = .indA j ∧ v = .barR r) ∨ (u = .barL r ∧ v = .indB j)))) ∨
    (∃ (j : Fin K) (t : Fin (c j)) (r : Fin d),
      (code j r = true ∧ u = .del r ∧ (v = .swY j t ∨ v = .swZ j t)) ∨
      (code j r = false ∧ ((u = .swY j t ∧ v = .barR r) ∨ (u = .barL r ∧ v = .swZ j t)))) ∨
    (∃ (j : Fin K) (e : Fin n × Fin n), e ∈ (CP.cubes j).fix ∧
      ((e ∈ P ∧ u = .port e ∧ v = .indB j) ∨ (e ∉ P ∧ u = .indA j ∧ v = .port e))) ∨
    (∃ (j : Fin K) (t : Fin (c j)),
      (u = .swY j t ∧ v = .swZ j t) ∨
      (∃ e ∈ (CP.cubes j).pos t, u = .port e ∧ v = .swZ j t) ∨
      (∃ e ∈ (CP.cubes j).neg t, u = .swY j t ∧ v = .port e))
  have hraw_ne : ∀ u v, rawE u v → u ≠ v := by
    intro u v h
    rcases h with ⟨r, rfl, rfl | rfl⟩ |
      ⟨j, r, ⟨_, rfl, rfl | rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j, t, r, ⟨_, rfl, rfl | rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j, e, _, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ |
      ⟨j, t, ⟨rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩ | ⟨e, _, rfl, rfl⟩⟩ <;>
      exact fun hc => by cases hc
  have hraw_bip : ∀ u v, rawE u v → ¬ isD u → ¬ isD v → (inS u ↔ ¬ inS v) := by
    intro u v h hu hv
    rcases h with ⟨r, rfl, _⟩ |
      ⟨j, r, ⟨_, rfl, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j, t, r, ⟨_, rfl, _⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j, e, _, ⟨hP, rfl, rfl⟩ | ⟨hP, rfl, rfl⟩⟩ |
      ⟨j, t, ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩
    · exact absurd trivial hu
    · exact absurd trivial hu
    · simp [inS]
    · simp [inS]
    · exact absurd trivial hu
    · simp [inS]
    · simp [inS]
    · simp [inS, hP]
    · simp [inS, hP]
    · simp [inS]
    · have hP := (CP.cubes j).pos_sub t he; simp [inS, hP]
    · have hP : e ∉ P := Finset.disjoint_left.mp ((CP.cubes j).neg_disj t) he; simp [inS, hP]
  let fullCost : Fin K → Nat := fun j => wV (.indA j) + wV (.indB j) + 2 * c j * W_sw
  have hfull_sub : ∀ j : Fin K, fullCost j = c j * W_sw + W_save := by
    intro j
    have hcle : c j ≤ n := (CP.cubes j).numSw_le
    dsimp only [fullCost, wV, W_save]
    have h1 : (n + 1 - c j) * W_sw + c j * W_sw = (n + 1) * W_sw := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    linarith
  set sumFull : Nat := Finset.univ.sum fullCost
  have hsumFull_ge : W_save ≤ sumFull := by
    let j₀ : Fin K := ⟨0, hK_pos⟩
    have h1 : fullCost j₀ ≤ sumFull :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
    have h2 := hfull_sub j₀
    omega
  set Mstar : Nat := 2 * d * W_rail + sumFull - W_save + n
  let covV : Finset V → Prop := fun C => ∀ u v, rawE u v → u ∈ C ∨ v ∈ C
  let mkCov : ∀ (j : Fin K) (b : Fin (c j) → Bool), Finset V := fun j b =>
    Finset.univ.filter (fun v : V => match v with
      | .port e => e ∈ graphPerm ((CP.cubes j).eval b)
      | .del r => code j r = true
      | .barL r => code j r = false
      | .barR r => code j r = false
      | .indA j' => j' ≠ j
      | .indB j' => j' ≠ j
      | .swY j' t => j' ≠ j ∨ (∃ h : j' = j, b (h ▸ t) = true)
      | .swZ j' t => j' ≠ j ∨ (∃ h : j' = j, b (h ▸ t) = false))
  have hmkCov_cov : ∀ (j : Fin K) (b : Fin (c j) → Bool), covV (mkCov j b) := by
    intro j b u v huv
    simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases huv with ⟨r, rfl, rfl | rfl⟩ |
      ⟨j', r, ⟨hc, rfl, rfl | rfl⟩ | ⟨hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j', t, r, ⟨hc, rfl, rfl | rfl⟩ | ⟨hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ |
      ⟨j', e, he, ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩⟩ |
      ⟨j', t, ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩
    · cases code j r <;> simp
    · cases code j r <;> simp
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; right; exact hc
      · left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; right; exact hc
      · left; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left; exact hc
      · right; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; left
        rw [(CP.cubes j').eval_graph b]
        exact Finset.mem_union_left _ he
      · right; exact hjj
    · by_cases hjj : j' = j
      · subst hjj; right
        rw [(CP.cubes j').eval_graph b]
        exact Finset.mem_union_left _ he
      · left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj
        cases hbt : b t
        · right; right; exact ⟨rfl, hbt⟩
        · left; right; exact ⟨rfl, hbt⟩
      · left; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj
        cases hbt : b t
        · right; right; exact ⟨rfl, hbt⟩
        · left
          rw [(CP.cubes j').eval_graph b]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩)
          simp [hbt, he]
      · right; left; exact hjj
    · by_cases hjj : j' = j
      · subst hjj
        cases hbt : b t
        · right
          rw [(CP.cubes j').eval_graph b]
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, ?_⟩)
          simp [hbt, he]
        · left; right; exact ⟨rfl, hbt⟩
      · left; left; exact hjj
  have hmkCov_wt : ∀ (j : Fin K) (b : Fin (c j) → Bool), (mkCov j b).sum wV = Mstar := by
    intro j b
    rw [sum_vert]
    have hports : Finset.univ.sum (fun e : Fin n × Fin n =>
        if Vert.port e ∈ mkCov j b then wV (.port e) else 0) = n := by
      have : Finset.univ.sum (fun e : Fin n × Fin n =>
          if Vert.port e ∈ mkCov j b then wV (.port e) else 0) =
          (graphPerm ((CP.cubes j).eval b)).card := by
        simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, wV, Finset.sum_boole,
          Nat.cast_id]
        congr 1; ext e; simp
      rw [this, card_graphPerm]
    have hrails : Finset.univ.sum (fun r : Fin d =>
        (if Vert.del r ∈ mkCov j b then wV (.del r) else 0) +
        (if Vert.barL r ∈ mkCov j b then wV (.barL r) else 0) +
        (if Vert.barR r ∈ mkCov j b then wV (.barR r) else 0)) = 2 * d * W_rail := by
      have hterm : ∀ r : Fin d,
          (if Vert.del r ∈ mkCov j b then wV (.del r) else 0) +
          (if Vert.barL r ∈ mkCov j b then wV (.barL r) else 0) +
          (if Vert.barR r ∈ mkCov j b then wV (.barR r) else 0) = 2 * W_rail := by
        intro r
        simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, wV]
        cases code j r <;> simp
        ring
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hblocks : Finset.univ.sum (fun j' : Fin K =>
        (if Vert.indA j' ∈ mkCov j b then wV (.indA j') else 0) +
        (if Vert.indB j' ∈ mkCov j b then wV (.indB j') else 0) +
        Finset.univ.sum (fun t : Fin (c j') =>
          (if Vert.swY j' t ∈ mkCov j b then wV (.swY j' t) else 0) +
          (if Vert.swZ j' t ∈ mkCov j b then wV (.swZ j' t) else 0))) = sumFull - W_save := by
      have hterm : ∀ j' : Fin K,
          (if Vert.indA j' ∈ mkCov j b then wV (.indA j') else 0) +
          (if Vert.indB j' ∈ mkCov j b then wV (.indB j') else 0) +
          Finset.univ.sum (fun t : Fin (c j') =>
            (if Vert.swY j' t ∈ mkCov j b then wV (.swY j' t) else 0) +
            (if Vert.swZ j' t ∈ mkCov j b then wV (.swZ j' t) else 0)) =
          if j' = j then c j * W_sw else fullCost j' := by
        intro j'
        by_cases hjj : j' = j
        · subst hjj
          simp only [ite_true, mkCov, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
            not_true_eq_false, false_or, exists_const, ite_false, zero_add, wV]
          have hsw : ∀ t : Fin (c j'),
              (if b t = true then W_sw else 0) + (if b t = false then W_sw else 0) = W_sw := by
            intro t; cases b t <;> simp
          simp only [hsw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · simp only [hjj, ite_false, mkCov, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, not_false_eq_true, true_or, ite_true, wV, fullCost]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      simp only [hterm]
      have h1 : Finset.univ.sum (fun j' : Fin K => if j' = j then c j * W_sw else fullCost j') +
          W_save = sumFull := by
        have h2 : Finset.univ.sum (fun j' : Fin K => if j' = j then c j * W_sw else fullCost j') +
            Finset.univ.sum (fun j' : Fin K => if j' = j then W_save else 0) = sumFull := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j' _
          by_cases hjj : j' = j
          · subst hjj; simp [hfull_sub j']
          · simp [hjj]
        simpa [Finset.sum_ite_eq'] using h2
      omega
    rw [hports, hrails, hblocks]
    dsimp only [Mstar]
    omega
  have hchar : ∀ C : Finset V, covV C →
      Mstar ≤ C.sum wV ∧
      (C.sum wV = Mstar → ∃ (j : Fin K) (b : Fin (c j) → Bool), C = mkCov j b) := by
    intro C hC
    have hrail_ge : ∀ r : Fin d,
        2 * W_rail ≤
          (if Vert.del r ∈ C then wV (.del r) else 0) +
          (if Vert.barL r ∈ C then wV (.barL r) else 0) +
          (if Vert.barR r ∈ C then wV (.barR r) else 0) := by
      intro r
      have hL := hC (.del r) (.barL r) (Or.inl ⟨r, rfl, Or.inl rfl⟩)
      have hR := hC (.del r) (.barR r) (Or.inl ⟨r, rfl, Or.inr rfl⟩)
      dsimp only [wV]
      by_cases hd : Vert.del r ∈ C
      · simp only [hd, ite_true]; omega
      · have hbL : Vert.barL r ∈ C := hL.resolve_left hd
        have hbR : Vert.barR r ∈ C := hR.resolve_left hd
        simp only [hd, hbL, hbR, ite_false, ite_true]; omega
    have hsw_ge : ∀ (j : Fin K) (t : Fin (c j)),
        W_sw ≤ (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
               (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0) := by
      intro j t
      have h := hC (.swY j t) (.swZ j t) (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, t, Or.inl ⟨rfl, rfl⟩⟩))))
      dsimp only [wV]
      by_cases hy : Vert.swY j t ∈ C
      · simp only [hy, ite_true]; omega
      · have hz : Vert.swZ j t ∈ C := h.resolve_left hy
        simp only [hy, hz, ite_false, ite_true]; omega
    have hblock_ge : ∀ j : Fin K,
        c j * W_sw ≤
          (if Vert.indA j ∈ C then wV (.indA j) else 0) +
          (if Vert.indB j ∈ C then wV (.indB j) else 0) +
          Finset.univ.sum (fun t : Fin (c j) =>
            (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
            (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) := by
      intro j
      have h1 : c j * W_sw ≤ Finset.univ.sum (fun t : Fin (c j) =>
          (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
          (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) := by
        calc c j * W_sw = Finset.univ.sum (fun _ : Fin (c j) => W_sw) := by simp
          _ ≤ _ := Finset.sum_le_sum (fun t _ => hsw_ge j t)
      omega
    have hsum_rails_ge : 2 * d * W_rail ≤
        Finset.univ.sum (fun r : Fin d =>
          (if Vert.del r ∈ C then wV (.del r) else 0) +
          (if Vert.barL r ∈ C then wV (.barL r) else 0) +
          (if Vert.barR r ∈ C then wV (.barR r) else 0)) := by
      calc 2 * d * W_rail = Finset.univ.sum (fun _ : Fin d => 2 * W_rail) := by
            simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun r _ => hrail_ge r)
    by_cases hbad_rail : ∃ r₀ : Fin d,
        Vert.del r₀ ∈ C ∧ (Vert.barL r₀ ∈ C ∨ Vert.barR r₀ ∈ C)
    · rcases hbad_rail with ⟨r₀, hd0, hbr0⟩
      have hstrict_r : 3 * W_rail ≤
          (if Vert.del r₀ ∈ C then wV (.del r₀) else 0) +
          (if Vert.barL r₀ ∈ C then wV (.barL r₀) else 0) +
          (if Vert.barR r₀ ∈ C then wV (.barR r₀) else 0) := by
        dsimp only [wV]
        rcases hbr0 with hL | hR
        · simp only [hd0, hL, ite_true]; omega
        · simp only [hd0, hR, ite_true]; omega
      have hrails_extra : 2 * d * W_rail + W_rail ≤
          Finset.univ.sum (fun r : Fin d =>
            (if Vert.del r ∈ C then wV (.del r) else 0) +
            (if Vert.barL r ∈ C then wV (.barL r) else 0) +
            (if Vert.barR r ∈ C then wV (.barR r) else 0)) := by
        have h1 : Finset.univ.sum (fun r : Fin d => if r = r₀ then 3 * W_rail else 2 * W_rail) ≤
            Finset.univ.sum (fun r : Fin d =>
              (if Vert.del r ∈ C then wV (.del r) else 0) +
              (if Vert.barL r ∈ C then wV (.barL r) else 0) +
              (if Vert.barR r ∈ C then wV (.barR r) else 0)) := by
          apply Finset.sum_le_sum; intro r _
          by_cases hr : r = r₀
          · subst hr; simpa using hstrict_r
          · simp only [hr, ite_false]; exact hrail_ge r
        have h2 : Finset.univ.sum (fun r : Fin d => if r = r₀ then 3 * W_rail else 2 * W_rail) =
            2 * d * W_rail + W_rail := by
          have : ∀ r : Fin d, (if r = r₀ then 3 * W_rail else 2 * W_rail) =
              2 * W_rail + (if r = r₀ then W_rail else 0) := by
            intro r; split_ifs <;> omega
          simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          ring
        rw [h2] at h1; exact h1
      have hblocks_sum_ge : Finset.univ.sum (fun j : Fin K => c j * W_sw) ≤
          Finset.univ.sum (fun j : Fin K =>
            (if Vert.indA j ∈ C then wV (.indA j) else 0) +
            (if Vert.indB j ∈ C then wV (.indB j) else 0) +
            Finset.univ.sum (fun t : Fin (c j) =>
              (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
              (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0))) :=
        Finset.sum_le_sum (fun j _ => hblock_ge j)
      have hfull_eq_sum : sumFull = Finset.univ.sum (fun j : Fin K => c j * W_sw) + K * W_save := by
        dsimp only [sumFull]
        simp only [hfull_sub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      have hgt : Mstar < C.sum wV := by
        rw [sum_vert]
        dsimp only [Mstar, W_rail] at hrails_extra ⊢
        omega
      exact ⟨le_of_lt hgt, fun heq => absurd heq (ne_of_gt hgt)⟩
    · push Not at hbad_rail
      let u : Fin d → Bool := fun r => decide (Vert.del r ∈ C)
      have hrail_exact : ∀ r : Fin d,
          (Vert.del r ∈ C ↔ u r = true) ∧
          (Vert.barL r ∈ C ↔ u r = false) ∧
          (Vert.barR r ∈ C ↔ u r = false) := by
        intro r
        have hL := hC (.del r) (.barL r) (Or.inl ⟨r, rfl, Or.inl rfl⟩)
        have hR := hC (.del r) (.barR r) (Or.inl ⟨r, rfl, Or.inr rfl⟩)
        by_cases hd : Vert.del r ∈ C
        · have hnot := hbad_rail r hd
          simp [u, hd, hnot.1, hnot.2]
        · have hbL := hL.resolve_left hd
          have hbR := hR.resolve_left hd
          simp [u, hd, hbL, hbR]
      have hrail_sum_eq : Finset.univ.sum (fun r : Fin d =>
          (if Vert.del r ∈ C then wV (.del r) else 0) +
          (if Vert.barL r ∈ C then wV (.barL r) else 0) +
          (if Vert.barR r ∈ C then wV (.barR r) else 0)) = 2 * d * W_rail := by
        have hterm : ∀ r : Fin d,
            (if Vert.del r ∈ C then wV (.del r) else 0) +
            (if Vert.barL r ∈ C then wV (.barL r) else 0) +
            (if Vert.barR r ∈ C then wV (.barR r) else 0) = 2 * W_rail := by
          intro r
          have hr := hrail_exact r
          dsimp only [wV]
          cases hu : u r <;> simp [hr.1, hr.2.1, hr.2.2, hu]
          ring
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have hne_full : ∀ j : Fin K, code j ≠ u →
          Vert.indA j ∈ C ∧ Vert.indB j ∈ C ∧
          (∀ t : Fin (c j), Vert.swY j t ∈ C ∧ Vert.swZ j t ∈ C) := by
        intro j hne
        have hex : ∃ r : Fin d, code j r ≠ u r := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        rcases hex with ⟨r, hr⟩
        have hre := hrail_exact r
        cases hcj : code j r
        · have hur : u r = true := by cases h : u r <;> simp_all
          have hnL : Vert.barL r ∉ C := by rw [hre.2.1, hur]; decide
          have hnR : Vert.barR r ∉ C := by rw [hre.2.2, hur]; decide
          refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩
          · exact (hC (.indA j) (.barR r)
              (Or.inr (Or.inl ⟨j, r, Or.inr ⟨hcj, Or.inl ⟨rfl, rfl⟩⟩⟩))).resolve_right hnR
          · exact (hC (.barL r) (.indB j)
              (Or.inr (Or.inl ⟨j, r, Or.inr ⟨hcj, Or.inr ⟨rfl, rfl⟩⟩⟩))).resolve_left hnL
          · exact (hC (.swY j t) (.barR r)
              (Or.inr (Or.inr (Or.inl ⟨j, t, r, Or.inr ⟨hcj, Or.inl ⟨rfl, rfl⟩⟩⟩)))).resolve_right hnR
          · exact (hC (.barL r) (.swZ j t)
              (Or.inr (Or.inr (Or.inl ⟨j, t, r, Or.inr ⟨hcj, Or.inr ⟨rfl, rfl⟩⟩⟩)))).resolve_left hnL
        · have hur : u r = false := by cases h : u r <;> simp_all
          have hnD : Vert.del r ∉ C := by rw [hre.1, hur]; decide
          refine ⟨?_, ?_, fun t => ⟨?_, ?_⟩⟩
          · exact (hC (.del r) (.indA j)
              (Or.inr (Or.inl ⟨j, r, Or.inl ⟨hcj, rfl, Or.inl rfl⟩⟩))).resolve_left hnD
          · exact (hC (.del r) (.indB j)
              (Or.inr (Or.inl ⟨j, r, Or.inl ⟨hcj, rfl, Or.inr rfl⟩⟩))).resolve_left hnD
          · exact (hC (.del r) (.swY j t)
              (Or.inr (Or.inr (Or.inl ⟨j, t, r, Or.inl ⟨hcj, rfl, Or.inl rfl⟩⟩)))).resolve_left hnD
          · exact (hC (.del r) (.swZ j t)
              (Or.inr (Or.inr (Or.inl ⟨j, t, r, Or.inl ⟨hcj, rfl, Or.inr rfl⟩⟩)))).resolve_left hnD
      have hne_block : ∀ j : Fin K, code j ≠ u →
          (if Vert.indA j ∈ C then wV (.indA j) else 0) +
          (if Vert.indB j ∈ C then wV (.indB j) else 0) +
          Finset.univ.sum (fun t : Fin (c j) =>
            (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
            (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) = fullCost j := by
        intro j hne
        rcases hne_full j hne with ⟨hA, hB, hsw⟩
        simp only [hA, hB, ite_true, fullCost, wV]
        have hst : ∀ t : Fin (c j),
            (if Vert.swY j t ∈ C then W_sw else 0) + (if Vert.swZ j t ∈ C then W_sw else 0) = 2 * W_sw := by
          intro t; simp [(hsw t).1, (hsw t).2]; ring
        simp only [hst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      by_cases hhit : ∃ j : Fin K, code j = u
      · rcases hhit with ⟨j, hj⟩
        have hblocks_split : Finset.univ.sum (fun j' : Fin K =>
            (if Vert.indA j' ∈ C then wV (.indA j') else 0) +
            (if Vert.indB j' ∈ C then wV (.indB j') else 0) +
            Finset.univ.sum (fun t : Fin (c j') =>
              (if Vert.swY j' t ∈ C then wV (.swY j' t) else 0) +
              (if Vert.swZ j' t ∈ C then wV (.swZ j' t) else 0))) + fullCost j =
            sumFull +
              ((if Vert.indA j ∈ C then wV (.indA j) else 0) +
               (if Vert.indB j ∈ C then wV (.indB j) else 0) +
               Finset.univ.sum (fun t : Fin (c j) =>
                 (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
                 (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0))) := by
          have h1 : ∀ j' : Fin K, j' ≠ j →
              (if Vert.indA j' ∈ C then wV (.indA j') else 0) +
              (if Vert.indB j' ∈ C then wV (.indB j') else 0) +
              Finset.univ.sum (fun t : Fin (c j') =>
                (if Vert.swY j' t ∈ C then wV (.swY j' t) else 0) +
                (if Vert.swZ j' t ∈ C then wV (.swZ j' t) else 0)) = fullCost j' :=
            fun j' hne => hne_block j' (fun heq => hne (hcode_inj (heq.trans hj.symm)))
          have h2 := Finset.add_sum_erase Finset.univ (fun j' : Fin K =>
            (if Vert.indA j' ∈ C then wV (.indA j') else 0) +
            (if Vert.indB j' ∈ C then wV (.indB j') else 0) +
            Finset.univ.sum (fun t : Fin (c j') =>
              (if Vert.swY j' t ∈ C then wV (.swY j' t) else 0) +
              (if Vert.swZ j' t ∈ C then wV (.swZ j' t) else 0))) (Finset.mem_univ j)
          have h3 := Finset.add_sum_erase Finset.univ fullCost (Finset.mem_univ j)
          have h4 : (Finset.univ.erase j).sum (fun j' : Fin K =>
              (if Vert.indA j' ∈ C then wV (.indA j') else 0) +
              (if Vert.indB j' ∈ C then wV (.indB j') else 0) +
              Finset.univ.sum (fun t : Fin (c j') =>
                (if Vert.swY j' t ∈ C then wV (.swY j' t) else 0) +
                (if Vert.swZ j' t ∈ C then wV (.swZ j' t) else 0))) =
              (Finset.univ.erase j).sum fullCost :=
            Finset.sum_congr rfl (fun j' hj' => h1 j' (Finset.ne_of_mem_erase hj'))
          dsimp only [sumFull]
          rw [← h2, ← h3, h4]
          ring
        by_cases hclean : Vert.indA j ∉ C ∧ Vert.indB j ∉ C ∧
            ∀ t : Fin (c j), ¬(Vert.swY j t ∈ C ∧ Vert.swZ j t ∈ C)
        · rcases hclean with ⟨hnA, hnB, hns⟩
          let b : Fin (c j) → Bool := fun t => decide (Vert.swY j t ∈ C)
          have hsw_exact : ∀ t : Fin (c j),
              (Vert.swY j t ∈ C ↔ b t = true) ∧ (Vert.swZ j t ∈ C ↔ b t = false) := by
            intro t
            have hcov_t := hC (.swY j t) (.swZ j t)
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, t, Or.inl ⟨rfl, rfl⟩⟩))))
            by_cases hy : Vert.swY j t ∈ C
            · have hnz : Vert.swZ j t ∉ C := fun hz => hns t ⟨hy, hz⟩
              simp [b, hy, hnz]
            · have hz : Vert.swZ j t ∈ C := hcov_t.resolve_left hy
              simp [b, hy, hz]
          have hblock_j_eq : (if Vert.indA j ∈ C then wV (.indA j) else 0) +
              (if Vert.indB j ∈ C then wV (.indB j) else 0) +
              Finset.univ.sum (fun t : Fin (c j) =>
                (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
                (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) = c j * W_sw := by
            simp only [hnA, hnB, ite_false, zero_add, wV]
            have hst : ∀ t : Fin (c j),
                (if Vert.swY j t ∈ C then W_sw else 0) + (if Vert.swZ j t ∈ C then W_sw else 0) = W_sw := by
              intro t; cases hbt : b t <;> simp [(hsw_exact t).1, (hsw_exact t).2, hbt]
            simp only [hst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          let portSet := Finset.univ.filter (fun e : Fin n × Fin n => Vert.port e ∈ C)
          have hsub_ports : graphPerm ((CP.cubes j).eval b) ⊆ portSet := by
            intro e he
            rw [(CP.cubes j).eval_graph b] at he
            simp only [portSet, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_union.mp he with hfix | hsw
            · by_cases hP : e ∈ P
              · exact (hC (.port e) (.indB j)
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, e, hfix, Or.inl ⟨hP, rfl, rfl⟩⟩))))).resolve_right hnB
              · exact (hC (.indA j) (.port e)
                  (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, e, hfix, Or.inr ⟨hP, rfl, rfl⟩⟩))))).resolve_left hnA
            · rcases Finset.mem_biUnion.mp hsw with ⟨t, _, ht⟩
              cases hbt : b t
              · simp only [hbt, Bool.false_eq_true, ite_false] at ht
                have hny : Vert.swY j t ∉ C := by rw [(hsw_exact t).1, hbt]; decide
                exact (hC (.swY j t) (.port e)
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, t, Or.inr (Or.inr ⟨e, ht, rfl, rfl⟩)⟩))))).resolve_left hny
              · simp only [hbt, ite_true] at ht
                have hnz : Vert.swZ j t ∉ C := by rw [(hsw_exact t).2, hbt]; decide
                exact (hC (.port e) (.swZ j t)
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, t, Or.inr (Or.inl ⟨e, ht, rfl, rfl⟩)⟩))))).resolve_right hnz
          have hport_sum_eq : Finset.univ.sum (fun e : Fin n × Fin n =>
              if Vert.port e ∈ C then wV (.port e) else 0) = portSet.card := by
            simp only [portSet, wV, Finset.card_filter]
          have hport_card_ge : n ≤ portSet.card :=
            calc n = (graphPerm ((CP.cubes j).eval b)).card := (card_graphPerm _).symm
              _ ≤ portSet.card := Finset.card_le_card hsub_ports
          have hwt_eq : C.sum wV = 2 * d * W_rail + (sumFull - W_save) + portSet.card := by
            rw [sum_vert, hrail_sum_eq, hport_sum_eq]
            have h2 := hfull_sub j
            omega
          refine ⟨by rw [hwt_eq]; dsimp only [Mstar]; omega, ?_⟩
          intro hopt
          have hcard_eq : portSet.card = n := by
            rw [hwt_eq] at hopt; dsimp only [Mstar] at hopt; omega
          have hport_eq : portSet = graphPerm ((CP.cubes j).eval b) :=
            (Finset.eq_of_subset_of_card_le hsub_ports (by rw [card_graphPerm, hcard_eq])).symm
          refine ⟨j, b, ?_⟩
          ext v
          cases v with
          | port e =>
            have : e ∈ portSet ↔ e ∈ graphPerm ((CP.cubes j).eval b) := by rw [hport_eq]
            simpa only [portSet, mkCov, Finset.mem_filter, Finset.mem_univ, true_and] using this
          | del r =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, (hrail_exact r).1, hj]
          | barL r =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, (hrail_exact r).2.1, hj]
          | barR r =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, (hrail_exact r).2.2, hj]
          | indA j' =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjj : j' = j
            · subst hjj; simp [hnA]
            · simp [hjj, (hne_full j' (fun h => hjj (hcode_inj (h.trans hj.symm)))).1]
          | indB j' =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjj : j' = j
            · subst hjj; simp [hnB]
            · simp [hjj, (hne_full j' (fun h => hjj (hcode_inj (h.trans hj.symm)))).2.1]
          | swY j' t =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjj : j' = j
            · subst hjj; simp [(hsw_exact t).1]
            · simp [hjj, ((hne_full j' (fun h => hjj (hcode_inj (h.trans hj.symm)))).2.2 t).1]
          | swZ j' t =>
            simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hjj : j' = j
            · subst hjj; simp [(hsw_exact t).2]
            · simp [hjj, ((hne_full j' (fun h => hjj (hcode_inj (h.trans hj.symm)))).2.2 t).2]
        · have hextra : c j * W_sw + (n + 2) ≤
              (if Vert.indA j ∈ C then wV (.indA j) else 0) +
              (if Vert.indB j ∈ C then wV (.indB j) else 0) +
              Finset.univ.sum (fun t : Fin (c j) =>
                (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
                (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) := by
            have hsw_sum : c j * W_sw ≤ Finset.univ.sum (fun t : Fin (c j) =>
                (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
                (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) := by
              calc c j * W_sw = Finset.univ.sum (fun _ : Fin (c j) => W_sw) := by simp
                _ ≤ _ := Finset.sum_le_sum (fun t _ => hsw_ge j t)
            by_cases hA : Vert.indA j ∈ C
            · have : n + 2 ≤ wV (.indA j) := by dsimp only [wV]; omega
              simp only [hA, ite_true]; omega
            · by_cases hB : Vert.indB j ∈ C
              · have : n + 2 ≤ wV (.indB j) := by dsimp only [wV]; omega
                simp only [hB, ite_true]; omega
              · have hex_sw : ∃ t₀ : Fin (c j), Vert.swY j t₀ ∈ C ∧ Vert.swZ j t₀ ∈ C := by
                  by_contra hno; push Not at hno
                  exact hclean ⟨hA, hB, fun t ⟨hy, hz⟩ => hno t hy hz⟩
                rcases hex_sw with ⟨t₀, hy0, hz0⟩
                have h1 : Finset.univ.sum (fun t : Fin (c j) =>
                    if t = t₀ then 2 * W_sw else W_sw) ≤
                    Finset.univ.sum (fun t : Fin (c j) =>
                      (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
                      (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0)) := by
                  apply Finset.sum_le_sum; intro t _
                  by_cases ht : t = t₀
                  · subst ht; simp [hy0, hz0, wV]; omega
                  · simp only [ht, ite_false]; exact hsw_ge j t
                have h2 : Finset.univ.sum (fun t : Fin (c j) =>
                    if t = t₀ then 2 * W_sw else W_sw) = c j * W_sw + W_sw := by
                  have : ∀ t : Fin (c j), (if t = t₀ then 2 * W_sw else W_sw) =
                      W_sw + (if t = t₀ then W_sw else 0) := by
                    intro t; split_ifs <;> omega
                  simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
                rw [h2] at h1
                have hW : W_sw = n + 2 := rfl
                omega
          have hgt : Mstar < C.sum wV := by
            rw [sum_vert, hrail_sum_eq]
            have h2 := hfull_sub j
            dsimp only [Mstar]
            omega
          exact ⟨le_of_lt hgt, fun heq => absurd heq (ne_of_gt hgt)⟩
      · push Not at hhit
        have hblocks_eq : Finset.univ.sum (fun j : Fin K =>
            (if Vert.indA j ∈ C then wV (.indA j) else 0) +
            (if Vert.indB j ∈ C then wV (.indB j) else 0) +
            Finset.univ.sum (fun t : Fin (c j) =>
              (if Vert.swY j t ∈ C then wV (.swY j t) else 0) +
              (if Vert.swZ j t ∈ C then wV (.swZ j t) else 0))) = sumFull :=
          Finset.sum_congr rfl (fun j _ => hne_block j (hhit j))
        have hgt : Mstar < C.sum wV := by
          rw [sum_vert, hrail_sum_eq, hblocks_eq]
          dsimp only [Mstar, W_save, W_sw]
          omega
        exact ⟨le_of_lt hgt, fun heq => absurd heq (ne_of_gt hgt)⟩
  let N := Fintype.card V
  let eV : V ≃ Fin N := Fintype.equivFin V
  let G : Finset (Fin N × Fin N) :=
    (Finset.univ.filter (fun uv : V × V => rawE uv.1 uv.2)).image
      (fun uv => (min (eV uv.1) (eV uv.2), max (eV uv.1) (eV uv.2)))
  let w : Fin N → Nat := fun x => wV (eV.symm x)
  let p : (Fin n × Fin n) ↪ Fin N :=
    ⟨fun e => eV (.port e), fun e₁ e₂ h => by
      have h1 := eV.injective h
      exact Vert.port.inj h1⟩
  let D : Finset (Fin N) := Finset.univ.image (fun r : Fin d => eV (.del r))
  let S : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => inS (eV.symm x))
  have hcov_iff : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covV (C.image eV.symm) := by
    intro C
    have hmem : ∀ v : V, v ∈ C.image eV.symm ↔ eV v ∈ C := by
      intro v
      simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, h⟩ => by rw [← h, eV.apply_symm_apply]; exact hx,
        fun h => ⟨eV v, h, eV.symm_apply_apply v⟩⟩
    constructor
    · intro h u v huv
      have he : (min (eV u) (eV v), max (eV u) (eV v)) ∈ G :=
        Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
      have h1 := h _ he
      rw [hmem u, hmem v]
      rcases le_total (eV u) (eV v) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at h1; exact h1
      · rw [min_eq_right hle, max_eq_left hle] at h1; exact h1.symm
    · intro h e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      have h1 := h u v (Finset.mem_filter.mp huv).2
      rw [hmem u, hmem v] at h1
      rcases le_total (eV u) (eV v) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact h1
      · rw [min_eq_right hle, max_eq_left hle]; exact h1.symm
  have hsum_eq : ∀ C : Finset (Fin N), C.sum w = (C.image eV.symm).sum wV := by
    intro C
    rw [Finset.sum_image (fun x _ y _ h => eV.symm.injective h)]
  have hopt_iff : ∀ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ↔
      ∃ (j : Fin K) (b : Fin (c j) → Bool), C = (mkCov j b).image eV := by
    intro C
    constructor
    · rintro ⟨hCcov, hCmin⟩
      have hCcovV : covV (C.image eV.symm) := (hcov_iff C).mp hCcov
      let j₀ : Fin K := ⟨0, hK_pos⟩
      let B₀ : Finset (Fin N) := (mkCov j₀ (fun _ => false)).image eV
      have hB₀_img : B₀.image eV.symm = mkCov j₀ (fun _ => false) := by
        ext v; simp [B₀]
      have hB₀_cov : ∀ e ∈ G, e.1 ∈ B₀ ∨ e.2 ∈ B₀ := by
        rw [hcov_iff, hB₀_img]; exact hmkCov_cov j₀ (fun _ => false)
      have hle1 : (C.image eV.symm).sum wV ≤ Mstar := by
        calc (C.image eV.symm).sum wV = C.sum w := (hsum_eq C).symm
          _ ≤ B₀.sum w := hCmin B₀ hB₀_cov
          _ = (mkCov j₀ (fun _ => false)).sum wV := by rw [hsum_eq B₀, hB₀_img]
          _ = Mstar := hmkCov_wt j₀ (fun _ => false)
      have hge1 := (hchar (C.image eV.symm) hCcovV).1
      rcases (hchar (C.image eV.symm) hCcovV).2 (le_antisymm hle1 hge1) with ⟨j, b, hEq⟩
      refine ⟨j, b, ?_⟩
      ext x
      have h1 := Finset.ext_iff.mp hEq (eV.symm x)
      simp only [Finset.mem_image] at h1 ⊢
      constructor
      · intro hx
        have : eV.symm x ∈ mkCov j b := h1.mp ⟨x, hx, rfl⟩
        exact ⟨eV.symm x, this, eV.apply_symm_apply x⟩
      · rintro ⟨v, hv, rfl⟩
        rw [eV.symm_apply_apply] at h1
        rcases h1.mpr hv with ⟨y, hy, hyEq⟩
        rw [← eV.symm.injective (hyEq.trans (eV.symm_apply_apply v).symm)]
        exact hy
    · rintro ⟨j, b, rfl⟩
      have himg : ((mkCov j b).image eV).image eV.symm = mkCov j b := by
        ext v; simp
      refine ⟨(hcov_iff _).mpr (by rw [himg]; exact hmkCov_cov j b), ?_⟩
      intro B hB
      rw [hsum_eq, himg, hmkCov_wt, hsum_eq]
      exact (hchar (B.image eV.symm) ((hcov_iff B).mp hB)).1
  refine ⟨N, G, w, p, D, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun r₁ r₂ h => Vert.del.inj (eV.injective h)),
      Finset.card_univ, Fintype.card_fin]
  · intro x; exact hwV_pos (eV.symm x)
  · intro e he
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hne : eV u ≠ eV v := fun h => hraw_ne u v (Finset.mem_filter.mp huv).2 (eV.injective h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
    · rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]; exact hlt
  · intro e hmem
    rcases Finset.mem_image.mp hmem with ⟨r, _, h⟩
    exact by have h1 := eV.injective h; cases h1
  · intro e he h1 h2
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    have hD_iff : ∀ x : V, eV x ∈ D ↔ isD x := by
      intro x
      simp only [D, Finset.mem_image, Finset.mem_univ, true_and]
      cases x <;> simp [isD]
    have hS_iff : ∀ x : V, eV x ∈ S ↔ inS x := by
      intro x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, eV.symm_apply_apply]
    rcases le_total (eV u) (eV v) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at h1 h2 ⊢
      rw [hD_iff] at h1 h2
      rw [hS_iff, hS_iff]
      exact hraw_bip u v (Finset.mem_filter.mp huv).2 h1 h2
    · rw [min_eq_right hle, max_eq_left hle] at h1 h2 ⊢
      rw [hD_iff] at h1 h2
      rw [hS_iff, hS_iff]
      have hb := hraw_bip u v (Finset.mem_filter.mp huv).2 h2 h1
      tauto
  · intro C hC
    rcases (hopt_iff C).mp hC with ⟨j, b, rfl⟩
    refine ⟨(CP.cubes j).eval b, fun i k => ?_⟩
    simp only [p, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, heq⟩
      have hv_eq : v = .port (i, k) := eV.injective heq
      subst hv_eq
      simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, mem_graphPerm] at hv
      exact hv
    · intro h
      refine ⟨.port (i, k), ?_, rfl⟩
      simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, mem_graphPerm]
      exact h
  · intro σ
    rcases CP.cover σ with ⟨j, ⟨b, hb⟩, huniq⟩
    let C₀ : Finset (Fin N) := (mkCov j b).image eV
    have hW_eq : Finset.univ.filter (fun C : Finset (Fin N) =>
        ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          ∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
        ∀ i k, p (i, k) ∈ C ↔ σ i = k) = {C₀} := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hopt, hreads⟩
        rcases (hopt_iff C).mp hopt with ⟨j', b', rfl⟩
        have heval : (CP.cubes j').eval b' = σ := by
          apply Equiv.ext; intro i
          have h1 := (hreads i ((CP.cubes j').eval b' i)).mp
          have hmem : p (i, (CP.cubes j').eval b' i) ∈ (mkCov j' b').image eV := by
            refine Finset.mem_image.mpr ⟨.port (i, (CP.cubes j').eval b' i), ?_, rfl⟩
            simp [mkCov, mem_graphPerm]
          exact (h1 hmem).symm
        have hj' : j' = j := huniq j' ⟨b', heval⟩
        subst hj'
        have hb' : b' = b := (CP.cubes j').eval_inj (heval.trans hb.symm)
        subst hb'
        rfl
      · rintro rfl
        refine ⟨(hopt_iff C₀).mpr ⟨j, b, rfl⟩, fun i k => ?_⟩
        simp only [C₀, p, Finset.mem_image]
        constructor
        · rintro ⟨v, hv, heq⟩
          have hv_eq : v = .port (i, k) := eV.injective heq
          subst hv_eq
          simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, mem_graphPerm, hb] at hv
          exact hv
        · intro h
          refine ⟨.port (i, k), ?_, rfl⟩
          simp only [mkCov, Finset.mem_filter, Finset.mem_univ, true_and, mem_graphPerm, hb]
          exact h
    dsimp only
    rw [hW_eq, Finset.card_singleton]
    refine ⟨by omega, ?_, ?_⟩
    · have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
      omega
    · intro C hC B hB
      rw [Finset.mem_singleton] at hC hB
      intro _
      rw [hC, hB]

theorem main_aux (n d : Nat)
    (h : 5 * (n + 1) ^ 2 * n.factorial * 727 ^ (n / 12) ≤ 2 ^ d * 4096 ^ (n / 12)) :
    let V := Fin n
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : V × V ↪ Fin N) (D S : Finset (Fin N)),
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let opt := fun (C : Finset (Fin N)) =>
        cov C ∧ ∀ B : Finset (Fin N), cov B → C.sum w ≤ B.sum w
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        ∀ i j, p (i, j) ∈ C ↔ σ i = j
      D.card = d ∧ (∀ x, 0 < w x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e, p e ∉ D) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      ∀ σ, let W := Finset.univ.filter (fun C => opt C ∧ reads C σ)
           0 < W.card ∧ W.card ≤ 16 * (n + 1) ^ 2 ∧
           ∀ C ∈ W, ∀ B ∈ W, C ∩ D = B ∩ D → C = B := by
  rcases exists_good_board n with ⟨c, CP, hCP⟩
  have hK : CP.size ≤ 2 ^ d := by
    have h1 : 1 ≤ 5 * (n + 1) ^ 2 :=
      calc 1 ≤ 5 * 1 ^ 2 := by norm_num
        _ ≤ 5 * (n + 1) ^ 2 := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : CP.size * 4096 ^ (n / 12) ≤ 2 ^ d * 4096 ^ (n / 12) := by
      calc CP.size * 4096 ^ (n / 12)
          ≤ n.factorial * 727 ^ (n / 12) := hCP
        _ = 1 * (n.factorial * 727 ^ (n / 12)) := by ring
        _ ≤ 5 * (n + 1) ^ 2 * (n.factorial * 727 ^ (n / 12)) :=
            Nat.mul_le_mul_right _ h1
        _ = 5 * (n + 1) ^ 2 * n.factorial * 727 ^ (n / 12) := by ring
        _ ≤ 2 ^ d * 4096 ^ (n / 12) := h
    have hpos : 0 < 4096 ^ (n / 12) := Nat.pow_pos (by omega)
    exact Nat.le_of_mul_le_mul_right h2 hpos
  exact realize_cubePart CP hK

end

end PEqualNP.Outside.L_pcx_516_aux

theorem PEqualNP.Outside.L_pcx_516 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d : Nat,
  5*(n+1)^2 * n.factorial * 727^(n/12) ≤ 2^d * 4096^(n/12) →
  let V := Fin n
  ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V × V ↪ Fin N) (D S : Finset (Fin N)),
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let opt := fun (C : Finset (Fin N)) =>
      cov C ∧ ∀ B : Finset (Fin N), cov B → C.sum w ≤ B.sum w
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, p (i,j) ∈ C ↔ σ i = j
    D.card = d ∧ (∀ x, 0 < w x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ e, p e ∉ D) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    (∀ C, opt C → ∃ σ, reads C σ) ∧
    ∀ σ, let W := Finset.univ.filter (fun C => opt C ∧ reads C σ)
         0 < W.card ∧ W.card ≤ 16*(n+1)^2 ∧
         ∀ C ∈ W, ∀ B ∈ W, C ∩ D = B ∩ D → C = B := by
  intro n d h
  rcases PEqualNP.Outside.L_pcx_516_aux.main_aux n d h with
    ⟨N, G, w, p, D, S, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨N, G, w, p, D, S, h1, h2, h3, h4, h5, h6, ?_⟩
  intro σ
  rcases h7 σ with ⟨ha, hb, hc⟩
  refine ⟨by convert ha using 1; congr 1; ext C; simp, by convert hb using 1; congr 1; ext C; simp, ?_⟩
  intro C hC B hB hinter
  apply hc C (by simpa using hC) B (by simpa using hB)
  convert hinter using 1 <;> (ext x; simp)
