import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2663

lemma det_block_antidiag {K : Type} [Field K] {k : Nat}
    (A B : Matrix (Fin k) (Fin k) K) :
    (Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) K) A B 0).det ≠ 0 ↔
      A.det ≠ 0 ∧ B.det ≠ 0 := by
  let J : Matrix (Sum (Fin k) (Fin k)) (Sum (Fin k) (Fin k)) K :=
    Matrix.fromBlocks 0 1 1 0
  have hJ2 : J * J = 1 := by
    dsimp [J]
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hJdet : J.det ≠ 0 := by
    intro h0
    have h1 : (J * J).det = 1 := by rw [hJ2, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hmul : Matrix.fromBlocks (0 : Matrix (Fin k) (Fin k) K) A B 0 =
      J * Matrix.fromBlocks B 0 0 A := by
    dsimp [J]
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hmul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hA
      exact h (by simp [hA])
    · intro hB
      exact h (by simp [hB])
  · rintro ⟨hA, hB⟩
    exact mul_ne_zero hJdet (mul_ne_zero hB hA)

lemma det_antidiag_uneq {K : Type} [Field K] {m n : Nat}
    (M : Matrix (Sum (Fin m) (Fin n)) (Sum (Fin m) (Fin n)) K)
    (hLL : ∀ i j, M (Sum.inl i) (Sum.inl j) = 0)
    (hRR : ∀ i j, M (Sum.inr i) (Sum.inr j) = 0)
    (hne : m ≠ n) : M.det = 0 := by
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  suffices h0 : ∃ x, M (σ x) x = 0 by
    rcases h0 with ⟨x, hx⟩
    have hp : ∏ i, M (σ i) i = 0 := Finset.prod_eq_zero (Finset.mem_univ x) hx
    simp [hp]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · by_contra hall
    have hmap : ∀ j : Fin n, ∃ i : Fin m, σ (Sum.inr j) = Sum.inl i := by
      intro j
      cases h : σ (Sum.inr j) with
      | inl i => exact ⟨i, rfl⟩
      | inr j' =>
        exfalso
        exact hall ⟨Sum.inr j, by rw [h]; exact hRR j' j⟩
    choose f hf using hmap
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      have h1 : σ (Sum.inr j₁) = σ (Sum.inr j₂) := by rw [hf, hf, heq]
      exact Sum.inr.inj (σ.injective h1)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  · by_contra hall
    have hmap : ∀ i : Fin m, ∃ j : Fin n, σ (Sum.inl i) = Sum.inr j := by
      intro i
      cases h : σ (Sum.inl i) with
      | inr j => exact ⟨j, rfl⟩
      | inl i' =>
        exfalso
        exact hall ⟨Sum.inl i, by rw [h]; exact hLL i' i⟩
    choose f hf using hmap
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : σ (Sum.inl i₁) = σ (Sum.inl i₂) := by rw [hf, hf, heq]
      exact Sum.inl.inj (σ.injective h1)
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega

lemma det_submatrix_equiv {K : Type} [Field K] {V α : Type} [DecidableEq V]
    [Fintype α] [DecidableEq α]
    (C : Matrix V V K) (T : Finset V) (e : α ≃ ↥T) :
    (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)).det =
      (C.submatrix (fun i : α => (e i).val) (fun j : α => (e j).val)).det := by
  have h : C.submatrix (fun i : α => (e i).val) (fun j : α => (e j).val) =
      Matrix.reindex e.symm e.symm
        (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [h, Matrix.det_reindex_self]

noncomputable def sumEquivSubtype {a b : Nat} (T : Finset (Sum (Fin a) (Fin b))) :
    Sum (Fin (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T)).card)
        (Fin (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T)).card) ≃ ↥T :=
  let TL := Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T)
  let TR := Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T)
  let eL : ↥TL ≃ Fin TL.card := TL.equivFin
  let eR : ↥TR ≃ Fin TR.card := TR.equivFin
  { toFun := fun x => match x with
      | Sum.inl k => ⟨Sum.inl (eL.symm k).val, (Finset.mem_filter.mp (eL.symm k).prop).2⟩
      | Sum.inr k => ⟨Sum.inr (eR.symm k).val, (Finset.mem_filter.mp (eR.symm k).prop).2⟩
    invFun := fun w => match w with
      | ⟨Sum.inl i, hi⟩ => Sum.inl (eL ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
      | ⟨Sum.inr j, hj⟩ => Sum.inr (eR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
    left_inv := fun x => by
      cases x with
      | inl k => simp [eL.apply_symm_apply]
      | inr k => simp [eR.apply_symm_apply]
    right_inv := fun w => by
      rcases w with ⟨v, hv⟩
      cases v with
      | inl i =>
        apply Subtype.ext
        dsimp
        exact congrArg Sum.inl (congrArg Subtype.val (eL.symm_apply_apply _))
      | inr j =>
        apply Subtype.ext
        dsimp
        exact congrArg Sum.inr (congrArg Subtype.val (eR.symm_apply_apply _)) }

lemma det_singleton {K : Type} [Field K] {V : Type} [DecidableEq V]
    (C : Matrix V V K) (x : V) :
    (C.submatrix (fun i : ↥({x} : Finset V) => i.val)
      (fun j : ↥({x} : Finset V) => j.val)).det = C x x := by
  let e : Fin 1 ≃ ↥({x} : Finset V) :=
    { toFun := fun _ => ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun _ => 0
      left_inv := fun k => by fin_cases k; rfl
      right_inv := fun w => by
        rcases w with ⟨v, hv⟩
        simp only [Finset.mem_singleton] at hv
        subst hv
        rfl }
  rw [det_submatrix_equiv C {x} e, Matrix.det_fin_one]
  rfl

lemma det_pair {K : Type} [Field K] {V : Type} [DecidableEq V]
    (C : Matrix V V K) (x y : V) (hxy : x ≠ y) :
    (C.submatrix (fun i : ↥({x, y} : Finset V) => i.val)
      (fun j : ↥({x, y} : Finset V) => j.val)).det =
      C x x * C y y - C x y * C y x := by
  let e : Fin 2 ≃ ↥({x, y} : Finset V) :=
    { toFun := fun k =>
        if k = 0 then ⟨x, by simp⟩ else ⟨y, by simp⟩
      invFun := fun w =>
        if w.val = x then 0 else 1
      left_inv := fun k => by
        fin_cases k <;> simp [hxy.symm]
      right_inv := fun w => by
        rcases w with ⟨v, hv⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [hxy.symm] }
  rw [det_submatrix_equiv C {x, y} e, Matrix.det_fin_two]
  simp [e]

lemma det_triple {K : Type} [Field K] {V : Type} [DecidableEq V]
    (C : Matrix V V K) (x y z : V) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxx : C x x = 0) (hyy : C y y = 0) (hzz : C z z = 0) :
    (C.submatrix (fun i : ↥({x, y, z} : Finset V) => i.val)
      (fun j : ↥({x, y, z} : Finset V) => j.val)).det =
      C x y * C y z * C z x + C x z * C y x * C z y := by
  let e : Fin 3 ≃ ↥({x, y, z} : Finset V) :=
    { toFun := fun k =>
        if k = 0 then ⟨x, by simp⟩
        else if k = 1 then ⟨y, by simp⟩
        else ⟨z, by simp⟩
      invFun := fun w =>
        if w.val = x then 0
        else if w.val = y then 1
        else 2
      left_inv := fun k => by
        fin_cases k <;> simp [hxy.symm, hxz.symm, hyz.symm]
      right_inv := fun w => by
        rcases w with ⟨v, hv⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> simp [hxy.symm, hxz.symm, hyz.symm] }
  rw [det_submatrix_equiv C {x, y, z} e, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, hxx, hyy, hzz]
  ring

lemma main_proof (K : Type) [Field K] (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (C : Matrix (Sum (Fin a) (Fin b)) (Sum (Fin a) (Fin b)) K) :
    (∀ T : Finset (Sum (Fin a) (Fin b)),
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 ↔
      (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T)).card =
        (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T)).card) ↔
    (∀ i j, C (Sum.inl i) (Sum.inl j) = 0) ∧ (∀ i j, C (Sum.inr i) (Sum.inr j) = 0) ∧
      (∀ (k : Nat) (u : Fin k → Fin a) (v : Fin k → Fin b),
        Function.Injective u → Function.Injective v →
        Matrix.det ((C.submatrix Sum.inl Sum.inr).submatrix u v) ≠ 0) ∧
      (∀ (k : Nat) (u : Fin k → Fin b) (v : Fin k → Fin a),
        Function.Injective u → Function.Injective v →
        Matrix.det ((C.submatrix Sum.inr Sum.inl).submatrix u v) ≠ 0) := by
  constructor
  · intro hT
    have hLL_diag : ∀ i : Fin a, C (Sum.inl i) (Sum.inl i) = 0 := by
      intro i
      have hcardL : (Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
        have : Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i} : Finset (Sum (Fin a) (Fin b)))) = {i} := by
          ext i'; simp
        rw [this, Finset.card_singleton]
      have hcardR : (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i} : Finset (Sum (Fin a) (Fin b))))).card = 0 := by
        have : Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i} : Finset (Sum (Fin a) (Fin b)))) = ∅ := by
          ext j; simp
        rw [this, Finset.card_empty]
      have hdet := hT {Sum.inl i}
      rw [det_singleton, hcardL, hcardR] at hdet
      by_contra hne
      exact Nat.one_ne_zero (hdet.mp hne)
    have hRR_diag : ∀ j : Fin b, C (Sum.inr j) (Sum.inr j) = 0 := by
      intro j
      have hcardL : (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j} : Finset (Sum (Fin a) (Fin b))))).card = 0 := by
        have : Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j} : Finset (Sum (Fin a) (Fin b)))) = ∅ := by
          ext i; simp
        rw [this, Finset.card_empty]
      have hcardR : (Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
        have : Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j} : Finset (Sum (Fin a) (Fin b)))) = {j} := by
          ext j'; simp
        rw [this, Finset.card_singleton]
      have hdet := hT {Sum.inr j}
      rw [det_singleton, hcardL, hcardR] at hdet
      by_contra hne
      exact Nat.zero_ne_one (hdet.mp hne)
    have hLR_nz : ∀ (i : Fin a) (j : Fin b), C (Sum.inl i) (Sum.inr j) ≠ 0 ∧ C (Sum.inr j) (Sum.inl i) ≠ 0 := by
      intro i j
      have hcardL : (Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i, Sum.inr j} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
        have : Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i, Sum.inr j} : Finset (Sum (Fin a) (Fin b)))) = {i} := by
          ext i'; simp
        rw [this, Finset.card_singleton]
      have hcardR : (Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inl i, Sum.inr j} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
        have : Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inl i, Sum.inr j} : Finset (Sum (Fin a) (Fin b)))) = {j} := by
          ext j'; simp
        rw [this, Finset.card_singleton]
      have hdet := (hT {Sum.inl i, Sum.inr j}).mpr (by rw [hcardL, hcardR])
      rw [det_pair C (Sum.inl i) (Sum.inr j) Sum.inl_ne_inr, hLL_diag i, hRR_diag j] at hdet
      simp only [zero_mul, zero_sub, neg_ne_zero] at hdet
      exact ⟨left_ne_zero_of_mul hdet, right_ne_zero_of_mul hdet⟩
    have hLL : ∀ i₁ i₂ : Fin a, C (Sum.inl i₁) (Sum.inl i₂) = 0 := by
      intro i₁ i₂
      by_cases heq : i₁ = i₂
      · subst heq; exact hLL_diag i₁
      · have hne : (Sum.inl i₁ : Sum (Fin a) (Fin b)) ≠ Sum.inl i₂ := fun h => heq (Sum.inl.inj h)
        have hpair : C (Sum.inl i₁) (Sum.inl i₂) = 0 ∨ C (Sum.inl i₂) (Sum.inl i₁) = 0 := by
          have hcardL : (Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i₁, Sum.inl i₂} : Finset (Sum (Fin a) (Fin b))))).card = 2 := by
            have : Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i₁, Sum.inl i₂} : Finset (Sum (Fin a) (Fin b)))) = {i₁, i₂} := by
              ext i'; simp
            rw [this, Finset.card_pair heq]
          have hcardR : (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i₁, Sum.inl i₂} : Finset (Sum (Fin a) (Fin b))))).card = 0 := by
            have : Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i₁, Sum.inl i₂} : Finset (Sum (Fin a) (Fin b)))) = ∅ := by
              ext j; simp
            rw [this, Finset.card_empty]
          have hdet := hT {Sum.inl i₁, Sum.inl i₂}
          rw [det_pair C (Sum.inl i₁) (Sum.inl i₂) hne, hLL_diag i₁, hLL_diag i₂, hcardL, hcardR] at hdet
          have hzero : 0 * 0 - C (Sum.inl i₁) (Sum.inl i₂) * C (Sum.inl i₂) (Sum.inl i₁) = 0 := by
            by_contra hnz
            have := hdet.mp hnz
            omega
          simp only [zero_mul, zero_sub, neg_eq_zero] at hzero
          exact mul_eq_zero.mp hzero
        rcases hpair with h1 | h2
        · exact h1
        · let j₀ : Fin b := ⟨0, hb⟩
          have hcardL : (Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i₁, Sum.inl i₂, Sum.inr j₀} : Finset (Sum (Fin a) (Fin b))))).card = 2 := by
            have : Finset.univ.filter (fun i' : Fin a => Sum.inl i' ∈ ({Sum.inl i₁, Sum.inl i₂, Sum.inr j₀} : Finset (Sum (Fin a) (Fin b)))) = {i₁, i₂} := by
              ext i'; simp
            rw [this, Finset.card_pair heq]
          have hcardR : (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i₁, Sum.inl i₂, Sum.inr j₀} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
            have : Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ ({Sum.inl i₁, Sum.inl i₂, Sum.inr j₀} : Finset (Sum (Fin a) (Fin b)))) = {j₀} := by
              ext j; simp
            rw [this, Finset.card_singleton]
          have hdet := hT {Sum.inl i₁, Sum.inl i₂, Sum.inr j₀}
          rw [det_triple C (Sum.inl i₁) (Sum.inl i₂) (Sum.inr j₀) hne
            Sum.inl_ne_inr Sum.inl_ne_inr (hLL_diag i₁) (hLL_diag i₂) (hRR_diag j₀),
            hcardL, hcardR] at hdet
          have hzero : C (Sum.inl i₁) (Sum.inl i₂) * C (Sum.inl i₂) (Sum.inr j₀) * C (Sum.inr j₀) (Sum.inl i₁) +
              C (Sum.inl i₁) (Sum.inr j₀) * C (Sum.inl i₂) (Sum.inl i₁) * C (Sum.inr j₀) (Sum.inl i₂) = 0 := by
            by_contra hnz
            have := hdet.mp hnz
            omega
          rw [h2, mul_zero, zero_mul, add_zero] at hzero
          have hnz1 := (hLR_nz i₂ j₀).1
          have hnz2 := (hLR_nz i₁ j₀).2
          rcases mul_eq_zero.mp hzero with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2'
            · exact h1
            · exact absurd h2' hnz1
          · exact absurd h3 hnz2
    have hRR : ∀ j₁ j₂ : Fin b, C (Sum.inr j₁) (Sum.inr j₂) = 0 := by
      intro j₁ j₂
      by_cases heq : j₁ = j₂
      · subst heq; exact hRR_diag j₁
      · have hne : (Sum.inr j₁ : Sum (Fin a) (Fin b)) ≠ Sum.inr j₂ := fun h => heq (Sum.inr.inj h)
        have hpair : C (Sum.inr j₁) (Sum.inr j₂) = 0 ∨ C (Sum.inr j₂) (Sum.inr j₁) = 0 := by
          have hcardL : (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j₁, Sum.inr j₂} : Finset (Sum (Fin a) (Fin b))))).card = 0 := by
            have : Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j₁, Sum.inr j₂} : Finset (Sum (Fin a) (Fin b)))) = ∅ := by
              ext i; simp
            rw [this, Finset.card_empty]
          have hcardR : (Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j₁, Sum.inr j₂} : Finset (Sum (Fin a) (Fin b))))).card = 2 := by
            have : Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j₁, Sum.inr j₂} : Finset (Sum (Fin a) (Fin b)))) = {j₁, j₂} := by
              ext j'; simp
            rw [this, Finset.card_pair heq]
          have hdet := hT {Sum.inr j₁, Sum.inr j₂}
          rw [det_pair C (Sum.inr j₁) (Sum.inr j₂) hne, hRR_diag j₁, hRR_diag j₂, hcardL, hcardR] at hdet
          have hzero : 0 * 0 - C (Sum.inr j₁) (Sum.inr j₂) * C (Sum.inr j₂) (Sum.inr j₁) = 0 := by
            by_contra hnz
            have := hdet.mp hnz
            omega
          simp only [zero_mul, zero_sub, neg_eq_zero] at hzero
          exact mul_eq_zero.mp hzero
        rcases hpair with h1 | h2
        · exact h1
        · let i₀ : Fin a := ⟨0, ha⟩
          have hcardL : (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j₁, Sum.inr j₂, Sum.inl i₀} : Finset (Sum (Fin a) (Fin b))))).card = 1 := by
            have : Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ ({Sum.inr j₁, Sum.inr j₂, Sum.inl i₀} : Finset (Sum (Fin a) (Fin b)))) = {i₀} := by
              ext i; simp
            rw [this, Finset.card_singleton]
          have hcardR : (Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j₁, Sum.inr j₂, Sum.inl i₀} : Finset (Sum (Fin a) (Fin b))))).card = 2 := by
            have : Finset.univ.filter (fun j' : Fin b => Sum.inr j' ∈ ({Sum.inr j₁, Sum.inr j₂, Sum.inl i₀} : Finset (Sum (Fin a) (Fin b)))) = {j₁, j₂} := by
              ext j'; simp
            rw [this, Finset.card_pair heq]
          have hdet := hT {Sum.inr j₁, Sum.inr j₂, Sum.inl i₀}
          rw [det_triple C (Sum.inr j₁) (Sum.inr j₂) (Sum.inl i₀) hne
            Sum.inr_ne_inl Sum.inr_ne_inl (hRR_diag j₁) (hRR_diag j₂) (hLL_diag i₀),
            hcardL, hcardR] at hdet
          have hzero : C (Sum.inr j₁) (Sum.inr j₂) * C (Sum.inr j₂) (Sum.inl i₀) * C (Sum.inl i₀) (Sum.inr j₁) +
              C (Sum.inr j₁) (Sum.inl i₀) * C (Sum.inr j₂) (Sum.inr j₁) * C (Sum.inl i₀) (Sum.inr j₂) = 0 := by
            by_contra hnz
            have := hdet.mp hnz
            omega
          rw [h2, mul_zero, zero_mul, add_zero] at hzero
          have hnz1 := (hLR_nz i₀ j₂).2
          have hnz2 := (hLR_nz i₀ j₁).1
          rcases mul_eq_zero.mp hzero with h12 | h3
          · rcases mul_eq_zero.mp h12 with h1 | h2'
            · exact h1
            · exact absurd h2' hnz1
          · exact absurd h3 hnz2
    have hboth : ∀ (k : Nat) (u : Fin k → Fin a) (v : Fin k → Fin b),
        Function.Injective u → Function.Injective v →
        Matrix.det ((C.submatrix Sum.inl Sum.inr).submatrix u v) ≠ 0 ∧
        Matrix.det ((C.submatrix Sum.inr Sum.inl).submatrix v u) ≠ 0 := by
      intro k u v hu hv
      let T : Finset (Sum (Fin a) (Fin b)) :=
        (Finset.univ.image (Sum.inl ∘ u)) ∪ (Finset.univ.image (Sum.inr ∘ v))
      have hcardL : (Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T)).card = k := by
        have hEq : Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T) = Finset.univ.image u := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Function.comp_apply, T]
          constructor
          · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
            · exact ⟨p, Sum.inl.inj hp⟩
            · exact absurd hq Sum.inr_ne_inl
          · rintro ⟨p, rfl⟩
            exact Or.inl ⟨p, rfl⟩
        rw [hEq, Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
      have hcardR : (Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T)).card = k := by
        have hEq : Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T) = Finset.univ.image v := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Function.comp_apply, T]
          constructor
          · rintro (⟨p, hp⟩ | ⟨q, hq⟩)
            · exact absurd hp Sum.inl_ne_inr
            · exact ⟨q, Sum.inr.inj hq⟩
          · rintro ⟨q, rfl⟩
            exact Or.inr ⟨q, rfl⟩
        rw [hEq, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
      have hdetT : Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 :=
        (hT T).mpr (by rw [hcardL, hcardR])
      let f : Sum (Fin k) (Fin k) → ↥T := fun x => match x with
        | Sum.inl p => ⟨Sum.inl (u p), Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ p))⟩
        | Sum.inr q => ⟨Sum.inr (v q), Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        cases x with
        | inl p₁ =>
          cases y with
          | inl p₂ =>
            have h1 := congrArg Subtype.val hxy
            exact congrArg Sum.inl (hu (Sum.inl.inj h1))
          | inr q₂ =>
            exact absurd (congrArg Subtype.val hxy) Sum.inl_ne_inr
        | inr q₁ =>
          cases y with
          | inl p₂ =>
            exact absurd (congrArg Subtype.val hxy) Sum.inr_ne_inl
          | inr q₂ =>
            have h1 := congrArg Subtype.val hxy
            exact congrArg Sum.inr (hv (Sum.inr.inj h1))
      have hf_surj : Function.Surjective f := by
        rintro ⟨w, hw⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Function.comp_apply, T] at hw
        rcases hw with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨Sum.inl p, rfl⟩
        · exact ⟨Sum.inr q, rfl⟩
      let e : Sum (Fin k) (Fin k) ≃ ↥T := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      rw [det_submatrix_equiv C T e] at hdetT
      have hmat : C.submatrix (fun i : Sum (Fin k) (Fin k) => (e i).val)
          (fun j : Sum (Fin k) (Fin k) => (e j).val) =
          Matrix.fromBlocks 0 ((C.submatrix Sum.inl Sum.inr).submatrix u v)
            ((C.submatrix Sum.inr Sum.inl).submatrix v u) 0 := by
        have he : ∀ x, e x = f x := fun _ => rfl
        ext x y
        cases x <;> cases y <;>
          simp [he, f, Matrix.submatrix_apply,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hLL, hRR]
      rw [hmat] at hdetT
      exact (det_block_antidiag _ _).mp hdetT
    refine ⟨hLL, hRR, ?_, ?_⟩
    · intro k u v hu hv
      exact (hboth k u v hu hv).1
    · intro k u v hu hv
      exact (hboth k v u hv hu).2
  · rintro ⟨hLL, hRR, hLR, hRL⟩ T
    let TL := Finset.univ.filter (fun i : Fin a => Sum.inl i ∈ T)
    let TR := Finset.univ.filter (fun j : Fin b => Sum.inr j ∈ T)
    change Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 ↔
      TL.card = TR.card
    by_cases hmn : TL.card = TR.card
    · constructor
      · intro _
        exact hmn
      · intro _
        let e : Sum (Fin TL.card) (Fin TL.card) ≃ ↥T :=
          ((Equiv.refl (Fin TL.card)).sumCongr (finCongr hmn)).trans (sumEquivSubtype T)
        rw [det_submatrix_equiv C T e]
        let u : Fin TL.card → Fin a := fun k => (TL.equivFin.symm k).val
        let v : Fin TL.card → Fin b := fun k => (TR.equivFin.symm (finCongr hmn k)).val
        have hu : Function.Injective u :=
          Subtype.val_injective.comp TL.equivFin.symm.injective
        have hv : Function.Injective v :=
          Subtype.val_injective.comp (TR.equivFin.symm.injective.comp (finCongr hmn).injective)
        have hmat : C.submatrix (fun i : Sum (Fin TL.card) (Fin TL.card) => (e i).val)
            (fun j : Sum (Fin TL.card) (Fin TL.card) => (e j).val) =
            Matrix.fromBlocks 0 ((C.submatrix Sum.inl Sum.inr).submatrix u v)
              ((C.submatrix Sum.inr Sum.inl).submatrix v u) 0 := by
          ext x y
          cases x <;> cases y <;>
            simp [e, u, v, TL, TR, sumEquivSubtype,
              Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂, hLL, hRR]
        rw [hmat]
        exact (det_block_antidiag _ _).mpr
          ⟨hLR TL.card u v hu hv, hRL TL.card v u hv hu⟩
    · constructor
      · intro hdet
        exfalso
        let e := sumEquivSubtype T
        rw [det_submatrix_equiv C T e] at hdet
        have hzero := det_antidiag_uneq
          (C.submatrix (fun i => (e i).val) (fun j => (e j).val))
          (fun i j => by
            simp [e, sumEquivSubtype, Matrix.submatrix_apply]
            exact hLL _ _)
          (fun i j => by
            simp [e, sumEquivSubtype, Matrix.submatrix_apply]
            exact hRR _ _)
          hmn
        exact hdet hzero
      · intro heq
        exact absurd heq hmn

end PEqualNP.Outside.L_lib_2663

theorem PEqualNP.Outside.L_lib_2663 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (a b : Nat), 0 < a → 0 < b →
  let V := Sum (Fin a) (Fin b)
  let L : Fin a → V := Sum.inl
  let R : Fin b → V := Sum.inr
  let total := fun {m n : Nat} (P : Matrix (Fin m) (Fin n) K) =>
    ∀ (k : Nat) (u : Fin k → Fin m) (v : Fin k → Fin n),
      Function.Injective u → Function.Injective v → Matrix.det (P.submatrix u v) ≠ 0
  ∀ C : Matrix V V K,
    (∀ T : Finset V,
      Matrix.det (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)) ≠ 0 ↔
      (Finset.univ.filter (fun i => L i ∈ T)).card =
        (Finset.univ.filter (fun j => R j ∈ T)).card) ↔
    (∀ i j, C (L i) (L j) = 0) ∧ (∀ i j, C (R i) (R j) = 0) ∧
      total (C.submatrix L R) ∧ total (C.submatrix R L)) := by
  intro K _ a b ha hb V L R total C
  convert PEqualNP.Outside.L_lib_2663.main_proof K a b ha hb C
