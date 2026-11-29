import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61558

private def w3 (c : Fin 3) : ℚ :=
  if c = 0 then 2 else -1

private lemma w3_shift_sum (c : Fin 3) :
    w3 c + w3 (c + 1) + w3 (c + 2) = 0 := by
  fin_cases c <;> norm_num [w3]

private lemma sum_w3_univ : (Finset.univ : Finset (Fin 3)).sum w3 = 0 := by
  rw [Fin.sum_univ_three]
  norm_num [w3]

private noncomputable def coloringPoly {n : ℕ} (z : Fin n → Fin 3) : Polynomial ℚ :=
  (Finset.univ : Finset (Fin n)).prod (fun i => 1 + Polynomial.C (w3 (z i)) * Polynomial.X)

private lemma coloringPoly_eval {n : ℕ} (z : Fin n → Fin 3) (r : ℚ) :
    (coloringPoly z).eval r =
      (Finset.univ : Finset (Fin n)).prod (fun i => if z i = 0 then 1 + 2 * r else 1 - r) := by
  simp only [coloringPoly, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : z i = 0
  · simp [w3, h]
  · simp [w3, h]; ring

private lemma linear_natDegree_le (a : ℚ) :
    (1 + Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_mul_le).trans (by simp)

private lemma linear_natDegree_eq_one {a : ℚ} (ha : a ≠ 0) :
    (1 + Polynomial.C a * Polynomial.X).natDegree = 1 ∧
      (1 + Polynomial.C a * Polynomial.X).coeff 1 ≠ 0 := by
  have hc1 : (1 + Polynomial.C a * Polynomial.X).coeff 1 = a := by
    simp [Polynomial.coeff_one]
  have hle : (1 + Polynomial.C a * Polynomial.X).natDegree ≤ 1 := linear_natDegree_le a
  have hge : 1 ≤ (1 + Polynomial.C a * Polynomial.X).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rwa [hc1]
  exact ⟨Nat.le_antisymm hle hge, by rwa [hc1]⟩

private lemma prod_linear_props {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ) :
    (s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)).natDegree ≤ s.card ∧
      (s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)).coeff 0 = 1 ∧
      (s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)).coeff 1 = s.sum a := by
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Finset.sum_insert hj]
    set Q := s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)
    have hdeg : ((1 + Polynomial.C (a j) * Polynomial.X) * Q).natDegree ≤ s.card + 1 := by
      refine (Polynomial.natDegree_mul_le).trans ?_
      linarith [linear_natDegree_le (a j), ih.1]
    have hc0 : ((1 + Polynomial.C (a j) * Polynomial.X) * Q).coeff 0 = 1 := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul_zero, mul_zero, add_zero, ih.2.1]
    have hc1 : ((1 + Polynomial.C (a j) * Polynomial.X) * Q).coeff 1 = a j + s.sum a := by
      rw [add_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.2.2, ih.2.1]
      ring
    exact ⟨hdeg, hc0, hc1⟩

private lemma prod_linear_deg_eq {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    (s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)).natDegree = s.card ∧
      (s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)).coeff s.card ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have haj := ha j (Finset.mem_insert_self j s)
    have has : ∀ i ∈ s, a i ≠ 0 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨hdQ, hcQ⟩ := ih has
    obtain ⟨hdf, hcf⟩ := linear_natDegree_eq_one haj
    set f := 1 + Polynomial.C (a j) * Polynomial.X
    set Q := s.prod (fun i => 1 + Polynomial.C (a i) * Polynomial.X)
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcf
      exact hcf rfl
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcQ
      exact hcQ rfl
    have hdeg : (f * Q).natDegree = s.card + 1 := by
      rw [Polynomial.natDegree_mul hf0 hQ0, hdf, hdQ, add_comm]
    have hcoeff : (f * Q).coeff (s.card + 1) ≠ 0 := by
      rw [← hdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
      have hlf : f.leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff, hdf]
        exact hcf
      have hlQ : Q.leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff, hdQ]
        exact hcQ
      exact mul_ne_zero hlf hlQ
    exact ⟨hdeg, hcoeff⟩

private lemma poly_coeff_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (k : ℕ) :
    (s.sum f).coeff k = s.sum (fun x => (f x).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

private lemma poly_eval_sum {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (x : ℚ) :
    (s.sum f).eval x = s.sum (fun a => (f a).eval x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma coloringPoly_natDegree_le {n : ℕ} (z : Fin n → Fin 3) :
    (coloringPoly z).natDegree ≤ n := by
  have h := (prod_linear_props Finset.univ (fun i => w3 (z i))).1
  simpa [coloringPoly] using h

private lemma coloringPoly_coeff_one {n : ℕ} (z : Fin n → Fin 3) :
    (coloringPoly z).coeff 1 = (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i)) :=
  (prod_linear_props Finset.univ (fun i => w3 (z i))).2.2

private lemma natDegree_sum_le_bound {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (m : ℕ)
    (h : ∀ x ∈ s, (f x).natDegree ≤ m) :
    (s.sum f).natDegree ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (h x (Finset.mem_insert_self x s)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

private noncomputable def scorePoly {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℚ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)).sum coloringPoly

private lemma scorePoly_eval {n : ℕ} (G : SimpleGraph (Fin n))
    (ft : Fintype (Fin n → Fin 3))
    (d₁ : DecidablePred (fun z : Fin n → Fin 3 => ∀ i j, G.Adj i j → z i ≠ z j))
    (d₂ : ∀ i : Fin 3, Decidable (i = 0)) (r : ℚ) :
    (@Finset.filter (Fin n → Fin 3) (fun z : Fin n → Fin 3 => ∀ i j, G.Adj i j → z i ≠ z j)
      d₁ (@Finset.univ (Fin n → Fin 3) ft)).sum (fun z =>
      (Finset.univ : Finset (Fin n)).prod (fun i =>
        @ite ℚ (z i = 0) (d₂ (z i)) (1 + 2 * r) (1 - r))) = (scorePoly G).eval r := by
  rw [scorePoly, poly_eval_sum]
  refine Finset.sum_congr ?_ fun z _ => ?_
  · ext z
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨by simp, h.2⟩, fun h => ⟨ft.complete z, h.2⟩⟩
  · rw [coloringPoly_eval z r]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hz : z i = 0 <;> simp [hz]

private lemma scorePoly_eval_classical {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℚ) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
       ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
       (Finset.univ : Finset (Fin n)).prod (fun i =>
         if z i = 0 then 1 + 2 * r else 1 - r))) = (scorePoly G).eval r :=
  scorePoly_eval G _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) r

private lemma scorePoly_natDegree_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).natDegree ≤ n := by
  refine natDegree_sum_le_bound _ _ n fun z _ => coloringPoly_natDegree_le z

private lemma fin3_add_one_cancel (a b : Fin 3) : a + 1 = b + 1 → a = b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma fin3_add_one_add_one (a : Fin 3) : a + 1 + 1 = a + 2 := by
  fin_cases a <;> decide

private lemma fin3_add_two_add_one (a : Fin 3) : a + 2 + 1 = a := by
  fin_cases a <;> decide

private lemma scorePoly_coeff_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).coeff 1 = 0 := by
  let _ := Classical.propDecidable
  let C := (Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)
  have hS : (scorePoly G).coeff 1 =
      C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i))) := by
    rw [scorePoly, poly_coeff_sum]
    refine Finset.sum_congr rfl fun z _ => coloringPoly_coeff_one z
  let shift : (Fin n → Fin 3) → (Fin n → Fin 3) := fun z i => z i + 1
  have hshift_mem : ∀ z ∈ C, shift z ∈ C := by
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, fun i j hij h => ?_⟩
    exact hz.2 i j hij (fin3_add_one_cancel _ _ h)
  have hshift_inj : ∀ z₁ ∈ C, ∀ z₂ ∈ C, shift z₁ = shift z₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ h
    funext i
    exact fin3_add_one_cancel (z₁ i) (z₂ i) (congrFun h i)
  have hshift_surj : ∀ z' ∈ C, ∃ z, ∃ (_ : z ∈ C), shift z = z' := by
    intro z' hz'
    refine ⟨fun i => z' i + 2, ?_, ?_⟩
    · rw [Finset.mem_filter] at hz' ⊢
      refine ⟨Finset.mem_univ _, fun i j hij h => ?_⟩
      apply hz'.2 i j hij
      have := congrArg (· + 1) h
      simpa [fin3_add_two_add_one] using this
    · funext i
      exact fin3_add_two_add_one (z' i)
  have h1 : C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i + 1))) =
      C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i))) :=
    Finset.sum_bij (fun z _ => shift z) hshift_mem hshift_inj hshift_surj fun _ _ => rfl
  have h2 : C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i + 2))) =
      C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i + 1))) :=
    Finset.sum_bij (fun z _ => shift z) hshift_mem hshift_inj hshift_surj fun z _ =>
      Finset.sum_congr rfl fun i _ => by dsimp [shift]; rw [fin3_add_one_add_one]
  have hsum3 : 3 * (scorePoly G).coeff 1 = 0 := by
    rw [hS]
    calc
      3 * C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i)))
        = C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i))) +
          C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i + 1))) +
          C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i => w3 (z i + 2))) := by
            linarith [h1, h2]
      _ = C.sum (fun z => (Finset.univ : Finset (Fin n)).sum (fun i =>
            w3 (z i) + w3 (z i + 1) + w3 (z i + 2))) := by
          simp only [← Finset.sum_add_distrib]
      _ = 0 := by
          simp [w3_shift_sum]
  linarith

private def IsTest {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
  ∀ i (s : Finset (Fin n)), (∀ j ∈ s, G.Adj i j) → s.card ≤ 2

private lemma isTest_to_goal {n : ℕ} (G : SimpleGraph (Fin n))
    (d : ∀ i, DecidablePred (G.Adj i)) (hG : IsTest G) :
    (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
    ∀ i, (@Finset.filter (Fin n) (fun j => G.Adj i j) (d i) Finset.univ).card ≤ 2 :=
  ⟨hG.1, fun i => hG.2 i _ fun _ hj => (Finset.mem_filter.mp hj).2⟩

private def addAdj {a b : ℕ} (G₁ : SimpleGraph (Fin a)) (G₂ : SimpleGraph (Fin b))
    (i j : Fin (a + b)) : Prop :=
  match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
  | Sum.inl x, Sum.inl y => G₁.Adj x y
  | Sum.inr x, Sum.inr y => G₂.Adj x y
  | _, _ => False

private def addGraph {a b : ℕ} (G₁ : SimpleGraph (Fin a)) (G₂ : SimpleGraph (Fin b)) :
    SimpleGraph (Fin (a + b)) where
  Adj := addAdj G₁ G₂
  symm := ⟨fun i j h => by
    dsimp [addAdj] at h ⊢
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      rw [hi, hj] at h
    · exact G₁.symm.symm _ _ h
    · exact False.elim h
    · exact False.elim h
    · exact G₂.symm.symm _ _ h⟩
  loopless := ⟨fun i h => by
    dsimp [addAdj] at h
    cases hi : finSumFinEquiv.symm i <;> rw [hi] at h
    · exact G₁.loopless.irrefl _ h
    · exact G₂.loopless.irrefl _ h⟩

private lemma addGraph_isTest {a b : ℕ} {G₁ : SimpleGraph (Fin a)} {G₂ : SimpleGraph (Fin b)}
    (h1 : IsTest G₁) (h2 : IsTest G₂) : IsTest (addGraph G₁ G₂) := by
  refine ⟨?_, ?_⟩
  · intro i j l hij hjl hil
    dsimp [addGraph, addAdj] at hij hjl ⊢
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
      cases hl : finSumFinEquiv.symm l <;> simp_all
    · apply h1.1 _ _ _ hij hjl
      intro hxz
      apply hil
      apply finSumFinEquiv.symm.injective
      rw [hi, hl, hxz]
    · apply h2.1 _ _ _ hij hjl
      intro hxz
      apply hil
      apply finSumFinEquiv.symm.injective
      rw [hi, hl, hxz]
  · intro i s hs
    classical
    cases hi : finSumFinEquiv.symm i with
    | inl x =>
      let s₁ : Finset (Fin a) := Finset.univ.filter (fun y => finSumFinEquiv (Sum.inl y) ∈ s)
      have hsub : s ⊆ s₁.image (fun y => finSumFinEquiv (Sum.inl y)) := by
        intro j hj
        have hadj := hs j hj
        dsimp [addGraph, addAdj] at hadj
        rw [hi] at hadj
        cases hj' : finSumFinEquiv.symm j with
        | inl y =>
          simp only [hj'] at hadj
          rw [Finset.mem_image]
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hjj : finSumFinEquiv (Sum.inl y) = j := by
              rw [← hj']
              exact finSumFinEquiv.apply_symm_apply j
            rwa [hjj]
          · rw [← hj']
            exact finSumFinEquiv.apply_symm_apply j
        | inr y =>
          simp only [hj'] at hadj
      refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
      refine h1.2 x s₁ fun y hy => ?_
      have hy' : finSumFinEquiv (Sum.inl y) ∈ s := (Finset.mem_filter.mp hy).2
      have hadj := hs _ hy'
      dsimp [addGraph, addAdj] at hadj
      simpa [hi] using hadj
    | inr x =>
      let s₂ : Finset (Fin b) := Finset.univ.filter (fun y => finSumFinEquiv (Sum.inr y) ∈ s)
      have hsub : s ⊆ s₂.image (fun y => finSumFinEquiv (Sum.inr y)) := by
        intro j hj
        have hadj := hs j hj
        dsimp [addGraph, addAdj] at hadj
        rw [hi] at hadj
        cases hj' : finSumFinEquiv.symm j with
        | inl y =>
          simp only [hj'] at hadj
        | inr y =>
          simp only [hj'] at hadj
          rw [Finset.mem_image]
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have hjj : finSumFinEquiv (Sum.inr y) = j := by
              rw [← hj']
              exact finSumFinEquiv.apply_symm_apply j
            rwa [hjj]
          · rw [← hj']
            exact finSumFinEquiv.apply_symm_apply j
      refine (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans ?_)
      refine h2.2 x s₂ fun y hy => ?_
      have hy' : finSumFinEquiv (Sum.inr y) ∈ s := (Finset.mem_filter.mp hy).2
      have hadj := hs _ hy'
      dsimp [addGraph, addAdj] at hadj
      simpa [hi] using hadj

private lemma scorePoly_addGraph {a b : ℕ} (G₁ : SimpleGraph (Fin a)) (G₂ : SimpleGraph (Fin b)) :
    scorePoly (addGraph G₁ G₂) = scorePoly G₁ * scorePoly G₂ := by
  let _ := Classical.propDecidable
  let e : (Fin a → Fin 3) × (Fin b → Fin 3) ≃ (Fin (a + b) → Fin 3) :=
    { toFun := fun p i => Sum.elim p.1 p.2 (finSumFinEquiv.symm i)
      invFun := fun z =>
        (fun x => z (finSumFinEquiv (Sum.inl x)), fun y => z (finSumFinEquiv (Sum.inr y)))
      left_inv := fun ⟨z₁, z₂⟩ => by
        ext x <;> simp
      right_inv := fun z => by
        funext i
        cases hi : finSumFinEquiv.symm i with
        | inl x =>
          have h : finSumFinEquiv (Sum.inl x) = i := by
            rw [← hi]; exact finSumFinEquiv.apply_symm_apply i
          dsimp only
          rw [hi, Sum.elim_inl, h]
        | inr y =>
          have h : finSumFinEquiv (Sum.inr y) = i := by
            rw [← hi]; exact finSumFinEquiv.apply_symm_apply i
          dsimp only
          rw [hi, Sum.elim_inr, h] }
  have hcol : ∀ z₁ z₂, coloringPoly (e (z₁, z₂)) = coloringPoly z₁ * coloringPoly z₂ := by
    intro z₁ z₂
    dsimp [coloringPoly]
    rw [Fintype.prod_equiv finSumFinEquiv.symm _
      (fun s => 1 + Polynomial.C (w3 (Sum.elim z₁ z₂ s)) * Polynomial.X)]
    · rw [Fintype.prod_sum_type]
      simp
    · intro i
      rfl
  have hprop : ∀ z₁ z₂,
      (∀ i j, (addGraph G₁ G₂).Adj i j → e (z₁, z₂) i ≠ e (z₁, z₂) j) ↔
        (∀ x y, G₁.Adj x y → z₁ x ≠ z₁ y) ∧ (∀ x y, G₂.Adj x y → z₂ x ≠ z₂ y) := by
    intro z₁ z₂
    constructor
    · intro h
      refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
      · have := h (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inl y))
        simp only [addGraph, addAdj, e, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inl]
          at this
        exact this hxy
      · have := h (finSumFinEquiv (Sum.inr x)) (finSumFinEquiv (Sum.inr y))
        simp only [addGraph, addAdj, e, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Sum.elim_inr]
          at this
        exact this hxy
    · rintro ⟨h1, h2⟩ i j hij
      dsimp [addGraph, addAdj] at hij
      cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
        rw [hi, hj] at hij
      · change Sum.elim z₁ z₂ (finSumFinEquiv.symm i) ≠ Sum.elim z₁ z₂ (finSumFinEquiv.symm j)
        rw [hi, hj, Sum.elim_inl, Sum.elim_inl]
        exact h1 _ _ hij
      · exact False.elim hij
      · exact False.elim hij
      · change Sum.elim z₁ z₂ (finSumFinEquiv.symm i) ≠ Sum.elim z₁ z₂ (finSumFinEquiv.symm j)
        rw [hi, hj, Sum.elim_inr, Sum.elim_inr]
        exact h2 _ _ hij
  let C₁ := (Finset.univ : Finset (Fin a → Fin 3)).filter (fun z => ∀ x y, G₁.Adj x y → z x ≠ z y)
  let C₂ := (Finset.univ : Finset (Fin b → Fin 3)).filter (fun z => ∀ x y, G₂.Adj x y → z x ≠ z y)
  let C := (Finset.univ : Finset (Fin (a + b) → Fin 3)).filter (fun z =>
    ∀ i j, (addGraph G₁ G₂).Adj i j → z i ≠ z j)
  have hsum : C.sum coloringPoly = (C₁ ×ˢ C₂).sum (fun p => coloringPoly (e p)) := by
    symm
    refine Finset.sum_bij (fun p _ => e p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hprop p.1 p.2).mpr ⟨hp.1.2, hp.2.2⟩⟩
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro z hz
      rw [Finset.mem_filter] at hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
      have hz' : ∀ i j, (addGraph G₁ G₂).Adj i j → e (e.symm z) i ≠ e (e.symm z) j := by
        simpa [e.apply_symm_apply z] using hz.2
      have := (hprop (e.symm z).1 (e.symm z).2).mp hz'
      exact ⟨⟨Finset.mem_univ _, this.1⟩, ⟨Finset.mem_univ _, this.2⟩⟩
    · intro p _
      rfl
  change C.sum coloringPoly = C₁.sum coloringPoly * C₂.sum coloringPoly
  rw [hsum, Finset.sum_product]
  simp only [hcol, ← Finset.sum_mul, ← Finset.mul_sum]

private def reindexGraph {m n : ℕ} (e : Fin m ≃ Fin n) (G : SimpleGraph (Fin m)) :
    SimpleGraph (Fin n) :=
  G.comap e.symm

private lemma reindexGraph_isTest {m n : ℕ} (e : Fin m ≃ Fin n) {G : SimpleGraph (Fin m)}
    (hG : IsTest G) : IsTest (reindexGraph e G) := by
  refine ⟨?_, ?_⟩
  · intro i j l hij hjl hil
    apply hG.1 (e.symm i) (e.symm j) (e.symm l) hij hjl
    intro h
    exact hil (e.symm.injective h)
  · intro i s hs
    classical
    let s' := s.image e.symm
    have hs' : ∀ y ∈ s', G.Adj (e.symm i) y := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact hs j hj
    have hcard : s.card = s'.card := (Finset.card_image_of_injective s e.symm.injective).symm
    rw [hcard]
    exact hG.2 (e.symm i) s' hs'

private lemma scorePoly_reindexGraph {m n : ℕ} (e : Fin m ≃ Fin n) (G : SimpleGraph (Fin m)) :
    scorePoly (reindexGraph e G) = scorePoly G := by
  let _ := Classical.propDecidable
  let eqv : (Fin m → Fin 3) ≃ (Fin n → Fin 3) :=
    { toFun := fun z i => z (e.symm i)
      invFun := fun z j => z (e j)
      left_inv := fun z => by ext j; simp
      right_inv := fun z => by ext i; simp }
  refine Finset.sum_bij (fun z _ => eqv.symm z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, fun x y hxy => ?_⟩
    have := hz.2 (e x) (e y)
    simp [reindexGraph, hxy] at this
    exact this
  · intro z₁ _ z₂ _ h
    exact eqv.symm.injective h
  · intro z' hz'
    rw [Finset.mem_filter] at hz'
    refine ⟨eqv z', ?_, eqv.symm_apply_apply z'⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i j hij => ?_⟩
    exact hz'.2 (e.symm i) (e.symm j) hij
  · intro z _
    dsimp [coloringPoly, eqv]
    exact (Fintype.prod_equiv e (fun x => 1 + Polynomial.C (w3 (z (e x))) * Polynomial.X)
      (fun y => 1 + Polynomial.C (w3 (z y)) * Polynomial.X) (fun _ => rfl)).symm

private lemma sum_linear_w3 :
    (Finset.univ : Finset (Fin 3)).sum (fun x => 1 + Polynomial.C (w3 x) * Polynomial.X) =
      Polynomial.C (3 : ℚ) := by
  rw [Fin.sum_univ_three]
  have hw0 : w3 0 = 2 := by simp [w3]
  have hw1 : w3 1 = -1 := by simp [w3]
  have hw2 : w3 2 = -1 := by simp [w3]
  rw [hw0, hw1, hw2]
  simp only [map_ofNat, map_neg, map_one]
  ring

private lemma scorePoly_bot (c : ℕ) :
    scorePoly (⊥ : SimpleGraph (Fin c)) = Polynomial.C ((3 : ℚ) ^ c) := by
  let _ := Classical.propDecidable
  have hC : ((Finset.univ : Finset (Fin c → Fin 3)).filter (fun z : Fin c → Fin 3 =>
      ∀ i j, (⊥ : SimpleGraph (Fin c)).Adj i j → z i ≠ z j)) = Finset.univ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i j hij
    exact False.elim hij
  rw [scorePoly, hC]
  change (Finset.univ : Finset (Fin c → Fin 3)).sum (fun z =>
    (Finset.univ : Finset (Fin c)).prod (fun i => 1 + Polynomial.C (w3 (z i)) * Polynomial.X)) = _
  rw [← Fintype.prod_sum (fun (_ : Fin c) (x : Fin 3) => 1 + Polynomial.C (w3 x) * Polynomial.X)]
  rw [Finset.prod_congr rfl (fun _ _ => sum_linear_w3), Finset.prod_const, Finset.card_fin, ← map_pow]

private lemma isTest_bot (c : ℕ) : IsTest (⊥ : SimpleGraph (Fin c)) := by
  refine ⟨fun _ _ _ h => False.elim h, fun i s hs => ?_⟩
  have he : s = ∅ := by
    ext j
    simp only [Finset.notMem_empty, iff_false]
    intro hj
    exact hs j hj
  simp [he]

private def K2 : SimpleGraph (Fin 2) := ⊤

private lemma isTest_K2 : IsTest K2 := by
  refine ⟨fun _ _ _ _ _ hil => hil, fun i s _ => ?_⟩
  exact (Finset.card_le_univ s).trans (by simp)

private lemma scorePoly_K2 : scorePoly K2 = 6 * (1 - Polynomial.X ^ 2) := by
  have hscore : scorePoly K2 =
      ((Finset.univ : Finset (Fin 2 → Fin 3)).filter (fun z => z 0 ≠ z 1)).sum coloringPoly := by
    rw [scorePoly]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact h 0 1 Fin.zero_ne_one
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp [K2] at hij
      · exact h
      · exact h.symm
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun z => (z 0, z 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun z => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [hscore, Finset.sum_filter]
  rw [Fintype.sum_equiv e _ (fun p =>
    if p.1 ≠ p.2 then (1 + Polynomial.C (w3 p.1) * Polynomial.X) *
      (1 + Polynomial.C (w3 p.2) * Polynomial.X) else 0) (fun z => by
      simp only [coloringPoly, Fin.prod_univ_two, e, Equiv.coe_fn_mk])]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.isValue, ne_eq]
  norm_num [w3]
  simp only [map_ofNat]
  ring

private def K3 : SimpleGraph (Fin 3) := ⊤

private lemma isTest_K3 : IsTest K3 := by
  refine ⟨fun _ _ _ _ _ hil => hil, fun i s hs => ?_⟩
  have hi : i ∉ s := fun h => (hs i h) rfl
  have hle : (insert i s).card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_insert_of_notMem hi] at hle
  omega

private lemma scorePoly_K3 :
    scorePoly K3 = 6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) := by
  have hscore : scorePoly K3 =
      ((Finset.univ : Finset (Fin 3 → Fin 3)).filter (fun z =>
        z 0 ≠ z 1 ∧ z 0 ≠ z 2 ∧ z 1 ≠ z 2)).sum coloringPoly := by
    rw [scorePoly]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    constructor
    · intro h
      exact ⟨h 0 1 h01, h 0 2 h02, h 1 2 h12⟩
    · rintro ⟨hz01, hz02, hz12⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp [K3] at hij
      · exact hz01
      · exact hz02
      · exact hz01.symm
      · exact hz12
      · exact hz02.symm
      · exact hz12.symm
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × Fin 3 × Fin 3 :=
    { toFun := fun z => (z 0, z 1, z 2)
      invFun := fun p i => if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2
      left_inv := fun z => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [hscore, Finset.sum_filter]
  rw [Fintype.sum_equiv e _ (fun p =>
    if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 then
      (1 + Polynomial.C (w3 p.1) * Polynomial.X) *
        (1 + Polynomial.C (w3 p.2.1) * Polynomial.X) *
        (1 + Polynomial.C (w3 p.2.2) * Polynomial.X)
    else 0) (fun z => by
      simp only [coloringPoly, Fin.prod_univ_three, e, Equiv.coe_fn_mk, mul_assoc])]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.isValue, ne_eq]
  norm_num [w3]
  simp only [map_ofNat]
  ring

private def iterK3 : (a : ℕ) → SimpleGraph (Fin (3 * a))
  | 0 => ⊥
  | a + 1 => reindexGraph (finCongr (by ring)) (addGraph K3 (iterK3 a))

private lemma isTest_iterK3 (a : ℕ) : IsTest (iterK3 a) := by
  induction a with
  | zero => exact isTest_bot 0
  | succ a ih => exact reindexGraph_isTest _ (addGraph_isTest isTest_K3 ih)

private lemma scorePoly_iterK3 (a : ℕ) :
    scorePoly (iterK3 a) = (6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3)) ^ a := by
  induction a with
  | zero =>
    change scorePoly (⊥ : SimpleGraph (Fin 0)) = 1
    simp [scorePoly_bot]
  | succ a ih =>
    rw [iterK3, scorePoly_reindexGraph, scorePoly_addGraph, scorePoly_K3, ih]
    ring

private def iterK2 : (b : ℕ) → SimpleGraph (Fin (2 * b))
  | 0 => ⊥
  | b + 1 => reindexGraph (finCongr (by ring)) (addGraph K2 (iterK2 b))

private lemma isTest_iterK2 (b : ℕ) : IsTest (iterK2 b) := by
  induction b with
  | zero => exact isTest_bot 0
  | succ b ih => exact reindexGraph_isTest _ (addGraph_isTest isTest_K2 ih)

private lemma scorePoly_iterK2 (b : ℕ) :
    scorePoly (iterK2 b) = (6 * (1 - Polynomial.X ^ 2)) ^ b := by
  induction b with
  | zero =>
    change scorePoly (⊥ : SimpleGraph (Fin 0)) = 1
    simp [scorePoly_bot]
  | succ b ih =>
    rw [iterK2, scorePoly_reindexGraph, scorePoly_addGraph, scorePoly_K2, ih]
    ring

private def testGraph (n a b : ℕ) (h : 3 * a + 2 * b ≤ n) : SimpleGraph (Fin n) :=
  reindexGraph (finCongr (by omega : 3 * a + 2 * b + (n - (3 * a + 2 * b)) = n))
    (addGraph (addGraph (iterK3 a) (iterK2 b)) (⊥ : SimpleGraph (Fin (n - (3 * a + 2 * b)))))

private lemma isTest_testGraph (n a b : ℕ) (h : 3 * a + 2 * b ≤ n) :
    IsTest (testGraph n a b h) :=
  reindexGraph_isTest _ (addGraph_isTest (addGraph_isTest (isTest_iterK3 a) (isTest_iterK2 b))
    (isTest_bot _))

private lemma scorePoly_testGraph (n a b : ℕ) (h : 3 * a + 2 * b ≤ n) :
    scorePoly (testGraph n a b h) =
      (6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3)) ^ a *
      (6 * (1 - Polynomial.X ^ 2)) ^ b *
      Polynomial.C ((3 : ℚ) ^ (n - (3 * a + 2 * b))) := by
  rw [testGraph, scorePoly_reindexGraph, scorePoly_addGraph, scorePoly_addGraph,
    scorePoly_iterK3, scorePoly_iterK2, scorePoly_bot]

private lemma poly_mul_deg_ne {p q : Polynomial ℚ} {d₁ d₂ : ℕ}
    (hp : p.natDegree = d₁ ∧ p.coeff d₁ ≠ 0) (hq : q.natDegree = d₂ ∧ q.coeff d₂ ≠ 0) :
    (p * q).natDegree = d₁ + d₂ ∧ (p * q).coeff (d₁ + d₂) ≠ 0 := by
  have hp0 : p ≠ 0 := fun h => hp.2 (by simp [h])
  have hq0 : q ≠ 0 := fun h => hq.2 (by simp [h])
  have hdeg : (p * q).natDegree = d₁ + d₂ := by
    rw [Polynomial.natDegree_mul hp0 hq0, hp.1, hq.1]
  have hc : (p * q).coeff (d₁ + d₂) ≠ 0 := by
    rw [← hdeg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul]
    exact mul_ne_zero (by rw [Polynomial.leadingCoeff, hp.1]; exact hp.2)
      (by rw [Polynomial.leadingCoeff, hq.1]; exact hq.2)
  exact ⟨hdeg, hc⟩

private lemma poly_pow_deg_ne {p : Polynomial ℚ} {d : ℕ}
    (hp : p.natDegree = d ∧ p.coeff d ≠ 0) (a : ℕ) :
    (p ^ a).natDegree = d * a ∧ (p ^ a).coeff (d * a) ≠ 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.mul_succ]
    exact poly_mul_deg_ne ih hp

private lemma coeff_C_mul_X_pow_val (a : ℚ) (k m : ℕ) :
    (Polynomial.C a * Polynomial.X ^ k).coeff m = if m = k then a else 0 := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> simp

private lemma poly_K3_deg :
    (6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) : Polynomial ℚ).natDegree = 3 ∧
      (6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) : Polynomial ℚ).coeff 3 ≠ 0 := by
  have hform : (6 * (1 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) : Polynomial ℚ) =
      Polynomial.C (6 : ℚ) + Polynomial.C (-18 : ℚ) * Polynomial.X ^ 2 +
        Polynomial.C (12 : ℚ) * Polynomial.X ^ 3 := by
    simp only [map_ofNat, map_neg]
    ring
  rw [hform]
  have hle : (Polynomial.C (6 : ℚ) + Polynomial.C (-18 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (12 : ℚ) * Polynomial.X ^ 3).natDegree ≤ 3 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      coeff_C_mul_X_pow_val, coeff_C_mul_X_pow_val]
    have hm0 : m ≠ 0 := by omega
    have hm2 : m ≠ 2 := by omega
    have hm3 : m ≠ 3 := by omega
    simp [hm0, hm2, hm3]
  have hc3 : (Polynomial.C (6 : ℚ) + Polynomial.C (-18 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (12 : ℚ) * Polynomial.X ^ 3).coeff 3 = 12 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
      coeff_C_mul_X_pow_val, coeff_C_mul_X_pow_val]
    norm_num
  have hge : 3 ≤ (Polynomial.C (6 : ℚ) + Polynomial.C (-18 : ℚ) * Polynomial.X ^ 2 +
      Polynomial.C (12 : ℚ) * Polynomial.X ^ 3).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc3]; norm_num)
  exact ⟨Nat.le_antisymm hle hge, by rw [hc3]; norm_num⟩

private lemma poly_K2_deg :
    (6 * (1 - Polynomial.X ^ 2) : Polynomial ℚ).natDegree = 2 ∧
      (6 * (1 - Polynomial.X ^ 2) : Polynomial ℚ).coeff 2 ≠ 0 := by
  have hform : (6 * (1 - Polynomial.X ^ 2) : Polynomial ℚ) =
      Polynomial.C (6 : ℚ) + Polynomial.C (-6 : ℚ) * Polynomial.X ^ 2 := by
    simp only [map_ofNat, map_neg]
    ring
  rw [hform]
  have hle : (Polynomial.C (6 : ℚ) + Polynomial.C (-6 : ℚ) * Polynomial.X ^ 2).natDegree ≤ 2 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [Polynomial.coeff_add, Polynomial.coeff_C, coeff_C_mul_X_pow_val]
    have hm0 : m ≠ 0 := by omega
    have hm2 : m ≠ 2 := by omega
    simp [hm0, hm2]
  have hc2 : (Polynomial.C (6 : ℚ) + Polynomial.C (-6 : ℚ) * Polynomial.X ^ 2).coeff 2 = -6 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_C, coeff_C_mul_X_pow_val]
    norm_num
  have hge : 2 ≤ (Polynomial.C (6 : ℚ) + Polynomial.C (-6 : ℚ) * Polynomial.X ^ 2).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; norm_num)
  exact ⟨Nat.le_antisymm hle hge, by rw [hc2]; norm_num⟩

private lemma exists_testGraph_of_deg (n m : ℕ) (hm : m ≤ n) (hm1 : m ≠ 1) :
    ∃ G : SimpleGraph (Fin n), IsTest G ∧
      (scorePoly G).natDegree = m ∧ (scorePoly G).coeff m ≠ 0 := by
  have hconst : ∀ c : ℕ,
      (Polynomial.C ((3 : ℚ) ^ c)).natDegree = 0 ∧
        (Polynomial.C ((3 : ℚ) ^ c)).coeff 0 ≠ 0 := by
    intro c
    exact ⟨Polynomial.natDegree_C _, by rw [Polynomial.coeff_C_zero]; exact pow_ne_zero c (by norm_num)⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h0 : 3 * 0 + 2 * 0 ≤ n := by omega
    refine ⟨testGraph n 0 0 h0, isTest_testGraph n 0 0 h0, ?_⟩
    rw [scorePoly_testGraph]
    simpa using poly_mul_deg_ne (poly_mul_deg_ne (poly_pow_deg_ne poly_K3_deg 0)
      (poly_pow_deg_ne poly_K2_deg 0)) (hconst (n - (3 * 0 + 2 * 0)))
  · have hm2 : 2 ≤ m := by omega
    by_cases hev : m % 2 = 0
    · have hab : 3 * 0 + 2 * (m / 2) ≤ n := by omega
      have hdeg : 2 * (m / 2) = m := by omega
      refine ⟨testGraph n 0 (m / 2) hab, isTest_testGraph n 0 (m / 2) hab, ?_⟩
      rw [scorePoly_testGraph]
      have hd := poly_mul_deg_ne (poly_mul_deg_ne (poly_pow_deg_ne poly_K3_deg 0)
        (poly_pow_deg_ne poly_K2_deg (m / 2))) (hconst (n - (3 * 0 + 2 * (m / 2))))
      simpa [hdeg] using hd
    · have hm3 : 3 ≤ m := by omega
      have hab : 3 * 1 + 2 * ((m - 3) / 2) ≤ n := by omega
      have hdeg : 3 + 2 * ((m - 3) / 2) = m := by omega
      refine ⟨testGraph n 1 ((m - 3) / 2) hab, isTest_testGraph n 1 ((m - 3) / 2) hab, ?_⟩
      rw [scorePoly_testGraph]
      have hd := poly_mul_deg_ne (poly_mul_deg_ne (poly_pow_deg_ne poly_K3_deg 1)
        (poly_pow_deg_ne poly_K2_deg ((m - 3) / 2))) (hconst (n - (3 * 1 + 2 * ((m - 3) / 2))))
      simpa [hdeg] using hd

private lemma linear_vanish_of_tests {n : ℕ} (L : Polynomial ℚ → ℚ)
    (hadd : ∀ p q, L (p + q) = L p + L q)
    (hsmul : ∀ c p, L (Polynomial.C c * p) = c * L p)
    (htests : ∀ G : SimpleGraph (Fin n), IsTest G → L (scorePoly G) = 0) :
    ∀ d ≤ n, ∀ p : Polynomial ℚ, p.natDegree ≤ d → p.coeff 1 = 0 → L p = 0 := by
  intro d hd
  induction d with
  | zero =>
    intro p hdeg _
    obtain ⟨G0, hG0_test, hG0_deg, hG0_c⟩ := exists_testGraph_of_deg n 0 (Nat.zero_le n) (by omega)
    let p0 : ℚ := p.coeff 0
    let g0 : ℚ := (scorePoly G0).coeff 0
    have hpC : p = Polynomial.C p0 :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hGC : scorePoly G0 = Polynomial.C g0 :=
      Polynomial.eq_C_of_natDegree_eq_zero hG0_deg
    have hg0_ne : g0 ≠ 0 := hG0_c
    have hmul : p = Polynomial.C (p0 / g0) * scorePoly G0 := by
      rw [hpC, hGC, ← map_mul, div_mul_cancel₀ _ hg0_ne]
    rw [hmul, hsmul, htests G0 hG0_test, mul_zero]
  | succ d ih =>
    intro p hdeg hc1
    by_cases hd0 : d = 0
    · subst hd0
      have hdeg0 : p.natDegree ≤ 0 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        by_cases hm1 : m = 1
        · subst hm1; exact hc1
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
      exact ih (Nat.zero_le n) p hdeg0 hc1
    · have hd_ne : d + 1 ≠ 1 := by omega
      obtain ⟨Gd, hGd_test, hGd_deg, hGd_c⟩ := exists_testGraph_of_deg n (d + 1) hd hd_ne
      let c := p.coeff (d + 1) / (scorePoly Gd).coeff (d + 1)
      let q := p - Polynomial.C c * scorePoly Gd
      have hq_deg : q.natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hm1 : m = d + 1
        · subst hm1
          simp [c, div_mul_cancel₀ _ hGd_c]
        · have h1 : p.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
          have h2 : (scorePoly Gd).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGd_deg.le (by omega))
          simp [h1, h2]
      have hq_c1 : q.coeff 1 = 0 := by
        simp [q, hc1, scorePoly_coeff_one]
      have hLq : L q = 0 := ih (Nat.le_of_succ_le hd) q hq_deg hq_c1
      have hp_eq : p = q + Polynomial.C c * scorePoly Gd := by
        simp [q]
      rw [hp_eq, hadd, hLq, zero_add, hsmul, htests Gd hGd_test, mul_zero]

private lemma poly_eq_zero_of_natDegree_lt_card {k : ℕ} (r : Fin k → ℚ)
    (hr : Function.Injective r) (p : Polynomial ℚ) (hdeg : p.natDegree < k)
    (hroot : ∀ i, p.eval (r i) = 0) : p = 0 := by
  classical
  by_contra hp
  let Z : Finset ℚ := Finset.univ.image r
  have hZcard : Z.card = k := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_fin]
  have hZsub : Z.val ⊆ p.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact (Polynomial.mem_roots hp).mpr (hroot i)
  have hle := Polynomial.card_le_degree_of_subset_roots hZsub
  omega

private noncomputable def lagrangeBasis {k : ℕ} (r : Fin k → ℚ) (i : Fin k) : Polynomial ℚ :=
  (Finset.univ.erase i).prod (fun j =>
    Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j)))

private lemma lagrangeBasis_eval_self {k : ℕ} (r : Fin k → ℚ) (hr : Function.Injective r)
    (i : Fin k) : (lagrangeBasis r i).eval (r i) = 1 := by
  rw [lagrangeBasis, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hsub : r i - r j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hr h).symm)
  simp [inv_mul_cancel₀ hsub]

private lemma lagrangeBasis_eval_ne {k : ℕ} (r : Fin k → ℚ) {i j : Fin k} (hji : j ≠ i) :
    (lagrangeBasis r i).eval (r j) = 0 := by
  rw [lagrangeBasis, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
  simp

private lemma lagrangeBasis_natDegree_le {k : ℕ} (r : Fin k → ℚ) (i : Fin k) :
    (lagrangeBasis r i).natDegree ≤ k - 1 := by
  rw [lagrangeBasis]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  have h1 : ∀ j ∈ Finset.univ.erase i,
      (Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j))).natDegree ≤ 1 := by
    intro j _
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  have hsum : (Finset.univ.erase i).sum (fun j =>
      (Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j))).natDegree) ≤
      (Finset.univ.erase i).sum (fun _ => 1) :=
    Finset.sum_le_sum h1
  refine hsum.trans ?_
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]

private noncomputable def vanisher {k : ℕ} (r : Fin k → ℚ) : Polynomial ℚ :=
  (Finset.univ : Finset (Fin k)).prod (fun i => 1 - Polynomial.C (r i)⁻¹ * Polynomial.X)

private lemma vanisher_eq_add {k : ℕ} (r : Fin k → ℚ) :
    vanisher r = (Finset.univ : Finset (Fin k)).prod
      (fun i => 1 + Polynomial.C (-(r i)⁻¹) * Polynomial.X) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_neg, neg_mul, sub_eq_add_neg]

private lemma vanisher_props {k : ℕ} (r : Fin k → ℚ) :
    (vanisher r).natDegree ≤ k ∧
      (vanisher r).coeff 0 = 1 ∧
      (vanisher r).coeff 1 = -(Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹) := by
  rw [vanisher_eq_add]
  have h := prod_linear_props Finset.univ (fun i => -(r i)⁻¹)
  simpa [Finset.sum_neg_distrib] using h

private lemma vanisher_deg_eq {k : ℕ} (r : Fin k → ℚ) (hr0 : ∀ i, r i ≠ 0) :
    (vanisher r).natDegree = k ∧ (vanisher r).coeff k ≠ 0 := by
  rw [vanisher_eq_add]
  have h := prod_linear_deg_eq Finset.univ (fun i => -(r i)⁻¹) (fun i _ =>
    neg_ne_zero.mpr (inv_ne_zero (hr0 i)))
  simpa using h

private lemma vanisher_eval_zero {k : ℕ} (r : Fin k → ℚ) : (vanisher r).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact (vanisher_props r).2.1

private lemma vanisher_eval_root {k : ℕ} (r : Fin k → ℚ) (hr0 : ∀ i, r i ≠ 0) (j : Fin k) :
    (vanisher r).eval (r j) = 0 := by
  rw [vanisher, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, inv_mul_cancel₀ (hr0 j), sub_self]

private lemma interp_eval {k : ℕ} (r : Fin k → ℚ) (hr : Function.Injective r)
    (p : Polynomial ℚ) (j : Fin k) :
    ((Finset.univ : Finset (Fin k)).sum (fun i =>
      Polynomial.C (p.eval (r i)) * lagrangeBasis r i)).eval (r j) = p.eval (r j) := by
  rw [poly_eval_sum, Finset.sum_eq_single j]
  · simp [lagrangeBasis_eval_self r hr j]
  · intro i _ hij
    simp [lagrangeBasis_eval_ne r (Ne.symm hij)]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

private lemma poly_recovery_iff {n k : ℕ} (hn : 2 ≤ n) (r : Fin k → ℚ)
    (hr : Function.Injective r) (hr0 : ∀ i, r i ≠ 0) :
    (∃ w : Fin k → ℚ, ∀ p : Polynomial ℚ, p.natDegree ≤ n → p.coeff 1 = 0 →
      (Finset.univ : Finset (Fin k)).sum (fun i => w i * p.eval (r i)) = p.eval 0) ↔
      n < k ∨ (k = n ∧ (Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹) ≠ 0) := by
  constructor
  · rintro ⟨w, hw⟩
    by_contra hneg
    have hkn : k ≤ n := by omega
    by_cases hlt : k < n
    · let s : ℚ := (Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹)
      let P : Polynomial ℚ := vanisher r * (1 + Polynomial.C s * Polynomial.X)
      have hPdeg : P.natDegree ≤ n := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have := (vanisher_props r).1
        have := linear_natDegree_le s
        omega
      have hPc1 : P.coeff 1 = 0 := by
        have hPeq : P = vanisher r + Polynomial.C s * (vanisher r * Polynomial.X) := by
          dsimp [P]; ring
        rw [hPeq, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
          (vanisher_props r).2.1, (vanisher_props r).2.2]
        ring
      have hPeval : ∀ i, P.eval (r i) = 0 := by
        intro i
        simp [P, vanisher_eval_root r hr0 i]
      have hP0 : P.eval 0 = 1 := by
        simp [P, vanisher_eval_zero]
      have h := hw P hPdeg hPc1
      simp only [hPeval, mul_zero, Finset.sum_const_zero, hP0] at h
      norm_num at h
    · have hkeq : k = n := by omega
      have hsum0 : (Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹) = 0 := by
        by_contra hs
        exact hneg (Or.inr ⟨hkeq, hs⟩)
      have hVdeg : (vanisher r).natDegree ≤ n := by
        simpa [hkeq] using (vanisher_props r).1
      have hVc1 : (vanisher r).coeff 1 = 0 := by
        rw [(vanisher_props r).2.2, hsum0, neg_zero]
      have h := hw (vanisher r) hVdeg hVc1
      simp only [vanisher_eval_root r hr0, mul_zero, Finset.sum_const_zero,
        vanisher_eval_zero] at h
      norm_num at h
  · rintro (hnk | ⟨rfl, hsum⟩)
    · refine ⟨fun i => (lagrangeBasis r i).eval 0, fun p hpdeg _ => ?_⟩
      let P : Polynomial ℚ := (Finset.univ : Finset (Fin k)).sum (fun i =>
        Polynomial.C (p.eval (r i)) * lagrangeBasis r i)
      have hPdeg : P.natDegree ≤ k - 1 := by
        refine natDegree_sum_le_bound _ _ (k - 1) fun i _ => ?_
        exact (Polynomial.natDegree_mul_le).trans (by simpa using lagrangeBasis_natDegree_le r i)
      have hDdeg : (p - P).natDegree < k := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
        exact max_lt (lt_of_le_of_lt hpdeg hnk) (lt_of_le_of_lt hPdeg (by omega))
      have hDroot : ∀ j, (p - P).eval (r j) = 0 := fun j => by
        simp [P, interp_eval r hr p j]
      have hpP : p = P := sub_eq_zero.mp (poly_eq_zero_of_natDegree_lt_card r hr (p - P) hDdeg hDroot)
      conv_rhs => rw [hpP]
      simp only [P, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
    · have hvc1 : (vanisher r).coeff 1 ≠ 0 := by
        rw [(vanisher_props r).2.2]
        exact neg_ne_zero.mpr hsum
      obtain ⟨hvdeg, hvc_top⟩ := vanisher_deg_eq r hr0
      refine ⟨fun i => (lagrangeBasis r i).eval 0 -
          (lagrangeBasis r i).coeff 1 / (vanisher r).coeff 1, fun p hpdeg hpc1 => ?_⟩
      let P : Polynomial ℚ := (Finset.univ : Finset (Fin k)).sum (fun i =>
        Polynomial.C (p.eval (r i)) * lagrangeBasis r i)
      let R : Polynomial ℚ := p - P
      have hPdeg : P.natDegree ≤ k - 1 := by
        refine natDegree_sum_le_bound _ _ (k - 1) fun i _ => ?_
        exact (Polynomial.natDegree_mul_le).trans (by simpa using lagrangeBasis_natDegree_le r i)
      have hRdeg : R.natDegree ≤ k :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le hpdeg (hPdeg.trans (Nat.sub_le k 1)))
      let c : ℚ := R.coeff k / (vanisher r).coeff k
      let D : Polynomial ℚ := R - Polynomial.C c * vanisher r
      have hDdeg : D.natDegree < k := by
        refine lt_of_le_of_lt ?_ (by omega : k - 1 < k)
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
        simp only [D, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        by_cases hmk : m = k
        · subst hmk
          simp [c, div_mul_cancel₀ _ hvc_top]
        · have hkm : k < m := by omega
          have hRm : R.coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hRdeg hkm)
          have hVm : (vanisher r).coeff m = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hvdeg.le hkm)
          simp [hRm, hVm]
      have hDroot : ∀ j, D.eval (r j) = 0 := fun j => by
        simp [D, R, P, interp_eval r hr p j, vanisher_eval_root r hr0 j]
      have hp_eq : p = P + Polynomial.C c * vanisher r := by
        have hD0 := poly_eq_zero_of_natDegree_lt_card r hr D hDdeg hDroot
        dsimp [D, R] at hD0
        rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hD0
        exact hD0
      have hc_val : c = - P.coeff 1 / (vanisher r).coeff 1 := by
        have h1 := congrArg (fun q : Polynomial ℚ => q.coeff 1) hp_eq
        rw [hpc1, Polynomial.coeff_add, Polynomial.coeff_C_mul] at h1
        have hmul : c * (vanisher r).coeff 1 = - P.coeff 1 := by linarith
        exact eq_div_of_mul_eq hvc1 hmul
      have hpe0 : p.eval 0 = P.eval 0 - P.coeff 1 / (vanisher r).coeff 1 := by
        conv_lhs => rw [hp_eq]
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          vanisher_eval_zero, mul_one, hc_val]
        ring
      rw [hpe0]
      have hPe0 : P.eval 0 = (Finset.univ : Finset (Fin k)).sum (fun i =>
          (lagrangeBasis r i).eval 0 * p.eval (r i)) := by
        simp only [P, poly_eval_sum, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
      have hPc1 : P.coeff 1 = (Finset.univ : Finset (Fin k)).sum (fun i =>
          (lagrangeBasis r i).coeff 1 * p.eval (r i)) := by
        simp only [P, poly_coeff_sum, Polynomial.coeff_C_mul]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hPe0, hPc1, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring

private lemma neg_half_pow_inj : Function.Injective (fun m : ℕ => (-(1 : ℚ) / 2) ^ m) := by
  intro a b hab
  have h1 : |(-(1 : ℚ) / 2) ^ a| = |(-(1 : ℚ) / 2) ^ b| := congrArg abs hab
  rw [abs_pow, abs_pow] at h1
  have hneg : |(-(1 : ℚ) / 2)| = (2 : ℚ)⁻¹ := by norm_num
  rw [hneg, inv_pow, inv_pow, inv_inj] at h1
  have h2 : (2 : ℕ) ^ a = (2 : ℕ) ^ b := by exact_mod_cast h1
  exact Nat.pow_right_injective (by norm_num) h2

private lemma neg_two_pow_sum_ne_zero {k : ℕ} (hk : 0 < k) (length : Fin k → ℕ)
    (hlength : Function.Injective length) :
    (Finset.univ : Finset (Fin k)).sum (fun i => (-2 : ℤ) ^ (length i)) ≠ 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ length Finset.univ_nonempty
  set m := length i₀
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm : ∀ j ∈ Finset.univ.erase i₀,
      (-2 : ℤ) ^ (length j) = (-2 : ℤ) ^ m * (2 * (-(-2 : ℤ) ^ (length j - (m + 1)))) := by
    intro j hj
    have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hle : m ≤ length j := hi₀ j (Finset.mem_univ j)
    have hne : length j ≠ m := fun h => hjne (hlength h)
    have hgt : m + 1 ≤ length j := Nat.lt_of_le_of_ne hle hne.symm
    have hpow : length j = m + (1 + (length j - (m + 1))) := by omega
    conv_lhs => rw [hpow, pow_add, pow_add, pow_one]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum]
  have heq : (-2 : ℤ) ^ m + (-2 : ℤ) ^ m * (2 * (Finset.univ.erase i₀).sum
      (fun j => -(-2 : ℤ) ^ (length j - (m + 1)))) =
      (-2 : ℤ) ^ m * (1 + 2 * (Finset.univ.erase i₀).sum
        (fun j => -(-2 : ℤ) ^ (length j - (m + 1)))) := by
    ring
  rw [heq]
  exact mul_ne_zero (pow_ne_zero m (by norm_num)) (by omega)

private lemma pathBias_inv_sum_ne_zero {k : ℕ} (hk : 0 < k) (length : Fin k → ℕ)
    (hlength : Function.Injective length) :
    (Finset.univ : Finset (Fin k)).sum (fun i => ((-(1 : ℚ) / 2) ^ (length i))⁻¹) ≠ 0 := by
  have heq : ∀ i : Fin k, ((-(1 : ℚ) / 2) ^ (length i))⁻¹ =
      (((-2 : ℤ) ^ (length i) : ℤ) : ℚ) := by
    intro i
    have hb : (-(1 : ℚ) / 2) = ((-2 : ℚ))⁻¹ := by norm_num
    rw [hb, inv_pow, inv_inv]
    push_cast
    rfl
  simp_rw [heq, ← Int.cast_sum, Int.cast_ne_zero]
  exact neg_two_pow_sum_ne_zero hk length hlength

end PEqualNP.Outside.L_meta_61558

theorem PEqualNP.Outside.L_meta_61558 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 2 ≤ n →
  let score := fun (G : SimpleGraph (Fin n)) (r : ℚ) =>
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
      ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
      (Finset.univ : Finset (Fin n)).prod (fun i =>
        if z i = 0 then 1+2*r else 1-r))
  let tests := fun (G : SimpleGraph (Fin n)) =>
    (∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
    ∀ i, ((Finset.univ : Finset (Fin n)).filter (fun j => G.Adj i j)).card ≤ 2
  let correct := fun (k : Nat) (r w : Fin k → ℚ) (G : SimpleGraph (Fin n)) =>
    (Finset.univ : Finset (Fin k)).sum (fun i => w i * score G (r i)) = score G 0
  (∀ (k : Nat) (r : Fin k → ℚ), Function.Injective r → (∀ i, r i ≠ 0) →
    (∀ w, (∀ G, tests G → correct k r w G) ↔ ∀ G, correct k r w G) ∧
    ((∃ w, ∀ G, correct k r w G) ↔
      n < k ∨ (k = n ∧ (Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹) ≠ 0))) ∧
  ∀ (k : Nat) (length : Fin k → Nat), Function.Injective length →
    let pathBias : Fin k → ℚ := fun i => (-(1:ℚ)/2)^(length i)
    ((∃ w : Fin k → ℚ, ∀ G : SimpleGraph (Fin n),
      (Finset.univ : Finset (Fin k)).sum (fun i => w i * score G (pathBias i)) = score G 0) ↔ n ≤ k)) := by
  intro n hn
  dsimp only
  have hscore_rw : ∀ (G : SimpleGraph (Fin n)) (r : ℚ),
      (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
       ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
         ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
         (Finset.univ : Finset (Fin n)).prod (fun i =>
           if z i = 0 then 1 + 2 * r else 1 - r))) =
        (PEqualNP.Outside.L_meta_61558.scorePoly G).eval r :=
    PEqualNP.Outside.L_meta_61558.scorePoly_eval_classical
  simp only [hscore_rw]
  have hmain : ∀ (k : Nat) (r : Fin k → ℚ), Function.Injective r → (∀ i, r i ≠ 0) →
      (∀ w : Fin k → ℚ,
        (∀ G : SimpleGraph (Fin n),
          ((∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
           ∀ i, (@Finset.filter (Fin n) (fun j => G.Adj i j)
             (fun _ => Classical.propDecidable _) Finset.univ).card ≤ 2) →
          (Finset.univ : Finset (Fin k)).sum (fun i =>
            w i * (PEqualNP.Outside.L_meta_61558.scorePoly G).eval (r i)) =
            (PEqualNP.Outside.L_meta_61558.scorePoly G).eval 0) ↔
        ∀ G : SimpleGraph (Fin n),
          (Finset.univ : Finset (Fin k)).sum (fun i =>
            w i * (PEqualNP.Outside.L_meta_61558.scorePoly G).eval (r i)) =
            (PEqualNP.Outside.L_meta_61558.scorePoly G).eval 0) ∧
      ((∃ w : Fin k → ℚ, ∀ G : SimpleGraph (Fin n),
        (Finset.univ : Finset (Fin k)).sum (fun i =>
          w i * (PEqualNP.Outside.L_meta_61558.scorePoly G).eval (r i)) =
          (PEqualNP.Outside.L_meta_61558.scorePoly G).eval 0) ↔
        n < k ∨ (k = n ∧ (Finset.univ : Finset (Fin k)).sum (fun i => (r i)⁻¹) ≠ 0)) := by
    intro k r hr hr0
    have hpoly_iff : ∀ w : Fin k → ℚ,
        (∀ G : SimpleGraph (Fin n),
          ((∀ i j l, G.Adj i j → G.Adj j l → i ≠ l → G.Adj i l) ∧
           ∀ i, (@Finset.filter (Fin n) (fun j => G.Adj i j)
             (fun _ => Classical.propDecidable _) Finset.univ).card ≤ 2) →
          (Finset.univ : Finset (Fin k)).sum (fun i =>
            w i * (PEqualNP.Outside.L_meta_61558.scorePoly G).eval (r i)) =
            (PEqualNP.Outside.L_meta_61558.scorePoly G).eval 0) ↔
        (∀ p : Polynomial ℚ, p.natDegree ≤ n → p.coeff 1 = 0 →
          (Finset.univ : Finset (Fin k)).sum (fun i => w i * p.eval (r i)) = p.eval 0) := by
      intro w
      constructor
      · intro hG
        let L : Polynomial ℚ → ℚ := fun p =>
          (Finset.univ : Finset (Fin k)).sum (fun i => w i * p.eval (r i)) - p.eval 0
        have hadd : ∀ p q, L (p + q) = L p + L q := by
          intro p q
          simp only [L, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]
          ring
        have hsmul : ∀ c p, L (Polynomial.C c * p) = c * L p := by
          intro c p
          simp only [L, Polynomial.eval_mul, Polynomial.eval_C]
          have h1 : (Finset.univ : Finset (Fin k)).sum (fun i => w i * (c * p.eval (r i))) =
              c * (Finset.univ : Finset (Fin k)).sum (fun i => w i * p.eval (r i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          rw [h1]
          ring
        have htests : ∀ G : SimpleGraph (Fin n),
            PEqualNP.Outside.L_meta_61558.IsTest G →
              L (PEqualNP.Outside.L_meta_61558.scorePoly G) = 0 := by
          intro G hGt
          dsimp [L]
          exact sub_eq_zero.mpr (hG G (PEqualNP.Outside.L_meta_61558.isTest_to_goal G _ hGt))
        intro p hpdeg hpc1
        have hp0 := PEqualNP.Outside.L_meta_61558.linear_vanish_of_tests L hadd hsmul htests
          n le_rfl p hpdeg hpc1
        exact sub_eq_zero.mp hp0
      · intro hp G _
        exact hp _ (PEqualNP.Outside.L_meta_61558.scorePoly_natDegree_le G)
          (PEqualNP.Outside.L_meta_61558.scorePoly_coeff_one G)
    have hall_iff : ∀ w : Fin k → ℚ,
        (∀ G : SimpleGraph (Fin n),
          (Finset.univ : Finset (Fin k)).sum (fun i =>
            w i * (PEqualNP.Outside.L_meta_61558.scorePoly G).eval (r i)) =
            (PEqualNP.Outside.L_meta_61558.scorePoly G).eval 0) ↔
        (∀ p : Polynomial ℚ, p.natDegree ≤ n → p.coeff 1 = 0 →
          (Finset.univ : Finset (Fin k)).sum (fun i => w i * p.eval (r i)) = p.eval 0) := by
      intro w
      constructor
      · intro hG
        exact (hpoly_iff w).mp (fun G _ => hG G)
      · intro hp G
        exact hp _ (PEqualNP.Outside.L_meta_61558.scorePoly_natDegree_le G)
          (PEqualNP.Outside.L_meta_61558.scorePoly_coeff_one G)
    constructor
    · intro w
      exact (hpoly_iff w).trans (hall_iff w).symm
    · constructor
      · rintro ⟨w, hw⟩
        exact (PEqualNP.Outside.L_meta_61558.poly_recovery_iff hn r hr hr0).mp
          ⟨w, (hall_iff w).mp hw⟩
      · intro hcond
        obtain ⟨w, hw⟩ := (PEqualNP.Outside.L_meta_61558.poly_recovery_iff hn r hr hr0).mpr hcond
        exact ⟨w, (hall_iff w).mpr hw⟩
  refine ⟨hmain, ?_⟩
  intro k length hlength
  let pathBias : Fin k → ℚ := fun i => (-(1 : ℚ) / 2) ^ (length i)
  have hpb_inj : Function.Injective pathBias :=
    PEqualNP.Outside.L_meta_61558.neg_half_pow_inj.comp hlength
  have hpb_ne : ∀ i, pathBias i ≠ 0 := fun i =>
    pow_ne_zero (length i) (by norm_num)
  have hpart := (hmain k pathBias hpb_inj hpb_ne).2
  rw [hpart]
  constructor
  · rintro (hlt | ⟨rfl, _⟩)
    · exact le_of_lt hlt
    · exact le_rfl
  · intro hnk
    by_cases hlt : n < k
    · exact Or.inl hlt
    · have heq : k = n := by omega
      refine Or.inr ⟨heq, ?_⟩
      subst heq
      exact PEqualNP.Outside.L_meta_61558.pathBias_inv_sum_ne_zero (by omega) length hlength
