import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.L_lib_7420

open scoped BigOperators

private def incidence (i j : ZMod 7) : Prop :=
  j - i = 0 ∨ j - i = 1 ∨ j - i = 3

private instance (i j : ZMod 7) : Decidable (incidence i j) :=
  inferInstanceAs (Decidable (j - i = 0 ∨ j - i = 1 ∨ j - i = 3))

private def kept (t : Fin 4) (i j : ZMod 7) : Bool :=
  !(match t.val with
    | 0 => (i == 2 && j == 3) || (i == 6 && j == 2)
    | 1 => (i == 0 && j == 3) || (i == 3 && j == 6) || (i == 5 && j == 1)
    | 2 => i == 4 && j == 0
    | _ => (i == 2 && j == 5) || (i == 4 && j == 4))

private def bitWeight (b : Bool) : ℕ := if b then 1 else 0

private def sumPerm {n : ℕ} (A : Fin n → Fin n → ℕ) : ℕ :=
  ∑ π : Equiv.Perm (Fin n), ∏ a, A a (π a)

-- Expand along the first row, skipping the terms with a zero entry.
private def recCount : (n : ℕ) → (Fin n → Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, A => (List.ofFn fun j : Fin (n + 1) =>
      if A 0 j = 0 then 0 else A 0 j * recCount n (fun a b => A a.succ (j.succAbove b))).sum

private lemma sumList_eq (n : ℕ) (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ j, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private lemma sumPerm_step (n : ℕ) (A : Fin (n + 2) → Fin (n + 2) → ℕ) :
    sumPerm A = ∑ j : Fin (n + 2), A 0 j * sumPerm (fun a b : Fin (n + 1) =>
      A a.succ (j.succAbove b)) := by
  unfold sumPerm
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp (fun π => ∏ a, A a (π a)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]

private lemma recCount_eq (n : ℕ) (A : Fin n → Fin n → ℕ) :
    recCount n A = sumPerm A := by
  induction n with
  | zero => simp [recCount, sumPerm]
  | succ n ih =>
    rw [recCount, sumList_eq]
    calc
      _ = ∑ j : Fin (n + 1), A 0 j * sumPerm (fun a b : Fin n =>
          A a.succ (j.succAbove b)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ih]
        split
        · rename_i h
          rw [h, zero_mul]
        · rfl
      _ = _ := by
        cases n with
        | zero => simp [sumPerm]
        | succ n => exact (sumPerm_step n A).symm

private lemma count_matches {n : ℕ} (R C : Fin n → ZMod 7) :
    recCount n (fun a b => if incidence (R a) (C b) then 1 else 0) =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => ∀ a, incidence (R a) (C (π a)))).card := by
  rw [recCount_eq, sumPerm]
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one, Finset.sum_boole, Nat.cast_id]

private lemma det_eq_count {n : ℕ} (A : Fin n → Fin n → ℕ) :
    Matrix.det (Matrix.of (fun a b => (A a b : ZMod 2))) = (recCount n A : ZMod 2) := by
  rw [recCount_eq, sumPerm, Nat.cast_sum, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro π _
  rw [Nat.cast_prod]
  have hsign : (↑(↑(Equiv.Perm.sign π) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · rw [h]
      simp
    · rw [h]
      decide
  simp only [hsign, one_mul, Matrix.transpose_apply, Matrix.of_apply]

private lemma count_reindex {n : ℕ} (A : Fin n → Fin n → ℕ)
    (p q : Equiv.Perm (Fin n)) :
    recCount n (fun a b => A (p a) (q b)) = recCount n A := by
  simp only [recCount_eq, sumPerm]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    (Equiv.mulLeft q).trans (Equiv.mulRight p.symm)
  calc
    (∑ π : Equiv.Perm (Fin n), ∏ a, A (p a) (q (π a))) =
        ∑ π : Equiv.Perm (Fin n), ∏ a, A a ((e π) a) := by
      apply Finset.sum_congr rfl
      intro π _
      rw [← Equiv.prod_comp p (fun a => A a ((e π) a))]
      apply Finset.prod_congr rfl
      intro a _
      simp [e, Equiv.Perm.mul_apply]
    _ = _ := e.sum_comp (fun π => ∏ a, A a (π a))

private def label (i : Fin 7) : ZMod 7 := ZMod.finEquiv 7 i

private def entry (t : Option (Fin 4)) (i j : Fin 7) : ℕ :=
  if incidence (label i) (label j) then
    match t with
    | none => 1
    | some k => bitWeight (kept k (label i) (label j))
  else 0

private def pick (s : List (Fin 7)) {n : ℕ} (i : Fin n) : Fin 7 :=
  (s[i.val]?).getD 0

private def subsets : List (List (Fin 7)) := (List.finRange 7).sublists

private def tested (s t : List (Fin 7)) : Bool :=
  if s.length = t.length then
    let count := recCount s.length (fun a b => entry none (pick s a) (pick t b))
    if count = 1 ∨ count = 2 then
      (List.finRange 4).any (fun k =>
        recCount s.length (fun a b => entry (some k) (pick s a) (pick t b)) % 2 == 1)
    else true
  else true

private def testedBatch (ss : List (List (Fin 7))) : Bool :=
  ss.all (fun s => subsets.all (tested s))

-- Check eight row subsets at a time. Each batch checks all column subsets.

private lemma tested_0 : testedBatch (subsets.take 8) = true := by
  decide +kernel

private lemma tested_1 : testedBatch ((subsets.drop 8).take 8) = true := by
  decide +kernel

private lemma tested_2 : testedBatch ((subsets.drop 16).take 8) = true := by
  decide +kernel

private lemma tested_3 : testedBatch ((subsets.drop 24).take 8) = true := by
  decide +kernel

private lemma tested_4 : testedBatch ((subsets.drop 32).take 8) = true := by
  decide +kernel

private lemma tested_5 : testedBatch ((subsets.drop 40).take 8) = true := by
  decide +kernel

private lemma tested_6 : testedBatch ((subsets.drop 48).take 8) = true := by
  decide +kernel

private lemma tested_7 : testedBatch ((subsets.drop 56).take 8) = true := by
  decide +kernel

private lemma tested_8 : testedBatch ((subsets.drop 64).take 8) = true := by
  decide +kernel

private lemma tested_9 : testedBatch ((subsets.drop 72).take 8) = true := by
  decide +kernel

private lemma tested_10 : testedBatch ((subsets.drop 80).take 8) = true := by
  decide +kernel

private lemma tested_11 : testedBatch ((subsets.drop 88).take 8) = true := by
  decide +kernel

private lemma tested_12 : testedBatch ((subsets.drop 96).take 8) = true := by
  decide +kernel

private lemma tested_13 : testedBatch ((subsets.drop 104).take 8) = true := by
  decide +kernel

private lemma tested_14 : testedBatch ((subsets.drop 112).take 8) = true := by
  decide +kernel

private lemma tested_15 : testedBatch ((subsets.drop 120).take 8) = true := by
  decide +kernel

private lemma testedBatch_append (ss us : List (List (Fin 7))) :
    testedBatch (ss ++ us) = (testedBatch ss && testedBatch us) := by
  simp only [testedBatch, List.all_append]

private lemma tested_all : testedBatch subsets = true := by
  have h : subsets = subsets.take 8 ++
      (subsets.drop 8).take 8 ++ (subsets.drop 16).take 8 ++
      (subsets.drop 24).take 8 ++ (subsets.drop 32).take 8 ++
      (subsets.drop 40).take 8 ++ (subsets.drop 48).take 8 ++
      (subsets.drop 56).take 8 ++ (subsets.drop 64).take 8 ++
      (subsets.drop 72).take 8 ++ (subsets.drop 80).take 8 ++
      (subsets.drop 88).take 8 ++ (subsets.drop 96).take 8 ++
      (subsets.drop 104).take 8 ++ (subsets.drop 112).take 8 ++
      (subsets.drop 120).take 8 := by decide +kernel
  rw [h]
  simp only [testedBatch_append, tested_0, tested_1, tested_2, tested_3, tested_4, tested_5,
    tested_6, tested_7, tested_8, tested_9, tested_10, tested_11, tested_12, tested_13,
    tested_14, tested_15, Bool.and_self]

private lemma sort_mem (s : Finset (Fin 7)) : s.sort ∈ subsets := by
  apply List.mem_sublists.mpr
  have hsub : List.Sublist ((List.finRange 7).filter (fun i => decide (i ∈ s)))
      (List.finRange 7) := by
    apply List.filter_sublist
  have hsort : s.sort = (List.finRange 7).filter (fun i => decide (i ∈ s)) := by
    apply List.Pairwise.eq_of_mem_iff s.sortedLT_sort.pairwise
      ((List.sortedLT_finRange 7).pairwise.sublist hsub)
    intro i
    simp
  rw [hsort]
  exact hsub

private lemma normalize {n : ℕ} (R : Fin n → Fin 7) (hR : Function.Injective R) :
    ∃ s ∈ subsets, ∃ p : Equiv.Perm (Fin n), s.length = n ∧
      ∀ a, R (p a) = pick s a := by
  let S := Finset.univ.image R
  have hs : S.card = n := by
    simp [S, Finset.card_image_of_injective _ hR]
  let f : Fin n → S := fun a => ⟨R a, by simp [S]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact hR (congrArg Subtype.val h)
    · intro i
      obtain ⟨a, -, ha⟩ := Finset.mem_image.mp i.property
      exact ⟨a, Subtype.ext ha⟩
  let e := Equiv.ofBijective f hf
  let o := S.orderIsoOfFin hs
  refine ⟨S.sort, sort_mem S, o.toEquiv.trans e.symm, (S.length_sort _).trans hs, ?_⟩
  intro a
  change (↑(e (e.symm (o a))) : Fin 7) = pick S.sort a
  rw [e.apply_symm_apply]
  change S.orderEmbOfFin hs a = _
  rw [Finset.orderEmbOfFin_apply, pick, List.getElem?_eq_getElem (by
    rw [Finset.length_sort, hs]
    exact a.isLt)]
  rfl

private lemma from_lists {n : ℕ} (s u : List (Fin 7)) (hs : s ∈ subsets) (hu : u ∈ subsets)
    (hsl : s.length = n) (hul : u.length = n)
    (hcount : recCount n (fun a b => entry none (pick s a) (pick u b)) = 1 ∨
      recCount n (fun a b => entry none (pick s a) (pick u b)) = 2) :
    ∃ k : Fin 4, recCount n (fun a b => entry (some k) (pick s a) (pick u b)) % 2 = 1 := by
  subst n
  have hrows : subsets.all (tested s) = true := List.all_eq_true.mp tested_all s hs
  have h := List.all_eq_true.mp hrows u hu
  simp only [tested, if_pos hul.symm, if_pos hcount] at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  exact ⟨k, beq_iff_eq.mp hk⟩

private lemma arbitrary_minors {n : ℕ} (R C : Fin n → Fin 7)
    (hR : Function.Injective R) (hC : Function.Injective C)
    (hcount : recCount n (fun a b => entry none (R a) (C b)) = 1 ∨
      recCount n (fun a b => entry none (R a) (C b)) = 2) :
    ∃ k : Fin 4, recCount n (fun a b => entry (some k) (R a) (C b)) % 2 = 1 := by
  obtain ⟨s, hs, p, hsl, hp⟩ := normalize R hR
  obtain ⟨u, hu, q, hul, hq⟩ := normalize C hC
  have hperm (w : Option (Fin 4)) :
      recCount n (fun a b => entry w (pick s a) (pick u b)) =
        recCount n (fun a b => entry w (R a) (C b)) := by
    simp_rw [← hp, ← hq]
    exact count_reindex (fun a b => entry w (R a) (C b)) p q
  rw [← hperm none] at hcount
  obtain ⟨k, hk⟩ := from_lists s u hs hu hsl hul hcount
  exact ⟨k, by rwa [hperm (some k)] at hk⟩

end PEqualNP.Outside.L_lib_7420

theorem PEqualNP.Outside.L_lib_7420 : (
let fano : ZMod 7 → ZMod 7 → Prop := fun i j =>
  j - i = 0 ∨ j - i = 1 ∨ j - i = 3
let minorCount : ∀ (r : ℕ), (Fin r → ZMod 7) → (Fin r → ZMod 7) → ℕ := fun r R C =>
  ((Finset.univ : Finset (Equiv.Perm (Fin r))).filter (fun π =>
    ∀ a : Fin r, fano (R a) (C (π a)))).card
∃ eval : Fin 4 → ZMod 7 → ZMod 7 → ZMod 2,
  ∀ (r : ℕ) (R C : Fin r → ZMod 7),
    Function.Injective R → Function.Injective C →
    (minorCount r R C = 1 ∨ minorCount r R C = 2) →
    ∃ t : Fin 4,
      Matrix.det (Matrix.of (fun a b : Fin r =>
        if fano (R a) (C b) then eval t (R a) (C b) else (0 : ZMod 2))) = 1
) := by
  open PEqualNP.Outside.L_lib_7420 in
  refine ⟨fun t i j => (bitWeight (kept t i j) : ZMod 2), ?_⟩
  intro r R C hR hC hcount
  let R' : Fin r → Fin 7 := fun a => (ZMod.finEquiv 7).symm (R a)
  let C' : Fin r → Fin 7 := fun b => (ZMod.finEquiv 7).symm (C b)
  have hrow (a) : label (R' a) = R a := (ZMod.finEquiv 7).apply_symm_apply (R a)
  have hcol (b) : label (C' b) = C b := (ZMod.finEquiv 7).apply_symm_apply (C b)
  have hab :
      recCount r (fun a b => entry none (R' a) (C' b)) = 1 ∨
        recCount r (fun a b => entry none (R' a) (C' b)) = 2 := by
    simp only [entry, hrow, hcol, count_matches]
    exact hcount
  obtain ⟨k, hk⟩ := arbitrary_minors R' C' ((ZMod.finEquiv 7).symm.injective.comp hR)
    ((ZMod.finEquiv 7).symm.injective.comp hC) hab
  refine ⟨k, ?_⟩
  have hcast : (recCount r (fun a b => entry (some k) (R' a) (C' b)) : ZMod 2) = 1 := by
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast]
    exact hk
  rw [← det_eq_count] at hcast
  convert hcast using 2
  funext a b
  simp only [entry, hrow, hcol, apply_ite (fun n : ℕ => (n : ZMod 2)), Nat.cast_zero,
    incidence, Matrix.of_apply]
