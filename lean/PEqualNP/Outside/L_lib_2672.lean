import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2672_aux

open Classical

def Host (k l r : ℕ) (g : Finset (Fin k) → ℕ) : Prop :=
  ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
    ∀ X : Finset (Fin k),
      let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
        ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
      let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
      (∃ A B, legal A B ∧ cost A B + g X = c) ∧
        ∀ A B, legal A B → c ≤ cost A B + g X

noncomputable def gFun {k m H : ℕ} (T : Fin m → Finset (Fin k))
    (v : Fin m → Fin H) (X : Finset (Fin k)) : ℕ :=
  ∑ j : Fin m, if T j ⊆ X then (v j).val + 1 else 0

-- Part 1: Sufficiency (k <= l and m <= l + r -> Host k l r (gFun T v))

private lemma host_of_fits {k m H l r : ℕ} (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T)
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (hT_sing : ∀ i : Fin k, ∃ j, T j = {i})
    (v : Fin m → Fin H) (hkl : k ≤ l) (hmlr : m ≤ l + r) :
    Host k l r (gFun T v) := by
  choose idx hidx using hT_sing
  have hidx_inj : Function.Injective idx := by
    intro i1 i2 heq
    have h1 : ({i1} : Finset (Fin k)) = {i2} := by
      rw [← hidx i1, ← hidx i2, heq]
    exact Finset.singleton_injective h1
  let Singles : Finset (Fin m) := Finset.univ.image idx
  let Pairs : Finset (Fin m) := Finset.univ \ Singles
  have hSingles_card : Singles.card = k := by
    rw [Finset.card_image_of_injective _ hidx_inj]
    simp
  have hPairs_card : Pairs.card = m - k := by
    rw [Finset.card_sdiff]
    simp [hSingles_card]
  have hPairs_card2 : ∀ j ∈ Pairs, (T j).card = 2 := by
    intro j hj
    rcases hT_card j with h1 | h2
    · exfalso
      rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
      have hjeq : j = idx i := hT_inj (by rw [hi, hidx i])
      have hmem : j ∈ Singles := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hjeq.symm⟩
      exact (Finset.mem_sdiff.mp hj).2 hmem
    · exact h2
  have hPairs_le : Pairs.card ≤ (l - k) + r := by omega
  let eP : {j : Fin m // j ∈ Pairs} ≃ Fin Pairs.card := Pairs.equivFin
  let leftPair : Fin l → Option (Fin m) := fun x =>
    if hx : k ≤ x.val ∧ x.val - k < Pairs.card then
      some (eP.symm ⟨x.val - k, hx.2⟩).1
    else
      none
  let rightPair : Fin r → Option (Fin m) := fun h =>
    if hh : (l - k) + h.val < Pairs.card then
      some (eP.symm ⟨(l - k) + h.val, hh⟩).1
    else
      none
  let PL : Finset (Fin m) := Pairs.filter (fun j => ∃ x : Fin l, leftPair x = some j)
  let PR : Finset (Fin m) := Pairs.filter (fun j => ∃ h : Fin r, rightPair h = some j)
  have hPL_iff : ∀ j (hj : j ∈ Pairs), j ∈ PL ↔ (eP ⟨j, hj⟩).val < l - k := by
    intro j hj
    simp only [PL, Finset.mem_filter, hj, true_and]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hcond : k ≤ x.val ∧ x.val - k < Pairs.card
      · simp only [leftPair, dif_pos hcond] at hx
        have hsub : (eP.symm ⟨x.val - k, hcond.2⟩) = ⟨j, hj⟩ :=
          Subtype.ext (Option.some.inj hx)
        have hval : (eP ⟨j, hj⟩).val = x.val - k := by
          have := congrArg eP hsub
          simp only [Equiv.apply_symm_apply] at this
          exact (congrArg Fin.val this).symm
        omega
      · simp only [leftPair, dif_neg hcond] at hx
        cases hx
    · intro hlt
      let pos := (eP ⟨j, hj⟩).val
      have hpos_lt : pos < Pairs.card := (eP ⟨j, hj⟩).isLt
      let x : Fin l := ⟨k + pos, by omega⟩
      refine ⟨x, ?_⟩
      have hcond : k ≤ x.val ∧ x.val - k < Pairs.card := by
        dsimp only [x]
        omega
      simp only [leftPair, dif_pos hcond]
      congr 1
      have hfin : (⟨x.val - k, hcond.2⟩ : Fin Pairs.card) = eP ⟨j, hj⟩ := by
        apply Fin.ext
        dsimp only [x, pos]
        omega
      rw [hfin]
      exact congrArg Subtype.val (eP.symm_apply_apply ⟨j, hj⟩)
  have hPR_iff : ∀ j (hj : j ∈ Pairs), j ∈ PR ↔ l - k ≤ (eP ⟨j, hj⟩).val := by
    intro j hj
    simp only [PR, Finset.mem_filter, hj, true_and]
    constructor
    · rintro ⟨h, hh⟩
      by_cases hcond : (l - k) + h.val < Pairs.card
      · simp only [rightPair, dif_pos hcond] at hh
        have hsub : (eP.symm ⟨(l - k) + h.val, hcond⟩) = ⟨j, hj⟩ :=
          Subtype.ext (Option.some.inj hh)
        have hval : (eP ⟨j, hj⟩).val = (l - k) + h.val := by
          have := congrArg eP hsub
          simp only [Equiv.apply_symm_apply] at this
          exact (congrArg Fin.val this).symm
        omega
      · simp only [rightPair, dif_neg hcond] at hh
        cases hh
    · intro hge
      let pos := (eP ⟨j, hj⟩).val
      have hpos_lt : pos < Pairs.card := (eP ⟨j, hj⟩).isLt
      let h : Fin r := ⟨pos - (l - k), by omega⟩
      refine ⟨h, ?_⟩
      have hcond : (l - k) + h.val < Pairs.card := by
        dsimp only [h]
        omega
      simp only [rightPair, dif_pos hcond]
      congr 1
      have hfin : (⟨(l - k) + h.val, hcond⟩ : Fin Pairs.card) = eP ⟨j, hj⟩ := by
        apply Fin.ext
        dsimp only [h, pos]
        omega
      rw [hfin]
      exact congrArg Subtype.val (eP.symm_apply_apply ⟨j, hj⟩)
  have hPL_PR_disj : Disjoint PL PR := by
    rw [Finset.disjoint_left]
    intro j hL hR
    have hj : j ∈ Pairs := (Finset.mem_filter.mp hL).1
    have h1 := (hPL_iff j hj).mp hL
    have h2 := (hPR_iff j hj).mp hR
    omega
  have hPL_PR_union : PL ∪ PR = Pairs := by
    ext j
    simp only [Finset.mem_union]
    constructor
    · rintro (hL | hR)
      · exact (Finset.mem_filter.mp hL).1
      · exact (Finset.mem_filter.mp hR).1
    · intro hj
      by_cases hlt : (eP ⟨j, hj⟩).val < l - k
      · exact Or.inl ((hPL_iff j hj).mpr hlt)
      · exact Or.inr ((hPR_iff j hj).mpr (by omega))
  have hleft_inj : ∀ x1 x2 : Fin l, ∀ j : Fin m,
      leftPair x1 = some j → leftPair x2 = some j → x1 = x2 := by
    intro x1 x2 j h1 h2
    by_cases hc1 : k ≤ x1.val ∧ x1.val - k < Pairs.card
    · by_cases hc2 : k ≤ x2.val ∧ x2.val - k < Pairs.card
      · simp only [leftPair, dif_pos hc1] at h1
        simp only [leftPair, dif_pos hc2] at h2
        have heq : (eP.symm ⟨x1.val - k, hc1.2⟩) = (eP.symm ⟨x2.val - k, hc2.2⟩) :=
          Subtype.ext ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        have hfin := eP.symm.injective heq
        have hval : x1.val - k = x2.val - k := congrArg Fin.val hfin
        exact Fin.ext (by omega)
      · simp only [leftPair, dif_neg hc2] at h2
        cases h2
    · simp only [leftPair, dif_neg hc1] at h1
      cases h1
  have hright_inj : ∀ h1 h2 : Fin r, ∀ j : Fin m,
      rightPair h1 = some j → rightPair h2 = some j → h1 = h2 := by
    intro h1 h2 j he1 he2
    by_cases hc1 : (l - k) + h1.val < Pairs.card
    · by_cases hc2 : (l - k) + h2.val < Pairs.card
      · simp only [rightPair, dif_pos hc1] at he1
        simp only [rightPair, dif_pos hc2] at he2
        have heq : (eP.symm ⟨(l - k) + h1.val, hc1⟩) = (eP.symm ⟨(l - k) + h2.val, hc2⟩) :=
          Subtype.ext ((Option.some.inj he1).trans (Option.some.inj he2).symm)
        have hfin := eP.symm.injective heq
        have hval : (l - k) + h1.val = (l - k) + h2.val := congrArg Fin.val hfin
        exact Fin.ext (by omega)
      · simp only [rightPair, dif_neg hc2] at he2
        cases he2
    · simp only [rightPair, dif_neg hc1] at he1
      cases he1
  let val : Fin m → ℕ := fun j => (v j).val + 1
  let portV : Fin k → Fin l := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hkl⟩
  let u : Fin l → ℕ := fun x =>
    if hx : x.val < k then
      val (idx ⟨x.val, hx⟩) + ∑ j ∈ PR, if (⟨x.val, hx⟩ : Fin k) ∈ T j then val j else 0
    else
      match leftPair x with
      | some j => val j
      | none => 0
  let w : Fin r → ℕ := fun h =>
    match rightPair h with
    | some j => val j
    | none => 0
  let E : Finset (Fin l × (Fin k ⊕ Fin r)) :=
    Finset.univ.filter (fun e =>
      e.2.elim
        (fun i => e.1.val = i.val ∨ (match leftPair e.1 with | some j => i ∈ T j | none => False))
        (fun h => ∃ hi : e.1.val < k, match rightPair h with
          | some j => (⟨e.1.val, hi⟩ : Fin k) ∈ T j
          | none => False))
  let c : ℕ := (∑ j : Fin m, val j) + ∑ j ∈ PR, val j
  have hdecomp_m : ∀ f : Fin m → ℕ,
      (∑ j : Fin m, f j) = (∑ i : Fin k, f (idx i)) + (∑ j ∈ PL, f j) + ∑ j ∈ PR, f j := by
    intro f
    have h1 : (∑ j : Fin m, f j) = (∑ j ∈ Singles, f j) + ∑ j ∈ Pairs, f j := by
      have hu : Singles ∪ Pairs = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hd : Disjoint Singles Pairs := Finset.disjoint_sdiff
      rw [← hu, Finset.sum_union hd]
    have h2 : ∑ j ∈ Singles, f j = ∑ i : Fin k, f (idx i) :=
      Finset.sum_image (fun x _ y _ h => hidx_inj h)
    have h3 : ∑ j ∈ Pairs, f j = (∑ j ∈ PL, f j) + ∑ j ∈ PR, f j := by
      rw [← hPL_PR_union, Finset.sum_union hPL_PR_disj]
    omega
  have hcost_decomp : ∀ (A : Finset (Fin l)) (B : Finset (Fin r)),
      A.sum u + B.sum w =
        (∑ i : Fin k, if portV i ∈ A then val (idx i) else 0) +
        (∑ j ∈ PL, if ∃ x ∈ A, leftPair x = some j then val j else 0) +
        ∑ j ∈ PR, val j * (((T j).filter (fun i => portV i ∈ A)).card +
          if ∃ h ∈ B, rightPair h = some j then 1 else 0) := by
    intro A B
    have hA_split : A.sum u =
        (A.filter (fun x => x.val < k)).sum u + (A.filter (fun x => ¬ x.val < k)).sum u := by
      have hd : Disjoint (A.filter (fun x => x.val < k)) (A.filter (fun x => ¬ x.val < k)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : A.filter (fun x => x.val < k) ∪ A.filter (fun x => ¬ x.val < k) = A := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : x.val < k <;> tauto
      rw [← Finset.sum_union hd, hu]
    have hA_low : (A.filter (fun x => x.val < k)).sum u =
        (∑ i : Fin k, if portV i ∈ A then val (idx i) else 0) +
        ∑ j ∈ PR, val j * ((T j).filter (fun i => portV i ∈ A)).card := by
      have hbij :
          (A.filter (fun x => x.val < k)).sum u =
            ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => portV i ∈ A), u (portV i) := by
        symm
        refine Finset.sum_bij (fun i _ => portV i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨hi.2, i.isLt⟩
        · intro i1 _ i2 _ heq
          exact Fin.ext (congrArg (fun x : Fin l => x.val) heq)
        · intro x hx
          rw [Finset.mem_filter] at hx
          refine ⟨⟨x.val, hx.2⟩, ?_, Fin.ext rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by convert hx.1⟩
        · intro _ _
          rfl
      rw [hbij, Finset.sum_filter]
      have hexp :
          ∑ i : Fin k, (if portV i ∈ A then u (portV i) else 0) =
            (∑ i : Fin k, if portV i ∈ A then val (idx i) else 0) +
            ∑ i : Fin k, ∑ j ∈ PR, if portV i ∈ A ∧ i ∈ T j then val j else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hu_port : u (portV i) = val (idx i) + ∑ j ∈ PR, if i ∈ T j then val j else 0 := by
          dsimp only [u, portV]
          rw [dif_pos i.isLt]
        by_cases hA : portV i ∈ A
        · simp only [hA, ↓reduceIte, true_and, hu_port]
        · simp only [hA, ↓reduceIte, false_and, zero_add]
          symm
          exact Finset.sum_eq_zero (fun _ _ => rfl)
      rw [hexp]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hcard :
          ∑ i : Fin k, (if portV i ∈ A ∧ i ∈ T j then val j else 0) =
            ((T j).filter (fun i => portV i ∈ A)).sum (fun _ => val j) := by
        have hf : (T j).filter (fun i => portV i ∈ A) =
            Finset.univ.filter (fun i : Fin k => portV i ∈ A ∧ i ∈ T j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [hf, Finset.sum_filter]
      rw [hcard, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hA_high : (A.filter (fun x => ¬ x.val < k)).sum u =
        ∑ j ∈ PL, if ∃ x ∈ A, leftPair x = some j then val j else 0 := by
      rw [← Finset.sum_filter]
      have hsub_A : (A.filter (fun x => ¬ x.val < k)).sum u =
          ((A.filter (fun x => ¬ x.val < k)).filter (fun x => (leftPair x).isSome)).sum u := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro x hx hnot
        rw [Finset.mem_filter] at hx
        have hnone : leftPair x = none := by
          cases hlp : leftPair x with
          | none => rfl
          | some j =>
              exfalso
              exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr hx, by simp [hlp]⟩)
        simp only [u, dif_neg hx.2, hnone]
      rw [hsub_A]
      refine Finset.sum_bij (fun x hx => Option.get (leftPair x) (Finset.mem_filter.mp hx).2) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxA : x ∈ A := (Finset.mem_filter.mp hx.1).1
        have hsome : leftPair x = some (Option.get (leftPair x) hx.2) := (Option.some_get hx.2).symm
        have hcond : k ≤ x.val ∧ x.val - k < Pairs.card := by
          by_contra hc
          simp only [leftPair, dif_neg hc] at hsome
          cases hsome
        have hjP : Option.get (leftPair x) hx.2 ∈ Pairs := by
          simp only [leftPair, dif_pos hcond]
          exact (eP.symm ⟨x.val - k, hcond.2⟩).2
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨hjP, ⟨x, hsome⟩⟩, ⟨x, hxA, hsome⟩⟩
      · intro x1 hx1 x2 hx2 heq
        have h1 : leftPair x1 = some (Option.get (leftPair x1) (Finset.mem_filter.mp hx1).2) :=
          (Option.some_get _).symm
        have h2 : leftPair x2 = some (Option.get (leftPair x2) (Finset.mem_filter.mp hx2).2) :=
          (Option.some_get _).symm
        rw [heq] at h1
        exact hleft_inj x1 x2 _ h1 h2
      · intro j hj
        rw [Finset.mem_filter] at hj
        rcases hj.2 with ⟨x, hxA, hxj⟩
        have hxk : ¬ x.val < k := by
          by_contra hlt
          have hcond : ¬ (k ≤ x.val ∧ x.val - k < Pairs.card) := by omega
          simp only [leftPair, dif_neg hcond] at hxj
          cases hxj
        refine ⟨x, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_filter.mpr ⟨hxA, hxk⟩, by simp [hxj]⟩
        · simp [hxj]
      · intro x hx
        have hx2 := (Finset.mem_filter.mp hx).2
        have hxk := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
        have hsome : leftPair x = some (Option.get (leftPair x) hx2) := (Option.some_get hx2).symm
        generalize hj : Option.get (leftPair x) hx2 = j
        rw [hj] at hsome
        change (if hx' : x.val < k then _ else match leftPair x with | some j => val j | none => 0) = val j
        rw [dif_neg hxk, hsome]
    have hB_sum : B.sum w =
        ∑ j ∈ PR, if ∃ h ∈ B, rightPair h = some j then val j else 0 := by
      rw [← Finset.sum_filter]
      have hsub_B : B.sum w = (B.filter (fun h => (rightPair h).isSome)).sum w := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro h hh hnot
        have hnone : rightPair h = none := by
          cases hrp : rightPair h with
          | none => rfl
          | some j =>
              exfalso
              exact hnot (Finset.mem_filter.mpr ⟨hh, by simp [hrp]⟩)
        simp only [w, hnone]
      rw [hsub_B]
      refine Finset.sum_bij (fun h hh => Option.get (rightPair h) (Finset.mem_filter.mp hh).2) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh
        have hsome : rightPair h = some (Option.get (rightPair h) hh.2) := (Option.some_get hh.2).symm
        have hcond : (l - k) + h.val < Pairs.card := by
          by_contra hc
          simp only [rightPair, dif_neg hc] at hsome
          cases hsome
        have hjP : Option.get (rightPair h) hh.2 ∈ Pairs := by
          simp only [rightPair, dif_pos hcond]
          exact (eP.symm ⟨(l - k) + h.val, hcond⟩).2
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_filter.mpr ⟨hjP, ⟨h, hsome⟩⟩, ⟨h, hh.1, hsome⟩⟩
      · intro h1 hh1 h2 hh2 heq
        have he1 : rightPair h1 = some (Option.get (rightPair h1) (Finset.mem_filter.mp hh1).2) :=
          (Option.some_get _).symm
        have he2 : rightPair h2 = some (Option.get (rightPair h2) (Finset.mem_filter.mp hh2).2) :=
          (Option.some_get _).symm
        rw [heq] at he1
        exact hright_inj h1 h2 _ he1 he2
      · intro j hj
        rw [Finset.mem_filter] at hj
        rcases hj.2 with ⟨h, hhB, hhj⟩
        refine ⟨h, ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨hhB, by simp [hhj]⟩
        · simp [hhj]
      · intro h hh
        have hh2 := (Finset.mem_filter.mp hh).2
        have hsome : rightPair h = some (Option.get (rightPair h) hh2) := (Option.some_get hh2).symm
        generalize hj : Option.get (rightPair h) hh2 = j
        rw [hj] at hsome
        change (match rightPair h with | some j => val j | none => 0) = val j
        rw [hsome]
    have hPR_comb :
        (∑ j ∈ PR, val j * ((T j).filter (fun i => portV i ∈ A)).card) +
        (∑ j ∈ PR, if ∃ h ∈ B, rightPair h = some j then val j else 0) =
        ∑ j ∈ PR, val j * (((T j).filter (fun i => portV i ∈ A)).card +
          if ∃ h ∈ B, rightPair h = some j then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      by_cases hb : ∃ h ∈ B, rightPair h = some j <;> simp [hb, Nat.mul_add]
    rw [hA_split, hA_low, hA_high, hB_sum]
    omega
  refine ⟨E, u, w, c, ?_⟩
  intro X
  have hg_decomp : gFun T v X =
      (∑ i : Fin k, if i ∈ X then val (idx i) else 0) +
      (∑ j ∈ PL, if T j ⊆ X then val j else 0) +
      ∑ j ∈ PR, if T j ⊆ X then val j else 0 := by
    unfold gFun
    have h := hdecomp_m (fun j => if T j ⊆ X then val j else 0)
    rw [h]
    congr 2
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hidx i]
    by_cases hi : i ∈ X <;> simp [hi]
  have hc_decomp : c =
      (∑ i : Fin k, val (idx i)) + (∑ j ∈ PL, val j) + ∑ j ∈ PR, val j * 2 := by
    dsimp only [c]
    rw [hdecomp_m val]
    have h2 : (∑ j ∈ PR, val j) + (∑ j ∈ PR, val j) = ∑ j ∈ PR, val j * 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j _
      omega
    omega
  constructor
  · -- Optimal witness (A0, B0)
    let A0 : Finset (Fin l) := Finset.univ.filter (fun x =>
      if hx : x.val < k then (⟨x.val, hx⟩ : Fin k) ∉ X
      else match leftPair x with | some j => ¬ T j ⊆ X | none => False)
    let B0 : Finset (Fin r) := Finset.univ.filter (fun h =>
      match rightPair h with | some j => (T j ∩ X).Nonempty | none => False)
    refine ⟨A0, B0, ?_, ?_⟩
    · intro e he
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases e with ⟨x, i | h⟩
      · simp only [Sum.elim_inl] at he ⊢
        by_cases hiX : i ∈ X
        · exact Or.inr hiX
        · left
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ x, ?_⟩
          rcases he with hval | hlp
          · have hxk : x.val < k := by omega
            rw [dif_pos hxk]
            have hieq : (⟨x.val, hxk⟩ : Fin k) = i := Fin.ext hval
            rwa [hieq]
          · cases hopt : leftPair x with
            | none => simp [hopt] at hlp
            | some j =>
                simp only [hopt] at hlp
                have hxk : ¬ x.val < k := by
                  by_contra hlt
                  have hc : ¬ (k ≤ x.val ∧ x.val - k < Pairs.card) := by omega
                  simp only [leftPair, dif_neg hc] at hopt
                  cases hopt
                simp only [dif_neg hxk]
                intro hsub
                exact hiX (hsub hlp)
      · simp only [Sum.elim_inr] at he ⊢
        rcases he with ⟨hxk, hrp⟩
        cases hopt : rightPair h with
        | none => simp [hopt] at hrp
        | some j =>
            simp only [hopt] at hrp
            by_cases hiX : (⟨x.val, hxk⟩ : Fin k) ∈ X
            · right
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ h, by simp only [hopt]; exact ⟨⟨x.val, hxk⟩, Finset.mem_inter.mpr ⟨hrp, hiX⟩⟩⟩
            · left
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ x, by rw [dif_pos hxk]; exact hiX⟩
    · dsimp only
      rw [hcost_decomp A0 B0, hg_decomp, hc_decomp]
      have h1 :
          (∑ i : Fin k, if portV i ∈ A0 then val (idx i) else 0) +
          (∑ i : Fin k, if i ∈ X then val (idx i) else 0) = ∑ i : Fin k, val (idx i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have hmem : portV i ∈ A0 ↔ i ∉ X := by
          simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, portV, dif_pos i.isLt, Fin.eta]
        by_cases hi : i ∈ X <;> simp [hmem, hi]
      have h2 :
          (∑ j ∈ PL, if ∃ x ∈ A0, leftPair x = some j then val j else 0) +
          (∑ j ∈ PL, if T j ⊆ X then val j else 0) = ∑ j ∈ PL, val j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hmem : (∃ x ∈ A0, leftPair x = some j) ↔ ¬ T j ⊆ X := by
          rcases (Finset.mem_filter.mp hj).2 with ⟨x0, hx0⟩
          have hx0k : ¬ x0.val < k := by
            by_contra hlt
            have hc : ¬ (k ≤ x0.val ∧ x0.val - k < Pairs.card) := by omega
            simp only [leftPair, dif_neg hc] at hx0
            cases hx0
          constructor
          · rintro ⟨x, hxA, hxj⟩
            have hxx : x = x0 := hleft_inj x x0 j hxj hx0
            subst hxx
            simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, dif_neg hx0k, hx0] at hxA
            exact hxA
          · intro hnsub
            refine ⟨x0, ?_, hx0⟩
            simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, dif_neg hx0k, hx0]
            exact hnsub
        by_cases hsub : T j ⊆ X <;> simp [hmem, hsub]
      have h3 :
          (∑ j ∈ PR, val j * (((T j).filter (fun i => portV i ∈ A0)).card +
            if ∃ h ∈ B0, rightPair h = some j then 1 else 0)) +
          (∑ j ∈ PR, if T j ⊆ X then val j else 0) = ∑ j ∈ PR, val j * 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjP : j ∈ Pairs := (Finset.mem_filter.mp hj).1
        have hcard2 : (T j).card = 2 := hPairs_card2 j hjP
        have hfilt_eq : (T j).filter (fun i => portV i ∈ A0) = T j \ X := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_sdiff, A0, Finset.mem_univ, true_and,
            portV, dif_pos i.isLt, Fin.eta]
        have hB_iff : (∃ h ∈ B0, rightPair h = some j) ↔ (T j ∩ X).Nonempty := by
          rcases (Finset.mem_filter.mp hj).2 with ⟨h0, hh0⟩
          constructor
          · rintro ⟨h, hhB, hhj⟩
            have hhh : h = h0 := hright_inj h h0 j hhj hh0
            subst hhh
            simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, hh0] at hhB
            exact hhB
          · intro hne
            refine ⟨h0, ?_, hh0⟩
            simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, hh0]
            exact hne
        have hpart : (T j \ X).card + (T j ∩ X).card = 2 := by
          rw [Finset.card_sdiff_add_card_inter, hcard2]
        rw [hfilt_eq]
        have hsub_iff : T j ⊆ X ↔ (T j ∩ X).card = 2 := by
          constructor
          · intro hsub
            rw [Finset.inter_eq_left.mpr hsub, hcard2]
          · intro hc2
            have heq : T j ∩ X = T j :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            rw [← heq]
            exact Finset.inter_subset_right
        have hne_iff : (T j ∩ X).Nonempty ↔ 0 < (T j ∩ X).card := Finset.card_pos.symm
        by_cases hsub : T j ⊆ X
        · have hc2 : (T j ∩ X).card = 2 := hsub_iff.mp hsub
          have hne : (T j ∩ X).Nonempty := hne_iff.mpr (by omega)
          rw [if_pos (hB_iff.mpr hne), if_pos hsub]
          have hs0 : (T j \ X).card = 0 := by omega
          rw [hs0]
          ring
        · have hc_lt : (T j ∩ X).card < 2 := by
            have := hsub_iff.not.mp hsub
            omega
          by_cases hne : (T j ∩ X).Nonempty
          · have hc1 : (T j ∩ X).card = 1 := by
              have := hne_iff.mp hne
              omega
            rw [if_pos (hB_iff.mpr hne), if_neg hsub]
            have hs1 : (T j \ X).card = 1 := by omega
            rw [hs1]
            ring
          · have hc0 : (T j ∩ X).card = 0 := by
              have := hne_iff.not.mp hne
              omega
            rw [if_neg (hB_iff.not.mpr hne), if_neg hsub]
            have hs2 : (T j \ X).card = 2 := by omega
            rw [hs2]
            ring
      omega
  · -- Lower bound for any legal (A, B)
    intro A B hleg
    dsimp only
    rw [hcost_decomp A B, hg_decomp, hc_decomp]
    have hport_cov : ∀ i : Fin k, portV i ∈ A ∨ i ∈ X := by
      intro i
      have he : (portV i, Sum.inl i) ∈ E := by
        simp [E, portV]
      have hcov := hleg (portV i, Sum.inl i) he
      simpa using hcov
    have h1 : ∑ i : Fin k, val (idx i) ≤
        (∑ i : Fin k, if portV i ∈ A then val (idx i) else 0) +
        (∑ i : Fin k, if i ∈ X then val (idx i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i _
      rcases hport_cov i with hA | hX
      · rw [if_pos hA]; omega
      · rw [if_pos hX]; omega
    have h2 : ∑ j ∈ PL, val j ≤
        (∑ j ∈ PL, if ∃ x ∈ A, leftPair x = some j then val j else 0) +
        (∑ j ∈ PL, if T j ⊆ X then val j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨x0, hx0⟩
      by_cases hxA : x0 ∈ A
      · rw [if_pos ⟨x0, hxA, hx0⟩]
        omega
      · have hsub : T j ⊆ X := by
          intro i hi
          have he : (x0, Sum.inl i) ∈ E := by
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl, hx0]
            exact Or.inr hi
          have hcov := hleg (x0, Sum.inl i) he
          simp only [Sum.elim_inl] at hcov
          exact hcov.resolve_left hxA
        rw [if_pos hsub]
        omega
    have h3 : ∑ j ∈ PR, val j * 2 ≤
        (∑ j ∈ PR, val j * (((T j).filter (fun i => portV i ∈ A)).card +
          if ∃ h ∈ B, rightPair h = some j then 1 else 0)) +
        (∑ j ∈ PR, if T j ⊆ X then val j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro j hj
      have hjP : j ∈ Pairs := (Finset.mem_filter.mp hj).1
      have hcard2 : (T j).card = 2 := hPairs_card2 j hjP
      rcases (Finset.mem_filter.mp hj).2 with ⟨h0, hh0⟩
      by_cases hB : ∃ h ∈ B, rightPair h = some j
      · rw [if_pos hB]
        by_cases hsub : T j ⊆ X
        · rw [if_pos hsub]
          have : val j * (((T j).filter (fun i => portV i ∈ A)).card + 1) + val j =
              val j * (((T j).filter (fun i => portV i ∈ A)).card + 2) := by ring
          rw [this]
          exact Nat.mul_le_mul_left _ (by omega)
        · rw [if_neg hsub, add_zero]
          have hex : ∃ i ∈ T j, i ∉ X := by
            by_contra hall
            push_neg at hall
            exact hsub hall
          rcases hex with ⟨i, hiT, hiX⟩
          have hiA : portV i ∈ A := (hport_cov i).resolve_right hiX
          have hpos : 1 ≤ ((T j).filter (fun i => portV i ∈ A)).card :=
            Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hiT, hiA⟩⟩
          exact Nat.mul_le_mul_left _ (by omega)
      · rw [if_neg hB, add_zero]
        have hh0B : h0 ∉ B := fun hmem => hB ⟨h0, hmem, hh0⟩
        have hall : (T j).filter (fun i => portV i ∈ A) = T j := by
          ext i
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hiT
          have he : (portV i, Sum.inr h0) ∈ E := by
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr]
            refine ⟨i.isLt, ?_⟩
            simp only [hh0, portV, Fin.eta]
            exact hiT
          have hcov := hleg (portV i, Sum.inr h0) he
          simp only [Sum.elim_inr] at hcov
          exact hcov.resolve_right hh0B
        rw [hall, hcard2]
        omega
    omega

-- Part 2: k <= l always holds when Host k l r (gFun T v)

private lemma le_left_of_host {k m H l r : ℕ} (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T)
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (hT_sing : ∀ i : Fin k, ∃ j, T j = {i})
    (v : Fin m → Fin H) (hhost : Host k l r (gFun T v)) :
    k ≤ l := by
  rcases hhost with ⟨E, u, w, c, hspec⟩
  have hg0 : gFun T v ∅ = 0 := by
    unfold gFun
    refine Finset.sum_eq_zero ?_
    intro j _
    have hne : ¬ T j ⊆ ∅ := by
      intro hsub
      have hc0 : (T j).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
      rcases hT_card j with h1 | h2 <;> omega
    rw [if_neg hne]
  have hgi_pos : ∀ i : Fin k, 0 < gFun T v {i} := by
    intro i
    rcases hT_sing i with ⟨j0, hj0⟩
    unfold gFun
    have hle : (if T j0 ⊆ ({i} : Finset (Fin k)) then (v j0).val + 1 else 0) ≤
        ∑ j : Fin m, if T j ⊆ ({i} : Finset (Fin k)) then (v j).val + 1 else 0 :=
      Finset.single_le_sum (f := fun j : Fin m => if T j ⊆ ({i} : Finset (Fin k)) then (v j).val + 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    rw [hj0, if_pos (Finset.Subset.refl _)] at hle
    omega
  have hmate : ∀ i : Fin k, ∃ x : Fin l, (x, Sum.inl i) ∈ E ∧
      ∀ j : Fin k, j ≠ i → (x, Sum.inl j) ∉ E := by
    intro i
    rcases (hspec {i}).1 with ⟨Ai, Bi, hleg_i, hopt_i⟩
    have hpos := hgi_pos i
    have hnot0 : ¬ (∀ e ∈ E, e.1 ∈ Ai ∨ e.2.elim (fun x => x ∈ (∅ : Finset (Fin k))) (fun h => h ∈ Bi)) := by
      intro hleg0
      have hlb := (hspec ∅).2 Ai Bi hleg0
      dsimp only at hopt_i hlb
      omega
    push_neg at hnot0
    rcases hnot0 with ⟨e, heE, heA, heR⟩
    have hcov := (hleg_i e heE).resolve_left heA
    rcases e with ⟨x, j | h⟩
    · simp only [Sum.elim_inl, Finset.mem_singleton] at hcov
      subst hcov
      refine ⟨x, heE, ?_⟩
      intro j hji hmem
      have hj := hleg_i (x, Sum.inl j) hmem
      simp only [Sum.elim_inl, Finset.mem_singleton] at hj
      exact hji (hj.resolve_left heA)
    · simp only [Sum.elim_inr] at heR hcov
      exact False.elim (heR hcov)
  choose a ha_mem ha_only using hmate
  have ha_inj : Function.Injective a := by
    intro i1 i2 heq
    by_contra hne
    have hmem : (a i1, Sum.inl i2) ∈ E := by
      rw [heq]
      exact ha_mem i2
    exact ha_only i1 i2 (Ne.symm hne) hmem
  have hcard := Fintype.card_le_of_injective a ha_inj
  simpa using hcard

-- Part 3: Ternary matrix representation when l + r < m

private def decodeTern (c : Fin 3) : ℚ := (c.val : ℚ) - 1

private lemma exists_ternary_rep {k m H l r : ℕ} (T : Fin m → Finset (Fin k))
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (v : Fin m → Fin H) (hlr : l + r ≤ m - 1) (hhost : Host k l r (gFun T v)) :
    ∃ (M : Fin m → Fin (m - 1) → Fin 3) (W : Fin (m - 1) → ℚ),
      ∀ j : Fin m, (gFun T v (T j) : ℚ) = ∑ t : Fin (m - 1), decodeTern (M j t) * W t := by
  rcases hhost with ⟨E, u, w, c, hspec⟩
  have hg0 : gFun T v ∅ = 0 := by
    unfold gFun
    refine Finset.sum_eq_zero ?_
    intro j _
    have hne : ¬ T j ⊆ ∅ := by
      intro hsub
      have hc0 : (T j).card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
      rcases hT_card j with h1 | h2 <;> omega
    rw [if_neg hne]
  rcases (hspec ∅).1 with ⟨A0, B0, _, hopt0⟩
  dsimp only at hopt0
  rw [hg0, add_zero] at hopt0
  have hex : ∀ j : Fin m, ∃ (A : Finset (Fin l)) (B : Finset (Fin r)),
      A.sum u + B.sum w + gFun T v (T j) = c := by
    intro j
    rcases (hspec (T j)).1 with ⟨A, B, _, hopt⟩
    exact ⟨A, B, hopt⟩
  choose Aj Bj hoptj using hex
  let W : Fin (m - 1) → ℚ := fun t =>
    if ht1 : t.val < l then (u ⟨t.val, ht1⟩ : ℚ)
    else if ht2 : t.val < l + r then (w ⟨t.val - l, by omega⟩ : ℚ)
    else 0
  let chi : Finset (Fin l) → Finset (Fin r) → Fin (m - 1) → ℕ := fun A B t =>
    if ht1 : t.val < l then (if (⟨t.val, ht1⟩ : Fin l) ∈ A then 1 else 0)
    else if ht2 : t.val < l + r then (if (⟨t.val - l, by omega⟩ : Fin r) ∈ B then 1 else 0)
    else 0
  have hchi_le : ∀ A B t, chi A B t ≤ 1 := by
    intro A B t
    dsimp only [chi]
    split_ifs <;> omega
  have hchi_dot : ∀ A B,
      ∑ t : Fin (m - 1), (chi A B t : ℚ) * W t = ((A.sum u + B.sum w : ℕ) : ℚ) := by
    intro A B
    let S1 : Finset (Fin (m - 1)) := Finset.univ.filter (fun t => t.val < l)
    let S2 : Finset (Fin (m - 1)) := Finset.univ.filter (fun t => ¬ t.val < l ∧ t.val < l + r)
    let S3 : Finset (Fin (m - 1)) := Finset.univ.filter (fun t => ¬ t.val < l + r)
    have hsplit :
        ∑ t : Fin (m - 1), (chi A B t : ℚ) * W t =
          (∑ t ∈ S1, (chi A B t : ℚ) * W t) +
          (∑ t ∈ S2, (chi A B t : ℚ) * W t) +
          ∑ t ∈ S3, (chi A B t : ℚ) * W t := by
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro t h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
      have hd123 : Disjoint (S1 ∪ S2) S3 := by
        rw [Finset.disjoint_left]
        intro t h12 h3
        have hge := (Finset.mem_filter.mp h3).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · exact hge (Finset.mem_filter.mp h2).2.2
      have hu : (S1 ∪ S2) ∪ S3 = Finset.univ := by
        ext t
        simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h1 : t.val < l
        · exact iff_true_intro (Or.inl (Or.inl h1))
        · by_cases h2 : t.val < l + r
          · exact iff_true_intro (Or.inl (Or.inr ⟨h1, h2⟩))
          · exact iff_true_intro (Or.inr h2)
      rw [← hu, Finset.sum_union hd123, Finset.sum_union hd12]
    have hS3 : ∑ t ∈ S3, (chi A B t : ℚ) * W t = 0 := by
      refine Finset.sum_eq_zero ?_
      intro t ht
      have hge := (Finset.mem_filter.mp ht).2
      have h1 : ¬ t.val < l := by omega
      dsimp only [W]
      rw [dif_neg h1, dif_neg hge, mul_zero]
    have hS1 : ∑ t ∈ S1, (chi A B t : ℚ) * W t = ((A.sum u : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      have hbij :
          ∑ t ∈ S1, (chi A B t : ℚ) * W t =
            ∑ x : Fin l, if x ∈ A then (u x : ℚ) else 0 := by
        refine Finset.sum_bij (fun t ht => ⟨t.val, (Finset.mem_filter.mp ht).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t1 _ t2 _ heq
          exact Fin.ext (congrArg (fun x : Fin l => x.val) heq)
        · intro x _
          refine ⟨⟨x.val, by omega⟩, ?_, Fin.ext rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, x.isLt⟩
        · intro t ht
          have hlt := (Finset.mem_filter.mp ht).2
          dsimp only [chi, W]
          rw [dif_pos hlt, dif_pos hlt]
          by_cases hA : (⟨t.val, hlt⟩ : Fin l) ∈ A <;> simp [hA]
      rw [hbij, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp
    have hS2 : ∑ t ∈ S2, (chi A B t : ℚ) * W t = ((B.sum w : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      have hbij :
          ∑ t ∈ S2, (chi A B t : ℚ) * W t =
            ∑ h : Fin r, if h ∈ B then (w h : ℚ) else 0 := by
        refine Finset.sum_bij (fun t ht => ⟨t.val - l, by
            have := (Finset.mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t1 ht1 t2 ht2 heq
          have h1 := (Finset.mem_filter.mp ht1).2
          have h2 := (Finset.mem_filter.mp ht2).2
          have hv : t1.val - l = t2.val - l := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro h _
          refine ⟨⟨l + h.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
        · intro t ht
          have hcond := (Finset.mem_filter.mp ht).2
          dsimp only [chi, W]
          rw [dif_neg hcond.1, dif_pos hcond.2, dif_neg hcond.1, dif_pos hcond.2]
          by_cases hB : (⟨t.val - l, by omega⟩ : Fin r) ∈ B <;> simp [hB]
      rw [hbij, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext h
      simp
    rw [hsplit, hS1, hS2, hS3, add_zero, Nat.cast_add]
  let M : Fin m → Fin (m - 1) → Fin 3 := fun j t =>
    ⟨1 + chi A0 B0 t - chi (Aj j) (Bj j) t, by
      have h1 := hchi_le A0 B0 t
      have h2 := hchi_le (Aj j) (Bj j) t
      omega⟩
  refine ⟨M, W, ?_⟩
  intro j
  have hdec : ∀ t : Fin (m - 1),
      decodeTern (M j t) = (chi A0 B0 t : ℚ) - (chi (Aj j) (Bj j) t : ℚ) := by
    intro t
    dsimp only [decodeTern, M]
    have h1 := hchi_le A0 B0 t
    have h2 := hchi_le (Aj j) (Bj j) t
    have hle : chi (Aj j) (Bj j) t ≤ 1 + chi A0 B0 t := by omega
    rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    ring
  have hsum :
      ∑ t : Fin (m - 1), decodeTern (M j t) * W t =
        (∑ t : Fin (m - 1), (chi A0 B0 t : ℚ) * W t) -
        ∑ t : Fin (m - 1), (chi (Aj j) (Bj j) t : ℚ) * W t := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [hdec t, sub_mul]
  rw [hsum, hchi_dot A0 B0, hchi_dot (Aj j) (Bj j)]
  have hj_eq := hoptj j
  have h0q : ((A0.sum u + B0.sum w : ℕ) : ℚ) = (c : ℚ) := by exact_mod_cast hopt0
  have hjq : (( (Aj j).sum u + (Bj j).sum w : ℕ) : ℚ) + (gFun T v (T j) : ℚ) = (c : ℚ) := by
    exact_mod_cast hj_eq
  linarith

-- Part 4: Counting bound via linear algebra over Q

private lemma bad_card_for_matrix {k m H : ℕ} (hm : 1 ≤ m)
    (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T)
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (M : Fin m → Fin (m - 1) → Fin 3) :
    ((Finset.univ : Finset (Fin m → Fin H)).filter (fun v =>
      ∃ W : Fin (m - 1) → ℚ, ∀ j : Fin m,
        (gFun T v (T j) : ℚ) = ∑ t : Fin (m - 1), decodeTern (M j t) * W t)).card ≤
      H ^ (m - 1) := by
  let Φ : (Fin m → ℚ) →ₗ[ℚ] (Fin (m - 1) → ℚ) :=
    { toFun := fun α t => ∑ j : Fin m, α j * decodeTern (M j t)
      map_add' := fun α₁ α₂ => by
        ext t
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        ext t
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℚ, Module.finrank_fin_fun ℚ] at hle
    omega
  have hex_ker : ∃ α : Fin m → ℚ, α ≠ 0 ∧ Φ α = 0 := by
    by_contra hall
    push_neg at hall
    apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro α hα
    by_contra hne
    exact hall α hne hα
  rcases hex_ker with ⟨α, hα_ne, hΦα⟩
  let β : Fin m → ℚ := fun j' => ∑ j : Fin m, if T j' ⊆ T j then α j else 0
  have hβ_ne : β ≠ 0 := by
    intro hβ0
    have hpair0 : ∀ j : Fin m, (T j).card = 2 → α j = 0 := by
      intro j hj2
      have hbj : β j = 0 := congrFun hβ0 j
      have heq : β j = α j := by
        dsimp only [β]
        rw [Finset.sum_eq_single j]
        · rw [if_pos (Finset.Subset.refl _)]
        · intro j2 _ hne
          rw [if_neg]
          intro hsub
          have hc2 : (T j2).card ≤ 2 := by
            rcases hT_card j2 with h1 | h2 <;> omega
          have hTeq : T j = T j2 := Finset.eq_of_subset_of_card_le hsub (by omega)
          exact hne (hT_inj hTeq).symm
        · intro habs
          exact False.elim (habs (Finset.mem_univ j))
      rw [← heq]
      exact hbj
    apply hα_ne
    ext j
    rcases hT_card j with hj1 | hj2
    · have hbj : β j = 0 := congrFun hβ0 j
      have heq : β j = α j := by
        dsimp only [β]
        rw [Finset.sum_eq_single j]
        · rw [if_pos (Finset.Subset.refl _)]
        · intro j2 _ hne
          by_cases hsub : T j ⊆ T j2
          · rw [if_pos hsub]
            rcases hT_card j2 with h21 | h22
            · exfalso
              have hTeq : T j = T j2 := Finset.eq_of_subset_of_card_le hsub (by omega)
              exact hne (hT_inj hTeq).symm
            · exact hpair0 j2 h22
          · rw [if_neg hsub]
        · intro habs
          exact False.elim (habs (Finset.mem_univ j))
      rw [← heq]
      exact hbj
    · exact hpair0 j hj2
  have hex_j0 : ∃ j0 : Fin m, β j0 ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hβ_ne (funext hall)
  rcases hex_j0 with ⟨j0, hj0⟩
  let S := (Finset.univ : Finset (Fin m → Fin H)).filter (fun v =>
    ∃ W : Fin (m - 1) → ℚ, ∀ j : Fin m,
      (gFun T v (T j) : ℚ) = ∑ t : Fin (m - 1), decodeTern (M j t) * W t)
  have hS_lin : ∀ v ∈ S, ∑ j' : Fin m, β j' * (((v j').val + 1 : ℕ) : ℚ) = 0 := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨W, hW⟩
    have h1 :
        ∑ j' : Fin m, β j' * (((v j').val + 1 : ℕ) : ℚ) =
          ∑ j : Fin m, α j * (gFun T v (T j) : ℚ) := by
      have hLHS :
          ∑ j' : Fin m, β j' * (((v j').val + 1 : ℕ) : ℚ) =
            ∑ j' : Fin m, ∑ j : Fin m,
              if T j' ⊆ T j then α j * (((v j').val + 1 : ℕ) : ℚ) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro j' _
        dsimp only [β]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro j _
        split_ifs <;> simp
      rw [hLHS, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      unfold gFun
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j' _
      by_cases hsub : T j' ⊆ T j <;> simp [hsub]
    rw [h1]
    have h2 :
        ∑ j : Fin m, α j * (gFun T v (T j) : ℚ) =
          ∑ t : Fin (m - 1), (Φ α t) * W t := by
      have h3 :
          ∑ j : Fin m, α j * (gFun T v (T j) : ℚ) =
            ∑ j : Fin m, ∑ t : Fin (m - 1), (α j * decodeTern (M j t)) * W t := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hW j, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        ring
      rw [h3, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro t _
      change ∑ x : Fin m, α x * decodeTern (M x t) * W t =
        (∑ j : Fin m, α j * decodeTern (M j t)) * W t
      rw [Finset.sum_mul]
    rw [h2]
    refine Finset.sum_eq_zero ?_
    intro t _
    have ht0 : Φ α t = 0 := congrFun hΦα t
    rw [ht0, zero_mul]
  let proj : (Fin m → Fin H) → ({j : Fin m // j ≠ j0} → Fin H) := fun v j => v j.1
  have hinj_on : Set.InjOn proj (S : Set (Fin m → Fin H)) := by
    intro v1 hv1 v2 hv2 heq
    have h1 := hS_lin v1 hv1
    have h2 := hS_lin v2 hv2
    have hrest :
        ∑ j' ∈ Finset.univ.erase j0, β j' * (((v1 j').val + 1 : ℕ) : ℚ) =
          ∑ j' ∈ Finset.univ.erase j0, β j' * (((v2 j').val + 1 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro j' hj'
      have hne : j' ≠ j0 := (Finset.mem_erase.mp hj').1
      have hv_eq : v1 j' = v2 j' := congrFun heq ⟨j', hne⟩
      rw [hv_eq]
    have hs1 := Finset.add_sum_erase Finset.univ (fun j' => β j' * (((v1 j').val + 1 : ℕ) : ℚ))
      (Finset.mem_univ j0)
    have hs2 := Finset.add_sum_erase Finset.univ (fun j' => β j' * (((v2 j').val + 1 : ℕ) : ℚ))
      (Finset.mem_univ j0)
    have hmul_eq : β j0 * (((v1 j0).val + 1 : ℕ) : ℚ) = β j0 * (((v2 j0).val + 1 : ℕ) : ℚ) := by
      linarith
    have hval_q : (((v1 j0).val + 1 : ℕ) : ℚ) = (((v2 j0).val + 1 : ℕ) : ℚ) :=
      mul_left_cancel₀ hj0 hmul_eq
    have hval_n : (v1 j0).val + 1 = (v2 j0).val + 1 := by exact_mod_cast hval_q
    have hj0_eq : v1 j0 = v2 j0 := Fin.ext (by omega)
    funext j'
    by_cases h : j' = j0
    · rw [h, hj0_eq]
    · exact congrFun heq ⟨j', h⟩
  have hcard_le : S.card ≤ (Finset.univ : Finset ({j : Fin m // j ≠ j0} → Fin H)).card := by
    calc S.card
        = (S.image proj).card := (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ (Finset.univ : Finset ({j : Fin m // j ≠ j0} → Fin H)).card :=
          Finset.card_le_card (Finset.subset_univ _)
  have hsub_card : Fintype.card {j : Fin m // j ≠ j0} = m - 1 := by
    have h1 : Fintype.card {j : Fin m // j ≠ j0} = (Finset.univ.erase j0).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext j
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
  have huniv_card : (Finset.univ : Finset ({j : Fin m // j ≠ j0} → Fin H)).card = H ^ (m - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, hsub_card, Fintype.card_fin]
  exact hcard_le.trans_eq huniv_card

theorem main (k m : ℕ) (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T)
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (hT_sing : ∀ i : Fin k, ∃ j, T j = {i})
    (H : ℕ) (_hH : 0 < H) :
    (∀ (v : Fin m → Fin H) (l r : ℕ), (k ≤ l ∧ m ≤ l + r) → Host k l r (gFun T v)) ∧
      ((Finset.univ : Finset (Fin m → Fin H)).filter (fun v =>
        ¬ (∀ l r : ℕ, Host k l r (gFun T v) ↔ (k ≤ l ∧ m ≤ l + r)))).card ≤
        3 ^ (m * (m - 1)) * H ^ (m - 1) := by
  have hsuff : ∀ (v : Fin m → Fin H) (l r : ℕ), (k ≤ l ∧ m ≤ l + r) → Host k l r (gFun T v) :=
    fun v l r h => host_of_fits T hT_inj hT_card hT_sing v h.1 h.2
  refine ⟨hsuff, ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hk0 : k = 0 := by
      by_contra hk
      have hpos : 0 < k := Nat.pos_of_ne_zero hk
      rcases hT_sing ⟨0, hpos⟩ with ⟨j, _⟩
      exact Fin.elim0 j
    subst hk0
    have hemp : (Finset.univ : Finset (Fin 0 → Fin H)).filter (fun v =>
        ¬ (∀ l r : ℕ, Host 0 l r (gFun T v) ↔ (0 ≤ l ∧ 0 ≤ l + r))) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      intro l r
      exact ⟨fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun h => hsuff v l r h⟩
    rw [hemp]
    simp
  · have hm1 : 1 ≤ m := by omega
    let BadFor : (Fin m → Fin (m - 1) → Fin 3) → Finset (Fin m → Fin H) := fun M =>
      Finset.univ.filter (fun v =>
        ∃ W : Fin (m - 1) → ℚ, ∀ j : Fin m,
          (gFun T v (T j) : ℚ) = ∑ t : Fin (m - 1), decodeTern (M j t) * W t)
    have hsub :
        (Finset.univ : Finset (Fin m → Fin H)).filter (fun v =>
          ¬ (∀ l r : ℕ, Host k l r (gFun T v) ↔ (k ≤ l ∧ m ≤ l + r))) ⊆
        Finset.univ.biUnion BadFor := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hnot := hv.2
      push_neg at hnot
      rcases hnot with ⟨l, r, hiff⟩
      have hhost_and_not_fits : Host k l r (gFun T v) ∧ ¬ (k ≤ l ∧ m ≤ l + r) := by
        rcases hiff with ⟨hh, hnf⟩ | ⟨hnh, hf⟩
        · exact ⟨hh, fun h => by have := hnf h.1; omega⟩
        · exact False.elim (hnh (hsuff v l r hf))
      have hkl : k ≤ l := le_left_of_host T hT_inj hT_card hT_sing v hhost_and_not_fits.1
      have hlr : l + r ≤ m - 1 := by
        have hlt : ¬ m ≤ l + r := fun h => hhost_and_not_fits.2 ⟨hkl, h⟩
        omega
      rcases exists_ternary_rep T hT_card v hlr hhost_and_not_fits.1 with ⟨M, W, hMW⟩
      rw [Finset.mem_biUnion]
      refine ⟨M, Finset.mem_univ M, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ v, ⟨W, hMW⟩⟩
    have hcard_mats : (Finset.univ : Finset (Fin m → Fin (m - 1) → Fin 3)).card =
        3 ^ (m * (m - 1)) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm]
    calc ((Finset.univ : Finset (Fin m → Fin H)).filter (fun v =>
            ¬ (∀ l r : ℕ, Host k l r (gFun T v) ↔ (k ≤ l ∧ m ≤ l + r)))).card
        ≤ (Finset.univ.biUnion BadFor).card := Finset.card_le_card hsub
      _ ≤ ∑ M : Fin m → Fin (m - 1) → Fin 3, (BadFor M).card := Finset.card_biUnion_le
      _ ≤ ∑ _M : Fin m → Fin (m - 1) → Fin 3, H ^ (m - 1) :=
          Finset.sum_le_sum (fun M _ => bad_card_for_matrix hm1 T hT_inj hT_card M)
      _ = (Finset.univ : Finset (Fin m → Fin (m - 1) → Fin 3)).card * H ^ (m - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = 3 ^ (m * (m - 1)) * H ^ (m - 1) := by rw [hcard_mats]

theorem main_bridge (k m : ℕ) (T : Fin m → Finset (Fin k))
    (hT_inj : Function.Injective T)
    (hT_card : ∀ j, (T j).card = 1 ∨ (T j).card = 2)
    (hT_sing : ∀ i : Fin k, ∃ j, T j = {i})
    (H : ℕ) (hH : 0 < H)
    (g : (Fin m → Fin H) → Finset (Fin k) → ℕ)
    {instFin : Fintype (Fin m → Fin H)}
    {instF : DecidablePred (fun v : Fin m → Fin H =>
      ¬ (∀ l r : ℕ, Host k l r (g v) ↔ (k ≤ l ∧ m ≤ l + r)))}
    (hg : ∀ v X, g v X = gFun T v X) :
    (∀ (v : Fin m → Fin H) (l r : ℕ), (k ≤ l ∧ m ≤ l + r) → Host k l r (g v)) ∧
      (@Finset.filter (Fin m → Fin H)
        (fun v => ¬ (∀ l r : ℕ, Host k l r (g v) ↔ (k ≤ l ∧ m ≤ l + r)))
        instF (@Finset.univ (Fin m → Fin H) instFin)).card ≤ 3 ^ (m * (m - 1)) * H ^ (m - 1) := by
  have hmain := main k m T hT_inj hT_card hT_sing H hH
  have hg_fun : ∀ v, g v = gFun T v := fun v => funext (hg v)
  constructor
  · intro v l r hfits
    rw [hg_fun v]
    exact hmain.1 v l r hfits
  · have hfeq :
        @Finset.filter (Fin m → Fin H)
          (fun v => ¬ (∀ l r : ℕ, Host k l r (g v) ↔ (k ≤ l ∧ m ≤ l + r)))
          instF (@Finset.univ (Fin m → Fin H) instFin) =
        (@Finset.univ (Fin m → Fin H) Pi.instFintype).filter (fun v =>
          ¬ (∀ l r : ℕ, Host k l r (gFun T v) ↔ (k ≤ l ∧ m ≤ l + r))) := by
      ext v
      simp only [Finset.mem_filter, @Finset.mem_univ _ instFin, @Finset.mem_univ _ Pi.instFintype,
        true_and, hg_fun v]
    rw [hfeq]
    exact hmain.2

end PEqualNP.Outside.L_lib_2672_aux

theorem PEqualNP.Outside.L_lib_2672 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  ∀ (m : ℕ) (T : Fin m → S), Function.Injective T →
    (∀ j, (T j).card = 1 ∨ (T j).card = 2) → (∀ i : Fin k, ∃ j, T j = {i}) →
    ∀ H : ℕ, 0 < H →
      let g := fun (v : Fin m → Fin H) (X : S) =>
        ∑ j : Fin m, if T j ⊆ X then (v j).val + 1 else 0
      let fits := fun (l r : ℕ) => k ≤ l ∧ m ≤ l+r
      (∀ v l r, fits l r → host l r (g v)) ∧
        (Finset.univ.filter (fun v : Fin m → Fin H =>
          ¬ (∀ l r : ℕ, host l r (g v) ↔ fits l r))).card ≤
            3 ^ (m*(m-1)) * H ^ (m-1) := by
  intro k
  dsimp only
  intro m T hT_inj hT_card hT_sing H hH
  refine PEqualNP.Outside.L_lib_2672_aux.main_bridge k m T hT_inj hT_card hT_sing H hH _ ?_
  intro v X
  unfold PEqualNP.Outside.L_lib_2672_aux.gFun
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : T j ⊆ X <;> simp [h]
