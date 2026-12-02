import PEqualNP.Defs
import PEqualNP.Defs.ProofComplexity

namespace PEqualNP.Outside.L_pcx_223

open PEqualNP.ProofComplexity
open Finset

private abbrev Line (V : Type) := Clause V × ℕ

private lemma resolve {V : Type} [DecidableEq V] {z : V} {C D : Clause V}
    (hp : (z, true) ∉ C) (hn : (z, false) ∉ D) :
    IsResolvent (insert (z, true) C) (insert (z, false) D) (C ∪ D) := by
  exact ⟨z, mem_insert_self _ _, mem_insert_self _ _, by simp [hp, hn]⟩

private lemma sat_res {V : Type} [DecidableEq V] {x : V → Bool} {C D R : Clause V}
    (hc : ClauseSat x C) (hd : ClauseSat x D) (hr : IsResolvent C D R) :
    ClauseSat x R := by
  obtain ⟨z, _, _, rfl⟩ := hr
  cases hx : x z
  · obtain ⟨l, hl, hs⟩ := hc
    refine ⟨l, mem_union_left _ (mem_erase.mpr ⟨?_, hl⟩), hs⟩
    rintro rfl
    simp [hx] at hs
  · obtain ⟨l, hl, hs⟩ := hd
    refine ⟨l, mem_union_right _ (mem_erase.mpr ⟨?_, hl⟩), hs⟩
    rintro rfl
    simp [hx] at hs

private lemma sat_deriv {V : Type} [DecidableEq V] {F : Set (Clause V)} {x : V → Bool}
    {π : List (Clause V)} (hx : Satisfies x F) (hp : IsDerivation F π) :
    ∀ C ∈ π, ClauseSat x C := by
  induction hp with
  | nil => simp
  | ax _ h ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hx _ h
    · exact ih _ hc
  | res _ hc hd hr ih =>
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact sat_res (ih _ hc) (ih _ hd) hr
    · exact ih _ hC

private def IndexGood {V : Type} [DecidableEq V] (G : Finset (Clause V))
    (π : List (Line V)) : Prop :=
  ∀ h : Fin π.length, let L := π.get h
    (L.1 ∈ G ∧ L.2 = 0) ∨ ∃ j k : Fin π.length,
      h < j ∧ h < k ∧ (π.get j).2 < L.2 ∧ (π.get k).2 < L.2 ∧
        IsResolvent (π.get j).1 (π.get k).1 L.1

private lemma deriv_index {V : Type} [DecidableEq V] (G : Finset (Clause V))
    (π : List (Line V)) (hπ : IndexGood G π) : IsDerivation (↑G) (π.map Prod.fst) := by
  induction π with
  | nil => exact IsDerivation.nil
  | cons L ls ih =>
    have tailGood : IndexGood G ls := by
      intro i
      rcases hπ i.succ with ha | ⟨j, k, hj, hk, h1, h2, hr⟩
      · exact Or.inl ha
      · have hj0 : 0 < j.val := by
          change i.val + 1 < j.val at hj
          omega
        have hk0 : 0 < k.val := by
          change i.val + 1 < k.val at hk
          omega
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j ≠ 0 by
          intro he
          simpa [he] using hj0)
        obtain ⟨k', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show k ≠ 0 by
          intro he
          simpa [he] using hk0)
        exact Or.inr ⟨j', k', Fin.succ_lt_succ_iff.mp hj, Fin.succ_lt_succ_iff.mp hk,
          h1, h2, hr⟩
    have ht := ih tailGood
    rcases hπ 0 with ha | ⟨j, k, hj, hk, _, _, hr⟩
    · exact IsDerivation.ax ht ha.1
    · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt hj)
      obtain ⟨k', rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt hk)
      exact IsDerivation.res ht
        (List.mem_map_of_mem (f := Prod.fst) (List.get_mem ls j'))
        (List.mem_map_of_mem (f := Prod.fst) (List.get_mem ls k')) hr

private lemma arrange {V : Type} [DecidableEq V] (G : Finset (Clause V))
    (B : Finset (Line V))
    (hb : ∀ L ∈ B, (L.1 ∈ G ∧ L.2 = 0) ∨
      ∃ C ∈ B, ∃ D ∈ B, C.2 < L.2 ∧ D.2 < L.2 ∧ IsResolvent C.1 D.1 L.1) :
    ∃ π : List (Line V), π.length = B.card ∧ (∀ L, L ∈ π ↔ L ∈ B) ∧
      IndexGood G π := by
  let order : Line V → Line V → Bool := fun C D => decide (D.2 ≤ C.2)
  let π := B.toList.mergeSort order
  have perm : π.Perm B.toList := List.mergeSort_perm _ _
  have hm (L : Line V) : L ∈ π ↔ L ∈ B :=
    perm.mem_iff.trans Finset.mem_toList
  refine ⟨π, perm.length_eq.trans (Finset.length_toList B), hm, ?_⟩
  have sorted : π.Pairwise (fun C D => D.2 ≤ C.2) := by
    have hs : π.Pairwise (fun C D => order C D = true) :=
      List.pairwise_mergeSort
        (fun C D E h₁ h₂ => by simpa [order] using
          (Nat.le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁) : E.2 ≤ C.2))
        (fun C D => by simpa [order] using (Nat.le_total D.2 C.2)) _
    simpa [order] using hs
  have later (i j : Fin π.length) (h : (π.get j).2 < (π.get i).2) : i < j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exact False.elim ((Nat.lt_irrefl _) h)
    · exact False.elim ((Nat.not_lt_of_ge (List.pairwise_iff_get.mp sorted j i hgt)) h)
  intro i
  rcases hb (π.get i) ((hm _).mp (List.get_mem π i)) with ha | ⟨C, hC, D, hD, h₁, h₂, hr⟩
  · exact Or.inl ha
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ((hm C).mpr hC)
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((hm D).mpr hD)
    exact Or.inr ⟨j, k, later i j h₁, later i k h₂, h₁, h₂, hr⟩

-- Heap addresses run from 1 to 2 * n - 1. The leaves start at address n.
private abbrev Heap (n : ℕ) := Fin (2 * n - 1)
private abbrev Inner (n : ℕ) := Fin (n - 1)

private def addr {n : ℕ} (p : Heap n) : ℕ := p.val + 1

private lemma addr_pos {n : ℕ} (p : Heap n) : 0 < addr p := by
  simp [addr]

private lemma addr_lt {n : ℕ} (p : Heap n) : addr p < 2 * n := by
  have := p.isLt
  unfold addr
  omega

private def node {n : ℕ} (k : ℕ) (h₁ : 0 < k) (h₂ : k < 2 * n) : Heap n :=
  ⟨k - 1, by omega⟩

@[simp] private lemma addr_node {n k : ℕ} (h₁ : 0 < k) (h₂ : k < 2 * n) :
    addr (node k h₁ h₂) = k := by
  simp [addr, node, Nat.sub_add_cancel (Nat.succ_le_of_lt h₁)]

private lemma addr_inj {n : ℕ} : Function.Injective (@addr n) := by
  intro p p' h
  apply Fin.ext
  unfold addr at h
  omega

private def inner {n : ℕ} (p : Inner n) : Heap n :=
  ⟨p.val, by have := p.isLt; omega⟩

private lemma inner_lt {n : ℕ} (p : Inner n) : addr (inner p) < n := by
  have := p.isLt
  change p.val + 1 < n
  omega

private def tip {n : ℕ} (j : Fin n) : Heap n :=
  node (n + j.val) (by have := j.isLt; omega) (by have := j.isLt; omega)

@[simp] private lemma addr_tip {n : ℕ} (j : Fin n) : addr (tip j) = n + j.val := by
  simp [tip]

private lemma tip_inj {n : ℕ} : Function.Injective (@tip n) := by
  intro j k h
  apply Fin.ext
  have := congrArg addr h
  simp only [addr_tip] at this
  omega

private lemma inner_inj {n : ℕ} : Function.Injective (@inner n) := by
  intro p p' he
  apply Fin.ext
  exact congrArg (fun u : Heap n => u.val) he

private def asInner {n : ℕ} (p : Heap n) (h : addr p < n) : Inner n :=
  ⟨p.val, by unfold addr at h; omega⟩

@[simp] private lemma inner_asInner {n : ℕ} (p : Heap n) (h : addr p < n) :
    inner (asInner p h) = p := Fin.ext rfl

private def asTip {n : ℕ} (p : Heap n) (h : n ≤ addr p) : Fin n :=
  ⟨addr p - n, by have := addr_lt p; omega⟩

@[simp] private lemma tip_asTip {n : ℕ} (p : Heap n) (h : n ≤ addr p) :
    tip (asTip p h) = p := by
  apply addr_inj
  simp [asTip, Nat.add_sub_of_le h]

private def root {n : ℕ} (h : 0 < n) : Heap n := node 1 (by decide) (by omega)

@[simp] private lemma addr_root {n : ℕ} (h : 0 < n) : addr (root h) = 1 :=
  addr_node _ _

private def child {n : ℕ} (p : Inner n) (b : Bool) : Heap n :=
  node (2 * addr (inner p) + b.toNat)
    (by have := addr_pos (inner p); omega)
    (by
      have hh := inner_lt p
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      omega)

@[simp] private lemma addr_child {n : ℕ} (p : Inner n) (b : Bool) :
    addr (child p b) = 2 * addr (inner p) + b.toNat :=
  addr_node _ _

private lemma child_gt {n : ℕ} (p : Inner n) (b : Bool) :
    addr (inner p) < addr (child p b) := by
  rw [addr_child]
  have := addr_pos (inner p)
  omega

private lemma child_ne {n : ℕ} (p : Inner n) : child p false ≠ child p true := by
  intro h
  have he := congrArg addr h
  simp only [addr_child, Bool.toNat_false, Bool.toNat_true] at he
  omega

private def parent {n : ℕ} (p : Heap n) (h : 1 < addr p) : Inner n :=
  ⟨addr p / 2 - 1, by have := addr_lt p; omega⟩

@[simp] private lemma addr_parent {n : ℕ} (p : Heap n) (h : 1 < addr p) :
    addr (inner (parent p h)) = addr p / 2 := by
  change addr p / 2 - 1 + 1 = addr p / 2
  omega

private lemma parent_child {n : ℕ} (p : Inner n) (b : Bool)
    (h : 1 < addr (child p b)) : parent (child p b) h = p := by
  apply inner_inj
  apply addr_inj
  rw [addr_parent, addr_child]
  cases b <;> simp <;> omega

private lemma child_parent {n : ℕ} (p : Heap n) (h : 1 < addr p) :
    child (parent p h) false = p ∨ child (parent p h) true = p := by
  have hc : addr p % 2 = 0 ∨ addr p % 2 = 1 := by omega
  rcases hc with hc | hc
  · left
    apply addr_inj
    simp only [addr_child, addr_parent, Bool.toNat_false]
    omega
  · right
    apply addr_inj
    simp only [addr_child, addr_parent, Bool.toNat_true]
    omega

private def level {n : ℕ} (p : Heap n) : ℕ := Nat.log 2 (addr p)

private lemma level_child {n : ℕ} (p : Inner n) (b : Bool) :
    level (child p b) = level (inner p) + 1 := by
  have hk := addr_pos (inner p)
  have hc := addr_pos (child p b)
  have hlo := Nat.pow_log_le_self 2 (show addr (inner p) ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (addr (inner p))
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have h1 : 2 ^ (level (inner p) + 1) ≤ addr (child p b) := by
    rw [pow_succ, addr_child]
    unfold level
    omega
  have h2 : addr (child p b) < 2 ^ (level (inner p) + 1 + 1) := by
    rw [pow_succ, addr_child]
    unfold level
    change addr (inner p) < 2 ^ (Nat.log 2 (addr (inner p)) + 1) at hhi
    omega
  have h3 := Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ)) h1
  have h4 := Nat.log_lt_of_lt_pow (show addr (child p b) ≠ 0 by omega) h2
  unfold level at *
  omega

private lemma level_parent {n : ℕ} (p : Heap n) (h : 1 < addr p) :
    level (inner (parent p h)) + 1 = level p := by
  rcases child_parent p h with hp | hp
  · rw [← level_child (parent p h) false, hp]
  · rw [← level_child (parent p h) true, hp]

private lemma level_bound {n : ℕ} (p : Heap n) : level p ≤ Nat.clog 2 n := by
  have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) n
  have h' := addr_lt p
  have hh : addr p < 2 ^ (Nat.clog 2 n + 1) := by
    rw [pow_succ]
    omega
  have hx := Nat.log_lt_of_lt_pow (Nat.ne_of_gt (addr_pos p)) hh
  unfold level
  omega

private lemma fiber_inj {I : Type} {A B : I → Type} {f : ∀ i, A i → B i}
    (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (fun p : Sigma A => (⟨p.1, f p.1 p.2⟩ : Sigma B)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hxy : f i x = f i y := sigma_mk_injective h
  exact congrArg (Sigma.mk i) (hf i hxy)

section Construction

variable {v m : ℕ} (row : Fin m → Clause (Fin v))

private abbrev Bucket (l : Literal (Fin v)) : Finset (Fin m) :=
  univ.filter (fun i => l ∈ row i)

private abbrev RowSize (i : Fin m) := (row i).card
private abbrev FanSize (l : Literal (Fin v)) := (Bucket row l).card
private abbrev Fan := Σ l : Literal (Fin v), Heap (FanSize row l)
private abbrev Mark := Σ i : Fin m, Inner (RowSize row i)
private abbrev Branch := Σ i : Fin m, Heap (RowSize row i)
private abbrev Slot := Σ i : Fin m, Fin (RowSize row i)
private abbrev FanSlot := Σ l : Literal (Fin v), Fin (FanSize row l)
private abbrev Aux := Fan row ⊕ Mark row
private abbrev Var := Fin v ⊕ Fin (Fintype.card (Aux row))
private abbrev Cl := Clause (Var row)
private abbrev Lit := Literal (Var row)

-- Swapping the coordinates identifies row occurrences with leaves in the signed fan trees.
private noncomputable def swapSlots :
    (Σ i : Fin m, ↑(row i)) ≃ (Σ l : Literal (Fin v), ↑(Bucket row l)) where
  toFun p := ⟨p.2.val, ⟨p.1, mem_filter.mpr ⟨mem_univ _, p.2.property⟩⟩⟩
  invFun p := ⟨p.2.val, ⟨p.1, (mem_filter.mp p.2.property).2⟩⟩
  left_inv := by rintro ⟨i, l, hl⟩; rfl
  right_inv := by rintro ⟨l, i, hi⟩; rfl

private noncomputable def slots : Slot row ≃ FanSlot row :=
  (Equiv.sigmaCongrRight (fun i => (row i).equivFin.symm)).trans
    ((swapSlots row).trans (Equiv.sigmaCongrRight (fun l => (Bucket row l).equivFin)))

private noncomputable def rowLit (i : Fin m) (j : Fin (RowSize row i)) :
    Literal (Fin v) := ((row i).equivFin.symm j).val

private lemma rowLit_mem (i : Fin m) (j : Fin (RowSize row i)) :
    rowLit row i j ∈ row i :=
  ((row i).equivFin.symm j).property

private lemma rowLit_inj (i : Fin m) : Function.Injective (rowLit row i) := by
  intro j k h
  exact (row i).equivFin.symm.injective (Subtype.ext h)

private lemma rowLit_hits (i : Fin m) {l : Literal (Fin v)} (hl : l ∈ row i) :
    ∃ j, rowLit row i j = l := by
  exact ⟨(row i).equivFin ⟨l, hl⟩, congrArg Subtype.val ((row i).equivFin.symm_apply_apply _)⟩

private noncomputable def fanSlotNode (p : FanSlot row) : Fan row :=
  ⟨p.1, tip p.2⟩

private noncomputable def fanTip (p : Slot row) : Fan row :=
  fanSlotNode row (slots row p)

private lemma fanTip_inj : Function.Injective (fanTip row) :=
  (fiber_inj (fun _ => tip_inj)).comp (slots row).injective

private lemma fanTip_leaf (p : Slot row) :
    FanSize row (fanTip row p).1 ≤ addr (fanTip row p).2 := by
  unfold fanTip fanSlotNode
  simp

@[simp] private lemma fanTip_sign (i : Fin m) (j : Fin (RowSize row i)) :
    (fanTip row ⟨i, j⟩).1 = rowLit row i j := rfl

private noncomputable def fanVar (p : Fan row) : Var row :=
  Sum.inr (Fintype.equivFin (Aux row) (.inl p))

private noncomputable def markVar (p : Mark row) : Var row :=
  Sum.inr (Fintype.equivFin (Aux row) (.inr p))

@[simp] private lemma fanVar_eq (p p' : Fan row) :
    fanVar row p = fanVar row p' ↔ p = p' := by
  simp [fanVar]

@[simp] private lemma markVar_eq (p p' : Mark row) :
    markVar row p = markVar row p' ↔ p = p' := by
  simp [markVar]

@[simp] private lemma fanVar_ne_mark (p : Fan row) (p' : Mark row) :
    fanVar row p ≠ markVar row p' := by
  simp [fanVar, markVar]

@[simp] private lemma fanVar_ne_orig (p : Fan row) (j : Fin v) :
    fanVar row p ≠ Sum.inl j := by
  simp [fanVar]

@[simp] private lemma markVar_ne_orig (p : Mark row) (j : Fin v) :
    markVar row p ≠ Sum.inl j := by
  simp [markVar]

private noncomputable def branchVar (p : Branch row) : Var row :=
  if h : addr p.2 < RowSize row p.1 then
    markVar row ⟨p.1, asInner p.2 h⟩
  else
    fanVar row (fanTip row ⟨p.1, asTip p.2 (Nat.le_of_not_gt h)⟩)

@[simp] private lemma branch_inner (i : Fin m) (p : Inner (RowSize row i)) :
    branchVar row ⟨i, inner p⟩ = markVar row ⟨i, p⟩ := by
  rw [branchVar, dif_pos (inner_lt p)]
  rfl

@[simp] private lemma branch_tip (i : Fin m) (j : Fin (RowSize row i)) :
    branchVar row ⟨i, tip j⟩ = fanVar row (fanTip row ⟨i, j⟩) := by
  have h : ¬addr (tip j) < RowSize row i := by simp
  rw [branchVar, dif_neg h]
  simp [asTip]

private lemma branch_cases (p : Branch row) :
    (∃ k : Inner (RowSize row p.1), p.2 = inner k) ∨
      ∃ j : Fin (RowSize row p.1), p.2 = tip j := by
  by_cases h : addr p.2 < RowSize row p.1
  · exact Or.inl ⟨asInner p.2 h, (inner_asInner _ _).symm⟩
  · exact Or.inr ⟨asTip p.2 (Nat.le_of_not_gt h), (tip_asTip _ _).symm⟩

private lemma branchVar_inj : Function.Injective (branchVar row) := by
  rintro ⟨i, p⟩ ⟨i', p'⟩ he
  rcases branch_cases row (⟨i, p⟩ : Branch row) with ⟨k, hk⟩ | ⟨j, hj⟩
  · change p = inner k at hk
    rw [hk] at he ⊢
    rcases branch_cases row (⟨i', p'⟩ : Branch row) with ⟨k', hk⟩ | ⟨j', hj⟩
    · change p' = inner k' at hk
      rw [hk] at he ⊢
      simp only [branch_inner, markVar_eq] at he
      exact congrArg (fun k : Mark row => (⟨k.1, inner k.2⟩ : Branch row)) he
    · change p' = tip j' at hj
      rw [hj] at he ⊢
      simp only [branch_inner, branch_tip] at he
      exact False.elim (fanVar_ne_mark row _ _ he.symm)
  · change p = tip j at hj
    rw [hj] at he ⊢
    rcases branch_cases row (⟨i', p'⟩ : Branch row) with ⟨k', hk⟩ | ⟨j', hj⟩
    · change p' = inner k' at hk
      rw [hk] at he ⊢
      simp only [branch_tip, branch_inner, fanVar_ne_mark] at he
    · change p' = tip j' at hj
      rw [hj] at he ⊢
      simp only [branch_tip, fanVar_eq] at he
      exact congrArg (fun j : Slot row => (⟨j.1, tip j.2⟩ : Branch row)) (fanTip_inj row he)

@[simp] private lemma branch_ne_orig (p : Branch row) (j : Fin v) :
    branchVar row p ≠ Sum.inl j := by
  unfold branchVar
  split <;> simp

private lemma branch_hits_fan (p : Branch row) (f : Fan row)
    (h : branchVar row p = fanVar row f) :
    FanSize row f.1 ≤ addr f.2 := by
  unfold branchVar at h
  split at h
  · exact False.elim (fanVar_ne_mark row _ _ h.symm)
  · rw [fanVar_eq] at h
    rw [← h]
    exact fanTip_leaf row _

private def liftLit (l : Literal (Fin v)) : Lit row := (Sum.inl l.1, l.2)

private abbrev Total := ∑ i : Fin m, RowSize row i

private lemma row_le_total (i : Fin m) : RowSize row i ≤ Total row := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

private lemma sum_bucket : ∑ l : Literal (Fin v), FanSize row l = Total row := by
  have h := Fintype.card_congr (slots row)
  simp only [Slot, FanSlot, Fintype.card_sigma, Fintype.card_fin] at h
  exact h.symm

private lemma fan_le_total (l : Literal (Fin v)) : FanSize row l ≤ Total row := by
  rw [← sum_bucket row]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ l)

private lemma size_fan : Fintype.card (Fan row) ≤ 2 * Total row := by
  simp only [Fan, Heap, Fintype.card_sigma, Fintype.card_fin]
  rw [← sum_bucket row, Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)

private lemma size_mark : Fintype.card (Mark row) ≤ Total row := by
  simp only [Mark, Inner, Fintype.card_sigma, Fintype.card_fin, Total]
  exact Finset.sum_le_sum (fun _ _ => Nat.sub_le _ _)

private lemma size_aux : Fintype.card (Aux row) ≤ 3 * Total row := by
  rw [Fintype.card_sum]
  have := size_fan row
  have := size_mark row
  omega

end Construction

section Clauses

variable {v m : ℕ} (row : Fin m → Clause (Fin v))

private def fanUp (f : Fan row) (h : 1 < addr f.2) : Fan row :=
  ⟨f.1, inner (parent f.2 h)⟩

-- Each fan copy implies its parent. The root copy implies the signed original literal.
private noncomputable def fanTarget (f : Fan row) : Lit row :=
  if h : 1 < addr f.2 then (fanVar row (fanUp row f h), true)
  else liftLit row f.1

private noncomputable def fanClause (f : Fan row) : Cl row :=
  {(fanVar row f, false), fanTarget row f}

private def branchChild (p : Mark row) (b : Bool) : Branch row :=
  ⟨p.1, child p.2 b⟩

private noncomputable def rowClause : Mark row ⊕ Fin m → Cl row
  | .inl p => {(markVar row p, false),
      (branchVar row (branchChild row p false), true),
      (branchVar row (branchChild row p true), true)}
  | .inr i => if h : 0 < RowSize row i then
      {(branchVar row ⟨i, root h⟩, true)}
    else ∅

private abbrev Tag := Fan row ⊕ (Mark row ⊕ Fin m)

private noncomputable def formulaClause : Tag row → Cl row :=
  Sum.elim (fanClause row) (rowClause row)

private noncomputable def formula : Finset (Cl row) :=
  univ.image (formulaClause row)

private lemma formula_mem {C : Cl row} :
    C ∈ formula row ↔ ∃ u, formulaClause row u = C := by
  simp [formula]

private lemma raw_mem (u : Tag row) : formulaClause row u ∈ formula row :=
  (formula_mem row).mpr ⟨u, rfl⟩

private lemma card_insert_bound {α : Type} [DecidableEq α] (z : α)
    {B : Finset α} {n : ℕ} (h : B.card ≤ n) : (insert z B).card ≤ n + 1 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ h)

private lemma rowClause_width (u : Mark row ⊕ Fin m) : (rowClause row u).card ≤ 3 := by
  cases u with
  | inl p =>
    simp only [rowClause]
    apply card_insert_bound
    apply card_insert_bound
    simp
  | inr i =>
    by_cases h : 0 < RowSize row i
    · rw [rowClause, dif_pos h]
      simp
    · rw [rowClause, dif_neg h]
      simp

private lemma formula_width (C : Cl row) (hC : C ∈ formula row) : C.card ≤ 3 := by
  obtain ⟨u, rfl⟩ := (formula_mem row).mp hC
  cases u with
  | inl f =>
    have h : (fanClause row f).card ≤ 2 := card_insert_bound _ (by simp)
    exact h.trans (by decide)
  | inr p => exact rowClause_width row p

private lemma formula_size : (formula row).card ≤ 3 * Total row + m := by
  have h : (formula row).card ≤ Fintype.card (Tag row) := card_image_le
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin] at h
  have hf := size_fan row
  have hm := size_mark row
  omega

private lemma branch_children_ne (p : Mark row) :
    branchVar row (branchChild row p false) ≠ branchVar row (branchChild row p true) := by
  intro h
  have h' := branchVar_inj row h
  have hh : child p.2 false = child p.2 true :=
    @sigma_mk_injective (Fin m) (fun i => Heap (RowSize row i)) p.1 _ _ h'
  exact child_ne p.2 hh

private def rowSource (p : Branch row) : Mark row ⊕ Fin m :=
  if h : 1 < addr p.2 then .inl ⟨p.1, parent p.2 h⟩ else .inr p.1

private lemma child_source (p : Mark row) (b : Bool) :
    rowSource row (branchChild row p b) = .inl p := by
  have hc : 1 < addr (child p.2 b) := by
    have := child_gt p.2 b
    have := addr_pos (inner p.2)
    omega
  unfold rowSource branchChild
  rw [dif_pos hc, parent_child]

private lemma row_pos_src (u : Mark row ⊕ Fin m) (z : Var row)
    (h : (z, true) ∈ rowClause row u) :
    ∃ p : Branch row, branchVar row p = z ∧ rowSource row p = u := by
  cases u with
  | inl p =>
    simp only [rowClause, mem_insert, mem_singleton, Prod.mk.injEq, Bool.true_eq_false,
      and_false, false_or, and_true] at h
    rcases h with h | h
    · exact ⟨branchChild row p false, h.symm, child_source row p false⟩
    · exact ⟨branchChild row p true, h.symm, child_source row p true⟩
  | inr i =>
    by_cases hi : 0 < RowSize row i
    · have he : z = branchVar row ⟨i, root hi⟩ := by
        simpa [rowClause, hi] using h
      exact ⟨⟨i, root hi⟩, he.symm, by simp [rowSource]⟩
    · simp [rowClause, hi] at h

private lemma row_neg_src (u : Mark row ⊕ Fin m) (z : Var row)
    (h : (z, false) ∈ rowClause row u) :
    ∃ p : Mark row, markVar row p = z ∧ u = .inl p := by
  cases u with
  | inl p =>
    have he : z = markVar row p := by simpa [rowClause] using h
    exact ⟨p, he.symm, rfl⟩
  | inr i =>
    by_cases hi : 0 < RowSize row i <;> simp [rowClause, hi] at h

private lemma row_pos_unique (u u' : Mark row ⊕ Fin m) (z : Var row)
    (h : (z, true) ∈ rowClause row u) (h' : (z, true) ∈ rowClause row u') : u = u' := by
  obtain ⟨p, hp, hs⟩ := row_pos_src row u z h
  obtain ⟨p', hp', hs'⟩ := row_pos_src row u' z h'
  have hpp := branchVar_inj row (hp.trans hp'.symm)
  exact hs.symm.trans ((congrArg (rowSource row) hpp).trans hs')

private lemma row_ne_orig (u : Mark row ⊕ Fin m) (j : Fin v) (b : Bool) :
    (Sum.inl j, b) ∉ rowClause row u := by
  intro h
  cases b with
  | false =>
    obtain ⟨p, hp, _⟩ := row_neg_src row u _ h
    exact markVar_ne_orig row p j hp
  | true =>
    obtain ⟨p, hp, _⟩ := row_pos_src row u _ h
    exact branch_ne_orig row p j hp

private lemma fan_orig_src (f : Fan row) (l : Literal (Fin v))
    (h : liftLit row l ∈ fanClause row f) : f.1 = l ∧ addr f.2 = 1 := by
  have hh : liftLit row l = fanTarget row f := by
    have hx : liftLit row l ≠ (fanVar row f, false) := by
      intro he
      exact fanVar_ne_orig row f l.1 (congrArg Prod.fst he).symm
    simpa [fanClause, hx] using h
  unfold fanTarget at hh
  split at hh
  next hp =>
    exact False.elim (fanVar_ne_orig row _ l.1 (congrArg Prod.fst hh).symm)
  next hp =>
    have hl : Function.Injective (liftLit row) := by
      rintro ⟨j, b⟩ ⟨j', b'⟩ h
      simpa [liftLit] using h
    exact ⟨(hl hh).symm, by have := addr_pos f.2; omega⟩

private lemma fan_orig_exists (l : Literal (Fin v)) :
    (∃ f : Fan row, liftLit row l ∈ fanClause row f) ↔ ∃ i, l ∈ row i := by
  constructor
  · rintro ⟨f, hf⟩
    have h := (fan_orig_src row f l hf).1
    have hn : 0 < FanSize row l := by
      rw [← h]
      have := addr_lt f.2
      omega
    obtain ⟨i, hi⟩ := card_pos.mp hn
    exact ⟨i, (mem_filter.mp hi).2⟩
  · rintro ⟨i, hi⟩
    have hn : 0 < FanSize row l := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    refine ⟨⟨l, root hn⟩, ?_⟩
    simp [fanClause, fanTarget]

private lemma fan_false_src (u f : Fan row) (h : (fanVar row f, false) ∈ fanClause row u) :
    u = f := by
  simp only [fanClause, mem_insert, mem_singleton, Prod.mk.injEq,
    fanVar_eq, and_self, and_true] at h
  rcases h with h | h
  · exact h.symm
  · unfold fanTarget at h
    split at h
    · simp at h
    · exact False.elim (fanVar_ne_orig row f u.1.1 (congrArg Prod.fst h))

private lemma fan_target_src (u : Fan row) (f : Fan row) (h : (fanVar row f, true) ∈ fanClause row u) :
    ∃ hu : 1 < addr u.2, f = fanUp row u hu := by
  have he : (fanVar row f, true) = fanTarget row u := by
    simpa [fanClause] using h
  unfold fanTarget at he
  split at he
  next hu =>
    exact ⟨hu, (fanVar_eq row _ _).mp (congrArg Prod.fst he)⟩
  next hu =>
    exact False.elim (fanVar_ne_orig row f u.1.1 (congrArg Prod.fst he))

private lemma fan_target_inner (u f : Fan row) (h : (fanVar row f, true) ∈ fanClause row u) :
    addr f.2 < FanSize row f.1 := by
  obtain ⟨hu, rfl⟩ := fan_target_src row u f h
  exact inner_lt _

private def fanDown (f : Fan row) (h : addr f.2 < FanSize row f.1) (b : Bool) : Fan row :=
  ⟨f.1, child (asInner f.2 h) b⟩

private lemma fan_target_children (u f : Fan row) (h : (fanVar row f, true) ∈ fanClause row u)
    (hf : addr f.2 < FanSize row f.1) :
    u = fanDown row f hf false ∨ u = fanDown row f hf true := by
  obtain ⟨hu, rfl⟩ := fan_target_src row u f h
  rcases child_parent u.2 hu with hc | hc
  · exact Or.inl (congrArg (Sigma.mk u.1) hc.symm)
  · exact Or.inr (congrArg (Sigma.mk u.1) hc.symm)

private lemma fan_ne_mark (u : Fan row) (p : Mark row) (b : Bool) :
    (markVar row p, b) ∉ fanClause row u := by
  intro h
  rcases mem_insert.mp h with h | h
  · exact fanVar_ne_mark row u p (congrArg Prod.fst h).symm
  · have he := congrArg Prod.fst (mem_singleton.mp h)
    unfold fanTarget at he
    split at he
    · exact fanVar_ne_mark row _ p he.symm
    · exact markVar_ne_orig row p u.1.1 he

end Clauses

section Occurrences

variable {v m : ℕ} (row : Fin m → Clause (Fin v))

private noncomputable def hits (z : Var row) (b : Bool) : Finset (Cl row) :=
  (formula row).filter (fun D => (z, b) ∈ D)

private lemma hits_mem {z : Var row} {b : Bool} {D : Cl row} :
    D ∈ hits row z b ↔ D ∈ formula row ∧ (z, b) ∈ D :=
  mem_filter

private lemma hits_one {z : Var row} {b : Bool}
    (h : ∀ u w : Tag row, (z, b) ∈ formulaClause row u →
      (z, b) ∈ formulaClause row w → u = w) :
    (hits row z b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro C hc D hd
  obtain ⟨hCg, hCl⟩ := (hits_mem row).mp hc
  obtain ⟨hDg, hDl⟩ := (hits_mem row).mp hd
  obtain ⟨u, rfl⟩ := (formula_mem row).mp hCg
  obtain ⟨w, rfl⟩ := (formula_mem row).mp hDg
  exact congrArg (formulaClause row) (h u w hCl hDl)

private lemma hits_orig (j : Fin v) (b : Bool) :
    (hits row (Sum.inl j) b).card ≤ 1 ∧
      (0 < (hits row (Sum.inl j) b).card ↔ ∃ i, (j, b) ∈ row i) := by
  have src (u : Tag row) (h : (Sum.inl j, b) ∈ formulaClause row u) :
      ∃ f : Fan row, u = .inl f ∧ f.1 = (j, b) ∧ addr f.2 = 1 := by
    cases u with
    | inl f =>
      obtain ⟨hl, hn⟩ := fan_orig_src row f (j, b) h
      exact ⟨f, rfl, hl, hn⟩
    | inr p => exact False.elim (row_ne_orig row p j b h)
  constructor
  · apply hits_one row
    intro u w hu hw
    obtain ⟨⟨l, p⟩, rfl, hl, hp⟩ := src u hu
    obtain ⟨⟨l', p'⟩, rfl, hl', hp'⟩ := src w hw
    change l = (j, b) at hl
    change l' = (j, b) at hl'
    subst l
    subst l'
    have hpp : p = p' := addr_inj (hp.trans hp'.symm)
    cases hpp
    rfl
  · rw [card_pos]
    constructor
    · rintro ⟨D, hD⟩
      obtain ⟨hg, hx⟩ := (hits_mem row).mp hD
      obtain ⟨u, rfl⟩ := (formula_mem row).mp hg
      obtain ⟨f, rfl, _, _⟩ := src u hx
      exact (fan_orig_exists row (j, b)).mp ⟨f, hx⟩
    · intro hi
      obtain ⟨f, hf⟩ := (fan_orig_exists row (j, b)).mpr hi
      exact ⟨_, (hits_mem row).mpr ⟨raw_mem row (.inl f), hf⟩⟩

private lemma hits_mark (p : Mark row) (b : Bool) : (hits row (markVar row p) b).card ≤ 1 := by
  apply hits_one row
  intro u w hu hw
  cases u with
  | inl u => exact False.elim (fan_ne_mark row u p b hu)
  | inr u =>
    cases w with
    | inl w => exact False.elim (fan_ne_mark row w p b hw)
    | inr w =>
      congr 1
      cases b with
      | false =>
        obtain ⟨p', hp', rfl⟩ := row_neg_src row u _ hu
        obtain ⟨p'', hp'', rfl⟩ := row_neg_src row w _ hw
        exact congrArg Sum.inl ((markVar_eq row _ _).mp (hp'.trans hp''.symm))
      | true => exact row_pos_unique row u w _ hu hw

private lemma hits_fan_false (f : Fan row) : (hits row (fanVar row f) false).card ≤ 1 := by
  have src (u : Tag row) (h : (fanVar row f, false) ∈ formulaClause row u) : u = .inl f := by
    cases u with
    | inl u => exact congrArg Sum.inl (fan_false_src row u f h)
    | inr u =>
      obtain ⟨p, hp, _⟩ := row_neg_src row u _ h
      exact False.elim (fanVar_ne_mark row f p hp.symm)
  exact hits_one row (fun u w hu hw => (src u hu).trans (src w hw).symm)

private lemma hits_fan_true (f : Fan row) : (hits row (fanVar row f) true).card ≤ 2 := by
  by_cases hf : addr f.2 < FanSize row f.1
  · let C := fanClause row (fanDown row f hf false)
    let D := fanClause row (fanDown row f hf true)
    have sub : hits row (fanVar row f) true ⊆ {C, D} := by
      intro E hE
      obtain ⟨hg, he⟩ := (hits_mem row).mp hE
      obtain ⟨u, rfl⟩ := (formula_mem row).mp hg
      cases u with
      | inl u =>
        rcases fan_target_children row u f he hf with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
      | inr u =>
        obtain ⟨p, hp, _⟩ := row_pos_src row u _ he
        exact False.elim ((Nat.not_le_of_gt hf) (branch_hits_fan row p f hp))
    exact (card_le_card sub).trans (card_insert_bound _ (by simp))
  · apply Nat.le_trans ?_ (by decide : 1 ≤ 2)
    apply hits_one row
    intro u w hu hw
    cases u with
    | inl u => exact False.elim (hf (fan_target_inner row u f hu))
    | inr u =>
      cases w with
      | inl w => exact False.elim (hf (fan_target_inner row w f hw))
      | inr w => exact congrArg Sum.inr (row_pos_unique row u w _ hu hw)

private lemma hits_all (z : Var row) : (hits row z true).card + (hits row z false).card ≤ 3 := by
  cases z with
  | inl j =>
    have ht := (hits_orig row j true).1
    have hf := (hits_orig row j false).1
    omega
  | inr k =>
    obtain ⟨z, rfl⟩ := (Fintype.equivFin (Aux row)).surjective k
    cases z with
    | inl p =>
      have ht := hits_fan_true row p
      have hf := hits_fan_false row p
      change (hits row (fanVar row p) true).card + (hits row (fanVar row p) false).card ≤ 3
      omega
    | inr p =>
      have ht := hits_mark row p true
      have hf := hits_mark row p false
      change (hits row (markVar row p) true).card + (hits row (markVar row p) false).card ≤ 3
      omega

end Occurrences

-- The descendants at distance d occupy a half-open interval of heap addresses.
private def Below (k j : ℕ) : Prop :=
  ∃ d : ℕ, 2 ^ d * k ≤ j ∧ j < 2 ^ d * (k + 1)

private lemma below_self (k : ℕ) : Below k k :=
  ⟨0, by simp, by simp⟩

private lemma below_root {j : ℕ} (hj : 0 < j) : Below 1 j := by
  refine ⟨Nat.log 2 j, ?_, ?_⟩
  · simpa using Nat.pow_log_le_self 2 (Nat.ne_of_gt hj)
  · rw [show (1 : ℕ) + 1 = 2 by decide, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (b := 2) (by decide) j

private lemma below_child_left {k j : ℕ} (h : Below (2 * k) j) : Below k j := by
  obtain ⟨d, h₁, h₂⟩ := h
  refine ⟨d + 1, ?_, ?_⟩
  · simpa only [pow_succ, Nat.mul_assoc] using h₁
  · rw [pow_succ, Nat.mul_assoc]
    exact h₂.trans_le (Nat.mul_le_mul_left _ (by omega))

private lemma below_child_right {k j : ℕ} (h : Below (2 * k + 1) j) : Below k j := by
  obtain ⟨d, h₁, h₂⟩ := h
  refine ⟨d + 1, ?_, ?_⟩
  · rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (by omega)).trans h₁
  · have he : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [pow_succ, Nat.mul_assoc, he]
    exact h₂

private lemma below_children {k j : ℕ} (hk : k < j) :
    Below k j ↔ Below (2 * k) j ∨ Below (2 * k + 1) j := by
  refine ⟨?_, fun h => h.elim below_child_left below_child_right⟩
  rintro ⟨d, hlo, hhi⟩
  cases d with
  | zero => simp at hhi; omega
  | succ d =>
    simp only [pow_succ, Nat.mul_assoc] at hlo hhi
    by_cases h : j < 2 ^ d * (2 * k + 1)
    · exact Or.inl ⟨d, hlo, h⟩
    · have he : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [he] at hhi
      exact Or.inr ⟨d, Nat.le_of_not_gt h, hhi⟩

private lemma below_tip {n k j : ℕ} (hk : n ≤ k) (hj : j < 2 * n) :
    Below k j ↔ j = k := by
  refine ⟨?_, fun h => h ▸ below_self k⟩
  rintro ⟨d, hlo, hhi⟩
  cases d with
  | zero => simp at hlo hhi; omega
  | succ d =>
    rw [pow_succ, Nat.mul_assoc] at hlo
    have hp : 1 ≤ (2 : ℕ) ^ d := Nat.succ_le_of_lt (by positivity)
    have hh := Nat.mul_le_mul_right (2 * k) hp
    omega

private lemma below_disjoint {k j : ℕ} (hk : 0 < k)
    (h₁ : Below (2 * k) j) (h₂ : Below (2 * k + 1) j) : False := by
  obtain ⟨d, hlo, hhi⟩ := h₁
  obtain ⟨e, hlo', hhi'⟩ := h₂
  by_cases h : d ≤ e
  · have hp : (2 : ℕ) ^ d ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) h
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ hp).trans hlo')) hhi
  · have hp : (2 : ℕ) ^ (e + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have hc : 2 ^ e * (2 * k + 1 + 1) ≤ 2 ^ (e + 1) * (2 * k) := by
      rw [pow_succ, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (Nat.not_lt_of_ge (hc.trans ((Nat.mul_le_mul_right _ hp).trans hlo))) hhi'

private lemma has_tip {n : ℕ} (p : Heap n) :
    ∃ j : Fin n, Below (addr p) (addr (tip j)) := by
  by_cases hp : addr p < n
  · let k := asInner p hp
    obtain ⟨j, hj⟩ := has_tip (child k false)
    have he := inner_asInner p hp
    have h : Below (2 * addr p) (addr (tip j)) := by
      simpa only [addr_child, Bool.toNat_false, Nat.add_zero, k, he] using hj
    exact ⟨j, below_child_left h⟩
  · let j := asTip p (Nat.le_of_not_gt hp)
    exact ⟨j, by rw [tip_asTip]; exact below_self _⟩
termination_by 2 * n - addr p
decreasing_by
  have h1 := child_gt k false
  have h2 := addr_lt (child k false)
  have he : inner k = p := inner_asInner p hp
  rw [he] at h1
  dsimp [k] at h1 h2
  omega

section Supports

variable {v m : ℕ} (row : Fin m → Clause (Fin v))

private noncomputable def support (p : Branch row) : Clause (Fin v) := by
  classical
  exact (univ.filter (fun j : Fin (RowSize row p.1) => Below (addr p.2) (addr (tip j)))).image
    (rowLit row p.1)

private noncomputable def liftRow (C : Clause (Fin v)) : Cl row :=
  C.image (liftLit row)

private noncomputable def liftSupport (p : Branch row) : Cl row :=
  liftRow row (support row p)

private lemma support_mem {p : Branch row} {l : Literal (Fin v)} :
    l ∈ support row p ↔
      ∃ j : Fin (RowSize row p.1), Below (addr p.2) (addr (tip j)) ∧ rowLit row p.1 j = l := by
  classical
  simp [support]

private lemma support_sub (p : Branch row) : support row p ⊆ row p.1 := by
  intro l hl
  obtain ⟨j, _, rfl⟩ := (support_mem row).mp hl
  exact rowLit_mem row p.1 j

private lemma support_root (i : Fin m) (h : 0 < RowSize row i) :
    support row ⟨i, root h⟩ = row i := by
  apply Subset.antisymm (support_sub row _)
  intro l hl
  obtain ⟨j, rfl⟩ := rowLit_hits row i hl
  exact (support_mem row).mpr ⟨j, by
    simp only [addr_root]
    exact below_root (addr_pos (tip j)), rfl⟩

private lemma support_tip (i : Fin m) (j : Fin (RowSize row i)) :
    support row ⟨i, tip j⟩ = {rowLit row i j} := by
  ext l
  rw [support_mem, mem_singleton]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have he := (below_tip (by simp [addr_tip] : RowSize row i ≤ addr (tip j))
      (addr_lt (tip k))).mp hk
    exact congrArg (rowLit row i) (tip_inj (addr_inj he))
  · rintro rfl
    exact ⟨j, below_self _, rfl⟩

private lemma support_children (p : Mark row) :
    support row ⟨p.1, inner p.2⟩ =
      support row (branchChild row p false) ∪ support row (branchChild row p true) := by
  ext l
  rw [mem_union]
  simp only [support_mem, branchChild, addr_child, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hlt := inner_lt p.2
    have hlj : addr (inner p.2) < addr (tip j) := by rw [addr_tip]; omega
    rcases (below_children hlj).mp hj with h | h
    · exact Or.inl ⟨j, h, rfl⟩
    · exact Or.inr ⟨j, h, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨j, below_child_left hj, rfl⟩
    · exact ⟨j, below_child_right hj, rfl⟩

private lemma support_left_lt (p : Mark row) :
    (support row (branchChild row p false)).card < RowSize row p.1 := by
  apply card_lt_card
  have hsub : support row (branchChild row p false) ⊆ row p.1 :=
    support_sub row (branchChild row p false)
  apply (ssubset_iff_of_subset hsub).mpr
  obtain ⟨j, hj⟩ := has_tip (child p.2 true)
  refine ⟨rowLit row p.1 j, rowLit_mem row p.1 j, ?_⟩
  intro h
  obtain ⟨k, hk, he⟩ := (support_mem row).mp h
  change rowLit row p.1 k = rowLit row p.1 j at he
  have hkj := rowLit_inj row p.1 he
  subst k
  simp only [branchChild, addr_child, Bool.toNat_false, Nat.add_zero] at hk
  simp only [addr_child, Bool.toNat_true] at hj
  exact below_disjoint (addr_pos _) hk hj

private lemma liftSupport_aux (p j : Branch row) (b : Bool) :
    (branchVar row j, b) ∉ liftSupport row p := by
  intro h
  obtain ⟨l, _, he⟩ := mem_image.mp h
  exact branch_ne_orig row j l.1 (congrArg Prod.fst he).symm

private lemma liftLit_fan (f : Fan row) (l : Literal (Fin v)) (b : Bool) :
    (fanVar row f, b) ∉ ({liftLit row l} : Cl row) := by
  intro h
  exact fanVar_ne_orig row f l.1 (congrArg Prod.fst (mem_singleton.mp h))

end Supports

section Certificate

variable {v m : ℕ} (row : Fin m → Clause (Fin v))

private abbrev Height := Nat.clog 2 (Total row + 1)

private noncomputable def fanLine (f : Fan row) : Line (Var row) :=
  ({(fanVar row f, false), liftLit row f.1}, level f.2)

-- A row merge uses two resolution steps above the child certificates.
private def rowDepth (p : Branch row) : ℕ :=
  Height row + 2 * (Height row - level p.2)

private noncomputable def midLine (p : Mark row) : Line (Var row) :=
  (insert (markVar row p, false)
    (insert (branchVar row (branchChild row p true), true)
      (liftSupport row (branchChild row p false))),
   rowDepth row ⟨p.1, inner p.2⟩ - 1)

private noncomputable def innerLine (p : Mark row) : Line (Var row) :=
  (insert (markVar row p, false) (liftSupport row ⟨p.1, inner p.2⟩),
   rowDepth row ⟨p.1, inner p.2⟩)

private noncomputable def branchLine (p : Branch row) : Line (Var row) :=
  if h : addr p.2 < RowSize row p.1 then
    innerLine row ⟨p.1, asInner p.2 h⟩
  else
    fanLine row (fanTip row ⟨p.1, asTip p.2 (Nat.le_of_not_gt h)⟩)

private noncomputable def topLine (i : Fin m) : Line (Var row) :=
  (liftRow row (row i), if 0 < RowSize row i then 3 * Height row + 1 else 0)

private noncomputable def lines : Finset (Line (Var row)) :=
  ((formula row).image (fun C => (C, 0))) ∪ univ.image (fanLine row) ∪
    univ.image (midLine row) ∪ univ.image (innerLine row) ∪ univ.image (topLine row)

private def LineStep (L : Line (Var row)) : Prop :=
  (L.1 ∈ formula row ∧ L.2 = 0) ∨
    ∃ C ∈ lines row, ∃ D ∈ lines row, C.2 < L.2 ∧ D.2 < L.2 ∧ IsResolvent C.1 D.1 L.1

private lemma branchLine_inner (p : Mark row) :
    branchLine row ⟨p.1, inner p.2⟩ = innerLine row p := by
  rcases p with ⟨i, p⟩
  rw [branchLine, dif_pos (inner_lt p)]
  rfl

private lemma branchLine_tip (i : Fin m) (j : Fin (RowSize row i)) :
    branchLine row ⟨i, tip j⟩ = fanLine row (fanTip row ⟨i, j⟩) := by
  have h : ¬addr (tip j) < RowSize row i := by simp
  rw [branchLine, dif_neg h]
  have he := tip_inj (tip_asTip (tip j) (Nat.le_of_not_gt h))
  change fanLine row (fanTip row ⟨i, asTip (tip j) (Nat.le_of_not_gt h)⟩) = _
  rw [he]

private lemma branchLine_clause (p : Branch row) :
    (branchLine row p).1 = insert (branchVar row p, false) (liftSupport row p) := by
  rcases p with ⟨i, p⟩
  rcases branch_cases row (⟨i, p⟩ : Branch row) with ⟨k, hk⟩ | ⟨j, hj⟩
  · change p = inner k at hk
    rw [hk, branchLine_inner row ⟨i, k⟩, branch_inner]
    rfl
  · change p = tip j at hj
    rw [hj, branchLine_tip, branch_tip]
    simp [fanLine, liftSupport, liftRow, support_tip]

private lemma fan_level_le (f : Fan row) : level f.2 ≤ Height row :=
  (level_bound f.2).trans (Nat.clog_mono_right _ (by have := fan_le_total row f.1; omega))

private lemma branch_level_le (p : Branch row) : level p.2 ≤ Height row :=
  (level_bound p.2).trans (Nat.clog_mono_right _ (by have := row_le_total row p.1; omega))

private lemma branchLine_depth (p : Branch row) :
    (branchLine row p).2 ≤ rowDepth row p := by
  rcases p with ⟨i, p⟩
  rcases branch_cases row (⟨i, p⟩ : Branch row) with ⟨k, hk⟩ | ⟨j, hj⟩
  · change p = inner k at hk
    rw [hk, branchLine_inner row ⟨i, k⟩]
    exact Nat.le_refl _
  · change p = tip j at hj
    rw [hj, branchLine_tip]
    have h := fan_level_le row (fanTip row ⟨i, j⟩)
    change level (fanTip row ⟨i, j⟩).2 ≤ Height row + 2 * (Height row - level (tip j))
    omega

private lemma child_before_mid (p : Mark row) (b : Bool) :
    (branchLine row (branchChild row p b)).2 < (midLine row p).2 := by
  have hdepth := branchLine_depth row (branchChild row p b)
  have hlev := level_child p.2 b
  have hbound := branch_level_le row (branchChild row p b)
  change level (child p.2 b) ≤ Height row at hbound
  change (branchLine row (branchChild row p b)).2 ≤
    Height row + 2 * (Height row - level (child p.2 b)) at hdepth
  change _ < Height row + 2 * (Height row - level (inner p.2)) - 1
  omega

private lemma mid_pos (p : Mark row) : 0 < (midLine row p).2 :=
  Nat.zero_le _ |>.trans_lt (child_before_mid row p false)

private lemma mid_before_inner (p : Mark row) :
    (midLine row p).2 < (innerLine row p).2 := by
  have h := mid_pos row p
  change 0 < rowDepth row ⟨p.1, inner p.2⟩ - 1 at h
  change rowDepth row ⟨p.1, inner p.2⟩ - 1 < rowDepth row ⟨p.1, inner p.2⟩
  omega

private lemma depth_le (p : Branch row) : rowDepth row p ≤ 3 * Height row := by
  unfold rowDepth
  omega

private lemma lines_mem (L : Line (Var row)) :
    L ∈ lines row ↔
      (∃ C ∈ formula row, (C, 0) = L) ∨ (∃ f, fanLine row f = L) ∨
      (∃ p, midLine row p = L) ∨ (∃ p, innerLine row p = L) ∨ (∃ i, topLine row i = L) := by
  simp only [lines, mem_union, mem_image, mem_univ, true_and]
  simp only [or_assoc]

private lemma axLine_mem {C : Cl row} (h : C ∈ formula row) : (C, 0) ∈ lines row :=
  (lines_mem row _).mpr (Or.inl ⟨C, h, rfl⟩)

private lemma fanLine_mem (f : Fan row) : fanLine row f ∈ lines row :=
  (lines_mem row _).mpr (Or.inr (Or.inl ⟨f, rfl⟩))

private lemma midLine_mem (p : Mark row) : midLine row p ∈ lines row :=
  (lines_mem row _).mpr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩)))

private lemma innerLine_mem (p : Mark row) : innerLine row p ∈ lines row :=
  (lines_mem row _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, rfl⟩))))

private lemma topLine_mem (i : Fin m) : topLine row i ∈ lines row :=
  (lines_mem row _).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))

private lemma branchLine_mem (p : Branch row) : branchLine row p ∈ lines row := by
  unfold branchLine
  split
  · exact innerLine_mem row _
  · exact fanLine_mem row _

private lemma union_image_size {I A : Type} [Fintype I] [DecidableEq A]
    (B : Finset A) (f : I → A) :
    (B ∪ univ.image f).card ≤ B.card + Fintype.card I :=
  (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

private lemma lines_size : (lines row).card ≤ 8 * Total row + 2 * m := by
  unfold lines
  let A := (formula row).image (fun C => (C, 0))
  let B := A ∪ univ.image (fanLine row)
  let C := B ∪ univ.image (midLine row)
  let D := C ∪ univ.image (innerLine row)
  have hA : A.card ≤ (formula row).card := card_image_le
  have hB := union_image_size A (fanLine row)
  have hC := union_image_size B (midLine row)
  have hD := union_image_size C (innerLine row)
  have hE := union_image_size D (topLine row)
  change B.card ≤ A.card + Fintype.card (Fan row) at hB
  change C.card ≤ B.card + Fintype.card (Mark row) at hC
  change D.card ≤ C.card + Fintype.card (Mark row) at hD
  rw [Fintype.card_fin] at hE
  have hf := size_fan row
  have hm := size_mark row
  have hg := formula_size row
  change (D ∪ univ.image (topLine row)).card ≤ _
  omega

private lemma support_width (p : Branch row) :
    (liftSupport row p).card ≤ RowSize row p.1 :=
  card_image_le.trans (card_le_card (support_sub row p))

private lemma lines_bounds (a : ℕ) (ha : ∀ i, RowSize row i ≤ a) :
    ∀ L ∈ lines row, L.1.card ≤ max 3 (a + 1) ∧ L.2 ≤ 3 * Height row + 3 := by
  intro L h
  rcases (lines_mem row L).mp h with ⟨C, hC, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨(formula_width row C hC).trans (le_max_left _ _), Nat.zero_le _⟩
  · have hw : (fanLine row f).1.card ≤ 2 := card_insert_bound _ (by simp)
    have hd := fan_level_le row f
    exact ⟨hw.trans (Nat.le_trans (by decide) (le_max_left _ _)), by
      change level f.2 ≤ _
      omega⟩
  · have hs := support_left_lt row p
    have hi : (liftSupport row (branchChild row p false)).card ≤
        (support row (branchChild row p false)).card := card_image_le
    have hw : (midLine row p).1.card ≤ a + 1 := by
      apply card_insert_bound
      have hr := card_insert_le (branchVar row (branchChild row p true), true)
        (liftSupport row (branchChild row p false))
      have hra := ha p.1
      omega
    have hd := depth_le row ⟨p.1, inner p.2⟩
    exact ⟨hw.trans (le_max_right _ _), by
      change rowDepth row ⟨p.1, inner p.2⟩ - 1 ≤ _
      omega⟩
  · have hs : (liftSupport row ⟨p.1, inner p.2⟩).card ≤ a :=
      (support_width row ⟨p.1, inner p.2⟩).trans (ha p.1)
    have hw : (innerLine row p).1.card ≤ a + 1 := card_insert_bound _ hs
    exact ⟨hw.trans (le_max_right _ _),
      (depth_le row ⟨p.1, inner p.2⟩).trans (by omega)⟩
  · have hl : (topLine row i).1.card ≤ RowSize row i := card_image_le
    refine ⟨hl.trans ((ha i).trans ?_), ?_⟩
    · exact (Nat.le_succ _).trans (le_max_right _ _)
    · unfold topLine
      split <;> omega

private lemma fanLine_step (f : Fan row) : LineStep row (fanLine row f) := by
  have hC : fanClause row f ∈ formula row := raw_mem row (.inl f)
  by_cases h : 1 < addr f.2
  · let u := fanUp row f h
    have hu : level u.2 + 1 = level f.2 := level_parent f.2 h
    refine Or.inr ⟨(fanClause row f, 0), axLine_mem row hC, fanLine row u, fanLine_mem row u,
      ?_, ?_, ?_⟩
    · change 0 < level f.2
      omega
    · change level u.2 < level f.2
      omega
    · have hp : (fanVar row u, true) ∉ ({(fanVar row f, false)} : Cl row) := by simp
      have hn := liftLit_fan row u f.1 false
      have hr := resolve hp hn
      have he : fanClause row f = {(fanVar row u, true), (fanVar row f, false)} := by
        dsimp only [fanClause, fanTarget]
        rw [dif_pos h]
        exact pair_comm _ _
      change IsResolvent (fanClause row f) (fanLine row u).1 (fanLine row f).1
      rw [he]
      have hu' : u.1 = f.1 := rfl
      simpa only [fanLine, singleton_union, hu'] using hr
  · have ha : addr f.2 = 1 := by have := addr_pos f.2; omega
    have he : (fanLine row f).1 = fanClause row f := by
      simp [fanLine, fanClause, fanTarget, h]
    exact Or.inl ⟨he ▸ hC, by simp [fanLine, level, ha]⟩

private lemma midLine_step (p : Mark row) : LineStep row (midLine row p) := by
  let L := branchChild row p false
  let R := branchChild row p true
  let C := rowClause row (.inl p)
  have hC : C ∈ formula row := raw_mem row (.inr (.inl p))
  refine Or.inr ⟨(C, 0), axLine_mem row hC, branchLine row L, branchLine_mem row L,
    mid_pos row p, child_before_mid row p false, ?_⟩
  have hp : (branchVar row L, true) ∉
      ({(markVar row p, false), (branchVar row R, true)} : Cl row) := by
    simp [L, R, branch_children_ne]
  have hn := liftSupport_aux row L L false
  have hr := resolve hp hn
  have he : C = insert (branchVar row L, true) {(markVar row p, false), (branchVar row R, true)} :=
    insert_comm _ _ _
  change IsResolvent C (branchLine row L).1 (midLine row p).1
  rw [he, branchLine_clause]
  simpa only [midLine, insert_union, singleton_union] using hr

private lemma innerLine_step (p : Mark row) : LineStep row (innerLine row p) := by
  let L := branchChild row p false
  let R := branchChild row p true
  refine Or.inr ⟨midLine row p, midLine_mem row p, branchLine row R, branchLine_mem row R,
    mid_before_inner row p, (child_before_mid row p true).trans (mid_before_inner row p), ?_⟩
  have hp : (branchVar row R, true) ∉ insert (markVar row p, false) (liftSupport row L) := by
    simp only [mem_insert, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or]
    exact liftSupport_aux row L R true
  have hr := resolve hp (liftSupport_aux row R R false)
  rw [branchLine_clause]
  have he : liftSupport row ⟨p.1, inner p.2⟩ = liftSupport row L ∪ liftSupport row R := by
    change liftRow row (support row ⟨p.1, inner p.2⟩) = _
    rw [support_children]
    exact image_union _ _
  simp only [innerLine, midLine, Prod.fst, he]
  simpa only [insert_union, insert_comm (branchVar row R, true) (markVar row p, false)] using hr

private lemma topLine_step (i : Fin m) : LineStep row (topLine row i) := by
  have hC : rowClause row (.inr i) ∈ formula row := raw_mem row (.inr (.inr i))
  by_cases hi : 0 < RowSize row i
  · let p : Branch row := ⟨i, root hi⟩
    have hunit : {(branchVar row p, true)} ∈ formula row := by
      simpa only [rowClause, dif_pos hi] using hC
    have hd : (branchLine row p).2 ≤ 3 * Height row :=
      (branchLine_depth row p).trans (depth_le row p)
    refine Or.inr ⟨({(branchVar row p, true)}, 0), axLine_mem row hunit,
      branchLine row p, branchLine_mem row p, ?_, ?_, ?_⟩
    · simp only [topLine, if_pos hi, Prod.snd]
      omega
    · simp only [topLine, if_pos hi, Prod.snd]
      omega
    · have hr := resolve (notMem_empty (branchVar row p, true)) (liftSupport_aux row p p false)
      have hs : liftSupport row p = liftRow row (row i) := congrArg (liftRow row) (support_root row i hi)
      rw [branchLine_clause]
      simpa only [insert_empty, empty_union, hs, topLine, Prod.fst] using hr
  · have he : row i = ∅ := card_eq_zero.mp (by
      change ¬0 < (row i).card at hi
      omega)
    rw [rowClause, dif_neg hi] at hC
    exact Or.inl ⟨by simpa only [topLine, Prod.fst, liftRow, he, image_empty] using hC,
      by simp only [topLine, if_neg hi, Prod.snd]⟩

private lemma lines_step : ∀ L ∈ lines row, LineStep row L := by
  intro L h
  rcases (lines_mem row L).mp h with ⟨C, hC, rfl⟩ | ⟨f, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨hC, rfl⟩
  · exact fanLine_step row f
  · exact midLine_step row p
  · exact innerLine_step row p
  · exact topLine_step row i

private lemma row_derivation (a : ℕ) (ha : ∀ i, RowSize row i ≤ a) :
    ∃ π : List (Line (Var row)),
      IsDerivation (↑(formula row)) (π.map Prod.fst) ∧
      π.length ≤ 8 * Total row + 2 * m ∧
      (∀ i, liftRow row (row i) ∈ π.map Prod.fst) ∧
      ∀ h : Fin π.length, let L := π.get h
        L.1.card ≤ max 3 (a + 1) ∧ L.2 ≤ 3 * Height row + 3 ∧
        ((L.1 ∈ formula row ∧ L.2 = 0) ∨ ∃ j k : Fin π.length,
          h < j ∧ h < k ∧ (π.get j).2 < L.2 ∧ (π.get k).2 < L.2 ∧
          IsResolvent (π.get j).1 (π.get k).1 L.1) := by
  obtain ⟨π, hlen, hmem, hindex⟩ := arrange (formula row) (lines row) (lines_step row)
  refine ⟨π, deriv_index _ _ hindex, hlen.le.trans (lines_size row), ?_, ?_⟩
  · intro i
    exact List.mem_map_of_mem (f := Prod.fst) ((hmem _).mpr (topLine_mem row i))
  · intro h
    obtain ⟨hw, hd⟩ := lines_bounds row a ha _ ((hmem _).mp (List.get_mem π h))
    exact ⟨hw, hd, hindex h⟩

private noncomputable def values (x : Fin v → Bool) : Aux row → Bool := by
  classical
  exact Sum.elim (fun f => decide (x f.1.1 = f.1.2))
    (fun p => decide (ClauseSat x (support row ⟨p.1, inner p.2⟩)))

private noncomputable def assignment (x : Fin v → Bool) : Var row → Bool :=
  Sum.elim x (values row x ∘ (Fintype.equivFin (Aux row)).symm)

private lemma fan_holds (x : Fin v → Bool) (f : Fan row) :
    assignment row x (fanVar row f) = true ↔ x f.1.1 = f.1.2 := by
  classical
  simp [assignment, fanVar, values]

private lemma mark_holds (x : Fin v → Bool) (p : Mark row) :
    assignment row x (markVar row p) = true ↔ ClauseSat x (support row ⟨p.1, inner p.2⟩) := by
  classical
  simp [assignment, markVar, values]

private lemma branch_holds (x : Fin v → Bool) (p : Branch row) :
    assignment row x (branchVar row p) = true ↔ ClauseSat x (support row p) := by
  rcases p with ⟨i, p⟩
  rcases branch_cases row (⟨i, p⟩ : Branch row) with ⟨k, hk⟩ | ⟨j, hj⟩
  · change p = inner k at hk
    rw [hk, branch_inner]
    exact mark_holds row x ⟨i, k⟩
  · change p = tip j at hj
    rw [hj, branch_tip, support_tip, fan_holds, fanTip_sign]
    simp [ClauseSat]

private lemma fan_model (x : Fin v → Bool) (f : Fan row) :
    ClauseSat (assignment row x) (fanClause row f) := by
  cases hv : assignment row x (fanVar row f)
  · exact ⟨_, mem_insert_self _ _, hv⟩
  · refine ⟨fanTarget row f, mem_insert_of_mem (mem_singleton_self _), ?_⟩
    have hf := (fan_holds row x f).mp hv
    unfold fanTarget
    split
    · exact (fan_holds row x _).mpr hf
    · exact hf

private lemma row_model (x : Fin v → Bool) (hx : ∀ i, ClauseSat x (row i))
    (u : Mark row ⊕ Fin m) : ClauseSat (assignment row x) (rowClause row u) := by
  cases u with
  | inl p =>
    cases hp : assignment row x (markVar row p)
    · exact ⟨_, mem_insert_self _ _, hp⟩
    · have hs := (mark_holds row x p).mp hp
      rw [support_children] at hs
      obtain ⟨l, hl, hv⟩ := hs
      rcases mem_union.mp hl with hl | hl
      · have h := (branch_holds row x (branchChild row p false)).mpr ⟨l, hl, hv⟩
        exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), h⟩
      · have h := (branch_holds row x (branchChild row p true)).mpr ⟨l, hl, hv⟩
        exact ⟨_, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), h⟩
  | inr i =>
    have hi : 0 < RowSize row i := by
      obtain ⟨l, hl, _⟩ := hx i
      exact card_pos.mpr ⟨l, hl⟩
    have h := (branch_holds row x ⟨i, root hi⟩).mpr (by
      rw [support_root]
      exact hx i)
    rw [rowClause, dif_pos hi]
    exact ⟨_, mem_singleton_self _, h⟩

private lemma extend_model (x : Fin v → Bool)
    (hx : ∀ i, ClauseSat x (row i)) :
    ∃ y : Fin (Fintype.card (Aux row)) → Bool,
      Satisfies (Sum.elim x y) (↑(formula row)) := by
  refine ⟨values row x ∘ (Fintype.equivFin (Aux row)).symm, ?_⟩
  intro C hC
  obtain ⟨u, rfl⟩ := (formula_mem row).mp hC
  cases u with
  | inl f => exact fan_model row x f
  | inr p => exact row_model row x hx p

private lemma restrict_model (x : Fin v → Bool)
    (y : Fin (Fintype.card (Aux row)) → Bool)
    (hy : Satisfies (Sum.elim x y) (↑(formula row)))
    (π : List (Line (Var row))) (hπ : IsDerivation (↑(formula row)) (π.map Prod.fst))
    (hmem : ∀ i, liftRow row (row i) ∈ π.map Prod.fst) :
    ∀ i, ClauseSat x (row i) := by
  intro i
  obtain ⟨l, hl, hs⟩ := sat_deriv hy hπ _ (hmem i)
  obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
  exact ⟨l', hl', hs⟩

end Certificate

end PEqualNP.Outside.L_pcx_223

theorem PEqualNP.Outside.L_pcx_223 : ∀ (v m a : ℕ) (row : Fin m → PEqualNP.ProofComplexity.Clause (Fin v)),
  (∀ i, (row i).card ≤ a) →
  let q := ∑ i : Fin m, (row i).card
  ∃ t : ℕ, t ≤ 3 * q ∧
    ∃ G : Finset (PEqualNP.ProofComplexity.Clause (Fin v ⊕ Fin t)),
      let orig := fun j : Fin v => (Sum.inl j : Fin v ⊕ Fin t)
      let liftRow := fun i : Fin m => (row i).image (fun lit => (orig lit.1, lit.2))
      let count := fun (z : Fin v ⊕ Fin t) (b : Bool) => (G.filter (fun D => (z, b) ∈ D)).card
      G.card ≤ 3 * q + m ∧ (∀ C ∈ G, C.card ≤ 3) ∧
      (∀ z, count z true + count z false ≤ 3) ∧
      (∀ j s, count (orig j) s ≤ 1 ∧ (0 < count (orig j) s ↔ ∃ i, (j, s) ∈ row i)) ∧
      (∀ x : Fin v → Bool,
        (∀ i, PEqualNP.ProofComplexity.ClauseSat x (row i)) ↔
          ∃ y : Fin t → Bool, PEqualNP.ProofComplexity.Satisfies (Sum.elim x y) (↑G)) ∧
      ∃ π : List (PEqualNP.ProofComplexity.Clause (Fin v ⊕ Fin t) × ℕ),
        PEqualNP.ProofComplexity.IsDerivation (↑G) (π.map Prod.fst) ∧
        π.length ≤ 8 * q + 2 * m ∧ (∀ i, liftRow i ∈ π.map Prod.fst) ∧
        ∀ h : Fin π.length, let L := π.get h
          L.1.card ≤ max 3 (a + 1) ∧ L.2 ≤ 3 * Nat.clog 2 (q + 1) + 3 ∧
          ((L.1 ∈ G ∧ L.2 = 0) ∨ ∃ j k : Fin π.length,
            h < j ∧ h < k ∧ (π.get j).2 < L.2 ∧ (π.get k).2 < L.2 ∧
            PEqualNP.ProofComplexity.IsResolvent (π.get j).1 (π.get k).1 L.1) := by
  intro v m a row ha
  dsimp only
  obtain ⟨π, hπ, hlen, hrows, hbounds⟩ := PEqualNP.Outside.L_pcx_223.row_derivation row a ha
  refine ⟨_, PEqualNP.Outside.L_pcx_223.size_aux row, PEqualNP.Outside.L_pcx_223.formula row,
    PEqualNP.Outside.L_pcx_223.formula_size row, PEqualNP.Outside.L_pcx_223.formula_width row,
    PEqualNP.Outside.L_pcx_223.hits_all row, PEqualNP.Outside.L_pcx_223.hits_orig row,
    ?_, π, hπ, hlen, hrows, hbounds⟩
  intro x
  refine ⟨PEqualNP.Outside.L_pcx_223.extend_model row x, ?_⟩
  rintro ⟨y, hy⟩
  exact PEqualNP.Outside.L_pcx_223.restrict_model row x y hy π hπ hrows
