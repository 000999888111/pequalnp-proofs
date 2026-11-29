import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_pcx_693

open Finset

private abbrev V (n : ℕ) := Fin (n + 2) × Fin (n + 2)
private abbrev E (n : ℕ) := (Fin (n + 2) × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (n + 2))

private def tailE {n : ℕ} : E n → V n :=
  Sum.elim (fun z => (z.1, z.2.castSucc)) (fun z => (z.1.castSucc, z.2))

private def headE {n : ℕ} : E n → V n :=
  Sum.elim (fun z => (z.1, z.2.succ)) (fun z => (z.1.succ, z.2))

private def uV (n : ℕ) : V n := (Fin.last (n + 1), 0)
private def vV (n : ℕ) : V n := (Fin.last (n + 1), (0 : Fin (n + 1)).succ)

private def cutProp {n : ℕ} (S : Finset (E n)) : Prop :=
  ∃ K : Finset (V n), vV n ∈ K ∧ uV n ∉ K ∧
    (∀ i, tailE i ∈ K → headE i ∈ K) ∧ (∀ i ∈ S, headE i ∈ K → tailE i ∈ K)

private def nV (n : ℕ) : ℕ := (n + 2) * (n + 2)
private def nE (n : ℕ) : ℕ := 2 * (n + 2) * (n + 1)
private def totalN (n : ℕ) : ℕ := 3 + nV n + 4 * nE n

private def idxV {n : ℕ} (w : V n) : ℕ := w.1.val * (n + 2) + w.2.val

private lemma idxV_lt {n : ℕ} (w : V n) : idxV w < nV n := by
  dsimp only [idxV, nV]
  have h1 : w.1.val + 1 ≤ n + 2 := w.1.isLt
  have h2 : w.2.val < n + 2 := w.2.isLt
  have h3 : (w.1.val + 1) * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right _ h1
  nlinarith

private lemma idxV_inj {n : ℕ} {w1 w2 : V n} (h : idxV w1 = idxV w2) : w1 = w2 := by
  dsimp only [idxV] at h
  have h1a := w1.2.isLt
  have h2a := w2.2.isLt
  have hfst : w1.1.val = w2.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (w1.1.val + 1) * (n + 2) ≤ w2.1.val * (n + 2) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · have : (w2.1.val + 1) * (n + 2) ≤ w1.1.val * (n + 2) := Nat.mul_le_mul_right _ hgt
      nlinarith
  have hsnd : w1.2.val = w2.2.val := by nlinarith
  exact Prod.ext (Fin.ext hfst) (Fin.ext hsnd)

private def idxE {n : ℕ} : E n → ℕ
  | Sum.inl z => z.1.val * (n + 1) + z.2.val
  | Sum.inr z => (n + 2) * (n + 1) + z.1.val * (n + 2) + z.2.val

private lemma idxE_lt {n : ℕ} (i : E n) : idxE i < nE n := by
  cases i with
  | inl z =>
    dsimp only [idxE, nE]
    have h1 : z.1.val + 1 ≤ n + 2 := z.1.isLt
    have h2 : z.2.val < n + 1 := z.2.isLt
    have h3 : (z.1.val + 1) * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right _ h1
    nlinarith
  | inr z =>
    dsimp only [idxE, nE]
    have h1 : z.1.val + 1 ≤ n + 1 := z.1.isLt
    have h2 : z.2.val < n + 2 := z.2.isLt
    have h3 : (z.1.val + 1) * (n + 2) ≤ (n + 1) * (n + 2) := Nat.mul_le_mul_right _ h1
    nlinarith

private lemma idxE_inj {n : ℕ} {i1 i2 : E n} (h : idxE i1 = idxE i2) : i1 = i2 := by
  cases i1 with
  | inl z1 =>
    cases i2 with
    | inl z2 =>
      dsimp only [idxE] at h
      have h1a := z1.2.isLt; have h2a := z2.2.isLt
      have hfst : z1.1.val = z2.1.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (z1.1.val + 1) * (n + 1) ≤ z2.1.val * (n + 1) := Nat.mul_le_mul_right _ hlt
          nlinarith
        · have : (z2.1.val + 1) * (n + 1) ≤ z1.1.val * (n + 1) := Nat.mul_le_mul_right _ hgt
          nlinarith
      have hsnd : z1.2.val = z2.2.val := by nlinarith
      exact congrArg Sum.inl (Prod.ext (Fin.ext hfst) (Fin.ext hsnd))
    | inr z2 =>
      exfalso
      dsimp only [idxE] at h
      have h1 : (z1.1.val + 1) * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right _ z1.1.isLt
      have h2 := z1.2.isLt
      nlinarith
  | inr z1 =>
    cases i2 with
    | inl z2 =>
      exfalso
      dsimp only [idxE] at h
      have h1 : (z2.1.val + 1) * (n + 1) ≤ (n + 2) * (n + 1) := Nat.mul_le_mul_right _ z2.1.isLt
      have h2 := z2.2.isLt
      nlinarith
    | inr z2 =>
      dsimp only [idxE] at h
      have h1a := z1.2.isLt; have h2a := z2.2.isLt
      have hfst : z1.1.val = z2.1.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (z1.1.val + 1) * (n + 2) ≤ z2.1.val * (n + 2) := Nat.mul_le_mul_right _ hlt
          nlinarith
        · have : (z2.1.val + 1) * (n + 2) ≤ z1.1.val * (n + 2) := Nat.mul_le_mul_right _ hgt
          nlinarith
      have hsnd : z1.2.val = z2.2.val := by nlinarith
      exact congrArg Sum.inr (Prod.ext (Fin.ext hfst) (Fin.ext hsnd))

private def vR (n : ℕ) : Fin (totalN n) := ⟨0, by dsimp [totalN]; omega⟩
private def vT (n : ℕ) : Fin (totalN n) := ⟨1, by dsimp [totalN]; omega⟩
private def vF (n : ℕ) : Fin (totalN n) := ⟨2, by dsimp [totalN]; omega⟩
private def vX {n : ℕ} (w : V n) : Fin (totalN n) := ⟨3 + idxV w, by have := idxV_lt w; dsimp [totalN]; omega⟩
private def vPf {n : ℕ} (i : E n) : Fin (totalN n) := ⟨3 + nV n + 4 * idxE i, by have := idxE_lt i; dsimp [totalN]; omega⟩
private def vQf {n : ℕ} (i : E n) : Fin (totalN n) := ⟨3 + nV n + 4 * idxE i + 1, by have := idxE_lt i; dsimp [totalN]; omega⟩
private def vPb {n : ℕ} (i : E n) : Fin (totalN n) := ⟨3 + nV n + 4 * idxE i + 2, by have := idxE_lt i; dsimp [totalN]; omega⟩
private def vQb {n : ℕ} (i : E n) : Fin (totalN n) := ⟨3 + nV n + 4 * idxE i + 3, by have := idxE_lt i; dsimp [totalN]; omega⟩

private lemma vR_val (n : ℕ) : (vR n).val = 0 := rfl
private lemma vT_val (n : ℕ) : (vT n).val = 1 := rfl
private lemma vF_val (n : ℕ) : (vF n).val = 2 := rfl
private lemma vX_val {n : ℕ} (w : V n) : (vX w).val = 3 + idxV w := rfl
private lemma vPf_val {n : ℕ} (i : E n) : (vPf i).val = 3 + nV n + 4 * idxE i := rfl
private lemma vQf_val {n : ℕ} (i : E n) : (vQf i).val = 3 + nV n + 4 * idxE i + 1 := rfl
private lemma vPb_val {n : ℕ} (i : E n) : (vPb i).val = 3 + nV n + 4 * idxE i + 2 := rfl
private lemma vQb_val {n : ℕ} (i : E n) : (vQb i).val = 3 + nV n + 4 * idxE i + 3 := rfl

private def portFn {n : ℕ} (p : E n × Bool) : Fin (totalN n) :=
  if p.2 then vQb p.1 else vPb p.1

private lemma portFn_inj (n : ℕ) : Function.Injective (@portFn n) := by
  rintro ⟨i1, b1⟩ ⟨i2, b2⟩ h
  dsimp only [portFn] at h
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · have hv : (vPb i1).val = (vPb i2).val := congrArg Fin.val h
    rw [vPb_val, vPb_val] at hv
    have hi : idxE i1 = idxE i2 := by omega
    exact Prod.ext (idxE_inj hi) rfl
  · exfalso; have hv : (vPb i1).val = (vQb i2).val := congrArg Fin.val h; rw [vPb_val, vQb_val] at hv; omega
  · exfalso; have hv : (vQb i1).val = (vPb i2).val := congrArg Fin.val h; rw [vQb_val, vPb_val] at hv; omega
  · have hv : (vQb i1).val = (vQb i2).val := congrArg Fin.val h
    rw [vQb_val, vQb_val] at hv
    have hi : idxE i1 = idxE i2 := by omega
    exact Prod.ext (idxE_inj hi) rfl

private def allV (n : ℕ) : List (V n) :=
  (List.finRange (n + 2)).flatMap (fun x => (List.finRange (n + 2)).map (fun y => (x, y)))

private lemma mem_allV {n : ℕ} (w : V n) : w ∈ allV n := by
  rcases w with ⟨x, y⟩
  simp [allV]

private lemma len_allV (n : ℕ) : (allV n).length = nV n := by
  simp [allV, nV, List.length_flatMap]

private def allE (n : ℕ) : List (E n) :=
  (List.finRange (n + 2)).flatMap (fun x => (List.finRange (n + 1)).map (fun y => Sum.inl (x, y))) ++
  (List.finRange (n + 1)).flatMap (fun x => (List.finRange (n + 2)).map (fun y => Sum.inr (x, y)))

private lemma mem_allE {n : ℕ} (i : E n) : i ∈ allE n := by
  cases i with
  | inl z => rcases z with ⟨x, y⟩; simp [allE]
  | inr z => rcases z with ⟨x, y⟩; simp [allE]

private lemma len_allE (n : ℕ) : (allE n).length = nE n := by
  simp [allE, nE, List.length_flatMap]
  ring

private def edgeList (n : ℕ) : List (Fin (totalN n) × Fin (totalN n)) :=
  [(vR n, vT n), (vR n, vF n), (vT n, vF n), (vX (vV n), vF n), (vX (uV n), vT n)] ++
  (allV n).map (fun w => (vX w, vR n)) ++
  (allE n).flatMap (fun i =>
    [(vPf i, vX (tailE i)), (vPf i, vF n), (vQf i, vX (headE i)), (vQf i, vT n), (vPf i, vQf i),
     (vPb i, vX (headE i)), (vPb i, vF n), (vQb i, vX (tailE i)), (vQb i, vT n)])

private lemma len_edgeList (n : ℕ) : (edgeList n).length = 5 + nV n + 9 * nE n := by
  simp [edgeList, len_allV, len_allE, List.length_flatMap]
  ring

private lemma edgeList_ne {n : ℕ} {a b : Fin (totalN n)} (h : (a, b) ∈ edgeList n) : a ≠ b := by
  intro heq
  subst heq
  simp only [edgeList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap] at h
  have hval : ∀ {x y : Fin (totalN n)}, (a, a) = (x, y) → x.val = y.val := by
    intro x y hp
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    exact congrArg Fin.val (h1.symm.trans h2)
  have hval' : ∀ {x y : Fin (totalN n)}, (x, y) = (a, a) → x.val = y.val := by
    intro x y hp
    rcases Prod.mk.inj hp with ⟨h1, h2⟩
    exact congrArg Fin.val (h1.trans h2.symm)
  rcases h with (((h | h | h | h | h) | ⟨w, _, h⟩) | ⟨i, _, h | h | h | h | h | h | h | h | h⟩)
  · have hv := hval h; rw [vR_val, vT_val] at hv; omega
  · have hv := hval h; rw [vR_val, vF_val] at hv; omega
  · have hv := hval h; rw [vT_val, vF_val] at hv; omega
  · have hv := hval h; rw [vX_val, vF_val] at hv; omega
  · have hv := hval h; rw [vX_val, vT_val] at hv; omega
  · have hv := hval' h; rw [vX_val, vR_val] at hv; omega
  · have hv := hval h; have hlt := idxV_lt (tailE i); rw [vPf_val, vX_val] at hv; omega
  · have hv := hval h; rw [vPf_val, vF_val] at hv; omega
  · have hv := hval h; have hlt := idxV_lt (headE i); rw [vQf_val, vX_val] at hv; omega
  · have hv := hval h; rw [vQf_val, vT_val] at hv; omega
  · have hv := hval h; rw [vPf_val, vQf_val] at hv; omega
  · have hv := hval h; have hlt := idxV_lt (headE i); rw [vPb_val, vX_val] at hv; omega
  · have hv := hval h; rw [vPb_val, vF_val] at hv; omega
  · have hv := hval h; have hlt := idxV_lt (tailE i); rw [vQb_val, vX_val] at hv; omega
  · have hv := hval h; rw [vQb_val, vT_val] at hv; omega

private def gadgetGraph (n : ℕ) : SimpleGraph (Fin (totalN n)) where
  Adj a b := (a, b) ∈ edgeList n ∨ (b, a) ∈ edgeList n
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with h | h <;> exact edgeList_ne h rfl⟩

private lemma not_adj_port (n : ℕ) (i : E n) : ¬ (gadgetGraph n).Adj (portFn (i, false)) (portFn (i, true)) := by
  simp only [portFn, Bool.false_eq_true, ↓reduceIte, gadgetGraph]
  have hnot : ∀ a b : Fin (totalN n),
      (a = vPb i ∧ b = vQb i) ∨ (a = vQb i ∧ b = vPb i) → (a, b) ∉ edgeList n := by
    intro a b hab hmem
    simp only [edgeList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_flatMap] at hmem
    have ha_ge : 3 + nV n ≤ a.val := by
      rcases hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rw [vPb_val]; omega
      · rw [vQb_val]; omega
    have hb_ge : 3 + nV n ≤ b.val := by
      rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rw [vQb_val]; omega
      · rw [vPb_val]; omega
    have hpair : ∀ {x y : Fin (totalN n)}, (a, b) = (x, y) → x.val = a.val ∧ y.val = b.val := by
      intro x y hp; rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact ⟨congrArg Fin.val h1.symm, congrArg Fin.val h2.symm⟩
    have hpair' : ∀ {x y : Fin (totalN n)}, (x, y) = (a, b) → x.val = a.val ∧ y.val = b.val := by
      intro x y hp; rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    rcases hmem with (((h | h | h | h | h) | ⟨w, _, h⟩) | ⟨j, _, h | h | h | h | h | h | h | h | h⟩)
    · have hv := (hpair h).1; rw [vR_val] at hv; omega
    · have hv := (hpair h).1; rw [vR_val] at hv; omega
    · have hv := (hpair h).1; rw [vT_val] at hv; omega
    · have hv := (hpair h).2; rw [vF_val] at hv; omega
    · have hv := (hpair h).2; rw [vT_val] at hv; omega
    · have hv := (hpair' h).2; rw [vR_val] at hv; omega
    · have hv := (hpair h).2; have hlt := idxV_lt (tailE j); rw [vX_val] at hv; omega
    · have hv := (hpair h).2; rw [vF_val] at hv; omega
    · have hv := (hpair h).2; have hlt := idxV_lt (headE j); rw [vX_val] at hv; omega
    · have hv := (hpair h).2; rw [vT_val] at hv; omega
    · have hp := hpair h; rw [vPf_val, vQf_val] at hp
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [vPb_val, vQb_val] at hp; omega
      · rw [vQb_val, vPb_val] at hp; omega
    · have hv := (hpair h).2; have hlt := idxV_lt (headE j); rw [vX_val] at hv; omega
    · have hv := (hpair h).2; rw [vF_val] at hv; omega
    · have hv := (hpair h).2; have hlt := idxV_lt (tailE j); rw [vX_val] at hv; omega
    · have hv := (hpair h).2; rw [vT_val] at hv; omega
  rintro (h | h)
  · exact hnot _ _ (Or.inl ⟨rfl, rfl⟩) h
  · exact hnot _ _ (Or.inr ⟨rfl, rfl⟩) h

private lemma edgeFinset_card_le (n : ℕ) [Fintype (gadgetGraph n).edgeSet] :
    (gadgetGraph n).edgeFinset.card ≤ (edgeList n).length := by
  have hsub : (gadgetGraph n).edgeFinset ⊆ ((edgeList n).map (fun p => s(p.1, p.2))).toFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [List.mem_toFinset, List.mem_map]
      rcases he with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Sym2.eq_swap⟩
  calc
    (gadgetGraph n).edgeFinset.card ≤ ((edgeList n).map (fun p => s(p.1, p.2))).toFinset.card :=
      Finset.card_le_card hsub
    _ ≤ ((edgeList n).map (fun p => s(p.1, p.2))).length := List.toFinset_card_le _
    _ = (edgeList n).length := List.length_map _

private lemma size_bound (n : ℕ) [Fintype (gadgetGraph n).edgeSet] :
    totalN n + (gadgetGraph n).edgeFinset.card ≤ 40 * (n + 2) ^ 2 := by
  have h1 := edgeFinset_card_le n
  rw [len_edgeList] at h1
  dsimp only [totalN, nV, nE] at h1 ⊢
  nlinarith

private lemma mem_edgeList_adj {n : ℕ} {a b : Fin (totalN n)} (h : (a, b) ∈ edgeList n) :
    (gadgetGraph n).Adj a b := Or.inl h

private lemma fin3_cases {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    x = a ∨ x = b ∨ x = c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hx := x.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  by_cases hxa : x.val = a.val
  · exact Or.inl (Fin.ext hxa)
  · by_cases hxb : x.val = b.val
    · exact Or.inr (Or.inl (Fin.ext hxb))
    · exact Or.inr (Or.inr (Fin.ext (by omega)))

private lemma good_iff_cut (n : ℕ) (S : Finset (E n)) :
    (∃ c : Fin (totalN n) → Fin 3,
      (∀ a b, (gadgetGraph n).Adj a b → c a ≠ c b) ∧
      ∀ i ∈ S, c (portFn (i, false)) ≠ c (portFn (i, true))) ↔ cutProp S := by
  have hRT : (gadgetGraph n).Adj (vR n) (vT n) := mem_edgeList_adj (by simp [edgeList])
  have hRF : (gadgetGraph n).Adj (vR n) (vF n) := mem_edgeList_adj (by simp [edgeList])
  have hTF : (gadgetGraph n).Adj (vT n) (vF n) := mem_edgeList_adj (by simp [edgeList])
  have hvF : (gadgetGraph n).Adj (vX (vV n)) (vF n) := mem_edgeList_adj (by simp [edgeList])
  have huT : (gadgetGraph n).Adj (vX (uV n)) (vT n) := mem_edgeList_adj (by simp [edgeList])
  have hXR : ∀ w : V n, (gadgetGraph n).Adj (vX w) (vR n) := fun w =>
    mem_edgeList_adj (by simp [edgeList, mem_allV])
  have hPfX : ∀ i : E n, (gadgetGraph n).Adj (vPf i) (vX (tailE i)) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hPfF : ∀ i : E n, (gadgetGraph n).Adj (vPf i) (vF n) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hQfX : ∀ i : E n, (gadgetGraph n).Adj (vQf i) (vX (headE i)) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hQfT : ∀ i : E n, (gadgetGraph n).Adj (vQf i) (vT n) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hPfQf : ∀ i : E n, (gadgetGraph n).Adj (vPf i) (vQf i) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hPbX : ∀ i : E n, (gadgetGraph n).Adj (vPb i) (vX (headE i)) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hPbF : ∀ i : E n, (gadgetGraph n).Adj (vPb i) (vF n) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hQbX : ∀ i : E n, (gadgetGraph n).Adj (vQb i) (vX (tailE i)) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  have hQbT : ∀ i : E n, (gadgetGraph n).Adj (vQb i) (vT n) := fun i =>
    mem_edgeList_adj (by
      simp only [edgeList, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, mem_allE i, by simp⟩)
  constructor
  · rintro ⟨c, hcG, hcS⟩
    have h1 : c (vR n) ≠ c (vT n) := hcG _ _ hRT
    have h2 : c (vR n) ≠ c (vF n) := hcG _ _ hRF
    have h3 : c (vT n) ≠ c (vF n) := hcG _ _ hTF
    refine ⟨Finset.univ.filter (fun w => c (vX w) = c (vT n)), ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hneR := hcG _ _ (hXR (vV n))
      have hneF := hcG _ _ hvF
      rcases fin3_cases h1 h2 h3 (x := c (vX (vV n))) with h | h | h
      · exact absurd h hneR
      · exact h
      · exact absurd h hneF
    · rw [Finset.mem_filter]; intro h; exact hcG _ _ huT h.2
    · intro i htail
      have htc : c (vX (tailE i)) = c (vT n) := (Finset.mem_filter.mp htail).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hhc
      have hhF : c (vX (headE i)) = c (vF n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vX (headE i))) with h | h | h
        · exact absurd h (hcG _ _ (hXR (headE i)))
        · exact absurd h hhc
        · exact h
      have hpf : c (vPf i) = c (vR n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vPf i)) with h | h | h
        · exact h
        · exact absurd (h.trans htc.symm) (hcG _ _ (hPfX i))
        · exact absurd h (hcG _ _ (hPfF i))
      have hqf : c (vQf i) = c (vR n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vQf i)) with h | h | h
        · exact h
        · exact absurd h (hcG _ _ (hQfT i))
        · exact absurd (h.trans hhF.symm) (hcG _ _ (hQfX i))
      exact hcG _ _ (hPfQf i) (hpf.trans hqf.symm)
    · intro i hiS hhead
      have hhc : c (vX (headE i)) = c (vT n) := (Finset.mem_filter.mp hhead).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      by_contra htc
      have htF : c (vX (tailE i)) = c (vF n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vX (tailE i))) with h | h | h
        · exact absurd h (hcG _ _ (hXR (tailE i)))
        · exact absurd h htc
        · exact h
      have hpb : c (vPb i) = c (vR n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vPb i)) with h | h | h
        · exact h
        · exact absurd (h.trans hhc.symm) (hcG _ _ (hPbX i))
        · exact absurd h (hcG _ _ (hPbF i))
      have hqb : c (vQb i) = c (vR n) := by
        rcases fin3_cases h1 h2 h3 (x := c (vQb i)) with h | h | h
        · exact h
        · exact absurd h (hcG _ _ (hQbT i))
        · exact absurd (h.trans htF.symm) (hcG _ _ (hQbX i))
      have hneq := hcS i hiS
      dsimp only [portFn, Bool.false_eq_true, ↓reduceIte] at hneq
      exact hneq (hpb.trans hqb.symm)
  · rintro ⟨K, hvK, huK, hfwd, hbwd⟩
    classical
    let c : Fin (totalN n) → Fin 3 := fun x =>
      if x = vR n then 0
      else if x = vT n then 1
      else if x = vF n then 2
      else if h : ∃ w : V n, x = vX w then
        if h.choose ∈ K then 1 else 2
      else if h : ∃ i : E n, x = vPf i then
        if tailE h.choose ∈ K then 0 else 1
      else if h : ∃ i : E n, x = vQf i then
        if tailE h.choose ∈ K then 2 else 0
      else if h : ∃ i : E n, x = vPb i then
        if headE h.choose ∈ K then 0 else 1
      else if h : ∃ i : E n, x = vQb i then
        if tailE h.choose ∈ K then 2 else 0
      else 0
    have hcR : c (vR n) = 0 := by simp [c]
    have hcT : c (vT n) = 1 := by simp [c, vR, vT]
    have hcF : c (vF n) = 2 := by simp [c, vR, vT, vF]
    have hcX : ∀ w : V n, c (vX w) = if w ∈ K then 1 else 2 := by
      intro w
      have h1 : vX w ≠ vR n := by intro h; have hv := congrArg Fin.val h; rw [vX_val, vR_val] at hv; omega
      have h2 : vX w ≠ vT n := by intro h; have hv := congrArg Fin.val h; rw [vX_val, vT_val] at hv; omega
      have h3 : vX w ≠ vF n := by intro h; have hv := congrArg Fin.val h; rw [vX_val, vF_val] at hv; omega
      have hex : ∃ w' : V n, vX w = vX w' := ⟨w, rfl⟩
      have hch : hex.choose = w := by
        have hv := congrArg Fin.val hex.choose_spec
        rw [vX_val, vX_val] at hv
        exact (idxV_inj (by omega)).symm
      simp only [c, h1, h2, h3, hex, hch, ↓reduceIte, ↓reduceDIte]
    have hcPf : ∀ i : E n, c (vPf i) = if tailE i ∈ K then 0 else 1 := by
      intro i
      have h1 : vPf i ≠ vR n := by intro h; have hv := congrArg Fin.val h; rw [vPf_val, vR_val] at hv; omega
      have h2 : vPf i ≠ vT n := by intro h; have hv := congrArg Fin.val h; rw [vPf_val, vT_val] at hv; omega
      have h3 : vPf i ≠ vF n := by intro h; have hv := congrArg Fin.val h; rw [vPf_val, vF_val] at hv; omega
      have h4 : ¬ ∃ w : V n, vPf i = vX w := by
        rintro ⟨w, h⟩; have hv := congrArg Fin.val h; have hlt := idxV_lt w; rw [vPf_val, vX_val] at hv; omega
      have hex : ∃ j : E n, vPf i = vPf j := ⟨i, rfl⟩
      have hch : hex.choose = i := by
        have hv := congrArg Fin.val hex.choose_spec
        rw [vPf_val, vPf_val] at hv
        exact (idxE_inj (by omega)).symm
      simp only [c, h1, h2, h3, h4, hex, hch, ↓reduceIte, ↓reduceDIte]
    have hcQf : ∀ i : E n, c (vQf i) = if tailE i ∈ K then 2 else 0 := by
      intro i
      have h1 : vQf i ≠ vR n := by intro h; have hv := congrArg Fin.val h; rw [vQf_val, vR_val] at hv; omega
      have h2 : vQf i ≠ vT n := by intro h; have hv := congrArg Fin.val h; rw [vQf_val, vT_val] at hv; omega
      have h3 : vQf i ≠ vF n := by intro h; have hv := congrArg Fin.val h; rw [vQf_val, vF_val] at hv; omega
      have h4 : ¬ ∃ w : V n, vQf i = vX w := by
        rintro ⟨w, h⟩; have hv := congrArg Fin.val h; have hlt := idxV_lt w; rw [vQf_val, vX_val] at hv; omega
      have h5 : ¬ ∃ j : E n, vQf i = vPf j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vQf_val, vPf_val] at hv; omega
      have hex : ∃ j : E n, vQf i = vQf j := ⟨i, rfl⟩
      have hch : hex.choose = i := by
        have hv := congrArg Fin.val hex.choose_spec
        rw [vQf_val, vQf_val] at hv
        exact (idxE_inj (by omega)).symm
      simp only [c, h1, h2, h3, h4, h5, hex, hch, ↓reduceIte, ↓reduceDIte]
    have hcPb : ∀ i : E n, c (vPb i) = if headE i ∈ K then 0 else 1 := by
      intro i
      have h1 : vPb i ≠ vR n := by intro h; have hv := congrArg Fin.val h; rw [vPb_val, vR_val] at hv; omega
      have h2 : vPb i ≠ vT n := by intro h; have hv := congrArg Fin.val h; rw [vPb_val, vT_val] at hv; omega
      have h3 : vPb i ≠ vF n := by intro h; have hv := congrArg Fin.val h; rw [vPb_val, vF_val] at hv; omega
      have h4 : ¬ ∃ w : V n, vPb i = vX w := by
        rintro ⟨w, h⟩; have hv := congrArg Fin.val h; have hlt := idxV_lt w; rw [vPb_val, vX_val] at hv; omega
      have h5 : ¬ ∃ j : E n, vPb i = vPf j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vPb_val, vPf_val] at hv; omega
      have h6 : ¬ ∃ j : E n, vPb i = vQf j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vPb_val, vQf_val] at hv; omega
      have hex : ∃ j : E n, vPb i = vPb j := ⟨i, rfl⟩
      have hch : hex.choose = i := by
        have hv := congrArg Fin.val hex.choose_spec
        rw [vPb_val, vPb_val] at hv
        exact (idxE_inj (by omega)).symm
      simp only [c, h1, h2, h3, h4, h5, h6, hex, hch, ↓reduceIte, ↓reduceDIte]
    have hcQb : ∀ i : E n, c (vQb i) = if tailE i ∈ K then 2 else 0 := by
      intro i
      have h1 : vQb i ≠ vR n := by intro h; have hv := congrArg Fin.val h; rw [vQb_val, vR_val] at hv; omega
      have h2 : vQb i ≠ vT n := by intro h; have hv := congrArg Fin.val h; rw [vQb_val, vT_val] at hv; omega
      have h3 : vQb i ≠ vF n := by intro h; have hv := congrArg Fin.val h; rw [vQb_val, vF_val] at hv; omega
      have h4 : ¬ ∃ w : V n, vQb i = vX w := by
        rintro ⟨w, h⟩; have hv := congrArg Fin.val h; have hlt := idxV_lt w; rw [vQb_val, vX_val] at hv; omega
      have h5 : ¬ ∃ j : E n, vQb i = vPf j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vQb_val, vPf_val] at hv; omega
      have h6 : ¬ ∃ j : E n, vQb i = vQf j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vQb_val, vQf_val] at hv; omega
      have h7 : ¬ ∃ j : E n, vQb i = vPb j := by
        rintro ⟨j, h⟩; have hv := congrArg Fin.val h; rw [vQb_val, vPb_val] at hv; omega
      have hex : ∃ j : E n, vQb i = vQb j := ⟨i, rfl⟩
      have hch : hex.choose = i := by
        have hv := congrArg Fin.val hex.choose_spec
        rw [vQb_val, vQb_val] at hv
        exact (idxE_inj (by omega)).symm
      simp only [c, h1, h2, h3, h4, h5, h6, h7, hex, hch, ↓reduceIte, ↓reduceDIte]
    refine ⟨c, ?_, ?_⟩
    · have hdir : ∀ a b, (a, b) ∈ edgeList n → c a ≠ c b := by
        intro a b hmem
        simp only [edgeList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_flatMap] at hmem
        rcases hmem with (((h | h | h | h | h) | ⟨w, _, h⟩) | ⟨i, _, h | h | h | h | h | h | h | h | h⟩)
        · cases h; rw [hcR, hcT]; decide
        · cases h; rw [hcR, hcF]; decide
        · cases h; rw [hcT, hcF]; decide
        · cases h; rw [hcX, hcF]; simp [hvK]
        · cases h; rw [hcX, hcT]; simp [huK]
        · cases h; rw [hcX, hcR]; split_ifs <;> decide
        · cases h; rw [hcPf, hcX]; split_ifs <;> decide
        · cases h; rw [hcPf, hcF]; split_ifs <;> decide
        · cases h; rw [hcQf, hcX]; by_cases ht : tailE i ∈ K
          · simp [ht, hfwd i ht]
          · simp [ht]; split_ifs <;> decide
        · cases h; rw [hcQf, hcT]; split_ifs <;> decide
        · cases h; rw [hcPf, hcQf]; split_ifs <;> decide
        · cases h; rw [hcPb, hcX]; split_ifs <;> decide
        · cases h; rw [hcPb, hcF]; split_ifs <;> decide
        · cases h; rw [hcQb, hcX]; split_ifs <;> decide
        · cases h; rw [hcQb, hcT]; split_ifs <;> decide
      intro a b hab
      rcases hab with h | h
      · exact hdir a b h
      · exact (hdir b a h).symm
    · intro i hiS
      simp only [portFn, Bool.false_eq_true, ↓reduceIte]
      rw [hcPb, hcQb]
      by_cases hh : headE i ∈ K
      · simp [hh, hbwd i hiS hh]
      · simp [hh]; split_ifs <;> decide

private def leftCnt {n : ℕ} (A : Finset (Fin (2 * n))) (t : ℕ) : ℕ :=
  (A.filter (fun j => j.val < t)).card

private lemma leftCnt_le_card {n : ℕ} (A : Finset (Fin (2 * n))) (t : ℕ) :
    leftCnt A t ≤ A.card := Finset.card_filter_le _ _

private lemma leftCnt_le_t {n : ℕ} (A : Finset (Fin (2 * n))) (t : ℕ) :
    leftCnt A t ≤ t := by
  have hsub : (A.filter (fun j => j.val < t)).image Fin.val ⊆ Finset.range t := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h1
  exact h1

private lemma leftCnt_sub_le {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (t : ℕ) (ht : t ≤ 2 * n) :
    t - leftCnt A t ≤ n := by
  have hcard_lt : (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t)).card = t := by
    have himg : (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t)).image Fin.val = Finset.range t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
    have := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
    exact this
  have hcomp : (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t ∧ j ∉ A)).card + leftCnt A t = t := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t ∧ j ∉ A))
        (A.filter (fun j => j.val < t)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).1
    have hunion :
        (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t ∧ j ∉ A)) ∪
        (A.filter (fun j => j.val < t)) =
        Finset.univ.filter (fun j : Fin (2 * n) => j.val < t) := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    dsimp only [leftCnt]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_lt]
  have hle_compl : (Finset.univ.filter (fun j : Fin (2 * n) => j.val < t ∧ j ∉ A)).card ≤ Aᶜ.card := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_compl.mpr (Finset.mem_filter.mp hj).2.2
  have hAc : A.card + Aᶜ.card = 2 * n := by
    simpa [Fintype.card_fin] using Finset.card_add_card_compl A
  omega

private lemma leftCnt_succ {n : ℕ} (A : Finset (Fin (2 * n))) (t : Fin (2 * n)) :
    leftCnt A (t.val + 1) = leftCnt A t.val + if t ∈ A then 1 else 0 := by
  by_cases ht : t ∈ A
  · simp only [ht, ↓reduceIte]
    have hins : A.filter (fun j => j.val < t.val + 1) = insert t (A.filter (fun j => j.val < t.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hjA, hlt⟩
        by_cases hjt : j = t
        · exact Or.inl hjt
        · right
          have hne : j.val ≠ t.val := fun h => hjt (Fin.ext h)
          exact ⟨hjA, by omega⟩
      · rintro (rfl | ⟨hjA, hlt⟩)
        · exact ⟨ht, Nat.lt_succ_self _⟩
        · exact ⟨hjA, by omega⟩
    have hnot : t ∉ A.filter (fun j => j.val < t.val) := by simp
    dsimp only [leftCnt]
    rw [hins, Finset.card_insert_of_notMem hnot]
  · simp only [ht, ↓reduceIte, Nat.add_zero]
    dsimp only [leftCnt]
    congr 1
    ext j
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjA, hlt⟩
      refine ⟨hjA, ?_⟩
      have hne : j.val ≠ t.val := fun h => ht (by rw [← Fin.ext h]; exact hjA)
      omega
    · rintro ⟨hjA, hlt⟩
      exact ⟨hjA, by omega⟩

private lemma leftCnt_full {n : ℕ} (A : Finset (Fin (2 * n))) :
    leftCnt A (2 * n) = A.card := by
  dsimp only [leftCnt]
  have : A.filter (fun j : Fin (2 * n) => j.val < 2 * n) = A := by
    ext j; simp [j.isLt]
  rw [this]

private def pathPt {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (k : Fin (2 * n + 3)) : V n :=
  if h0 : k.val = 0 then (Fin.last (n + 1), Fin.last (n + 1))
  else if hlast : k.val = 2 * n + 2 then (0, 0)
  else
    let t := k.val - 1
    let L := leftCnt A t
    let D := t - L
    (⟨n - L, by omega⟩, ⟨n + 1 - D, by omega⟩)

private lemma pathPt_coordSum {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (k : Fin (2 * n + 3)) :
    (pathPt A hA k).1.val + (pathPt A hA k).2.val = 2 * n + 2 - k.val := by
  dsimp only [pathPt]
  split_ifs with h0 hlast
  · simp [h0]; omega
  · simp [hlast]
  · have ht : k.val - 1 ≤ 2 * n := by omega
    have hL1 : leftCnt A (k.val - 1) ≤ n := (leftCnt_le_card A _).trans hA.le
    have hL2 : leftCnt A (k.val - 1) ≤ k.val - 1 := leftCnt_le_t A _
    have hD : (k.val - 1) - leftCnt A (k.val - 1) ≤ n := leftCnt_sub_le A hA _ ht
    dsimp only
    omega

private lemma pathPt_x_le {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n)
    (k : Fin (2 * n + 3)) (hk : 1 ≤ k.val) : (pathPt A hA k).1.val ≤ n := by
  dsimp only [pathPt]
  split_ifs with h0 hlast
  · omega
  · simp
  · dsimp only; omega

private lemma pathPt_y_ge1 {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n)
    (k : Fin (2 * n + 3)) (hk : k.val < 2 * n + 2) : 1 ≤ (pathPt A hA k).2.val := by
  dsimp only [pathPt]
  split_ifs with h0 hlast
  · simp
  · omega
  · have ht : k.val - 1 ≤ 2 * n := by omega
    have hD : (k.val - 1) - leftCnt A (k.val - 1) ≤ n := leftCnt_sub_le A hA _ ht
    dsimp only
    omega

private def pathEdge {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (k : Fin (2 * n + 2)) : E n :=
  if h0 : k.val = 0 then Sum.inr (Fin.last n, Fin.last (n + 1))
  else if hlast : k.val = 2 * n + 1 then Sum.inl (0, 0)
  else
    let t : Fin (2 * n) := ⟨k.val - 1, by omega⟩
    let L := leftCnt A t.val
    let D := t.val - L
    if htA : t ∈ A then
      have hLlt : L < n := by
        have h1 := leftCnt_succ A t
        simp only [htA, ↓reduceIte] at h1
        have h2 := leftCnt_le_card A (t.val + 1)
        omega
      Sum.inr (⟨n - L - 1, by omega⟩, ⟨n + 1 - D, by omega⟩)
    else
      have hDlt : D < n := by
        have h1 := leftCnt_succ A t
        simp only [htA, ↓reduceIte, Nat.add_zero] at h1
        have h2 := leftCnt_sub_le A hA (t.val + 1) (by omega)
        have h3 := leftCnt_le_t A t.val
        omega
      Sum.inl (⟨n - L, by omega⟩, ⟨n - D, by omega⟩)

private lemma pathEdge_head {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (k : Fin (2 * n + 2)) :
    headE (pathEdge A hA k) = pathPt A hA k.castSucc := by
  by_cases h0 : k.val = 0
  · dsimp only [pathEdge, pathPt]
    simp only [h0, Fin.val_castSucc, ↓reduceDIte, headE]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · by_cases hlast : k.val = 2 * n + 1
    · dsimp only [pathEdge, pathPt]
      have hk2 : k.val ≠ 2 * n + 2 := by omega
      have ht : k.val - 1 = 2 * n := by omega
      have hlf : leftCnt A (2 * n) = n := by rw [leftCnt_full, hA]
      simp only [h0, hlast, hk2, Fin.val_castSucc, ↓reduceDIte, ht, headE]
      exact Prod.ext (Fin.ext (by simp [hlf])) (Fin.ext (by simp [hlf]; omega))
    · dsimp only [pathEdge, pathPt]
      have hk2 : k.val ≠ 2 * n + 2 := by omega
      simp only [h0, hlast, hk2, Fin.val_castSucc, ↓reduceDIte]
      by_cases htA : (⟨k.val - 1, by omega⟩ : Fin (2 * n)) ∈ A
      · simp only [htA, ↓reduceDIte, headE]
        have hLlt : leftCnt A (k.val - 1) < n := by
          have h1 := leftCnt_succ A ⟨k.val - 1, by omega⟩
          simp only [htA, ↓reduceIte] at h1
          have h2 := leftCnt_le_card A (k.val - 1 + 1)
          omega
        exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
      · simp only [htA, ↓reduceDIte, headE]
        have hDlt : (k.val - 1) - leftCnt A (k.val - 1) < n := by
          have h1 := leftCnt_succ A ⟨k.val - 1, by omega⟩
          simp only [htA, ↓reduceIte, Nat.add_zero] at h1
          have h2 := leftCnt_sub_le A hA (k.val - 1 + 1) (by omega)
          have h3 := leftCnt_le_t A (k.val - 1)
          omega
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))

private lemma pathEdge_tail {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) (k : Fin (2 * n + 2)) :
    tailE (pathEdge A hA k) = pathPt A hA k.succ := by
  by_cases h0 : k.val = 0
  · dsimp only [pathEdge, pathPt]
    have hs1 : k.val + 1 ≠ 0 := by omega
    have hs2 : k.val + 1 ≠ 2 * n + 2 := by omega
    have hsub : k.val + 1 - 1 = 0 := by omega
    have hL0 : leftCnt A 0 = 0 := by have := leftCnt_le_t A 0; omega
    simp only [h0, Fin.val_succ, hs1, hs2, ↓reduceDIte, hsub, hL0, tailE]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
  · by_cases hlast : k.val = 2 * n + 1
    · dsimp only [pathEdge, pathPt]
      have hs1 : k.val + 1 ≠ 0 := by omega
      have hs2 : k.val + 1 = 2 * n + 2 := by omega
      simp only [h0, hlast, Fin.val_succ, hs1, hs2, ↓reduceDIte, tailE]
      exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · dsimp only [pathEdge, pathPt]
      have hs1 : k.val + 1 ≠ 0 := by omega
      have hs2 : k.val + 1 ≠ 2 * n + 2 := by omega
      have hsub : k.val + 1 - 1 = (k.val - 1) + 1 := by omega
      simp only [h0, hlast, Fin.val_succ, hs1, hs2, ↓reduceDIte, hsub]
      have hsucc := leftCnt_succ A ⟨k.val - 1, by omega⟩
      by_cases htA : (⟨k.val - 1, by omega⟩ : Fin (2 * n)) ∈ A
      · simp only [htA, ↓reduceDIte, tailE]
        simp only [htA, ↓reduceIte] at hsucc
        have hLle := leftCnt_le_t A (k.val - 1)
        exact Prod.ext (Fin.ext (by simp [hsucc]; omega)) (Fin.ext (by simp [hsucc]))
      · simp only [htA, ↓reduceDIte, tailE]
        simp only [htA, ↓reduceIte, Nat.add_zero] at hsucc
        have hLle := leftCnt_le_t A (k.val - 1)
        exact Prod.ext (Fin.ext (by simp [hsucc])) (Fin.ext (by simp [hsucc]; omega))

private lemma pathEdge_inj {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    Function.Injective (pathEdge A hA) := by
  intro k1 k2 h
  have h1 := congrArg (fun e => (headE e).1.val + (headE e).2.val) h
  rw [pathEdge_head, pathEdge_head, pathPt_coordSum, pathPt_coordSum] at h1
  simp only [Fin.val_castSucc] at h1
  have hk1 := k1.isLt; have hk2 := k2.isLt
  exact Fin.ext (by omega)

private def pathSet {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) : Finset (E n) :=
  Finset.univ.image (pathEdge A hA)

private lemma pathSet_card {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    (pathSet A hA).card = 2 * (n + 1) := by
  rw [pathSet, Finset.card_image_of_injective _ (pathEdge_inj A hA), Finset.card_univ, Fintype.card_fin]
  omega

private lemma pathSet_not_cut {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n) :
    ¬ cutProp (pathSet A hA) := by
  rintro ⟨K, hvK, huK, hfwd, hbwd⟩
  have hup : ∀ y : ℕ, (hy : 1 ≤ y) → (hylt : y < n + 2) → (Fin.last (n + 1), ⟨y, hylt⟩) ∈ K := by
    intro y hy hylt
    induction y with
    | zero => omega
    | succ y ih =>
      by_cases hy0 : y = 0
      · subst hy0
        exact hvK
      · have hprev := ih (by omega) (by omega)
        have hstep := hfwd (Sum.inl (Fin.last (n + 1), ⟨y, by omega⟩))
        exact hstep hprev
  have hp0 : pathPt A hA 0 ∈ K := by
    have h1 := hup (n + 1) (by omega) (by omega)
    simpa [pathPt, Fin.last] using h1
  have hwalk : ∀ k : ℕ, (hk : k < 2 * n + 3) → pathPt A hA ⟨k, hk⟩ ∈ K := by
    intro k hk
    induction k with
    | zero => exact hp0
    | succ k ih =>
      have hprev := ih (by omega)
      let kf : Fin (2 * n + 2) := ⟨k, by omega⟩
      have hmem : pathEdge A hA kf ∈ pathSet A hA := Finset.mem_image_of_mem _ (Finset.mem_univ kf)
      have hstep := hbwd (pathEdge A hA kf) hmem
      rw [pathEdge_head, pathEdge_tail] at hstep
      exact hstep hprev
  have h00 : ((0 : Fin (n + 2)), (0 : Fin (n + 2))) ∈ K := by
    have hlast := hwalk (2 * n + 2) (by omega)
    have hne : 2 * n + 2 ≠ 0 := by omega
    simpa [pathPt, hne] using hlast
  have hright : ∀ x : ℕ, (hx : x < n + 2) → (⟨x, hx⟩, (0 : Fin (n + 2))) ∈ K := by
    intro x hx
    induction x with
    | zero => exact h00
    | succ x ih =>
      have hprev := ih (by omega)
      have hstep := hfwd (Sum.inr (⟨x, by omega⟩, 0))
      exact hstep hprev
  exact huK (hright (n + 1) (by omega))

private lemma pathSet_erase_cut {n : ℕ} (A : Finset (Fin (2 * n))) (hA : A.card = n)
    (e : E n) (he : e ∈ pathSet A hA) : cutProp ((pathSet A hA).erase e) := by
  obtain ⟨k0, _, rfl⟩ := Finset.mem_image.mp he
  let K : Finset (V n) := Finset.univ.filter (fun w =>
    (w.1 = Fin.last (n + 1) ∧ 1 ≤ w.2.val) ∨
    ∃ j : Fin (2 * n + 3), j.val ≤ k0.val ∧ (pathPt A hA j).1.val ≤ w.1.val ∧ (pathPt A hA j).2.val ≤ w.2.val)
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl ⟨rfl, by simp [vV]⟩⟩
  · rw [Finset.mem_filter]; rintro ⟨_, ⟨_, h1⟩ | ⟨j, hjk, _, hy⟩⟩
    · simp [uV] at h1
    · have := pathPt_y_ge1 A hA j (by omega)
      have hu2 : (uV n).2.val = 0 := rfl
      omega
  · intro i hi
    have hle1 : (tailE i).1.val ≤ (headE i).1.val := by
      cases i <;> simp [tailE, headE]
    have hle2 : (tailE i).2.val ≤ (headE i).2.val := by
      cases i <;> simp [tailE, headE]
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hi.2 with ⟨hx, hy⟩ | ⟨j, hjk, h1, h2⟩
    · left
      have hxval : (tailE i).1.val = n + 1 := by rw [hx]; rfl
      have hxmax : (headE i).1.val ≤ n + 1 := Nat.lt_succ_iff.mp (headE i).1.isLt
      exact ⟨Fin.ext (by omega), by omega⟩
    · right
      exact ⟨j, hjk, h1.trans hle1, h2.trans hle2⟩
  · intro i hi hhead
    rcases Finset.mem_erase.mp hi with ⟨hine, hiS⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hiS
    have hkne : k ≠ k0 := fun h => hine (congrArg _ h)
    rw [pathEdge_head] at hhead
    rw [pathEdge_tail]
    by_cases hlt : k.val < k0.val
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Or.inr ⟨k.succ, by simp; omega, le_rfl, le_rfl⟩⟩
    · exfalso
      have hgt : k0.val < k.val := by
        have : k.val ≠ k0.val := fun h => hkne (Fin.ext h)
        omega
      rw [Finset.mem_filter] at hhead
      rcases hhead.2 with ⟨hx, _⟩ | ⟨j, hjk, h1, h2⟩
      · have hle := pathPt_x_le A hA k.castSucc (by simp; omega)
        have hxeq : (pathPt A hA k.castSucc).1.val = n + 1 := by rw [hx]; rfl
        omega
      · have hsum_j := pathPt_coordSum A hA j
        have hsum_k := pathPt_coordSum A hA k.castSucc
        simp only [Fin.val_castSucc] at hsum_k
        have hjlt := j.isLt; have hklt := k.isLt
        omega

private lemma pathSet_inj {n : ℕ} (A B : Finset (Fin (2 * n))) (hA : A.card = n) (hB : B.card = n)
    (heq : pathSet A hA = pathSet B hB) : A = B := by
  have hstep : ∀ k : Fin (2 * n + 2), pathEdge A hA k = pathEdge B hB k := by
    intro k
    have hmem : pathEdge A hA k ∈ pathSet B hB := by
      rw [← heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp hmem
    have hsum := congrArg (fun e => (headE e).1.val + (headE e).2.val) hk'
    rw [pathEdge_head, pathEdge_head, pathPt_coordSum, pathPt_coordSum] at hsum
    simp only [Fin.val_castSucc] at hsum
    have hk1 := k.isLt; have hk2 := k'.isLt
    have hkeq : k' = k := Fin.ext (by omega)
    subst hkeq
    exact hk'.symm
  ext t
  let k : Fin (2 * n + 2) := ⟨t.val + 1, by omega⟩
  have hk := hstep k
  have h0 : k.val ≠ 0 := by simp [k]
  have hlast : k.val ≠ 2 * n + 1 := by simp [k]; omega
  have ht_eq : (⟨k.val - 1, by omega⟩ : Fin (2 * n)) = t := Fin.ext (by simp [k])
  dsimp only [pathEdge] at hk
  simp only [h0, hlast, ↓reduceDIte, ht_eq] at hk
  by_cases h1 : t ∈ A <;> by_cases h2 : t ∈ B
  · exact iff_of_true h1 h2
  · exfalso; simp only [h1, h2, ↓reduceDIte] at hk; exact absurd hk (by simp)
  · exfalso; simp only [h1, h2, ↓reduceDIte] at hk; exact absurd hk (by simp)
  · exact iff_of_false h1 h2

private lemma main_proof :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (port : E n × Bool → Fin N),
        (∀ (inst : Fintype G.edgeSet), N + (@SimpleGraph.edgeFinset _ G inst).card ≤ C * (n + 2) ^ 2) ∧
        Function.Injective port ∧
        (∀ i, ¬ G.Adj (port (i, false)) (port (i, true))) ∧
        let good := fun S : Finset (E n) => ∃ c : Fin N → Fin 3,
          (∀ a b, G.Adj a b → c a ≠ c b) ∧
          ∀ i ∈ S, c (port (i, false)) ≠ c (port (i, true))
        (∀ S, good S ↔ cutProp S) ∧
        ∀ [DecidablePred (fun S : Finset (E n) => S.card = 2 * (n + 1) ∧ ¬ good S ∧ ∀ i ∈ S, good (S.erase i))],
          Nat.choose (2 * n) n ≤ (Finset.univ.filter (fun S : Finset (E n) =>
            S.card = 2 * (n + 1) ∧ ¬ good S ∧ ∀ i ∈ S, good (S.erase i))).card := by
  refine ⟨40, by omega, ?_⟩
  intro n
  refine ⟨totalN n, gadgetGraph n, portFn, ?_, portFn_inj n, not_adj_port n, good_iff_cut n, ?_⟩
  · intro inst
    exact @size_bound n inst
  · intro instDec
    let T := @Finset.filter (Finset (E n))
      (fun S => S.card = 2 * (n + 1) ∧
        ¬ (∃ c : Fin (totalN n) → Fin 3, (∀ a b, (gadgetGraph n).Adj a b → c a ≠ c b) ∧
            ∀ i ∈ S, c (portFn (i, false)) ≠ c (portFn (i, true))) ∧
        ∀ i ∈ S, ∃ c : Fin (totalN n) → Fin 3, (∀ a b, (gadgetGraph n).Adj a b → c a ≠ c b) ∧
            ∀ j ∈ S.erase i, c (portFn (j, false)) ≠ c (portFn (j, true)))
      instDec Finset.univ
    let P := (Finset.univ : Finset (Fin (2 * n))).powersetCard n
    have hPcard : P.card = Nat.choose (2 * n) n := by
      simp [P, Finset.card_powersetCard]
    rw [← hPcard]
    have hle : P.attach.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun a => pathSet a.1 (Finset.mem_powersetCard.mp a.2).2)
      · intro a _
        change pathSet a.1 (Finset.mem_powersetCard.mp a.2).2 ∈ T
        dsimp only [T]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, pathSet_card a.1 _, ?_, ?_⟩
        · rw [good_iff_cut]
          exact pathSet_not_cut a.1 _
        · intro i hi
          rw [good_iff_cut]
          exact pathSet_erase_cut a.1 _ i hi
      · intro a _ b _ hab
        exact Subtype.ext (pathSet_inj a.1 b.1 _ _ hab)
    simpa using hle

end PEqualNP.Outside.L_pcx_693

theorem PEqualNP.Outside.L_pcx_693 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
  let V := Fin (n+2) × Fin (n+2)
  let E := (Fin (n+2) × Fin (n+1)) ⊕ (Fin (n+1) × Fin (n+2))
  let tail : E → V := Sum.elim (fun z => (z.1,z.2.castSucc)) (fun z => (z.1.castSucc,z.2))
  let head : E → V := Sum.elim (fun z => (z.1,z.2.succ)) (fun z => (z.1.succ,z.2))
  let u : V := (Fin.last (n+1),0)
  let v : V := (Fin.last (n+1),(0 : Fin (n+1)).succ)
  let cut := fun S : Finset E => ∃ K : Finset V, v ∈ K ∧ u ∉ K ∧
    (∀ i, tail i ∈ K → head i ∈ K) ∧ (∀ i ∈ S, head i ∈ K → tail i ∈ K)
  ∃ (N : ℕ) (G : SimpleGraph (Fin N)) (port : E × Bool → Fin N),
    N + G.edgeFinset.card ≤ C*(n+2)^2 ∧ Function.Injective port ∧
    (∀ i, ¬ G.Adj (port (i,false)) (port (i,true))) ∧
    let good := fun S : Finset E => ∃ c : Fin N → Fin 3,
      (∀ a b, G.Adj a b → c a ≠ c b) ∧
      ∀ i ∈ S, c (port (i,false)) ≠ c (port (i,true))
    (∀ S, good S ↔ cut S) ∧
      Nat.choose (2*n) n ≤ (Finset.univ.filter (fun S : Finset E =>
        S.card = 2*(n+1) ∧ ¬ good S ∧ ∀ i ∈ S, good (S.erase i))).card) := by
  obtain ⟨C, hC, hmain⟩ := PEqualNP.Outside.L_pcx_693.main_proof
  refine ⟨C, hC, ?_⟩
  intro n
  obtain ⟨N, G, port, hsize, hinj, hnadj, hiff, hcnt⟩ := hmain n
  refine ⟨N, G, port, hsize _, hinj, hnadj, hiff, ?_⟩
  · have hU : ∀ (i1 i2 : Fintype (Finset (PEqualNP.Outside.L_pcx_693.E n))),
        @Finset.univ (Finset (PEqualNP.Outside.L_pcx_693.E n)) i1 =
        @Finset.univ (Finset (PEqualNP.Outside.L_pcx_693.E n)) i2 :=
      fun i1 i2 => congrArg (@Finset.univ _) (Subsingleton.elim i1 i2)
    have h1 := @hcnt (fun _ => Classical.propDecidable _)
    have heq : @Finset.filter (Finset (PEqualNP.Outside.L_pcx_693.E n))
        (fun S => S.card = 2 * (n + 1) ∧
          ¬ (∃ c : Fin N → Fin 3, (∀ a b, G.Adj a b → c a ≠ c b) ∧
              ∀ i ∈ S, c (port (i, false)) ≠ c (port (i, true))) ∧
          ∀ i ∈ S, ∃ c : Fin N → Fin 3, (∀ a b, G.Adj a b → c a ≠ c b) ∧
              ∀ j ∈ @Finset.erase _ (fun _ _ => Classical.propDecidable _) S i,
                c (port (j, false)) ≠ c (port (j, true)))
        (fun _ => Classical.propDecidable _)
        (@Finset.univ _ _) =
      @Finset.filter (Finset (PEqualNP.Outside.L_pcx_693.E n))
        (fun S => S.card = 2 * (n + 1) ∧
          ¬ (∃ c : Fin N → Fin 3, (∀ a b, G.Adj a b → c a ≠ c b) ∧
              ∀ i ∈ S, c (port (i, false)) ≠ c (port (i, true))) ∧
          ∀ i ∈ S, ∃ c : Fin N → Fin 3, (∀ a b, G.Adj a b → c a ≠ c b) ∧
              ∀ j ∈ S.erase i,
                c (port (j, false)) ≠ c (port (j, true)))
        (fun _ => Classical.propDecidable _) Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have her : ∀ i, @Finset.erase _ (fun _ _ => Classical.propDecidable _) S i = S.erase i := by
        intro i; ext x; simp
      simp_rw [her]
    rw [heq]
    exact h1
