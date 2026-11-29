import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2373_aux

noncomputable section

open scoped Classical

-- =====================================================================
-- Section 1: List bank and error/erasure counting helpers
-- =====================================================================

private lemma list_sum_map_eq_count_sum {n : Nat} (p : Fin n → Nat) :
    ∀ bank : List (Fin n), (bank.map p).sum = ∑ x : Fin n, bank.count x * p x
  | [] => by simp
  | y :: ys => by
    rw [List.map_cons, List.sum_cons, list_sum_map_eq_count_sum p ys]
    have h1 : ∀ x : Fin n, (y :: ys).count x * p x =
        (if x = y then p x else 0) + ys.count x * p x := by
      intro x
      rw [List.count_cons]
      by_cases hxy : x = y
      · subst hxy; simp [add_mul, add_comm]
      · simp [hxy, beq_iff_eq, Ne.symm hxy]
    simp_rw [h1, Finset.sum_add_distrib]
    simp

private lemma flatMap_replicate_count {X : Type*} [DecidableEq X] (m : X → Nat) :
    ∀ (L : List X), L.Nodup → ∀ x ∈ L,
      (L.flatMap (fun y => List.replicate (m y) y)).count x = m x
  | [], _, _, hx => by simp at hx
  | a :: as, hnd, x, hx => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append]
    by_cases hxa : x = a
    · subst hxa
      have h0 : (as.flatMap (fun y => List.replicate (m y) y)).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_flatMap] at hmem
        rcases hmem with ⟨y, hy, hyx⟩
        rw [List.mem_replicate] at hyx
        exact hnd.1 (hyx.2 ▸ hy)
      simp [h0]
    · have hxas : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact (hxa rfl).elim
        · exact h
      have h0 : (List.replicate (m a) a).count x = 0 := by
        rw [List.count_eq_zero, List.mem_replicate]
        intro h; exact hxa h.2
      rw [h0, zero_add]
      exact flatMap_replicate_count m as hnd.2 x hxas

private lemma flatMap_replicate_sum {X : Type*} (m p : X → Nat) :
    ∀ L : List X,
      ((L.flatMap (fun y => List.replicate (m y) y)).map p).sum =
        (L.map (fun y => m y * p y)).sum
  | [] => by simp
  | a :: as => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_replicate, List.sum_replicate, smul_eq_mul, flatMap_replicate_sum m p as]

private def mkBank {n : Nat} (m : Fin n → Nat) : List (Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap (fun x => List.replicate (m x) x)

private lemma mkBank_count {n : Nat} (m : Fin n → Nat) (x : Fin n) :
    (mkBank m).count x = m x := by
  apply flatMap_replicate_count m (Finset.univ : Finset (Fin n)).toList (Finset.nodup_toList _)
  simp

private lemma mkBank_sum {n : Nat} (m p : Fin n → Nat) :
    ((mkBank m).map p).sum = ∑ x : Fin n, m x * p x := by
  unfold mkBank
  rw [flatMap_replicate_sum, Finset.sum_eq_multiset_sum, ← Finset.coe_toList Finset.univ,
    Multiset.map_coe, Multiset.sum_coe]

private lemma count_le_filter_sum {X : Type*} [DecidableEq X]
    (P Q : X → Bool)
    (isNone : Option Bool → Bool) (hNone : ∀ o, isNone o = true ↔ o = none)
    (isErr : Option Bool × Bool → Bool)
    (hErr : ∀ v, isErr v = true ↔ v.1 ≠ none ∧ v.1 ≠ some v.2)
    (x₀ : X) (hdiff : P x₀ ≠ Q x₀) :
    ∀ (bank : List X) (ans : List (Option Bool)), ans.length = bank.length →
      bank.count x₀ ≤
        (ans.filter isNone).length +
        ((ans.zip (bank.map P)).filter isErr).length +
        ((ans.zip (bank.map Q)).filter isErr).length
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | y :: ys, o :: os, h => by
    have hlen : os.length = ys.length := by simpa using h
    have ih := count_le_filter_sum P Q isNone hNone isErr hErr x₀ hdiff ys os hlen
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    by_cases hy : y = x₀
    · subst hy
      rw [List.count_cons_self]
      cases o with
      | none =>
        have h1 : isNone none = true := (hNone none).mpr rfl
        simp only [h1, ↓reduceIte, List.length_cons]
        split_ifs <;> (try simp only [List.length_cons]) <;> omega
      | some b =>
        by_cases hbP : b = P y
        · have hbQ : b ≠ Q y := by rw [hbP]; exact hdiff
          have h3 : isErr (some b, Q y) = true :=
            (hErr _).mpr ⟨by simp, by simp [hbQ]⟩
          simp only [h3, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
        · have h2 : isErr (some b, P y) = true :=
            (hErr _).mpr ⟨by simp, by simp [hbP]⟩
          simp only [h2, ↓reduceIte, List.length_cons]
          split_ifs <;> (try simp only [List.length_cons]) <;> omega
    · rw [List.count_cons_of_ne hy]
      split_ifs <;> (try simp only [List.length_cons]) <;> omega

private lemma exists_ans_of_count_le {X : Type*} [DecidableEq X]
    (P Q : X → Bool)
    (isNone : Option Bool → Bool) (hNone : ∀ o, isNone o = true ↔ o = none)
    (isErr : Option Bool × Bool → Bool)
    (hErr : ∀ v, isErr v = true ↔ v.1 ≠ none ∧ v.1 ≠ some v.2)
    (x₀ : X) (honly : ∀ y, P y ≠ Q y → y = x₀) :
    ∀ (bank : List X) (e sI sJ : Nat), bank.count x₀ ≤ e + sI + sJ →
      ∃ ans : List (Option Bool),
        ans.length = bank.length ∧
        (ans.filter isNone).length ≤ e ∧
        ((ans.zip (bank.map P)).filter isErr).length ≤ sI ∧
        ((ans.zip (bank.map Q)).filter isErr).length ≤ sJ
  | [], e, sI, sJ, _ => ⟨[], by simp⟩
  | y :: ys, e, sI, sJ, hcnt => by
    by_cases hy : y = x₀
    · subst hy
      rw [List.count_cons_self] at hcnt
      by_cases he : 0 < e
      · rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys (e - 1) sI sJ (by omega) with
          ⟨os, hlen, h1, h2, h3⟩
        refine ⟨none :: os, by simp [hlen], ?_, ?_, ?_⟩
        · simp only [List.filter_cons]
          have hn : isNone none = true := (hNone none).mpr rfl
          simp only [hn, ↓reduceIte, List.length_cons]; omega
        · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          have hf : isErr (none, P y) = false := by
            cases h : isErr (none, P y)
            · rfl
            · exact ((hErr _).mp h).1 rfl |> False.elim
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
        · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
          have hf : isErr (none, Q y) = false := by
            cases h : isErr (none, Q y)
            · rfl
            · exact ((hErr _).mp h).1 rfl |> False.elim
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3
      · by_cases hsI : 0 < sI
        · rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys e (sI - 1) sJ (by omega) with
            ⟨os, hlen, h1, h2, h3⟩
          refine ⟨some (Q y) :: os, by simp [hlen], ?_, ?_, ?_⟩
          · simp only [List.filter_cons]
            have hf : isNone (some (Q y)) = false := by
              cases h : isNone (some (Q y))
              · rfl
              · exact absurd ((hNone _).mp h) (by simp)
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            have hf : isErr (some (Q y), Q y) = false := by
              cases h : isErr (some (Q y), Q y)
              · rfl
              · exact ((hErr _).mp h).2 rfl |> False.elim
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3
        · have hsJ : 0 < sJ := by omega
          rcases exists_ans_of_count_le P Q isNone hNone isErr hErr y honly ys e sI (sJ - 1) (by omega) with
            ⟨os, hlen, h1, h2, h3⟩
          refine ⟨some (P y) :: os, by simp [hlen], ?_, ?_, ?_⟩
          · simp only [List.filter_cons]
            have hf : isNone (some (P y)) = false := by
              cases h : isNone (some (P y))
              · rfl
              · exact absurd ((hNone _).mp h) (by simp)
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            have hf : isErr (some (P y), P y) = false := by
              cases h : isErr (some (P y), P y)
              · rfl
              · exact ((hErr _).mp h).2 rfl |> False.elim
            simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
          · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
            split_ifs <;> (try simp only [List.length_cons]) <;> omega
    · rw [List.count_cons_of_ne hy] at hcnt
      have hPQ : P y = Q y := by
        by_contra hne
        exact hy (honly y hne)
      rcases exists_ans_of_count_le P Q isNone hNone isErr hErr x₀ honly ys e sI sJ hcnt with
        ⟨os, hlen, h1, h2, h3⟩
      refine ⟨some (P y) :: os, by simp [hlen], ?_, ?_, ?_⟩
      · simp only [List.filter_cons]
        have hf : isNone (some (P y)) = false := by
          cases h : isNone (some (P y))
          · rfl
          · exact absurd ((hNone _).mp h) (by simp)
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h1
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
        have hf : isErr (some (P y), P y) = false := by
          cases h : isErr (some (P y), P y)
          · rfl
          · exact ((hErr _).mp h).2 rfl |> False.elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h2
      · simp only [List.map_cons, List.zip_cons_cons, List.filter_cons, ← hPQ]
        have hf : isErr (some (P y), P y) = false := by
          cases h : isErr (some (P y), P y)
          · rfl
          · exact ((hErr _).mp h).2 rfl |> False.elim
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact h3

-- =====================================================================
-- Section 2: Capacitated bipartite max-flow / min-vertex-cover
-- =====================================================================

private def ValidFlow {n : Nat} (E : Fin n → Fin n → Prop) (p : Fin n → Nat)
    (f : Fin n → Fin n → Nat) : Prop :=
  (∀ x, (∑ y, f x y) ≤ p x) ∧
  (∀ y, (∑ x, f x y) ≤ p y) ∧
  (∀ x y, 0 < f x y → E x y)

private def flowVal {n : Nat} (f : Fin n → Fin n → Nat) : Nat :=
  ∑ x, ∑ y, f x y

private lemma flowVal_le_sum {n : Nat} (E : Fin n → Fin n → Prop) (p : Fin n → Nat)
    (f : Fin n → Fin n → Nat) (hf : ValidFlow E p f) :
    flowVal f ≤ ∑ x, p x :=
  Finset.sum_le_sum (fun x _ => hf.1 x)

private def IsAlt {X : Type*} (E : X → X → Prop) (f : X → X → Nat) : List (X × X) → Prop
  | [] => True
  | [(x, y)] => E x y
  | (x₁, y₁) :: (x₂, y₂) :: rest => E x₁ y₁ ∧ 0 < f x₂ y₁ ∧ IsAlt E f ((x₂, y₂) :: rest)

private lemma isAlt_append_iff {X : Type*} (E : X → X → Prop) (f : X → X → Nat) :
    ∀ (a b : List (X × X)) (ha : a ≠ []) (hb : b ≠ []),
      IsAlt E f (a ++ b) ↔
        IsAlt E f a ∧ IsAlt E f b ∧ 0 < f (b.head hb).1 (a.getLast ha).2
  | [], _, ha, _ => (ha rfl).elim
  | [(x, y)], b, _, hb => by
    cases b with
    | nil => exact (hb rfl).elim
    | cons e bs =>
      simp only [List.singleton_append, IsAlt, List.head_cons, List.getLast_singleton]
      tauto
  | (x₁, y₁) :: (x₂, y₂) :: rest, b, _, hb => by
    have ha' : (x₂, y₂) :: rest ≠ [] := List.cons_ne_nil _ _
    have ih := isAlt_append_iff E f ((x₂, y₂) :: rest) b ha' hb
    simp only [List.cons_append, IsAlt, List.getLast_cons ha']
    tauto

private lemma isAlt_mem_E {X : Type*} (E : X → X → Prop) (f : X → X → Nat) :
    ∀ (l : List (X × X)), IsAlt E f l → ∀ e ∈ l, E e.1 e.2
  | [], _, _, he => by simp at he
  | [(x, y)], h, e, he => by
    simp only [List.mem_singleton] at he
    subst he; exact h
  | (x₁, y₁) :: (x₂, y₂) :: rest, h, e, he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact h.1
    · exact isAlt_mem_E E f ((x₂, y₂) :: rest) h.2.2 e he'

private def bwdEdges {X : Type*} : List (X × X) → List (X × X)
  | [] => []
  | [_] => []
  | (_, y₁) :: (x₂, y₂) :: rest => (x₂, y₁) :: bwdEdges ((x₂, y₂) :: rest)

private lemma bwdEdges_mem_pos {X : Type*} (E : X → X → Prop) (f : X → X → Nat) :
    ∀ (l : List (X × X)), IsAlt E f l → ∀ e ∈ bwdEdges l, 0 < f e.1 e.2
  | [], _, _, he => by simp [bwdEdges] at he
  | [_], _, _, he => by simp [bwdEdges] at he
  | (_, y₁) :: (x₂, y₂) :: rest, h, e, he => by
    simp only [bwdEdges, List.mem_cons] at he
    rcases he with rfl | he'
    · exact h.2.1
    · exact bwdEdges_mem_pos E f ((x₂, y₂) :: rest) h.2.2 e he'

private lemma bwdEdges_map_fst {X : Type*} :
    ∀ (l : List (X × X)), (bwdEdges l).map Prod.fst = l.tail.map Prod.fst
  | [] => rfl
  | [_] => rfl
  | (_, _) :: (x₂, y₂) :: rest => by
    simp only [bwdEdges, List.map_cons, List.tail_cons]
    congr 1
    exact bwdEdges_map_fst ((x₂, y₂) :: rest)

private lemma bwdEdges_map_snd {X : Type*} :
    ∀ (l : List (X × X)), (bwdEdges l).map Prod.snd = l.dropLast.map Prod.snd
  | [] => rfl
  | [_] => rfl
  | (_, y₁) :: (x₂, y₂) :: rest => by
    simp only [bwdEdges, List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
    congr 1
    exact bwdEdges_map_snd ((x₂, y₂) :: rest)

private lemma fwd_bwd_disjoint {X : Type*} :
    ∀ (l : List (X × X)), (l.map Prod.fst).Nodup → (l.map Prod.snd).Nodup →
      ∀ e ∈ l, e ∉ bwdEdges l
  | [], _, _, _, he, _ => by simp at he
  | [_], _, _, _, _, hb => by simp [bwdEdges] at hb
  | (x₁, y₁) :: (x₂, y₂) :: rest, hnd1, hnd2, e, he, hb => by
    rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
    simp only [bwdEdges, List.mem_cons] at hb
    rcases List.mem_cons.mp he with rfl | he'
    · rcases hb with hEq | hb'
      · have hx : x₁ = x₂ := congrArg Prod.fst hEq
        exact hnd1.1 (by simp [hx])
      · have hy : y₁ ∈ (bwdEdges ((x₂, y₂) :: rest)).map Prod.snd :=
          List.mem_map.mpr ⟨(x₁, y₁), hb', rfl⟩
        rw [bwdEdges_map_snd] at hy
        rcases List.mem_map.mp hy with ⟨p, hp, hpy⟩
        have hp' : p ∈ (x₂, y₂) :: rest := List.dropLast_subset _ hp
        exact hnd2.1 (by rw [← hpy]; exact List.mem_map.mpr ⟨p, hp', rfl⟩)
    · rcases hb with rfl | hb'
      · exact hnd2.1 (List.mem_map.mpr ⟨(x₂, y₁), he', rfl⟩)
      · exact fwd_bwd_disjoint ((x₂, y₂) :: rest) hnd1.2 hnd2.2 e he' hb'

private lemma not_nodup_map_split {α β : Type*} (g : α → β) :
    ∀ l : List α, ¬ (l.map g).Nodup →
      ∃ a e₁ b e₂ c, l = a ++ e₁ :: b ++ e₂ :: c ∧ g e₁ = g e₂
  | [], h => (h List.nodup_nil).elim
  | x :: xs, h => by
    rw [List.map_cons, List.nodup_cons] at h
    by_cases hmem : g x ∈ xs.map g
    · rcases List.mem_map.mp hmem with ⟨y, hy, hgy⟩
      rcases List.append_of_mem hy with ⟨b, c, rfl⟩
      exact ⟨[], x, b, y, c, rfl, hgy.symm⟩
    · have hxs : ¬ (xs.map g).Nodup := fun hnd => h ⟨hmem, hnd⟩
      rcases not_nodup_map_split g xs hxs with ⟨a, e₁, b, e₂, c, hEq, hge⟩
      exact ⟨x :: a, e₁, b, e₂, c, by simp [hEq], hge⟩

private lemma nodup_fst_unique {X : Type*} :
    ∀ (l : List (X × X)), (l.map Prod.fst).Nodup →
      ∀ x y₁ y₂, (x, y₁) ∈ l → (x, y₂) ∈ l → y₁ = y₂
  | [], _, _, _, _, h1, _ => by simp at h1
  | (a, b) :: rest, hnd, x, y₁, y₂, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1a | h1r <;> rcases List.mem_cons.mp h2 with h2a | h2r
    · exact congrArg Prod.snd (h1a.trans h2a.symm)
    · exfalso
      have hx : a = x := (congrArg Prod.fst h1a).symm
      exact hnd.1 (hx ▸ List.mem_map.mpr ⟨(x, y₂), h2r, rfl⟩)
    · exfalso
      have hx : a = x := (congrArg Prod.fst h2a).symm
      exact hnd.1 (hx ▸ List.mem_map.mpr ⟨(x, y₁), h1r, rfl⟩)
    · exact nodup_fst_unique rest hnd.2 x y₁ y₂ h1r h2r

private lemma nodup_snd_unique {X : Type*} :
    ∀ (l : List (X × X)), (l.map Prod.snd).Nodup →
      ∀ x₁ x₂ y, (x₁, y) ∈ l → (x₂, y) ∈ l → x₁ = x₂
  | [], _, _, _, _, h1, _ => by simp at h1
  | (a, b) :: rest, hnd, x₁, x₂, y, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1a | h1r <;> rcases List.mem_cons.mp h2 with h2a | h2r
    · exact congrArg Prod.fst (h1a.trans h2a.symm)
    · exfalso
      have hy : b = y := (congrArg Prod.snd h1a).symm
      exact hnd.1 (hy ▸ List.mem_map.mpr ⟨(x₂, y), h2r, rfl⟩)
    · exfalso
      have hy : b = y := (congrArg Prod.snd h2a).symm
      exact hnd.1 (hy ▸ List.mem_map.mpr ⟨(x₁, y), h1r, rfl⟩)
    · exact nodup_snd_unique rest hnd.2 x₁ x₂ y h1r h2r

private lemma sum_inc_one {n : Nat} (g : Fin n → Nat) (a : Fin n) :
    (∑ i : Fin n, if i = a then g i + 1 else g i) = (∑ i : Fin n, g i) + 1 := by
  have h : (∑ i : Fin n, if i = a then g i + 1 else g i) =
      ∑ i : Fin n, (g i + if i = a then 1 else 0) := by
    apply Finset.sum_congr rfl; intro i _; split <;> omega
  rw [h, Finset.sum_add_distrib]
  simp

private lemma sum_inc_dec {n : Nat} (g : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) (hb : 0 < g b) :
    (∑ i : Fin n, if i = a then g i + 1 else if i = b then g i - 1 else g i) =
      ∑ i : Fin n, g i := by
  have h1 : (∑ i : Fin n, if i = a then g i + 1 else if i = b then g i - 1 else g i) + 1 =
      (∑ i : Fin n, g i) + 1 := by
    have hl : (∑ i : Fin n, if i = a then g i + 1 else if i = b then g i - 1 else g i) + 1 =
        ∑ i : Fin n, ((if i = a then g i + 1 else if i = b then g i - 1 else g i) +
          if i = b then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp
    have hr : (∑ i : Fin n, g i) + 1 = ∑ i : Fin n, (g i + if i = a then 1 else 0) := by
      rw [Finset.sum_add_distrib]; simp
    rw [hl, hr]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hia : i = a
    · subst hia; simp [hab]
    · by_cases hib : i = b
      · subst hib; simp [hia]; omega
      · simp [hia, hib]
  omega

private lemma exists_augment_of_good_path {n : Nat} (E : Fin n → Fin n → Prop) (p : Fin n → Nat)
    (f : Fin n → Fin n → Nat) (hf : ValidFlow E p f)
    (path : List (Fin n × Fin n)) (hne : path ≠ [])
    (halt : IsAlt E f path)
    (hnd1 : (path.map Prod.fst).Nodup) (hnd2 : (path.map Prod.snd).Nodup)
    (hstart : (∑ y, f (path.head hne).1 y) < p (path.head hne).1)
    (hend : (∑ x, f x (path.getLast hne).2) < p (path.getLast hne).2) :
    ∃ f', ValidFlow E p f' ∧ flowVal f' = flowVal f + 1 := by
  let bwd := bwdEdges path
  let f' : Fin n → Fin n → Nat := fun x y =>
    if (x, y) ∈ path then f x y + 1
    else if (x, y) ∈ bwd then f x y - 1
    else f x y
  have hdisj : ∀ e ∈ path, e ∉ bwd := fwd_bwd_disjoint path hnd1 hnd2
  have hnd1_bwd : (bwd.map Prod.fst).Nodup := by
    rw [bwdEdges_map_fst]
    cases path with
    | nil => exact (hne rfl).elim
    | cons _ _ => exact (List.nodup_cons.mp (by simpa using hnd1)).2
  have hnd2_bwd : (bwd.map Prod.snd).Nodup := by
    rw [bwdEdges_map_snd]
    exact hnd2.sublist ((List.dropLast_sublist path).map Prod.snd)
  have hrow : ∀ x : Fin n,
      (∑ y, f' x y) = (∑ y, f x y) + if x = (path.head hne).1 then 1 else 0 := by
    intro x
    by_cases hxf : x ∈ path.map Prod.fst
    · rcases List.mem_map.mp hxf with ⟨⟨x1, y1⟩, hmem1, rfl⟩
      have huniq1 : ∀ y, (x1, y) ∈ path ↔ y = y1 :=
        fun y => ⟨fun h => nodup_fst_unique path hnd1 x1 y y1 h hmem1, fun h => h ▸ hmem1⟩
      by_cases hxb : x1 ∈ bwd.map Prod.fst
      · rcases List.mem_map.mp hxb with ⟨⟨x2, y2⟩, hmem2, hx2⟩
        simp only at hx2; subst hx2
        have huniq2 : ∀ y, (x2, y) ∈ bwd ↔ y = y2 :=
          fun y => ⟨fun h => nodup_fst_unique bwd hnd1_bwd x2 y y2 h hmem2, fun h => h ▸ hmem2⟩
        have hne_head : x2 ≠ (path.head hne).1 := by
          intro heq
          have hb' : x2 ∈ path.tail.map Prod.fst := by
            rw [← bwdEdges_map_fst]; exact hxb
          cases path with
          | nil => exact hne rfl
          | cons hd tl =>
            simp only [List.head_cons, List.tail_cons] at heq hb'
            rw [List.map_cons, List.nodup_cons] at hnd1
            exact hnd1.1 (heq ▸ hb')
        have hy12 : y1 ≠ y2 := by
          intro heq; subst heq; exact hdisj (x2, y1) hmem1 hmem2
        have hpos : 0 < f x2 y2 := bwdEdges_mem_pos E f path halt (x2, y2) hmem2
        simp only [hne_head, ↓reduceIte, add_zero]
        have hfn : ∀ y, f' x2 y =
            if y = y1 then f x2 y + 1 else if y = y2 then f x2 y - 1 else f x2 y := by
          intro y; simp only [f', huniq1 y, huniq2 y]
        simp_rw [hfn]
        exact sum_inc_dec (f x2) y1 y2 hy12 hpos
      · have hhead : x1 = (path.head hne).1 := by
          cases path with
          | nil => exact (hne rfl).elim
          | cons hd tl =>
            simp only [List.head_cons]
            rcases List.mem_cons.mp hmem1 with rfl | htl
            · rfl
            · exfalso; apply hxb
              rw [bwdEdges_map_fst, List.tail_cons]
              exact List.mem_map.mpr ⟨(x1, y1), htl, rfl⟩
        simp only [hhead, ↓reduceIte]
        have hfn : ∀ y, f' x1 y = if y = y1 then f x1 y + 1 else f x1 y := by
          intro y
          have hnb : (x1, y) ∉ bwd := fun hm => hxb (List.mem_map.mpr ⟨(x1, y), hm, rfl⟩)
          simp only [f', huniq1 y, hnb, ↓reduceIte]
        rw [← hhead]
        simp_rw [hfn]
        exact sum_inc_one (f x1) y1
    · have hne_head : x ≠ (path.head hne).1 := by
        intro heq; apply hxf
        exact List.mem_map.mpr ⟨path.head hne, List.head_mem hne, heq.symm⟩
      have hxb : x ∉ bwd.map Prod.fst := by
        rw [bwdEdges_map_fst]
        intro hmem; apply hxf
        rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
        exact List.mem_map.mpr ⟨e, List.mem_of_mem_tail he, rfl⟩
      simp only [hne_head, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro y _
      have h1 : (x, y) ∉ path := fun hm => hxf (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
      have h2 : (x, y) ∉ bwd := fun hm => hxb (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
      simp only [f', h1, h2, ↓reduceIte]
  have hcol : ∀ y : Fin n,
      (∑ x, f' x y) = (∑ x, f x y) + if y = (path.getLast hne).2 then 1 else 0 := by
    intro y
    by_cases hyf : y ∈ path.map Prod.snd
    · rcases List.mem_map.mp hyf with ⟨⟨x1, y1⟩, hmem1, rfl⟩
      have huniq1 : ∀ x, (x, y1) ∈ path ↔ x = x1 :=
        fun x => ⟨fun h => nodup_snd_unique path hnd2 x x1 y1 h hmem1, fun h => h ▸ hmem1⟩
      by_cases hyb : y1 ∈ bwd.map Prod.snd
      · rcases List.mem_map.mp hyb with ⟨⟨x2, y2⟩, hmem2, hy2⟩
        simp only at hy2; subst hy2
        have huniq2 : ∀ x, (x, y2) ∈ bwd ↔ x = x2 :=
          fun x => ⟨fun h => nodup_snd_unique bwd hnd2_bwd x x2 y2 h hmem2, fun h => h ▸ hmem2⟩
        have hne_last : y2 ≠ (path.getLast hne).2 := by
          intro heq
          have hb' : y2 ∈ path.dropLast.map Prod.snd := by
            rw [← bwdEdges_map_snd]; exact hyb
          have hnd_s : (path.dropLast.map Prod.snd ++ [(path.getLast hne).2]).Nodup := by
            have hmp : path.dropLast.map Prod.snd ++ [(path.getLast hne).2] =
                (path.dropLast ++ [path.getLast hne]).map Prod.snd := by simp
            rw [hmp, List.dropLast_append_getLast hne]
            exact hnd2
          rw [List.nodup_append] at hnd_s
          exact hnd_s.2.2 y2 hb' (path.getLast hne).2 (by simp) heq
        have hx12 : x1 ≠ x2 := by
          intro heq; subst heq; exact hdisj (x1, y2) hmem1 hmem2
        have hpos : 0 < f x2 y2 := bwdEdges_mem_pos E f path halt (x2, y2) hmem2
        simp only [hne_last, ↓reduceIte, add_zero]
        have hfn : ∀ x, f' x y2 =
            if x = x1 then f x y2 + 1 else if x = x2 then f x y2 - 1 else f x y2 := by
          intro x; simp only [f', huniq1 x, huniq2 x]
        simp_rw [hfn]
        exact sum_inc_dec (fun x => f x y2) x1 x2 hx12 hpos
      · have hlast : y1 = (path.getLast hne).2 := by
          have hsplit : path = path.dropLast ++ [path.getLast hne] :=
            (List.dropLast_append_getLast hne).symm
          have hmem' : (x1, y1) ∈ path.dropLast ++ [path.getLast hne] := hsplit ▸ hmem1
          rcases List.mem_append.mp hmem' with hdl | hgl
          · exfalso; apply hyb
            rw [bwdEdges_map_snd]
            exact List.mem_map.mpr ⟨(x1, y1), hdl, rfl⟩
          · rw [List.mem_singleton] at hgl
            exact congrArg Prod.snd hgl
        simp only [hlast, ↓reduceIte]
        have hfn : ∀ x, f' x y1 = if x = x1 then f x y1 + 1 else f x y1 := by
          intro x
          have hnb : (x, y1) ∉ bwd := fun hm => hyb (List.mem_map.mpr ⟨(x, y1), hm, rfl⟩)
          simp only [f', huniq1 x, hnb, ↓reduceIte]
        rw [← hlast]
        simp_rw [hfn]
        exact sum_inc_one (fun x => f x y1) x1
    · have hne_last : y ≠ (path.getLast hne).2 := by
        intro heq; apply hyf
        exact List.mem_map.mpr ⟨path.getLast hne, List.getLast_mem hne, heq.symm⟩
      have hyb : y ∉ bwd.map Prod.snd := by
        rw [bwdEdges_map_snd]
        intro hmem; apply hyf
        rcases List.mem_map.mp hmem with ⟨e, he, rfl⟩
        exact List.mem_map.mpr ⟨e, List.dropLast_subset _ he, rfl⟩
      simp only [hne_last, ↓reduceIte, add_zero]
      apply Finset.sum_congr rfl; intro x _
      have h1 : (x, y) ∉ path := fun hm => hyf (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
      have h2 : (x, y) ∉ bwd := fun hm => hyb (List.mem_map.mpr ⟨(x, y), hm, rfl⟩)
      simp only [f', h1, h2, ↓reduceIte]
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    rw [hrow x]
    split_ifs with hx
    · subst hx; omega
    · have := hf.1 x; omega
  · intro y
    rw [hcol y]
    split_ifs with hy
    · subst hy; omega
    · have := hf.2.1 y; omega
  · intro x y hpos
    simp only [f'] at hpos
    split_ifs at hpos with h1 h2
    · exact isAlt_mem_E E f path halt (x, y) h1
    · exact hf.2.2 x y (by omega)
    · exact hf.2.2 x y hpos
  · unfold flowVal
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    simp

private lemma capacitated_konig {n : Nat} (E : Fin n → Fin n → Prop) (p : Fin n → Nat) :
    ∃ (f : Fin n → Fin n → Nat) (L R : Finset (Fin n)),
      ValidFlow E p f ∧
      (∀ x y, E x y → x ∈ L ∨ y ∈ R) ∧
      flowVal f = (∑ x ∈ L, p x) + (∑ y ∈ R, p y) := by
  let P : Nat → Prop := fun k => ∃ f, ValidFlow E p f ∧ flowVal f = k
  let B := ∑ x : Fin n, p x
  have hP0 : P 0 := ⟨fun _ _ => 0, ⟨fun _ => by simp, fun _ => by simp, fun _ _ h => by simp at h⟩,
    by simp [flowVal]⟩
  let M := Nat.findGreatest P B
  have hPM : P M := Nat.findGreatest_spec (m := 0) (Nat.zero_le B) hP0
  have hmax : ∀ f, ValidFlow E p f → flowVal f ≤ M := fun f hf =>
    Nat.le_findGreatest (flowVal_le_sum E p f hf) ⟨f, hf, rfl⟩
  rcases hPM with ⟨f, hf, hfM⟩
  let ReachR : Fin n → Prop := fun y =>
    ∃ (path : List (Fin n × Fin n)) (hne : path ≠ []),
      IsAlt E f path ∧ (∑ y', f (path.head hne).1 y') < p (path.head hne).1 ∧
      (path.getLast hne).2 = y
  let ReachL : Fin n → Prop := fun x =>
    (∑ y, f x y) < p x ∨ ∃ y, ReachR y ∧ 0 < f x y
  have hstepR : ∀ x y, ReachL x → E x y → ReachR y := by
    intro x y hL hE
    rcases hL with hunsat | ⟨y₀, ⟨path, hne, halt, hst, hlast⟩, hpos⟩
    · exact ⟨[(x, y)], List.cons_ne_nil _ _, hE, hunsat, rfl⟩
    · refine ⟨path ++ [(x, y)], by simp, ?_, ?_, by simp⟩
      · rw [isAlt_append_iff E f path [(x, y)] hne (List.cons_ne_nil _ _)]
        refine ⟨halt, hE, ?_⟩
        simpa [hlast] using hpos
      · simpa [List.head_append_of_ne_nil hne] using hst
  have hno_unsatR : ∀ y, ReachR y → ∑ x, f x y = p y := by
    intro y hy
    have hle := hf.2.1 y
    by_contra hne_eq
    have hlt : (∑ x, f x y) < p y := Nat.lt_of_le_of_ne hle hne_eq
    let Good : List (Fin n × Fin n) → Prop := fun l =>
      ∃ hne : l ≠ [], IsAlt E f l ∧
        (∑ y', f (l.head hne).1 y') < p (l.head hne).1 ∧
        (∑ x', f x' (l.getLast hne).2) < p (l.getLast hne).2
    have hex : ∃ k, ∃ l, l.length = k ∧ Good l := by
      rcases hy with ⟨path, hne, halt, hst, hlast⟩
      exact ⟨path.length, path, rfl, hne, halt, hst, hlast ▸ hlt⟩
    let k0 := Nat.find hex
    have hk0 : ∃ l, l.length = k0 ∧ Good l := Nat.find_spec hex
    have hmin : ∀ l, Good l → k0 ≤ l.length := fun l hl => Nat.find_min' hex ⟨l, rfl, hl⟩
    rcases hk0 with ⟨path, hlen, hne, halt, hst, hend⟩
    have hnd1 : (path.map Prod.fst).Nodup := by
      by_contra hnot
      rcases not_nodup_map_split Prod.fst path hnot with ⟨a, e₁, b, e₂, c, hEq, hfst⟩
      cases a with
      | nil =>
        have hEq' : path = (e₁ :: b) ++ (e₂ :: c) := by simpa using hEq
        have halt' : IsAlt E f ((e₁ :: b) ++ (e₂ :: c)) := hEq' ▸ halt
        have hsub := (isAlt_append_iff E f (e₁ :: b) (e₂ :: c)
          (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).mp halt'
        have hhead_eq : (path.head hne).1 = e₂.1 := by
          have : path.head hne = e₁ := by simp [hEq']
          rw [this, hfst]
        have hlast_eq : path.getLast hne = (e₂ :: c).getLast (List.cons_ne_nil _ _) := by
          simp [hEq']
        have hgood : Good (e₂ :: c) :=
          ⟨List.cons_ne_nil _ _, hsub.2.1, hhead_eq ▸ hst, hlast_eq ▸ hend⟩
        have hle' := hmin (e₂ :: c) hgood
        have hlt' : (e₂ :: c).length < path.length := by simp [hEq']
        omega
      | cons a0 as =>
        have ha_ne : a0 :: as ≠ [] := List.cons_ne_nil _ _
        have hEq1 : path = (a0 :: as) ++ (e₁ :: (b ++ e₂ :: c)) := by simpa using hEq
        have hEq2 : path = ((a0 :: as) ++ e₁ :: b) ++ (e₂ :: c) := by simp [hEq]
        have h1 := (isAlt_append_iff E f (a0 :: as) (e₁ :: (b ++ e₂ :: c))
          ha_ne (List.cons_ne_nil _ _)).mp (hEq1 ▸ halt)
        have h2 := (isAlt_append_iff E f ((a0 :: as) ++ e₁ :: b) (e₂ :: c)
          (by simp) (List.cons_ne_nil _ _)).mp (hEq2 ▸ halt)
        let p' := (a0 :: as) ++ (e₂ :: c)
        have hp'_ne : p' ≠ [] := by simp [p']
        have hp'_alt : IsAlt E f p' := by
          rw [isAlt_append_iff E f (a0 :: as) (e₂ :: c) ha_ne (List.cons_ne_nil _ _)]
          refine ⟨h1.1, h2.2.1, ?_⟩
          simpa [← hfst] using h1.2.2
        have hhead_eq : p'.head hp'_ne = path.head hne := by simp [p', hEq1]
        have hlast_eq : p'.getLast hp'_ne = path.getLast hne := by simp [p', hEq2]
        have hgood : Good p' := ⟨hp'_ne, hp'_alt, hhead_eq ▸ hst, hlast_eq ▸ hend⟩
        have hle' := hmin p' hgood
        have hlt' : p'.length < path.length := by simp [p', hEq]
        omega
    have hnd2 : (path.map Prod.snd).Nodup := by
      by_contra hnot
      rcases not_nodup_map_split Prod.snd path hnot with ⟨a, e₁, b, e₂, c, hEq, hsnd⟩
      cases c with
      | nil =>
        have hEq' : path = (a ++ [e₁]) ++ (b ++ [e₂]) := by simp [hEq]
        have h1 := (isAlt_append_iff E f (a ++ [e₁]) (b ++ [e₂]) (by simp) (by simp)).mp
          (hEq' ▸ halt)
        let p' := a ++ [e₁]
        have hp'_ne : p' ≠ [] := by simp [p']
        have hhead_eq : p'.head hp'_ne = path.head hne := by
          cases a <;> simp [p', hEq']
        have hlast_eq : (path.getLast hne).2 = (p'.getLast hp'_ne).2 := by
          simp [p', hEq', hsnd]
        have hgood : Good p' := ⟨hp'_ne, h1.1, hhead_eq ▸ hst, hlast_eq ▸ hend⟩
        have hle' := hmin p' hgood
        have hlt' : p'.length < path.length := by simp [p', hEq]
        omega
      | cons c0 cs =>
        have hc_ne : c0 :: cs ≠ [] := List.cons_ne_nil _ _
        have hEq1 : path = (a ++ [e₁]) ++ (b ++ e₂ :: c0 :: cs) := by simp [hEq]
        have hEq2 : path = (a ++ e₁ :: b ++ [e₂]) ++ (c0 :: cs) := by simp [hEq]
        have h1 := (isAlt_append_iff E f (a ++ [e₁]) (b ++ e₂ :: c0 :: cs)
          (by simp) (by simp)).mp (hEq1 ▸ halt)
        have h2 := (isAlt_append_iff E f (a ++ e₁ :: b ++ [e₂]) (c0 :: cs)
          (by simp) hc_ne).mp (hEq2 ▸ halt)
        let p' := (a ++ [e₁]) ++ (c0 :: cs)
        have hp'_ne : p' ≠ [] := by simp [p']
        have hp'_alt : IsAlt E f p' := by
          rw [isAlt_append_iff E f (a ++ [e₁]) (c0 :: cs) (by simp) hc_ne]
          refine ⟨h1.1, h2.2.1, ?_⟩
          have hl1 : ((a ++ [e₁]).getLast (by simp)).2 = e₁.2 := by simp
          have hl2 : ((a ++ e₁ :: b ++ [e₂]).getLast (by simp)).2 = e₂.2 := by simp
          rw [hl1, hsnd, ← hl2]
          exact h2.2.2
        have hhead_eq : p'.head hp'_ne = path.head hne := by
          cases a <;> simp [p', hEq1]
        have hlast_eq : p'.getLast hp'_ne = path.getLast hne := by simp [p', hEq2]
        have hgood : Good p' := ⟨hp'_ne, hp'_alt, hhead_eq ▸ hst, hlast_eq ▸ hend⟩
        have hle' := hmin p' hgood
        have hlt' : p'.length < path.length := by simp [p', hEq]
        omega
    rcases exists_augment_of_good_path E p f hf path hne halt hnd1 hnd2 hst hend with
      ⟨f', hf', hval'⟩
    have := hmax f' hf'
    omega
  let L : Finset (Fin n) := Finset.univ.filter (fun x => ¬ ReachL x)
  let R : Finset (Fin n) := Finset.univ.filter (fun y => ReachR y)
  have hcov : ∀ x y, E x y → x ∈ L ∨ y ∈ R := by
    intro x y hE
    by_cases hL : ReachL x
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstepR x y hL hE⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
  have hzero_LR : ∀ x ∈ L, ∀ y ∈ R, f x y = 0 := by
    intro x hx y hy
    by_contra hne0
    have hpos : 0 < f x y := Nat.pos_of_ne_zero hne0
    have hRx : ReachL x := Or.inr ⟨y, (Finset.mem_filter.mp hy).2, hpos⟩
    exact (Finset.mem_filter.mp hx).2 hRx
  have hzero_nLnR : ∀ x ∉ L, ∀ y ∉ R, f x y = 0 := by
    intro x hx y hy
    by_contra hne0
    have hE : E x y := hf.2.2 x y (Nat.pos_of_ne_zero hne0)
    rcases hcov x y hE with h1 | h2
    · exact hx h1
    · exact hy h2
  have hsatL : ∀ x ∈ L, ∑ y, f x y = p x := by
    intro x hx
    have hle := hf.1 x
    have hnot : ¬ (∑ y, f x y) < p x := fun hlt => (Finset.mem_filter.mp hx).2 (Or.inl hlt)
    omega
  have hsatR : ∀ y ∈ R, ∑ x, f x y = p y := fun y hy => hno_unsatR y (Finset.mem_filter.mp hy).2
  have hval_eq : flowVal f = (∑ x ∈ L, p x) + (∑ y ∈ R, p y) := by
    unfold flowVal
    have hpart : ∀ x : Fin n, (∑ y, f x y) =
        (if x ∈ L then ∑ y, f x y else 0) + (∑ y ∈ R, f x y) := by
      intro x
      by_cases hx : x ∈ L
      · simp only [hx, ↓reduceIte]
        have h0 : ∑ y ∈ R, f x y = 0 := Finset.sum_eq_zero (fun y hy => hzero_LR x hx y hy)
        omega
      · simp only [hx, ↓reduceIte, zero_add]
        symm
        apply Finset.sum_subset (Finset.subset_univ R)
        intro y _ hyR
        exact hzero_nLnR x hx y hyR
    calc
      (∑ x : Fin n, ∑ y : Fin n, f x y)
          = ∑ x : Fin n, ((if x ∈ L then ∑ y, f x y else 0) + ∑ y ∈ R, f x y) :=
            Finset.sum_congr rfl (fun x _ => hpart x)
      _ = (∑ x : Fin n, if x ∈ L then ∑ y, f x y else 0) + ∑ x : Fin n, ∑ y ∈ R, f x y :=
            Finset.sum_add_distrib
      _ = (∑ x ∈ L, ∑ y : Fin n, f x y) + ∑ y ∈ R, ∑ x : Fin n, f x y := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
            congr 1
            exact Finset.sum_comm
      _ = (∑ x ∈ L, p x) + ∑ y ∈ R, p y := by
            congr 1
            · exact Finset.sum_congr rfl (fun x hx => hsatL x hx)
            · exact Finset.sum_congr rfl (fun y hy => hsatR y hy)
  exact ⟨f, L, R, hf, hcov, hval_eq⟩

-- =====================================================================
-- Section 3: Main theorem in clean Classical scope
-- =====================================================================

private lemma main_2373
    (n : Nat) (le : Fin n → Fin n → Prop)
    (hrefl : ∀ x, le x x) (htrans : ∀ x y z, le x y → le y z → le x z)
    (hanti : ∀ x y, le x y → le y x → x = y)
    (lo hi : Fin n) (hlohi : lo ≠ hi) (hlohi_bnd : ∀ x, le lo x ∧ le x hi)
    (A : Finset (Fin n)) (p : Fin n → Nat) (a c t z q : Nat)
    (hAne : A.Nonempty) (ha : 0 < a) (hc : 0 < c) (hact : a + c ≤ t) :
    let all := (Finset.univ : Finset (Fin n))
    let ideal := fun (I : Finset (Fin n)) => ∀ x y, le x y → y ∈ I → x ∈ I
    let spent := fun (I : Finset (Fin n)) => (if lo ∈ I then a else 0) + (if hi ∈ I then 0 else c)
    let price := fun (S : Finset (Fin n)) => ∑ x ∈ S, p x
    let works := ∃ P : Finset (Fin n) → List (Fin n),
      (∀ I : Finset (Fin n), ideal I → (((P (I ∩ A)).map p).sum) ≤ q) ∧
      (let ok := fun (I : Finset (Fin n)) (ans : List (Option Bool)) =>
         let bank := P (I ∩ A)
         let word := bank.map (fun x => decide (x ∈ I))
         ans.length = bank.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
           spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
       ∀ (I J : Finset (Fin n)) (ans : List (Option Bool)), ideal I → ideal J → I ∩ A = J ∩ A →
         ok I ans → ok J ans → I = J)
    let r := 2 * (t - (a + c)) + z + 1
    let pos := all.filter (fun x => ¬∃ u ∈ A, le x u)
    let neg := all.filter (fun x => ¬∃ u ∈ A, le u x)
    works ↔
      (∃ f : Fin n → Fin n → Nat,
        (∀ x, (∑ y, f x y) ≤ p x) ∧ (∀ y, (∑ x, f x y) ≤ p y) ∧
        (∀ x y, 0 < f x y → ∃ u ∈ A, le x u ∧ le u y) ∧
        r * price all ≤ q + r * (∑ x, ∑ y, f x y)) ∧
      r * price pos + (if hi ∈ pos then c * p hi else 0) ≤ q ∧
      r * price neg + (if lo ∈ neg then a * p lo else 0) ≤ q := by
  intro all ideal spent price works r pos neg
  let downS : Finset (Fin n) → Finset (Fin n) := fun S => all.filter (fun x => ∃ u ∈ S, le x u)
  let upOut : Finset (Fin n) → Finset (Fin n) := fun S => all.filter (fun x => ∃ v ∈ A \ S, le v x)
  let freeS : Finset (Fin n) → Finset (Fin n) := fun S => all.filter (fun x => (¬∃ u ∈ S, le x u) ∧ (¬∃ v ∈ A \ S, le v x))
  let E : Fin n → Fin n → Prop := fun x y => ∃ u ∈ A, le x u ∧ le u y
  have hspent_le : ∀ I : Finset (Fin n), spent I ≤ a + c := by
    intro I; dsimp only [spent]; split_ifs <;> omega
  have hspent_empty : spent ∅ = c := by
    dsimp only [spent]; simp
  have hspent_all : spent all = a := by
    dsimp only [spent]; simp [all]
  have hspent_proper : ∀ I : Finset (Fin n), ideal I → I ≠ ∅ → I ≠ all → spent I = a + c := by
    intro I hI hne hall
    have hlo : lo ∈ I := by
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      exact hI lo x (hlohi_bnd x).1 hx
    have hhi : hi ∉ I := by
      intro hhi
      apply hall
      ext x
      simp only [all, Finset.mem_univ, iff_true]
      exact hI x hi (hlohi_bnd x).2 hhi
    dsimp only [spent]
    simp [hlo, hhi]
  have hideal_empty : ideal ∅ := by intro x y _ hy; simp at hy
  have hideal_all : ideal all := by intro x y _ _; simp [all]
  have hideal_down : ∀ S : Finset (Fin n), ideal (downS S) := by
    intro S x y hxy hy
    simp only [downS, Finset.mem_filter, all, Finset.mem_univ, true_and] at hy ⊢
    rcases hy with ⟨u, hu, hyu⟩
    exact ⟨u, hu, htrans x y u hxy hyu⟩
  have hdisj_down_up : ∀ (I : Finset (Fin n)), ideal I → Disjoint (downS (I ∩ A)) (upOut (I ∩ A)) := by
    intro I hI
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [downS, upOut, Finset.mem_filter, all, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨u, hu, hxu⟩
    rcases h2 with ⟨v, hv, hvx⟩
    rw [Finset.mem_inter] at hu
    rw [Finset.mem_sdiff] at hv
    have hvI : v ∈ I := hI v u (htrans v x u hvx hxu) hu.1
    exact hv.2 (Finset.mem_inter.mpr ⟨hvI, hv.1⟩)
  have hprice_part : ∀ (I : Finset (Fin n)), ideal I →
      price (freeS (I ∩ A)) + price (downS (I ∩ A)) + price (upOut (I ∩ A)) = price all := by
    intro I hI
    have hdisj := hdisj_down_up I hI
    have hdisj2 : Disjoint (freeS (I ∩ A)) (downS (I ∩ A) ∪ upOut (I ∩ A)) := by
      rw [Finset.disjoint_left]
      intro x hx hdu
      simp only [freeS, downS, upOut, Finset.mem_union, Finset.mem_filter, all,
        Finset.mem_univ, true_and] at hx hdu
      rcases hdu with h1 | h2
      · exact hx.1 h1
      · exact hx.2 h2
    have hunion : freeS (I ∩ A) ∪ (downS (I ∩ A) ∪ upOut (I ∩ A)) = all := by
      ext x
      simp only [freeS, downS, upOut, Finset.mem_union, Finset.mem_filter, all,
        Finset.mem_univ, true_and, iff_true]
      by_cases h1 : ∃ u ∈ I ∩ A, le x u
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : ∃ v ∈ A \ (I ∩ A), le v x
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h2⟩
    dsimp only [price]
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj, add_assoc]
  have hcount_lb : ∀ (P : Finset (Fin n) → List (Fin n)),
      (let ok := fun (I : Finset (Fin n)) (ans : List (Option Bool)) =>
         let bank := P (I ∩ A)
         let word := bank.map (fun x => decide (x ∈ I))
         ans.length = bank.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
           spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
       ∀ (I J : Finset (Fin n)) (ans : List (Option Bool)), ideal I → ideal J → I ∩ A = J ∩ A →
         ok I ans → ok J ans → I = J) →
      ∀ (I J : Finset (Fin n)) (x₀ : Fin n), ideal I → ideal J → I ∩ A = J ∩ A → I ≠ J →
        (∀ y, y ≠ x₀ → (y ∈ I ↔ y ∈ J)) →
        (t - spent I) + (t - spent J) + z + 1 ≤ (P (I ∩ A)).count x₀ := by
    intro P hsep I J x₀ hI hJ hIA hne honly
    by_contra hlt
    have hle : (P (I ∩ A)).count x₀ ≤ z + (t - spent I) + (t - spent J) := by omega
    have hPonly : ∀ y, decide (y ∈ I) ≠ decide (y ∈ J) → y = x₀ := by
      intro y hdiff
      by_contra hy
      exact hdiff (by simp [honly y hy])
    rcases exists_ans_of_count_le
        (fun x => decide (x ∈ I)) (fun x => decide (x ∈ J))
        (fun o => decide (o = none)) (fun o => by simp)
        (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2)) (fun v => by simp)
        x₀ hPonly (P (I ∩ A)) z (t - spent I) (t - spent J) hle with
      ⟨ans, hlen, hz, hIerr, hJerr⟩
    have hsI := hspent_le I
    have hsJ := hspent_le J
    have hokI : ans.length = (P (I ∩ A)).length ∧
        (ans.filter (fun x => decide (x = none))).length ≤ z ∧
        spent I + ((ans.zip ((P (I ∩ A)).map (fun x => decide (x ∈ I)))).filter
          (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t :=
      ⟨hlen, hz, by omega⟩
    have hokJ : ans.length = (P (J ∩ A)).length ∧
        (ans.filter (fun x => decide (x = none))).length ≤ z ∧
        spent J + ((ans.zip ((P (J ∩ A)).map (fun x => decide (x ∈ J)))).filter
          (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t := by
      rw [← hIA]
      exact ⟨hlen, hz, by omega⟩
    exact hne (hsep I J ans hI hJ hIA hokI hokJ)
  constructor
  · rintro ⟨P, hbudget, hsep⟩
    have hfree_cnt : ∀ (I0 : Finset (Fin n)), ideal I0 → ∀ x ∈ freeS (I0 ∩ A), r ≤ (P (I0 ∩ A)).count x := by
      intro I0 hI0 x hx
      simp only [freeS, Finset.mem_filter, all, Finset.mem_univ, true_and] at hx
      let S := I0 ∩ A
      let I1 : Finset (Fin n) := downS S ∪ all.filter (fun y => le y x)
      let I2 : Finset (Fin n) := I1.erase x
      have hI1 : ideal I1 := by
        intro u v huv hv
        simp only [I1, downS, Finset.mem_union, Finset.mem_filter, all,
          Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨w, hw, hvw⟩ | hvx
        · exact Or.inl ⟨w, hw, htrans u v w huv hvw⟩
        · exact Or.inr (htrans u v x huv hvx)
      have hI2 : ideal I2 := by
        intro u v huv hv
        rw [Finset.mem_erase] at hv ⊢
        refine ⟨?_, hI1 u v huv hv.2⟩
        intro hux
        subst hux
        simp only [I1, downS, Finset.mem_union, Finset.mem_filter, all,
          Finset.mem_univ, true_and] at hv
        rcases hv.2 with ⟨w, hw, hvw⟩ | hvx
        · exact hx.1 ⟨w, hw, htrans u v w huv hvw⟩
        · exact hv.1 (hanti v u hvx huv)
      have hx_not_A : x ∉ A := by
        intro hxA
        by_cases hxS : x ∈ S
        · exact hx.1 ⟨x, hxS, hrefl x⟩
        · exact hx.2 ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxS⟩, hrefl x⟩
      have hI1A : I1 ∩ A = S := by
        ext u
        simp only [I1, S, downS, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, all,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, hw, huw⟩ | hux, huA⟩
          · exact ⟨hI0 u w huw hw.1, huA⟩
          · by_contra hnot
            exact hx.2 ⟨u, Finset.mem_sdiff.mpr ⟨huA, by simpa [Finset.mem_inter] using hnot⟩, hux⟩
        · rintro ⟨huI, huA⟩
          exact ⟨Or.inl ⟨u, ⟨huI, huA⟩, hrefl u⟩, huA⟩
      have hI2A : I2 ∩ A = S := by
        rw [← hI1A]
        ext u
        simp only [I2, Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hu1⟩, huA⟩; exact ⟨hu1, huA⟩
        · rintro ⟨hu1, huA⟩; exact ⟨⟨fun hux => hx_not_A (hux ▸ huA), hu1⟩, huA⟩
      have hxI1 : x ∈ I1 := by
        simp only [I1, Finset.mem_union, Finset.mem_filter, all, Finset.mem_univ, true_and]
        exact Or.inr (hrefl x)
      have hne : I1 ≠ I2 := by
        intro heq
        have h1 : x ∈ I2 := heq ▸ hxI1
        exact Finset.notMem_erase x I1 h1
      have honly : ∀ y, y ≠ x → (y ∈ I1 ↔ y ∈ I2) := by
        intro y hy; simp [I2, hy]
      have hlb := hcount_lb P hsep I1 I2 x hI1 hI2 (hI1A.trans hI2A.symm) hne honly
      rw [hI1A] at hlb
      have hs1 := hspent_le I1
      have hs2 := hspent_le I2
      dsimp only [r, S] at hlb ⊢
      omega
    have hcond1 : ∃ f : Fin n → Fin n → Nat,
        (∀ x, (∑ y, f x y) ≤ p x) ∧ (∀ y, (∑ x, f x y) ≤ p y) ∧
        (∀ x y, 0 < f x y → E x y) ∧
        r * price all ≤ q + r * (∑ x, ∑ y, f x y) := by
      rcases capacitated_konig E p with ⟨f, L, R, hf, hcov, hval⟩
      refine ⟨f, hf.1, hf.2.1, hf.2.2, ?_⟩
      let S : Finset (Fin n) := A.filter (fun u => ∀ x, le x u → x ∈ L)
      let I0 : Finset (Fin n) := downS S
      have hI0 : ideal I0 := hideal_down S
      have hI0A : I0 ∩ A = S := by
        ext u
        simp only [I0, downS, S, Finset.mem_inter, Finset.mem_filter, all,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w, ⟨hwA, hwL⟩, huw⟩, huA⟩
          exact ⟨huA, fun x hxu => hwL x (htrans x u w hxu huw)⟩
        · rintro ⟨huA, huL⟩
          exact ⟨⟨u, ⟨huA, huL⟩, hrefl u⟩, huA⟩
      have hdownL : downS (I0 ∩ A) ⊆ L := by
        intro x hx
        rw [hI0A] at hx
        simp only [downS, S, Finset.mem_filter, all, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨u, ⟨_, huL⟩, hxu⟩
        exact huL x hxu
      have hupR : upOut (I0 ∩ A) ⊆ R := by
        intro y hy
        rw [hI0A] at hy
        simp only [upOut, S, Finset.mem_sdiff, Finset.mem_filter, all,
          Finset.mem_univ, true_and] at hy
        rcases hy with ⟨v, ⟨hvA, hvnot⟩, hvy⟩
        have hnotall : ¬ ∀ x, le x v → x ∈ L := fun hall => hvnot ⟨hvA, hall⟩
        push_neg at hnotall
        rcases hnotall with ⟨x, hxv, hxL⟩
        rcases hcov x y ⟨v, hvA, hxv, hvy⟩ with hxL' | hyR
        · exact (hxL hxL').elim
        · exact hyR
      have hsum_free : r * price (freeS (I0 ∩ A)) ≤ q := by
        calc
          r * price (freeS (I0 ∩ A))
              = ∑ x ∈ freeS (I0 ∩ A), r * p x := by
                dsimp only [price]; rw [Finset.mul_sum]
          _ ≤ ∑ x ∈ freeS (I0 ∩ A), (P (I0 ∩ A)).count x * p x :=
                Finset.sum_le_sum (fun x hx => Nat.mul_le_mul_right (p x) (hfree_cnt I0 hI0 x hx))
          _ ≤ ∑ x : Fin n, (P (I0 ∩ A)).count x * p x :=
                Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = ((P (I0 ∩ A)).map p).sum :=
                (list_sum_map_eq_count_sum p (P (I0 ∩ A))).symm
          _ ≤ q := hbudget I0 hI0
      have hpL : price (downS (I0 ∩ A)) ≤ ∑ x ∈ L, p x :=
        Finset.sum_le_sum_of_subset hdownL
      have hpR : price (upOut (I0 ∩ A)) ≤ ∑ y ∈ R, p y :=
        Finset.sum_le_sum_of_subset hupR
      have hpart := hprice_part I0 hI0
      have hfv : (∑ x, ∑ y, f x y) = (∑ x ∈ L, p x) + (∑ y ∈ R, p y) := hval
      rw [hfv, ← hpart]
      have h1 : price (freeS (I0 ∩ A)) + price (downS (I0 ∩ A)) + price (upOut (I0 ∩ A)) ≤
          price (freeS (I0 ∩ A)) + ((∑ x ∈ L, p x) + (∑ y ∈ R, p y)) := by omega
      calc
        r * (price (freeS (I0 ∩ A)) + price (downS (I0 ∩ A)) + price (upOut (I0 ∩ A)))
            ≤ r * (price (freeS (I0 ∩ A)) + ((∑ x ∈ L, p x) + (∑ y ∈ R, p y))) :=
              Nat.mul_le_mul_left r h1
        _ = r * price (freeS (I0 ∩ A)) + r * ((∑ x ∈ L, p x) + (∑ y ∈ R, p y)) :=
              Nat.mul_add _ _ _
        _ ≤ q + r * ((∑ x ∈ L, p x) + (∑ y ∈ R, p y)) :=
              Nat.add_le_add_right hsum_free _
    have hcond2 : r * price pos + (if hi ∈ pos then c * p hi else 0) ≤ q := by
      have hIA_all : all ∩ A = A := by ext x; simp [all]
      have hfree_all : freeS (all ∩ A) = pos := by
        rw [hIA_all]
        ext x
        simp only [freeS, pos, Finset.mem_filter, Finset.sdiff_self, Finset.notMem_empty,
          false_and, exists_false, not_false_eq_true, and_true]
      have hhi_cnt : hi ∈ pos → r + c ≤ (P A).count hi := by
        intro hhipos
        let I2 : Finset (Fin n) := all.erase hi
        have hI2 : ideal I2 := by
          intro u v huv hv
          rw [Finset.mem_erase] at hv ⊢
          refine ⟨fun huhi => hv.1 (hanti v hi (hlohi_bnd v).2 (huhi ▸ huv)), Finset.mem_univ _⟩
        have hhi_not_A : hi ∉ A := by
          intro hhiA
          simp only [pos, Finset.mem_filter, all, Finset.mem_univ, true_and] at hhipos
          exact hhipos ⟨hi, hhiA, hrefl hi⟩
        have hI2A : I2 ∩ A = A := by
          ext u; simp only [I2, Finset.mem_inter, Finset.mem_erase, all, Finset.mem_univ, and_true]
          exact ⟨fun h => h.2, fun huA => ⟨fun huhi => hhi_not_A (huhi ▸ huA), huA⟩⟩
        have hne : all ≠ I2 := by
          intro heq
          have h1 : hi ∈ I2 := heq ▸ Finset.mem_univ hi
          exact Finset.notMem_erase hi all h1
        have honly : ∀ y, y ≠ hi → (y ∈ all ↔ y ∈ I2) := by intro y hy; simp [I2, hy, all]
        have hloI2 : lo ∈ I2 := Finset.mem_erase.mpr ⟨hlohi, Finset.mem_univ _⟩
        have hI2_ne : I2 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨lo, hloI2⟩
        have hsp2 : spent I2 = a + c := hspent_proper I2 hI2 hI2_ne hne.symm
        have hlb := hcount_lb P hsep all I2 hi hideal_all hI2 (hIA_all.trans hI2A.symm) hne honly
        rw [hIA_all, hspent_all, hsp2] at hlb
        dsimp only [r]
        omega
      have hsum_pos : r * price pos + (if hi ∈ pos then c * p hi else 0) =
          ∑ x ∈ pos, (r + if x = hi then c else 0) * p x := by
        have h1 : ∀ x ∈ pos, (r + if x = hi then c else 0) * p x =
            r * p x + (if x = hi then c * p x else 0) := by
          intro x _; split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · dsimp only [price]; rw [Finset.mul_sum]
        · simp
      rw [hsum_pos]
      calc
        ∑ x ∈ pos, (r + if x = hi then c else 0) * p x
            ≤ ∑ x ∈ pos, (P A).count x * p x := by
              apply Finset.sum_le_sum
              intro x hx
              apply Nat.mul_le_mul_right
              by_cases hxhi : x = hi
              · subst hxhi; simp only [↓reduceIte]; exact hhi_cnt hx
              · simp only [hxhi, ↓reduceIte]
                have hx' : x ∈ freeS (all ∩ A) := hfree_all.symm ▸ hx
                simpa [hIA_all] using hfree_cnt all hideal_all x hx'
        _ ≤ ∑ x : Fin n, (P A).count x * p x :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ((P A).map p).sum :=
              (list_sum_map_eq_count_sum p (P A)).symm
        _ ≤ q := by simpa [hIA_all] using hbudget all hideal_all
    have hcond3 : r * price neg + (if lo ∈ neg then a * p lo else 0) ≤ q := by
      have hIA_empty : (∅ : Finset (Fin n)) ∩ A = ∅ := Finset.empty_inter A
      have hfree_empty : freeS ((∅ : Finset (Fin n)) ∩ A) = neg := by
        rw [hIA_empty]
        ext x
        simp only [freeS, neg, Finset.mem_filter, Finset.sdiff_empty, Finset.notMem_empty,
          false_and, exists_false, not_false_eq_true, true_and]
      have hlo_cnt : lo ∈ neg → r + a ≤ (P ∅).count lo := by
        intro hloneg
        let I1 : Finset (Fin n) := {lo}
        have hI1 : ideal I1 := by
          intro u v huv hv
          rw [Finset.mem_singleton] at hv ⊢
          rw [hv] at huv
          exact hanti u lo huv (hlohi_bnd u).1
        have hlo_not_A : lo ∉ A := by
          intro hloA
          simp only [neg, Finset.mem_filter, all, Finset.mem_univ, true_and] at hloneg
          exact hloneg ⟨lo, hloA, hrefl lo⟩
        have hI1A : I1 ∩ A = ∅ := by
          ext u
          simp only [I1, Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, huA⟩
          exact hlo_not_A huA
        have hne : I1 ≠ ∅ := Finset.singleton_ne_empty lo
        have hI1_nall : I1 ≠ all := by
          intro heq
          have : hi ∈ I1 := heq ▸ Finset.mem_univ hi
          rw [Finset.mem_singleton] at this
          exact hlohi this.symm
        have hsp1 : spent I1 = a + c := hspent_proper I1 hI1 hne hI1_nall
        have honly : ∀ y, y ≠ lo → (y ∈ I1 ↔ y ∈ (∅ : Finset (Fin n))) := by intro y hy; simp [I1, hy]
        have hlb := hcount_lb P hsep I1 ∅ lo hI1 hideal_empty (hI1A.trans hIA_empty.symm) hne honly
        rw [hI1A, hsp1, hspent_empty] at hlb
        dsimp only [r]
        omega
      have hsum_neg : r * price neg + (if lo ∈ neg then a * p lo else 0) =
          ∑ x ∈ neg, (r + if x = lo then a else 0) * p x := by
        have h1 : ∀ x ∈ neg, (r + if x = lo then a else 0) * p x =
            r * p x + (if x = lo then a * p x else 0) := by
          intro x _; split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
        congr 1
        · dsimp only [price]; rw [Finset.mul_sum]
        · simp
      rw [hsum_neg]
      calc
        ∑ x ∈ neg, (r + if x = lo then a else 0) * p x
            ≤ ∑ x ∈ neg, (P ∅).count x * p x := by
              apply Finset.sum_le_sum
              intro x hx
              apply Nat.mul_le_mul_right
              by_cases hxlo : x = lo
              · subst hxlo; simp only [↓reduceIte]; exact hlo_cnt hx
              · simp only [hxlo, ↓reduceIte]
                have hx' : x ∈ freeS ((∅ : Finset (Fin n)) ∩ A) := hfree_empty.symm ▸ hx
                simpa [hIA_empty] using hfree_cnt ∅ hideal_empty x hx'
        _ ≤ ∑ x : Fin n, (P ∅).count x * p x :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = ((P ∅).map p).sum :=
              (list_sum_map_eq_count_sum p (P ∅)).symm
        _ ≤ q := by simpa [hIA_empty] using hbudget ∅ hideal_empty
    exact ⟨hcond1, hcond2, hcond3⟩
  · rintro ⟨⟨f, hf1, hf2, hfE, hfq⟩, hposq, hnegq⟩
    let mult : Finset (Fin n) → Fin n → Nat := fun S x =>
      if S = A then
        if x ∈ pos then r + (if x = hi then c else 0) else 0
      else if S = ∅ then
        if x ∈ neg then r + (if x = lo then a else 0) else 0
      else
        if x ∈ freeS S then r else 0
    let P : Finset (Fin n) → List (Fin n) := fun S => mkBank (mult S)
    refine ⟨P, ?_, ?_⟩
    · intro I hI
      dsimp only [P]
      rw [mkBank_sum]
      by_cases hSA : I ∩ A = A
      · have h1 : ∀ x : Fin n, mult (I ∩ A) x * p x =
            if x ∈ pos then r * p x + (if x = hi then c * p x else 0) else 0 := by
          intro x; simp only [mult, hSA, ↓reduceIte]
          split_ifs <;> ring
        simp_rw [h1]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
        have hrp : ∑ x ∈ pos, r * p x = r * price pos := by
          dsimp only [price]; rw [Finset.mul_sum]
        rw [hrp]
        simpa using hposq
      · by_cases hSe : I ∩ A = ∅
        · have h1 : ∀ x : Fin n, mult (I ∩ A) x * p x =
              if x ∈ neg then r * p x + (if x = lo then a * p x else 0) else 0 := by
            intro x
            have hneA : ∅ ≠ A := hAne.ne_empty.symm
            simp only [mult, hSe, hneA, ↓reduceIte]
            split_ifs <;> ring
          simp_rw [h1]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib]
          have hrn : ∑ x ∈ neg, r * p x = r * price neg := by
            dsimp only [price]; rw [Finset.mul_sum]
          rw [hrn]
          simpa using hnegq
        · have h1 : ∀ x : Fin n, mult (I ∩ A) x * p x =
              if x ∈ freeS (I ∩ A) then r * p x else 0 := by
            intro x; simp only [mult, hSA, hSe, ↓reduceIte]
            split_ifs <;> simp
          simp_rw [h1]
          rw [Finset.sum_ite_mem, Finset.univ_inter]
          have hrf : ∑ x ∈ freeS (I ∩ A), r * p x = r * price (freeS (I ∩ A)) := by
            dsimp only [price]; rw [Finset.mul_sum]
          rw [hrf]
          have hflow_le : (∑ x, ∑ y, f x y) ≤
              price (downS (I ∩ A)) + price (upOut (I ∩ A)) := by
            have hpt : ∀ x y : Fin n, f x y ≤
                (if x ∈ downS (I ∩ A) then f x y else 0) +
                (if y ∈ upOut (I ∩ A) then f x y else 0) := by
              intro x y
              by_cases h0 : f x y = 0
              · simp [h0]
              · rcases hfE x y (Nat.pos_of_ne_zero h0) with ⟨u, huA, hxu, huy⟩
                by_cases huS : u ∈ I ∩ A
                · have hx : x ∈ downS (I ∩ A) := by
                    simp only [downS, Finset.mem_filter, all, Finset.mem_univ, true_and]
                    exact ⟨u, huS, hxu⟩
                  simp only [hx, ↓reduceIte]; omega
                · have hy : y ∈ upOut (I ∩ A) := by
                    simp only [upOut, Finset.mem_filter, all, Finset.mem_univ, true_and]
                    exact ⟨u, Finset.mem_sdiff.mpr ⟨huA, huS⟩, huy⟩
                  simp only [hy, ↓reduceIte]; omega
            calc
              (∑ x : Fin n, ∑ y : Fin n, f x y)
                  ≤ ∑ x : Fin n, ∑ y : Fin n, ((if x ∈ downS (I ∩ A) then f x y else 0) +
                      (if y ∈ upOut (I ∩ A) then f x y else 0)) :=
                    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hpt x y))
              _ = (∑ x : Fin n, ∑ y : Fin n, if x ∈ downS (I ∩ A) then f x y else 0) +
                  (∑ x : Fin n, ∑ y : Fin n, if y ∈ upOut (I ∩ A) then f x y else 0) := by
                    simp_rw [Finset.sum_add_distrib]
              _ = (∑ x ∈ downS (I ∩ A), ∑ y : Fin n, f x y) +
                  (∑ y ∈ upOut (I ∩ A), ∑ x : Fin n, f x y) := by
                    congr 1
                    · trans (∑ x : Fin n, if x ∈ downS (I ∩ A) then ∑ y : Fin n, f x y else 0)
                      · apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
                      · rw [Finset.sum_ite_mem, Finset.univ_inter]
                    · rw [Finset.sum_comm]
                      trans (∑ y : Fin n, if y ∈ upOut (I ∩ A) then ∑ x : Fin n, f x y else 0)
                      · apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
                      · rw [Finset.sum_ite_mem, Finset.univ_inter]
              _ ≤ (∑ x ∈ downS (I ∩ A), p x) + (∑ y ∈ upOut (I ∩ A), p y) :=
                    Nat.add_le_add
                      (Finset.sum_le_sum (fun x _ => hf1 x))
                      (Finset.sum_le_sum (fun y _ => hf2 y))
          have hpart := hprice_part I hI
          have hmul : r * price (freeS (I ∩ A)) + r * (∑ x, ∑ y, f x y) ≤ r * price all := by
            rw [← hpart, ← Nat.mul_add]
            apply Nat.mul_le_mul_left
            omega
          omega
    · dsimp only
      intro I J ans hI hJ hIA hokI hokJ
      by_contra hne
      have hdiff_free : ∀ x, (x ∈ I ↔ x ∉ J) → x ∈ freeS (I ∩ A) := by
        intro x hdiff
        simp only [freeS, Finset.mem_filter, all, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, hxu⟩
          have huI : u ∈ I := (Finset.mem_inter.mp hu).1
          have huJ : u ∈ J := (Finset.mem_inter.mp (hIA ▸ hu)).1
          have hxI : x ∈ I := hI x u hxu huI
          have hxJ : x ∈ J := hJ x u hxu huJ
          exact (hdiff.mp hxI) hxJ
        · rintro ⟨v, hv, hvx⟩
          rw [Finset.mem_sdiff] at hv
          have hvnotI : v ∉ I := fun hvI => hv.2 (Finset.mem_inter.mpr ⟨hvI, hv.1⟩)
          have hvnotJ : v ∉ J := fun hvJ => hv.2 (hIA ▸ Finset.mem_inter.mpr ⟨hvJ, hv.1⟩)
          by_cases hxI : x ∈ I
          · exact hvnotI (hI v x hvx hxI)
          · have hxJ : x ∈ J := by_contra (fun hxnotJ => hxI (hdiff.mpr hxnotJ))
            exact hvnotJ (hJ v x hvx hxJ)
      have hex_diff : ∃ x, x ∈ I ↔ x ∉ J := by
        by_contra hall
        apply hne
        ext x
        by_cases hxI : x ∈ I <;> by_cases hxJ : x ∈ J
        · exact ⟨fun _ => hxJ, fun _ => hxI⟩
        · exact (hall ⟨x, ⟨fun _ => hxJ, fun _ => hxI⟩⟩).elim
        · exact (hall ⟨x, ⟨fun h => (hxI h).elim, fun h => (h hxJ).elim⟩⟩).elim
        · exact ⟨fun h => (hxI h).elim, fun h => (hxJ h).elim⟩
      have hboom : ∀ x₀, (x₀ ∈ I ↔ x₀ ∉ J) →
          (t - spent I) + (t - spent J) + z + 1 ≤ mult (I ∩ A) x₀ → False := by
        intro x₀ hdiff hbig
        have hPdiff : decide (x₀ ∈ I) ≠ decide (x₀ ∈ J) := by
          by_cases hxI : x₀ ∈ I
          · simp [hxI, hdiff.mp hxI]
          · have hxJ : x₀ ∈ J := by_contra (fun hxnotJ => hxI (hdiff.mpr hxnotJ))
            simp [hxI, hxJ]
        have hcnt := count_le_filter_sum
          (fun x => decide (x ∈ I)) (fun x => decide (x ∈ J))
          (fun o => decide (o = none)) (fun o => by simp)
          (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2)) (fun v => by simp)
          x₀ hPdiff (P (I ∩ A)) ans hokI.1
        have hm : (P (I ∩ A)).count x₀ = mult (I ∩ A) x₀ :=
          mkBank_count (mult (I ∩ A)) x₀
        rw [hm] at hcnt
        have hokI2 := hokI.2.1
        have hokI3 := hokI.2.2
        have hokJ3 : spent J + ((ans.zip ((P (I ∩ A)).map (fun x => decide (x ∈ J)))).filter
            (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t := by
          simpa [hIA] using hokJ.2.2
        have hsI := hspent_le I
        have hsJ := hspent_le J
        omega
      by_cases hSA : I ∩ A = A
      · have hIne : I ≠ ∅ := by
          rcases hAne with ⟨u, hu⟩
          have huI : u ∈ I := (Finset.mem_inter.mp (hSA.symm ▸ hu)).1
          exact Finset.nonempty_iff_ne_empty.mp ⟨u, huI⟩
        have hJne : J ≠ ∅ := by
          rcases hAne with ⟨u, hu⟩
          have huJ : u ∈ J := (Finset.mem_inter.mp ((hIA.symm.trans hSA).symm ▸ hu)).1
          exact Finset.nonempty_iff_ne_empty.mp ⟨u, huJ⟩
        by_cases hIall : I = all
        · have hJnall : J ≠ all := fun h => hne (hIall.trans h.symm)
          have hhi_not_J : hi ∉ J := by
            intro hhiJ; apply hJnall; ext x
            simp only [all, Finset.mem_univ, iff_true]
            exact hJ x hi (hlohi_bnd x).2 hhiJ
          have hhi_diff : hi ∈ I ↔ hi ∉ J := by simp [hIall, all, hhi_not_J]
          have hhi_pos : hi ∈ pos := by
            have hf := hdiff_free hi hhi_diff
            simp only [freeS, pos, hSA, Finset.mem_filter, all, Finset.mem_univ, true_and] at hf ⊢
            exact hf.1
          have hspI : spent I = a := hIall ▸ hspent_all
          have hspJ : spent J = a + c := hspent_proper J hJ hJne hJnall
          apply hboom hi hhi_diff
          simp only [mult, hSA, hhi_pos, ↓reduceIte, hspI, hspJ, r]
          omega
        · by_cases hJall : J = all
          · have hhi_not_I : hi ∉ I := by
              intro hhiI; apply hIall; ext x
              simp only [all, Finset.mem_univ, iff_true]
              exact hI x hi (hlohi_bnd x).2 hhiI
            have hhi_diff : hi ∈ I ↔ hi ∉ J := by simp [hJall, all, hhi_not_I]
            have hhi_pos : hi ∈ pos := by
              have hf := hdiff_free hi hhi_diff
              simp only [freeS, pos, hSA, Finset.mem_filter, all, Finset.mem_univ, true_and] at hf ⊢
              exact hf.1
            have hspI : spent I = a + c := hspent_proper I hI hIne hIall
            have hspJ : spent J = a := hJall ▸ hspent_all
            apply hboom hi hhi_diff
            simp only [mult, hSA, hhi_pos, ↓reduceIte, hspI, hspJ, r]
            omega
          · rcases hex_diff with ⟨x₀, hdiff⟩
            have hxpos : x₀ ∈ pos := by
              have hf := hdiff_free x₀ hdiff
              simp only [freeS, pos, hSA, Finset.mem_filter, all, Finset.mem_univ, true_and] at hf ⊢
              exact hf.1
            have hspI : spent I = a + c := hspent_proper I hI hIne hIall
            have hspJ : spent J = a + c := hspent_proper J hJ hJne hJall
            apply hboom x₀ hdiff
            simp only [mult, hSA, hxpos, ↓reduceIte, hspI, hspJ, r]
            split_ifs <;> omega
      · by_cases hSe : I ∩ A = ∅
        · have hInall : I ≠ all := by
            intro heq; apply hSA; rw [heq]; ext x; simp [all]
          have hJnall : J ≠ all := by
            intro heq; apply hSA; rw [hIA, heq]; ext x; simp [all]
          by_cases hIe : I = ∅
          · have hJne : J ≠ ∅ := fun h => hne (hIe.trans h.symm)
            have hlo_J : lo ∈ J := by
              rcases Finset.nonempty_iff_ne_empty.mpr hJne with ⟨x, hx⟩
              exact hJ lo x (hlohi_bnd x).1 hx
            have hlo_diff : lo ∈ I ↔ lo ∉ J := by simp [hIe, hlo_J]
            have hlo_neg : lo ∈ neg := by
              have hf := hdiff_free lo hlo_diff
              simp only [freeS, neg, hSe, Finset.sdiff_empty, Finset.mem_filter, all,
                Finset.mem_univ, true_and] at hf ⊢
              exact hf.2
            have hspI : spent I = c := hIe ▸ hspent_empty
            have hspJ : spent J = a + c := hspent_proper J hJ hJne hJnall
            have hneA : ∅ ≠ A := hAne.ne_empty.symm
            apply hboom lo hlo_diff
            simp only [mult, hSe, hneA, hlo_neg, ↓reduceIte, hspI, hspJ, r]
            omega
          · by_cases hJe : J = ∅
            · have hlo_I : lo ∈ I := by
                rcases Finset.nonempty_iff_ne_empty.mpr hIe with ⟨x, hx⟩
                exact hI lo x (hlohi_bnd x).1 hx
              have hlo_diff : lo ∈ I ↔ lo ∉ J := by simp [hJe, hlo_I]
              have hlo_neg : lo ∈ neg := by
                have hf := hdiff_free lo hlo_diff
                simp only [freeS, neg, hSe, Finset.sdiff_empty, Finset.mem_filter, all,
                  Finset.mem_univ, true_and] at hf ⊢
                exact hf.2
              have hspI : spent I = a + c := hspent_proper I hI hIe hInall
              have hspJ : spent J = c := hJe ▸ hspent_empty
              have hneA : ∅ ≠ A := hAne.ne_empty.symm
              apply hboom lo hlo_diff
              simp only [mult, hSe, hneA, hlo_neg, ↓reduceIte, hspI, hspJ, r]
              omega
            · rcases hex_diff with ⟨x₀, hdiff⟩
              have hxneg : x₀ ∈ neg := by
                have hf := hdiff_free x₀ hdiff
                simp only [freeS, neg, hSe, Finset.sdiff_empty, Finset.mem_filter, all,
                  Finset.mem_univ, true_and] at hf ⊢
                exact hf.2
              have hspI : spent I = a + c := hspent_proper I hI hIe hInall
              have hspJ : spent J = a + c := hspent_proper J hJ hJe hJnall
              have hneA : ∅ ≠ A := hAne.ne_empty.symm
              apply hboom x₀ hdiff
              simp only [mult, hSe, hneA, hxneg, ↓reduceIte, hspI, hspJ, r]
              split_ifs <;> omega
        · have hIne : I ≠ ∅ := fun h => hSe (by simp [h])
          have hJne : J ≠ ∅ := fun h => hSe (by rw [hIA, h]; simp)
          have hInall : I ≠ all := fun h => hSA (by rw [h]; ext x; simp [all])
          have hJnall : J ≠ all := fun h => hSA (by rw [hIA, h]; ext x; simp [all])
          rcases hex_diff with ⟨x₀, hdiff⟩
          have hxfree : x₀ ∈ freeS (I ∩ A) := hdiff_free x₀ hdiff
          have hspI : spent I = a + c := hspent_proper I hI hIne hInall
          have hspJ : spent J = a + c := hspent_proper J hJ hJne hJnall
          apply hboom x₀ hdiff
          simp only [mult, hSA, hSe, hxfree, ↓reduceIte, hspI, hspJ, r]
          omega

end

end PEqualNP.Outside.L_lib_2373_aux

theorem PEqualNP.Outside.L_lib_2373 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let X := Fin n
  let U := Finset X
  let all := (Finset.univ : U)
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (lo hi : X), lo ≠ hi → (∀ x, le lo x ∧ le x hi) →
  ∀ (A : U) (p : X → Nat) (a c t z q : Nat), A.Nonempty → 0 < a → 0 < c → a+c ≤ t →
    let spent := fun (I : U) => (if lo ∈ I then a else 0) + (if hi ∈ I then 0 else c)
    let price := fun (S : U) => ∑ x ∈ S, p x
    let works := ∃ P : U → List X,
      (∀ I : U, ideal I → (((P (I ∩ A)).map p).sum) ≤ q) ∧
      (let ok := fun (I : U) (ans : List (Option Bool)) =>
         let bank := P (I ∩ A)
         let word := bank.map (fun x => decide (x ∈ I))
         ans.length = bank.length ∧ (ans.filter (fun x => decide (x = none))).length ≤ z ∧
           spent I + ((ans.zip word).filter (fun v => decide (v.1 ≠ none ∧ v.1 ≠ some v.2))).length ≤ t
       ∀ (I J : U) (ans : List (Option Bool)), ideal I → ideal J → I ∩ A = J ∩ A →
         ok I ans → ok J ans → I = J)
    let r := 2*(t-(a+c))+z+1
    let pos := all.filter (fun x => ¬∃ u ∈ A, le x u)
    let neg := all.filter (fun x => ¬∃ u ∈ A, le u x)
    works ↔
      (∃ f : X → X → Nat,
        (∀ x, (∑ y, f x y) ≤ p x) ∧ (∀ y, (∑ x, f x y) ≤ p y) ∧
        (∀ x y, 0 < f x y → ∃ u ∈ A, le x u ∧ le u y) ∧
        r*price all ≤ q + r*(∑ x, ∑ y, f x y)) ∧
      r*price pos + (if hi ∈ pos then c*p hi else 0) ≤ q ∧
      r*price neg + (if lo ∈ neg then a*p lo else 0) ≤ q := by
  dsimp only
  intro n le hrefl htrans hanti lo hi hlohi hlohi_bnd A p a c t z q hAne ha hc hact
  have hmain := PEqualNP.Outside.L_lib_2373_aux.main_2373
    n le hrefl htrans hanti lo hi hlohi hlohi_bnd A p a c t z q hAne ha hc hact
  dsimp only at hmain ⊢
  convert hmain
