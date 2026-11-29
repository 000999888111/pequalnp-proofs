import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_3022

lemma exists_min_cover {V : Type*} [DecidableEq V] (cover : Finset V → Prop)
    (S : Finset V) (hS : cover S) :
    ∃ C ⊆ S, cover C ∧ ∀ v ∈ C, ¬ cover (C.erase v) := by
  classical
  have hstrong : ∀ m : Nat, ∀ S : Finset V, S.card ≤ m → cover S →
      ∃ C ⊆ S, cover C ∧ ∀ v ∈ C, ¬ cover (C.erase v) := by
    intro m
    induction m with
    | zero =>
      intro S hcard hcov
      refine ⟨S, Finset.Subset.rfl, hcov, ?_⟩
      intro v hv
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    | succ m ih =>
      intro S hcard hcov
      by_cases hmin : ∀ v ∈ S, ¬ cover (S.erase v)
      · exact ⟨S, Finset.Subset.rfl, hcov, hmin⟩
      · push Not at hmin
        obtain ⟨v, hv, hcov'⟩ := hmin
        have hcard' : (S.erase v).card ≤ m := by
          rw [Finset.card_erase_of_mem hv]; omega
        obtain ⟨C, hCsub, hCcov, hCmin⟩ := ih (S.erase v) hcard' hcov'
        exact ⟨C, Finset.Subset.trans hCsub (Finset.erase_subset v S), hCcov, hCmin⟩
  exact hstrong S.card S (le_refl _) hS

lemma list_count_flatMap_replicate {α : Type*} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (t : α → Nat) (x : α) (hx : x ∈ L) :
    (L.flatMap (fun S => List.replicate (t S) S)).count x = t x := by
  induction L with
  | nil => simp at hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, List.count_replicate]
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hzero : (rest.flatMap (fun S => List.replicate (t S) S)).count x = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨S, hS, hSx⟩ := hmem
        have := List.eq_of_mem_replicate hSx
        subst this
        exact hnd.1 hS
      simp [hzero]
    · have hne : a ≠ x := fun h => hnd.1 (h ▸ hx')
      simp [hne, ih hnd.2 hx']

lemma list_length_flatMap_replicate {α : Type*} (L : List α) (t : α → Nat) :
    (L.flatMap (fun S => List.replicate (t S) S)).length = (L.map t).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

def degL {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k)) (v : V) : Nat :=
  (E.filter (fun p => p.1 = v)).card

def degR {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k)) (i : Fin k) : Nat :=
  (E.filter (fun p => p.2 = i)).card

def Valid {V : Type*} {k : Nat} [DecidableEq V]
    (C : Fin k → Finset V) (r : V → Nat) (cap : Fin k → Nat) (E : Finset (V × Fin k)) : Prop :=
  (∀ p ∈ E, p.1 ∉ C p.2) ∧
  (∀ v : V, degL E v ≤ r v) ∧
  (∀ i : Fin k, degR E i ≤ cap i)

def Step {V : Type*} {k : Nat} (C : Fin k → Finset V) (E : Finset (V × Fin k)) (u w : V) : Prop :=
  ∃ i : Fin k, u ∉ C i ∧ (u, i) ∉ E ∧ (w, i) ∈ E

def Reach {V : Type*} {k : Nat} (C : Fin k → Finset V) (E : Finset (V × Fin k)) (v0 : V) :
    Nat → V → Prop
  | 0, v => v = v0
  | L + 1, w => ∃ u, Reach C E v0 L u ∧ Step C E u w

lemma degL_insert {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k))
    (u : V) (i : Fin k) (hni : (u, i) ∉ E) (v : V) :
    degL (insert (u, i) E) v = degL E v + if u = v then 1 else 0 := by
  unfold degL
  rw [Finset.filter_insert]
  by_cases huv : u = v
  · rw [if_pos huv, if_pos huv, Finset.card_insert_of_notMem]
    simp [hni]
  · rw [if_neg huv, if_neg huv]; simp

lemma degR_insert {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k))
    (u : V) (i : Fin k) (hni : (u, i) ∉ E) (j : Fin k) :
    degR (insert (u, i) E) j = degR E j + if i = j then 1 else 0 := by
  unfold degR
  rw [Finset.filter_insert]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, Finset.card_insert_of_notMem]
    simp [hni]
  · rw [if_neg hij, if_neg hij]; simp

lemma degL_erase {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k))
    (u : V) (i : Fin k) (hmem : (u, i) ∈ E) (v : V) :
    degL (E.erase (u, i)) v + (if u = v then 1 else 0) = degL E v := by
  have hins : insert (u, i) (E.erase (u, i)) = E := Finset.insert_erase hmem
  have hni : (u, i) ∉ E.erase (u, i) := Finset.notMem_erase _ _
  have := degL_insert (E.erase (u, i)) u i hni v
  rw [hins] at this
  exact this.symm

lemma degR_erase {V : Type*} {k : Nat} [DecidableEq V] (E : Finset (V × Fin k))
    (u : V) (i : Fin k) (hmem : (u, i) ∈ E) (j : Fin k) :
    degR (E.erase (u, i)) j + (if i = j then 1 else 0) = degR E j := by
  have hins : insert (u, i) (E.erase (u, i)) = E := Finset.insert_erase hmem
  have hni : (u, i) ∉ E.erase (u, i) := Finset.notMem_erase _ _
  have := degR_insert (E.erase (u, i)) u i hni j
  rw [hins] at this
  exact this.symm

lemma reach_transfer {V : Type*} {k : Nat} [DecidableEq V]
    (C : Fin k → Finset V) (E E1 : Finset (V × Fin k)) (v0 w : V)
    (hsame : ∀ x i, x ≠ w → ((x, i) ∈ E1 ↔ (x, i) ∈ E)) :
    ∀ L u, Reach C E v0 L u → (∀ t ≤ L, ¬ Reach C E v0 t w) → Reach C E1 v0 L u := by
  intro L
  induction L with
  | zero =>
    intro u hru _
    exact hru
  | succ L ih =>
    intro u hru hnow
    obtain ⟨prev, hprev, i, hniC, hniE, hinE⟩ := hru
    have hprev1 : Reach C E1 v0 L prev := ih prev hprev (fun t ht => hnow t (by omega))
    have hprev_ne : prev ≠ w := fun h => hnow L (by omega) (h ▸ hprev)
    have hu_ne : u ≠ w := fun h => hnow (L + 1) (le_refl _) (h ▸ ⟨prev, hprev, i, hniC, hniE, hinE⟩)
    refine ⟨prev, hprev1, i, hniC, ?_, ?_⟩
    · rw [hsame prev i hprev_ne]; exact hniE
    · rw [hsame u i hu_ne]; exact hinE

lemma augment_from {V : Type*} {k : Nat} [DecidableEq V]
    (C : Fin k → Finset V) (r : V → Nat) (cap : Fin k → Nat) (v0 : V) :
    ∀ L : Nat, ∀ E : Finset (V × Fin k),
      Valid C r cap E → degL E v0 < r v0 →
      ∀ u : V, Reach C E v0 L u →
      ∀ i : Fin k, u ∉ C i → (u, i) ∉ E → degR E i < cap i →
      ∃ E' : Finset (V × Fin k), Valid C r cap E' ∧ E'.card = E.card + 1 := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro E hval hdv0 u hru i huiC huiE hdi
    cases L with
    | zero =>
      dsimp [Reach] at hru; subst hru
      refine ⟨insert (u, i) E, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact huiC
          · exact hval.1 p hp'
        · intro v
          rw [degL_insert E u i huiE v]
          have hle := hval.2.1 v
          by_cases hv : u = v
          · subst hv; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hv]; omega
        · intro j
          rw [degR_insert E u i huiE j]
          have hle := hval.2.2 j
          by_cases hj : i = j
          · subst hj; rw [ite_eq_left rfl]; omega
          · rw [ite_eq_right hj]; omega
      · exact Finset.card_insert_of_notMem huiE
    | succ L =>
      by_cases hshorter : ∃ t ≤ L, Reach C E v0 t u
      · obtain ⟨t, ht, hrt⟩ := hshorter
        exact ih t (by omega) E hval hdv0 u hrt i huiC huiE hdi
      · push Not at hshorter
        obtain ⟨prev, hprev, j, hprevC, hprevE, hujE⟩ := hru
        by_cases hji : j = i
        · subst hji
          exact ih L (by omega) E hval hdv0 prev hprev j hprevC hprevE hdi
        · let E1 : Finset (V × Fin k) := insert (u, i) (E.erase (u, j))
          have hni_er : (u, i) ∉ E.erase (u, j) := by
            intro hmem; exact huiE (Finset.mem_of_mem_erase hmem)
          have hE1_card : E1.card = E.card := by
            dsimp [E1]
            rw [Finset.card_insert_of_notMem hni_er, Finset.card_erase_of_mem hujE]
            have hpos : 0 < E.card := Finset.card_pos.mpr ⟨(u, j), hujE⟩
            omega
          have hE1_degL : ∀ v, degL E1 v = degL E v := by
            intro v
            dsimp [E1]
            rw [degL_insert (E.erase (u, j)) u i hni_er v]
            have := degL_erase E u j hujE v
            omega
          have hE1_degR_j : degR E1 j < cap j := by
            dsimp [E1]
            rw [degR_insert (E.erase (u, j)) u i hni_er j]
            have h1 := degR_erase E u j hujE j
            have h2 := hval.2.2 j
            rw [if_neg (Ne.symm hji)]
            rw [if_pos rfl] at h1
            omega
          have hE1_val : Valid C r cap E1 := by
            refine ⟨?_, ?_, ?_⟩
            · intro p hp
              dsimp [E1] at hp
              rcases Finset.mem_insert.mp hp with rfl | hp'
              · exact huiC
              · exact hval.1 p (Finset.mem_of_mem_erase hp')
            · intro v; rw [hE1_degL v]; exact hval.2.1 v
            · intro k0
              dsimp [E1]
              rw [degR_insert (E.erase (u, j)) u i hni_er k0]
              have h1 := degR_erase E u j hujE k0
              have h2 := hval.2.2 k0
              by_cases hki : i = k0
              · subst hki
                rw [if_pos rfl]
                have hjk : ¬ j = i := hji
                rw [if_neg hjk] at h1
                omega
              · rw [if_neg hki]
                by_cases hjk : j = k0
                · subst hjk; rw [if_pos rfl] at h1; omega
                · rw [if_neg hjk] at h1; omega
          have hsame : ∀ x k0, x ≠ u → ((x, k0) ∈ E1 ↔ (x, k0) ∈ E) := by
            intro x k0 hxu
            dsimp [E1]
            simp [hxu]
          have hprev1 : Reach C E1 v0 L prev := reach_transfer C E E1 v0 u hsame L prev hprev hshorter
          have hprev_ne : prev ≠ u := fun h => hshorter L (le_refl L) (h ▸ hprev)
          have hprevE1 : (prev, j) ∉ E1 := by
            rw [hsame prev j hprev_ne]; exact hprevE
          obtain ⟨E', hE'val, hE'card⟩ :=
            ih L (by omega) E1 hE1_val (by rw [hE1_degL v0]; exact hdv0) prev hprev1 j hprevC hprevE1 hE1_degR_j
          exact ⟨E', hE'val, by omega⟩

theorem main_proof (a b k B : Nat) (G : Finset (Fin a × Fin b)) (d : Sum (Fin a) (Fin b) → Nat) :
    let V := Sum (Fin a) (Fin b)
    let seeds := (Finset.univ : Finset (Fin k))
    let types := (Finset.univ : Finset (Finset V))
    let cover := fun (C : Finset V) => ∀ e ∈ G, Sum.inl e.1 ∈ C ∨ Sum.inr e.2 ∈ C
    (∀ v, d v ≤ k) →
    ((∃ M : Fin k → Finset V, (∀ i, cover (M i) ∧ (M i).card ≤ B) ∧
      ∀ v, d v ≤ (seeds.filter (fun i => v ∈ M i)).card) ↔
    ∃ t : Finset V → Nat, types.sum t = k ∧
      (∀ C, 0 < t C → cover C ∧ C.card ≤ B ∧ ∀ v ∈ C, ¬ cover (C.erase v)) ∧
      ∀ U : Finset V,
        U.sum (fun v => d v - types.sum (fun C => if v ∈ C then t C else 0)) ≤
        types.sum (fun C => t C * min (B - C.card) (U \ C).card)) := by
  classical
  intro V seeds types cover _
  constructor
  · rintro ⟨M, hM, hdM⟩
    have hmin : ∀ i : Fin k, ∃ C ⊆ M i, cover C ∧ ∀ v ∈ C, ¬ cover (C.erase v) :=
      fun i => exists_min_cover cover (M i) (hM i).1
    let C : Fin k → Finset V := fun i => (hmin i).choose
    have hC_sub : ∀ i, C i ⊆ M i := fun i => (hmin i).choose_spec.1
    have hC_cov : ∀ i, cover (C i) := fun i => (hmin i).choose_spec.2.1
    have hC_min : ∀ i, ∀ v ∈ C i, ¬ cover ((C i).erase v) := fun i => (hmin i).choose_spec.2.2
    have hC_card : ∀ i, (C i).card ≤ B := fun i => le_trans (Finset.card_le_card (hC_sub i)) (hM i).2
    let t : Finset V → Nat := fun S => (seeds.filter (fun i => C i = S)).card
    have ht_sum : types.sum t = k := by
      have h1 := Finset.card_eq_sum_card_fiberwise (f := C) (s := seeds) (t := types) (fun i _ => Finset.mem_univ _)
      simpa [seeds, t, Fintype.card_fin] using h1.symm
    have ht_ok : ∀ S, 0 < t S → cover S ∧ S.card ≤ B ∧ ∀ v ∈ S, ¬ cover (S.erase v) := by
      intro S hS
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hS
      have hCi : C i = S := (Finset.mem_filter.mp hi).2
      rw [← hCi]
      exact ⟨hC_cov i, hC_card i, hC_min i⟩
    have hsum_v : ∀ v : V, types.sum (fun S => if v ∈ S then t S else 0) =
        (seeds.filter (fun i => v ∈ C i)).card := by
      intro v
      have h1 : types.sum (fun S => if v ∈ S then t S else 0) =
          types.sum (fun S => seeds.sum (fun i => if v ∈ S ∧ C i = S then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro S _
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          simp only [hv, true_and, t]
          exact Finset.card_filter _ _
        · rw [ite_eq_right hv]; simp [hv]
      rw [h1, Finset.sum_comm]
      have h2 : seeds.sum (fun i => types.sum (fun S => if v ∈ S ∧ C i = S then 1 else 0)) =
          seeds.sum (fun i => if v ∈ C i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have heq : (fun S : Finset V => if v ∈ S ∧ C i = S then (1 : Nat) else 0) =
            (fun S : Finset V => if S = C i then (if v ∈ C i then 1 else 0) else 0) := by
          funext S
          by_cases hSC : S = C i
          · subst hSC; simp
          · have hCS : C i ≠ S := Ne.symm hSC
            simp [hSC, hCS]
        rw [heq, Finset.sum_ite_eq']
        simp [types]
      rw [h2, ← Finset.card_filter]
    have hsum_rhs : ∀ U : Finset V,
        types.sum (fun S => t S * min (B - S.card) (U \ S).card) =
        seeds.sum (fun i => min (B - (C i).card) (U \ C i).card) := by
      intro U
      have h1 : types.sum (fun S => t S * min (B - S.card) (U \ S).card) =
          types.sum (fun S => seeds.sum (fun i => if C i = S then min (B - S.card) (U \ S).card else 0)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have heq : (fun S : Finset V => if C i = S then min (B - S.card) (U \ S).card else 0) =
          (fun S : Finset V => if S = C i then min (B - (C i).card) (U \ C i).card else 0) := by
        funext S
        by_cases hSC : S = C i
        · subst hSC; simp
        · have hCS : C i ≠ S := Ne.symm hSC
          simp [hSC, hCS]
      rw [heq, Finset.sum_ite_eq']
      simp [types]
    refine ⟨t, ht_sum, ht_ok, ?_⟩
    intro U
    rw [hsum_rhs U]
    have hle1 : U.sum (fun v => d v - types.sum (fun S => if v ∈ S then t S else 0)) ≤
        U.sum (fun v => (seeds.filter (fun i => v ∈ M i \ C i)).card) := by
      apply Finset.sum_le_sum
      intro v _
      rw [hsum_v v]
      have hsub : seeds.filter (fun i => v ∈ M i) ⊆
          seeds.filter (fun i => v ∈ C i) ∪ seeds.filter (fun i => v ∈ M i \ C i) := by
        intro i hi
        have hvM : v ∈ M i := (Finset.mem_filter.mp hi).2
        by_cases hvC : v ∈ C i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨hvM, hvC⟩⟩)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (seeds.filter (fun i => v ∈ C i)) (seeds.filter (fun i => v ∈ M i \ C i))
      have hdv := hdM v
      omega
    have hswap : U.sum (fun v => (seeds.filter (fun i => v ∈ M i \ C i)).card) =
        seeds.sum (fun i => (U ∩ (M i \ C i)).card) := by
      have h1 : U.sum (fun v => (seeds.filter (fun i => v ∈ M i \ C i)).card) =
          U.sum (fun v => seeds.sum (fun i => if v ∈ M i \ C i then 1 else 0)) := by
        apply Finset.sum_congr rfl; intro v _; rw [Finset.card_filter]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have heq : U.filter (fun v => v ∈ M i \ C i) = U ∩ (M i \ C i) := by
        ext v; simp
      rw [← heq, Finset.card_filter]
    have hle2 : seeds.sum (fun i => (U ∩ (M i \ C i)).card) ≤
        seeds.sum (fun i => min (B - (C i).card) (U \ C i).card) := by
      apply Finset.sum_le_sum
      intro i _
      apply le_min
      · have h1 : (U ∩ (M i \ C i)).card ≤ (M i \ C i).card := Finset.card_le_card Finset.inter_subset_right
        have h2 := Finset.card_sdiff_add_card_eq_card (hC_sub i)
        have h3 := (hM i).2
        omega
      · apply Finset.card_le_card
        intro v hv
        rw [Finset.mem_inter, Finset.mem_sdiff] at hv
        exact Finset.mem_sdiff.mpr ⟨hv.1, hv.2.2⟩
    omega
  · rintro ⟨t, ht_sum, ht_ok, hcut⟩
    let L : List (Finset V) := types.toList.flatMap (fun S => List.replicate (t S) S)
    have hL_len : L.length = k := by
      dsimp [L]
      rw [list_length_flatMap_replicate]
      have h1 : (types.toList.map t).sum = types.sum t := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
      rw [h1, ht_sum]
    have hL_count : ∀ S : Finset V, L.count S = t S := by
      intro S
      exact list_count_flatMap_replicate types.toList (Finset.nodup_toList types) t S
        (Finset.mem_toList.mpr (Finset.mem_univ S))
    let C : Fin k → Finset V := fun i => L[i.val]'(by omega)
    have hC_fiber : ∀ S : Finset V, (seeds.filter (fun i => C i = S)).card = t S := by
      intro S
      rw [← hL_count S]
      have hcount_get : L.count S = (seeds.filter (fun i : Fin k => L[i.val]'(by omega) = S)).card := by
        have hbij : ((List.finRange L.length).filter (fun i => decide (L[i.val] = S))).length = L.count S := by
          rw [List.count_eq_length_filter]
          have hmap : L = (List.finRange L.length).map (fun i => L[i.val]) := by
            apply List.ext_getElem
            · simp
            · intro j h1 h2; simp
          conv_rhs => rw [hmap]
          rw [List.filter_map, List.length_map]
          congr 1
        rw [← hbij]
        have hnd : ((List.finRange L.length).filter (fun i => decide (L[i.val] = S))).Nodup :=
          (List.nodup_finRange L.length).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        apply Finset.card_bij (fun i _ => ⟨i.val, by omega⟩)
        · intro i hi
          rw [List.mem_toFinset, List.mem_filter] at hi
          simp only [seeds, Finset.mem_filter, Finset.mem_univ, true_and]
          exact of_decide_eq_true hi.2
        · intro i1 _ i2 _ heq
          exact Fin.ext (congrArg (fun x : Fin k => x.val) heq)
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨List.mem_finRange _, decide_eq_true hj'⟩
      exact hcount_get.symm
    have hC_cov : ∀ i : Fin k, cover (C i) ∧ (C i).card ≤ B := by
      intro i
      have hpos : 0 < t (C i) := by
        rw [← hC_fiber (C i)]
        exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact ⟨(ht_ok (C i) hpos).1, (ht_ok (C i) hpos).2.1⟩
    have hsum_v : ∀ v : V, types.sum (fun S => if v ∈ S then t S else 0) =
        (seeds.filter (fun i => v ∈ C i)).card := by
      intro v
      have h1 : types.sum (fun S => if v ∈ S then t S else 0) =
          types.sum (fun S => seeds.sum (fun i => if v ∈ S ∧ C i = S then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← hC_fiber S]
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          simp only [hv, true_and]
          exact Finset.card_filter _ _
        · rw [ite_eq_right hv]; simp [hv]
      rw [h1, Finset.sum_comm]
      have h2 : seeds.sum (fun i => types.sum (fun S => if v ∈ S ∧ C i = S then 1 else 0)) =
          seeds.sum (fun i => if v ∈ C i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have heq : (fun S : Finset V => if v ∈ S ∧ C i = S then (1 : Nat) else 0) =
            (fun S : Finset V => if S = C i then (if v ∈ C i then 1 else 0) else 0) := by
          funext S
          by_cases hSC : S = C i
          · subst hSC; simp
          · have hCS : C i ≠ S := Ne.symm hSC
            simp [hSC, hCS]
        rw [heq, Finset.sum_ite_eq']
        simp [types]
      rw [h2, ← Finset.card_filter]
    have hsum_rhs : ∀ U : Finset V,
        types.sum (fun S => t S * min (B - S.card) (U \ S).card) =
        seeds.sum (fun i => min (B - (C i).card) (U \ C i).card) := by
      intro U
      have h1 : types.sum (fun S => t S * min (B - S.card) (U \ S).card) =
          types.sum (fun S => seeds.sum (fun i => if C i = S then min (B - S.card) (U \ S).card else 0)) := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← hC_fiber S, ← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
      rw [h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      have heq : (fun S : Finset V => if C i = S then min (B - S.card) (U \ S).card else 0) =
          (fun S : Finset V => if S = C i then min (B - (C i).card) (U \ C i).card else 0) := by
        funext S
        by_cases hSC : S = C i
        · subst hSC; simp
        · have hCS : C i ≠ S := Ne.symm hSC
          simp [hSC, hCS]
      rw [heq, Finset.sum_ite_eq']
      simp [types]
    let r : V → Nat := fun v => d v - (seeds.filter (fun i => v ∈ C i)).card
    let cap : Fin k → Nat := fun i => B - (C i).card
    let AllValid : Finset (Finset (V × Fin k)) :=
      Finset.univ.filter (fun E => Valid C r cap E)
    have hemp_val : Valid C r cap ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ => by simp [degL], fun _ => by simp [degR]⟩
    have hAV_ne : AllValid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemp_val⟩⟩
    obtain ⟨E, hE_mem, hE_max⟩ := Finset.exists_max_image AllValid Finset.card hAV_ne
    have hE_val : Valid C r cap E := (Finset.mem_filter.mp hE_mem).2
    have hE_full : ∀ v : V, degL E v = r v := by
      intro v0
      by_contra hne
      have hlt0 : degL E v0 < r v0 := lt_of_le_of_ne (hE_val.2.1 v0) hne
      let U : Finset V := Finset.univ.filter (fun v => ∃ L : Nat, Reach C E v0 L v)
      let W : Finset (Fin k) := seeds.filter (fun i => ∃ u ∈ U, u ∉ C i ∧ (u, i) ∉ E)
      have hv0U : v0 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
      have hW_sat : ∀ i ∈ W, degR E i = cap i := by
        intro i hiW
        by_contra hnei
        have hlti : degR E i < cap i := lt_of_le_of_ne (hE_val.2.2 i) hnei
        obtain ⟨u, huU, huiC, huiE⟩ := (Finset.mem_filter.mp hiW).2
        obtain ⟨L0, hru⟩ := (Finset.mem_filter.mp huU).2
        obtain ⟨E', hE'val, hE'card⟩ := augment_from C r cap v0 L0 E hE_val hlt0 u hru i huiC huiE hlti
        have hle := hE_max E' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE'val⟩)
        omega
      have hseed_bound : ∀ i : Fin k, min (cap i) (U \ C i).card ≤
          (E.filter (fun p => p.1 ∈ U ∧ p.2 = i)).card := by
        intro i
        by_cases hiW : i ∈ W
        · have hsub : E.filter (fun p => p.2 = i) ⊆ E.filter (fun p => p.1 ∈ U ∧ p.2 = i) := by
            intro ⟨w, j⟩ hwj
            rw [Finset.mem_filter] at hwj ⊢
            rcases hwj with ⟨hwE, rfl⟩
            refine ⟨hwE, ?_, rfl⟩
            obtain ⟨u, huU, huiC, huiE⟩ := (Finset.mem_filter.mp hiW).2
            obtain ⟨L0, hru⟩ := (Finset.mem_filter.mp huU).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L0 + 1, u, hru, j, huiC, huiE, hwE⟩
          have hle := Finset.card_le_card hsub
          have hsat := hW_sat i hiW
          have hmin : min (cap i) (U \ C i).card ≤ cap i := min_le_left _ _
          unfold degR at hsat
          omega
        · have hsub : (U \ C i).map ⟨fun u => (u, i), fun _ _ h => by injection h⟩ ⊆
              E.filter (fun p => p.1 ∈ U ∧ p.2 = i) := by
            intro p hp
            rcases Finset.mem_map.mp hp with ⟨u, hu, rfl⟩
            rw [Finset.mem_sdiff] at hu
            refine Finset.mem_filter.mpr ⟨?_, hu.1, rfl⟩
            by_contra hniE
            exact hiW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu.1, hu.2, hniE⟩)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_map] at hle
          exact le_trans (min_le_right _ _) hle
      have hsum_ge : seeds.sum (fun i => min (cap i) (U \ C i).card) ≤
          (E.filter (fun p => p.1 ∈ U)).card := by
        have h1 := Finset.sum_le_sum (fun i (_ : i ∈ seeds) => hseed_bound i)
        have hpart : (E.filter (fun p => p.1 ∈ U)).card =
            seeds.sum (fun i => (E.filter (fun p => p.1 ∈ U ∧ p.2 = i)).card) := by
          have hbi : E.filter (fun p => p.1 ∈ U) =
              seeds.biUnion (fun i => E.filter (fun p => p.1 ∈ U ∧ p.2 = i)) := by
            ext ⟨w, j⟩; simp [seeds]
          rw [hbi, Finset.card_biUnion]
          intro i1 _ i2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
        omega
      have hcount_U : (E.filter (fun p => p.1 ∈ U)).card = U.sum (fun v => degL E v) := by
        have hbi : E.filter (fun p => p.1 ∈ U) =
            U.biUnion (fun v => E.filter (fun p => p.1 = v)) := by
          ext ⟨w, j⟩; simp [and_comm]
        rw [hbi, Finset.card_biUnion]
        · rfl
        · intro v1 _ v2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hstrict : U.sum (fun v => degL E v) < U.sum (fun v => r v) := by
        exact Finset.sum_lt_sum (fun v _ => hE_val.2.1 v) ⟨v0, hv0U, hlt0⟩
      have hcutU := hcut U
      rw [hsum_rhs U] at hcutU
      have hcutU' : U.sum (fun v => r v) ≤ seeds.sum (fun i => min (cap i) (U \ C i).card) := by
        have hlhs : U.sum (fun v => d v - types.sum (fun S => if v ∈ S then t S else 0)) = U.sum (fun v => r v) := by
          apply Finset.sum_congr rfl; intro v _; rw [hsum_v v]
        rw [hlhs] at hcutU
        exact hcutU
      omega
    let M : Fin k → Finset V := fun i => C i ∪ (E.filter (fun p => p.2 = i)).image Prod.fst
    refine ⟨M, ?_, ?_⟩
    · intro i
      constructor
      · intro e he
        rcases (hC_cov i).1 e he with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr (Finset.mem_union_left _ h2)
      · dsimp [M]
        have h1 := Finset.card_union_le (C i) ((E.filter (fun p => p.2 = i)).image Prod.fst)
        have h2 := Finset.card_image_le (s := E.filter (fun p => p.2 = i)) (f := Prod.fst)
        have h3 : (E.filter (fun p => p.2 = i)).card ≤ B - (C i).card := hE_val.2.2 i
        have h4 := (hC_cov i).2
        omega
    · intro v
      have hdisj : Disjoint (seeds.filter (fun i => v ∈ C i))
          ((E.filter (fun p => p.1 = v)).image Prod.snd) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hvC : v ∈ C i := (Finset.mem_filter.mp h1).2
        rcases Finset.mem_image.mp h2 with ⟨⟨w, j⟩, hw, rfl⟩
        have ⟨hwE, hvw⟩ := Finset.mem_filter.mp hw
        dsimp at hvw; subst hvw
        exact hE_val.1 (w, j) hwE hvC
      have hsub : seeds.filter (fun i => v ∈ C i) ∪ (E.filter (fun p => p.1 = v)).image Prod.snd ⊆
          seeds.filter (fun i => v ∈ M i) := by
        intro i hi
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp h1).2⟩
        · rcases Finset.mem_image.mp h2 with ⟨⟨w, j⟩, hw, rfl⟩
          have ⟨hwE, hvw⟩ := Finset.mem_filter.mp hw
          dsimp at hvw; subst hvw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_image.mpr ⟨(w, j), Finset.mem_filter.mpr ⟨hwE, rfl⟩, rfl⟩
      have hinj_snd : Set.InjOn Prod.snd ((E.filter (fun p => p.1 = v) : Finset (V × Fin k)) : Set (V × Fin k)) := by
        intro ⟨w1, j1⟩ h1 ⟨w2, j2⟩ h2 hj
        dsimp at hj; subst hj
        have hw1 : w1 = v := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hw2 : w2 = v := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        subst hw1; subst hw2; rfl
      have hcard_img : ((E.filter (fun p => p.1 = v)).image Prod.snd).card = degL E v :=
        Finset.card_image_of_injOn hinj_snd
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcard_img, hE_full v] at hle
      dsimp [r] at hle
      omega

end PEqualNP.Outside.L_lib_3022

theorem PEqualNP.Outside.L_lib_3022 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a b k B : Nat,
  let V := Sum (Fin a) (Fin b)
  let seeds := (Finset.univ : Finset (Fin k))
  let types := (Finset.univ : Finset (Finset V))
  ∀ (G : Finset (Fin a × Fin b)) (d : V → Nat),
    let cover := fun (C : Finset V) =>
      ∀ e ∈ G, Sum.inl e.1 ∈ C ∨ Sum.inr e.2 ∈ C
    (∀ v, d v ≤ k) →
    ((∃ M : Fin k → Finset V, (∀ i, cover (M i) ∧ (M i).card ≤ B) ∧
      ∀ v, d v ≤ (seeds.filter (fun i => v ∈ M i)).card) ↔
    ∃ t : Finset V → Nat, types.sum t = k ∧
      (∀ C, 0 < t C → cover C ∧ C.card ≤ B ∧ ∀ v ∈ C, ¬ cover (C.erase v)) ∧
      ∀ U : Finset V,
        U.sum (fun v => d v - types.sum (fun C => if v ∈ C then t C else 0)) ≤
        types.sum (fun C => t C * min (B - C.card) (U \ C).card))) := by
  intro a b k B V seeds types G d cover hd
  have h := PEqualNP.Outside.L_lib_3022.main_proof a b k B G d hd
  convert h using 1
  · constructor
    · rintro ⟨M, hM, hdM⟩
      refine ⟨M, hM, fun v => ?_⟩
      convert hdM v using 2; ext i; simp [seeds]
    · rintro ⟨M, hM, hdM⟩
      refine ⟨M, hM, fun v => ?_⟩
      convert hdM v using 2; ext i; simp [seeds]
  · constructor
    · rintro ⟨t, h1, h2, h3⟩
      refine ⟨t, h1, ?_, ?_⟩
      · intro C hC
        obtain ⟨c1, c2, c3⟩ := h2 C hC
        refine ⟨c1, c2, fun v hv => ?_⟩
        convert c3 v hv using 2; ext x; simp
      · intro U
        convert h3 U using 1
        · apply Finset.sum_congr rfl; intro v _; congr 1
          apply Finset.sum_congr rfl; intro C _; split_ifs <;> rfl
        · apply Finset.sum_congr rfl; intro C _; congr 1; congr 1; congr 1; ext x; simp
    · rintro ⟨t, h1, h2, h3⟩
      refine ⟨t, h1, ?_, ?_⟩
      · intro C hC
        obtain ⟨c1, c2, c3⟩ := h2 C hC
        refine ⟨c1, c2, fun v hv => ?_⟩
        convert c3 v hv using 2; ext x; simp
      · intro U
        convert h3 U using 1
        · apply Finset.sum_congr rfl; intro v _; congr 1
          apply Finset.sum_congr rfl; intro C _; split_ifs <;> rfl
        · apply Finset.sum_congr rfl; intro C _; congr 1; congr 1; congr 1; ext x; simp
