import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69759

private lemma cfilter_mem {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ @Finset.filter α p (fun _ => Classical.propDecidable _) s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p (fun _ => Classical.propDecidable _) s a

private lemma cfilter_subset {α : Type*} (s : Finset α) (p : α → Prop) :
    @Finset.filter α p (fun _ => Classical.propDecidable _) s ⊆ s :=
  @Finset.filter_subset α p (fun _ => Classical.propDecidable _) s

private lemma cfilter_card_le {α : Type*} (s : Finset α) (p : α → Prop) :
    (@Finset.filter α p (fun _ => Classical.propDecidable _) s).card ≤ s.card :=
  @Finset.card_filter_le α s p (fun _ => Classical.propDecidable _)

private lemma cfilter_card {α : Type*} (s : Finset α) (p : α → Prop) :
    (@Finset.filter α p (fun _ => Classical.propDecidable _) s).card =
    s.sum (fun a => @ite Nat (p a) (Classical.propDecidable _) 1 0) :=
  @Finset.card_filter α p (fun _ => Classical.propDecidable _) s

private abbrev cliqueP {q : Nat} {V : Type} (G : SimpleGraph V) (a : Fin q → V) : Prop :=
  ∀ i j, i ≠ j → G.Adj (a i) (a j)

private noncomputable abbrev startP {q : Nat} {V : Type} (G : SimpleGraph V) (a : Fin q → V) (v : V) : Finset (Fin q) :=
  @Finset.filter (Fin q) (fun i => ¬ G.Adj v (a i)) (fun _ => Classical.propDecidable _) Finset.univ

private noncomputable abbrev stepP {q : Nat} {V : Type} (G : SimpleGraph V) (L : V → Finset (Fin q)) (v : V) : Finset (Fin q) :=
  @Finset.filter (Fin q) (fun i => ∀ u : V, G.Adj u v → L u ≠ {i}) (fun _ => Classical.propDecidable _) (L v)

private noncomputable abbrev listsP {q : Nat} {V : Type} [Fintype V] (G : SimpleGraph V) (a : Fin q → V) : V → Finset (Fin q) :=
  (stepP G)^[Fintype.card V * q] (startP G a)

private abbrev loadP {q : Nat} {V : Type} [Fintype V] (L : V → Finset (Fin q)) : Nat :=
  (Finset.univ : Finset V).sum (fun v => (L v).card - 1)

private abbrev ordPair {n : Nat} (u v : Fin n) : Fin n × Fin n :=
  if u < v then (u, v) else (v, u)

private lemma ordPair_of_lt {n : Nat} {u v : Fin n} (h : u < v) : ordPair u v = (u, v) := by
  dsimp only [ordPair]; split_ifs <;> rfl

private lemma ordPair_of_not_lt {n : Nat} {u v : Fin n} (h : ¬ u < v) : ordPair u v = (v, u) := by
  dsimp only [ordPair]; split_ifs <;> rfl

private lemma stepP_subset {q : Nat} {V : Type} (G : SimpleGraph V) (L : V → Finset (Fin q)) (v : V) :
    stepP G L v ⊆ L v :=
  cfilter_subset _ _

private lemma stepP_iter_subset {q : Nat} {V : Type} (G : SimpleGraph V) :
    ∀ (k : Nat) (L : V → Finset (Fin q)) (v : V), ((stepP G)^[k] L) v ⊆ L v
  | 0, _, _ => Finset.Subset.refl _
  | k + 1, L, v => by
      rw [Function.iterate_succ_apply]
      exact (stepP_iter_subset G k (stepP G L) v).trans (stepP_subset G L v)

private lemma stepP_iter_eq_of_fixed {q : Nat} {V : Type} (G : SimpleGraph V) (L : V → Finset (Fin q))
    (hfix : stepP G L = L) : ∀ k : Nat, (stepP G)^[k] L = L
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, hfix]
      exact stepP_iter_eq_of_fixed G L hfix k

private lemma stepP_total_lt {q : Nat} {V : Type} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin q)) (hne : stepP G L ≠ L) :
    (Finset.univ : Finset V).sum (fun v => (stepP G L v).card) <
      (Finset.univ : Finset V).sum (fun v => (L v).card) := by
  have hex : ∃ v : V, stepP G L v ≠ L v := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨v0, hv0⟩ := hex
  apply Finset.sum_lt_sum
  · intro v _
    exact Finset.card_le_card (stepP_subset G L v)
  · refine ⟨v0, Finset.mem_univ v0, ?_⟩
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨stepP_subset G L v0, hv0⟩)

private lemma stepP_iter_fixed {q : Nat} {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∀ (k : Nat) (L : V → Finset (Fin q)),
      (Finset.univ : Finset V).sum (fun v => (L v).card) ≤ k →
      stepP G ((stepP G)^[k] L) = (stepP G)^[k] L
  | 0, L, hle => by
      have hzero : ∀ v : V, L v = ∅ := by
        intro v
        have h1 : (L v).card ≤ (Finset.univ : Finset V).sum (fun u => (L u).card) :=
          Finset.single_le_sum (f := fun u => (L u).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
        exact Finset.card_eq_zero.mp (by omega)
      funext v
      have h0 : L v = ∅ := hzero v
      change stepP G L v = L v
      rw [h0, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have h2 := stepP_subset G L v hi
      rw [h0] at h2
      exact Finset.notMem_empty i h2
  | k + 1, L, hle => by
      by_cases hfix : stepP G L = L
      · rw [stepP_iter_eq_of_fixed G L hfix (k + 1), hfix]
      · have hlt := stepP_total_lt G L hfix
        rw [Function.iterate_succ_apply]
        exact stepP_iter_fixed G k (stepP G L) (by omega)

private lemma listsP_fixed {q : Nat} {V : Type} [Fintype V] (G : SimpleGraph V) (a : Fin q → V) :
    stepP G (listsP G a) = listsP G a := by
  apply stepP_iter_fixed
  calc
    (Finset.univ : Finset V).sum (fun v => (startP G a v).card)
      ≤ (Finset.univ : Finset V).sum (fun _ => q) := by
          apply Finset.sum_le_sum
          intro v _
          calc
            (startP G a v).card ≤ (Finset.univ : Finset (Fin q)).card := cfilter_card_le _ _
            _ = q := Fintype.card_fin q
    _ = Fintype.card V * q := by simp

private lemma nat_four_mul_le_sq_add (x y : Nat) : 4 * (x * y) ≤ (x + y) * (x + y) := by
  have h : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm y x]
    omega
  have hsq : 2 * (x * y) ≤ x * x + y * y := by
    by_cases hxy : x ≤ y
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
      have : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d x]
        omega
      have : x * (x + d) = x * x + x * d := Nat.mul_add x x d
      omega
    · have hyx : y ≤ x := Nat.le_of_not_le hxy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hyx
      have : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d y]
        omega
      have : (y + d) * y = y * y + d * y := Nat.add_mul y d y
      have hcomm : d * y = y * d := Nat.mul_comm d y
      omega
  omega

private lemma parabola_mono (m b D : Nat) (hbD : b ≤ D) (hDm : D ≤ m) :
    D ^ 2 / 2 ≤ b ^ 2 / 2 + m * (D - b) := by
  by_cases heq : b = D
  · subst heq; simp
  · have hlt : b < D := Nat.lt_of_le_of_ne hbD heq
    have hdiff : 1 ≤ D - b := by omega
    have hsum : D + b ≤ 2 * m - 1 := by omega
    have h1 : (D - b) * (D + b) ≤ (D - b) * (2 * m - 1) := Nat.mul_le_mul_left _ hsum
    have h2 : (D - b) * (2 * m - 1) + (D - b) = (D - b) * (2 * m) := by
      have hm1 : 1 ≤ 2 * m := by omega
      calc
        (D - b) * (2 * m - 1) + (D - b) = (D - b) * ((2 * m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (D - b) * (2 * m) := by rw [Nat.sub_add_cancel hm1]
    have h3 : D ^ 2 = b ^ 2 + (D - b) * (D + b) := by
      rw [sq, sq]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbD
      have hsub : b + d - b = d := Nat.add_sub_cancel_left b d
      rw [hsub]
      have hl : (b + d) * (b + d) = b * b + d * b + b * d + d * d := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have hr : d * (b + d + b) = d * b + d * d + d * b := by
        rw [Nat.mul_add, Nat.mul_add]
      have hc : b * d = d * b := Nat.mul_comm b d
      omega
    have h4 : (D - b) * (2 * m) = 2 * (m * (D - b)) := by
      rw [Nat.mul_comm (D - b) (2 * m), Nat.mul_assoc]
    have h5 : D ^ 2 ≤ 2 * (b ^ 2 / 2) + 2 * (m * (D - b)) := by omega
    omega

private lemma part1 (q n m : Nat) (z : Fin n → Fin q) (G : SimpleGraph (Fin n))
    (ha : ∀ i : Fin q, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card)
    (ht : 3 * (@Finset.filter (Fin n × Fin n)
        (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬ G.Adj e.1 e.2)
        (fun _ => Classical.propDecidable _) Finset.univ).card < m ^ 2) :
    ∃ a : Fin q → Fin n, (∀ i, z (a i) = i) ∧ cliqueP G a ∧
      ((∃ v, listsP G a v = ∅) ∨
        (let b := loadP (listsP G a)
         b ≤ m ∧ m * b ≤ (@Finset.filter (Fin n × Fin n)
           (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬ G.Adj e.1 e.2)
           (fun _ => Classical.propDecidable _) Finset.univ).card + b ^ 2 / 2)) := by
  let part : Fin q → Finset (Fin n) := fun i => (Finset.univ : Finset (Fin n)).filter (fun v => z v = i)
  let T : Finset (Fin q → Fin n) := Fintype.piFinset part
  let M_edges : Finset (Fin n × Fin n) := @Finset.filter (Fin n × Fin n)
    (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬ G.Adj e.1 e.2)
    (fun _ => Classical.propDecidable _) Finset.univ
  let t : Nat := M_edges.card
  have hm_pos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [sq, Nat.mul_zero] at ht
    omega
  have hT_card : T.card = (Finset.univ : Finset (Fin q)).prod (fun i => (part i).card) :=
    Fintype.card_piFinset part
  have hT_pos : 0 < T.card := by
    rw [hT_card]
    apply Finset.prod_pos
    intro i _
    have := ha i
    dsimp only [part]
    omega
  have hT_mem : ∀ a : Fin q → Fin n, a ∈ T ↔ ∀ i : Fin q, z (a i) = i := by
    intro a
    simp only [T, Fintype.mem_piFinset, part, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfix1 : ∀ (i0 : Fin q) (u0 : Fin n), z u0 = i0 →
      (T.filter (fun a => a i0 = u0)).card * (part i0).card = T.card := by
    intro i0 u0 hzu0
    let F1 : Fin q → Finset (Fin n) := fun i => if i = i0 then {u0} else part i
    have hEq : T.filter (fun a => a i0 = u0) = Fintype.piFinset F1 := by
      ext a
      simp only [Finset.mem_filter, hT_mem, Fintype.mem_piFinset, F1]
      constructor
      · rintro ⟨haT, hai0⟩ i
        by_cases hi : i = i0
        · subst hi; simp [hai0]
        · simp [hi, part, haT i]
      · intro hF
        refine ⟨fun i => ?_, ?_⟩
        · have h := hF i
          by_cases hi : i = i0
          · subst hi; simp only [↓reduceIte, Finset.mem_singleton] at h; rw [h, hzu0]
          · simp only [hi, ↓reduceIte, part, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
        · have h := hF i0
          simp only [↓reduceIte, Finset.mem_singleton] at h
          exact h
    rw [hEq, Fintype.card_piFinset, hT_card]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase _ (fun i => (part i).card) (Finset.mem_univ i0)]
    have hF1i0 : (F1 i0).card = 1 := by simp [F1]
    have hprod_eq : (Finset.univ.erase i0).prod (fun i => (F1 i).card) =
        (Finset.univ.erase i0).prod (fun i => (part i).card) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      simp [F1, hne]
    rw [hF1i0, Nat.one_mul, hprod_eq, Nat.mul_comm]
  have hfix2 : ∀ (i0 i1 : Fin q) (u0 u1 : Fin n), i0 ≠ i1 → z u0 = i0 → z u1 = i1 →
      (T.filter (fun a => a i0 = u0 ∧ a i1 = u1)).card * ((part i0).card * (part i1).card) = T.card := by
    intro i0 i1 u0 u1 hne hzu0 hzu1
    let F2 : Fin q → Finset (Fin n) := fun i => if i = i0 then {u0} else if i = i1 then {u1} else part i
    have hEq : T.filter (fun a => a i0 = u0 ∧ a i1 = u1) = Fintype.piFinset F2 := by
      ext a
      simp only [Finset.mem_filter, hT_mem, Fintype.mem_piFinset, F2]
      constructor
      · rintro ⟨haT, hai0, hai1⟩ i
        by_cases hi0 : i = i0
        · subst hi0; simp [hai0]
        · by_cases hi1 : i = i1
          · subst hi1; simp [hi0, hai1]
          · simp [hi0, hi1, part, haT i]
      · intro hF
        refine ⟨fun i => ?_, ?_, ?_⟩
        · have h := hF i
          by_cases hi0 : i = i0
          · subst hi0; simp only [↓reduceIte, Finset.mem_singleton] at h; rw [h, hzu0]
          · by_cases hi1 : i = i1
            · subst hi1; simp only [hi0, ↓reduceIte, Finset.mem_singleton] at h; rw [h, hzu1]
            · simp only [hi0, hi1, ↓reduceIte, part, Finset.mem_filter, Finset.mem_univ, true_and] at h; exact h
        · have h := hF i0
          simp only [↓reduceIte, Finset.mem_singleton] at h
          exact h
        · have h := hF i1
          simp only [hne.symm, ↓reduceIte, Finset.mem_singleton] at h
          exact h
    rw [hEq, Fintype.card_piFinset, hT_card]
    have hi1_mem : i1 ∈ (Finset.univ : Finset (Fin q)).erase i0 :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase _ _ hi1_mem]
    rw [← Finset.mul_prod_erase _ (fun i => (part i).card) (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase _ (fun i => (part i).card) hi1_mem]
    have hF2i0 : (F2 i0).card = 1 := by simp [F2]
    have hF2i1 : (F2 i1).card = 1 := by simp [F2, hne.symm]
    have hprod_eq : ((Finset.univ.erase i0).erase i1).prod (fun i => (F2 i).card) =
        ((Finset.univ.erase i0).erase i1).prod (fun i => (part i).card) := by
      apply Finset.prod_congr rfl
      intro i hi
      have h1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
      have h0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [F2, h0, h1]
    rw [hF2i0, hF2i1, Nat.one_mul, Nat.one_mul, hprod_eq]
    rw [Nat.mul_comm, Nat.mul_assoc]
  have hbad_clique : (@Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a)
      (fun _ => Classical.propDecidable _) T).card * m ^ 2 ≤ t * T.card := by
    have hsub : @Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a)
        (fun _ => Classical.propDecidable _) T ⊆
        M_edges.biUnion (fun e => T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)) := by
      intro a ha_mem
      rcases cfilter_mem.mp ha_mem with ⟨haT, hnot⟩
      have hza : ∀ i, z (a i) = i := (hT_mem a).mp haT
      have hex : ∃ i j : Fin q, i ≠ j ∧ ¬ G.Adj (a i) (a j) := by
        by_contra hall
        push_neg at hall
        exact hnot hall
      obtain ⟨i, j, hij, hnotadj⟩ := hex
      have hane : a i ≠ a j := fun h => hij (by rw [← hza i, ← hza j, h])
      rw [Finset.mem_biUnion]
      refine ⟨ordPair (a i) (a j), ?_, ?_⟩
      · by_cases hlt : a i < a j
        · rw [ordPair_of_lt hlt]
          exact cfilter_mem.mpr ⟨Finset.mem_univ _, hlt, by rw [hza i, hza j]; exact hij, hnotadj⟩
        · have hgt : a j < a i := lt_of_le_of_ne (le_of_not_gt hlt) hane.symm
          rw [ordPair_of_not_lt hlt]
          exact cfilter_mem.mpr ⟨Finset.mem_univ _, hgt, by rw [hza i, hza j]; exact hij.symm, fun h => hnotadj (G.symm.symm _ _ h)⟩
      · by_cases hlt : a i < a j
        · exact Finset.mem_filter.mpr ⟨haT,
            by rw [ordPair_of_lt hlt, hza i],
            by rw [ordPair_of_lt hlt, hza j]⟩
        · exact Finset.mem_filter.mpr ⟨haT,
            by rw [ordPair_of_not_lt hlt, hza j],
            by rw [ordPair_of_not_lt hlt, hza i]⟩
    calc
      (@Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a)
          (fun _ => Classical.propDecidable _) T).card * m ^ 2
        ≤ (M_edges.biUnion (fun e => T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2))).card * m ^ 2 :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (M_edges.sum (fun e => (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card)) * m ^ 2 :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = M_edges.sum (fun e => (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card * m ^ 2) :=
            Finset.sum_mul _ _ _
      _ ≤ M_edges.sum (fun _ => T.card) := by
            apply Finset.sum_le_sum
            intro e he
            have hzne : z e.1 ≠ z e.2 := (cfilter_mem.mp he).2.2.1
            have hle : m ^ 2 ≤ (part (z e.1)).card * (part (z e.2)).card := by
              rw [sq]
              exact Nat.mul_le_mul (ha (z e.1)) (ha (z e.2))
            calc
              (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card * m ^ 2
                ≤ (T.filter (fun a => a (z e.1) = e.1 ∧ a (z e.2) = e.2)).card *
                    ((part (z e.1)).card * (part (z e.2)).card) := Nat.mul_le_mul_left _ hle
              _ = T.card := hfix2 (z e.1) (z e.2) e.1 e.2 hzne rfl rfl
      _ = t * T.card := by simp [t]
  let miss : (Fin q → Fin n) → Nat := fun a =>
    (Finset.univ : Finset (Fin n)).sum (fun v =>
      (@Finset.filter (Fin q) (fun i => i ≠ z v ∧ ¬ G.Adj v (a i))
        (fun _ => Classical.propDecidable _) Finset.univ).card)
  have hsum_miss : (T.sum miss) * m ≤ 2 * t * T.card := by
    have hswap : T.sum miss = (Finset.univ : Finset (Fin n)).sum (fun v =>
        (Finset.univ : Finset (Fin q)).sum (fun i =>
          (@Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
            (fun _ => Classical.propDecidable _) T).card)) := by
      dsimp only [miss]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      have hinner : ∀ a : Fin q → Fin n,
          (@Finset.filter (Fin q) (fun i => i ≠ z v ∧ ¬ G.Adj v (a i))
            (fun _ => Classical.propDecidable _) Finset.univ).card =
          (Finset.univ : Finset (Fin q)).sum (fun i =>
            @ite Nat (i ≠ z v ∧ ¬ G.Adj v (a i)) (Classical.propDecidable _) 1 0) := by
        intro a
        exact cfilter_card _ _
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact (cfilter_card _ _).symm
    have hterm : ∀ (v : Fin n) (i : Fin q),
        (@Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
          (fun _ => Classical.propDecidable _) T).card * m ≤
        (@Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
          (fun _ => Classical.propDecidable _) Finset.univ).card * T.card := by
      intro v i
      let U := @Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
        (fun _ => Classical.propDecidable _) Finset.univ
      have hsub : @Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
          (fun _ => Classical.propDecidable _) T ⊆
          U.biUnion (fun u => T.filter (fun a => a i = u)) := by
        intro a ha_mem
        rcases cfilter_mem.mp ha_mem with ⟨haT, hiz, hnotadj⟩
        rw [Finset.mem_biUnion]
        refine ⟨a i, ?_, Finset.mem_filter.mpr ⟨haT, rfl⟩⟩
        exact cfilter_mem.mpr ⟨Finset.mem_univ _, (hT_mem a).mp haT i, hiz, hnotadj⟩
      calc
        (@Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
            (fun _ => Classical.propDecidable _) T).card * m
          ≤ (U.biUnion (fun u => T.filter (fun a => a i = u))).card * m :=
              Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ ≤ (U.sum (fun u => (T.filter (fun a => a i = u)).card)) * m :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = U.sum (fun u => (T.filter (fun a => a i = u)).card * m) := Finset.sum_mul _ _ _
        _ ≤ U.sum (fun _ => T.card) := by
              apply Finset.sum_le_sum
              intro u hu
              have hzu : z u = i := (cfilter_mem.mp hu).2.1
              calc
                (T.filter (fun a => a i = u)).card * m
                  ≤ (T.filter (fun a => a i = u)).card * (part i).card := Nat.mul_le_mul_left _ (ha i)
                _ = T.card := hfix1 i u hzu
        _ = U.card * T.card := by simp
    have hdir : (Finset.univ : Finset (Fin n)).sum (fun v =>
        (Finset.univ : Finset (Fin q)).sum (fun i =>
          (@Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
            (fun _ => Classical.propDecidable _) Finset.univ).card)) = 2 * t := by
      have h1 : ∀ v : Fin n,
          (Finset.univ : Finset (Fin q)).sum (fun i =>
            (@Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
              (fun _ => Classical.propDecidable _) Finset.univ).card) =
          (@Finset.filter (Fin n) (fun u => z u ≠ z v ∧ ¬ G.Adj v u)
            (fun _ => Classical.propDecidable _) Finset.univ).card := by
        intro v
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cfilter_mem]
          constructor
          · rintro ⟨i, rfl, hne, hna⟩; exact ⟨hne, hna⟩
          · rintro ⟨hne, hna⟩; exact ⟨z u, rfl, hne, hna⟩
        · intro i1 _ i2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro u hu1 hu2
          exact hne ((cfilter_mem.mp hu1).2.1.symm.trans (cfilter_mem.mp hu2).2.1)
      simp_rw [h1]
      let Edir := @Finset.filter (Fin n × Fin n) (fun e => z e.1 ≠ z e.2 ∧ ¬ G.Adj e.1 e.2)
        (fun _ => Classical.propDecidable _) Finset.univ
      have hsum_eq : (Finset.univ : Finset (Fin n)).sum (fun v =>
          (@Finset.filter (Fin n) (fun u => z u ≠ z v ∧ ¬ G.Adj v u)
            (fun _ => Classical.propDecidable _) Finset.univ).card) = Edir.card := by
        have hbi : Edir = (Finset.univ : Finset (Fin n)).biUnion (fun v =>
            (@Finset.filter (Fin n) (fun u => z u ≠ z v ∧ ¬ G.Adj v u)
              (fun _ => Classical.propDecidable _) Finset.univ).image (fun u => (v, u))) := by
          ext e
          simp only [Edir, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨hzne, hna⟩
            exact ⟨e.1, e.2, ⟨hzne.symm, hna⟩, rfl⟩
          · rintro ⟨v, u, ⟨hzne, hna⟩, rfl⟩
            exact ⟨hzne.symm, hna⟩
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro v _
          rw [Finset.card_image_of_injective]
          intro u1 u2 h; exact congrArg Prod.snd h
        · intro v1 _ v2 _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro e h1 h2
          rcases Finset.mem_image.mp h1 with ⟨u1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨u2, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
      rw [hsum_eq]
      let Erev := @Finset.filter (Fin n × Fin n) (fun e => e.2 < e.1 ∧ z e.1 ≠ z e.2 ∧ ¬ G.Adj e.1 e.2)
        (fun _ => Classical.propDecidable _) Finset.univ
      have hpart : Edir = M_edges ∪ Erev := by
        ext e
        simp only [Edir, M_edges, Erev, Finset.mem_union, cfilter_mem, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzne, hna⟩
          have hne : e.1 ≠ e.2 := fun h => hzne (congrArg z h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hlt, hzne, hna⟩
          · exact Or.inr ⟨hgt, hzne, hna⟩
        · rintro (⟨_, hzne, hna⟩ | ⟨_, hzne, hna⟩) <;> exact ⟨hzne, hna⟩
      have hdisj : Disjoint M_edges Erev := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have hlt := (cfilter_mem.mp h1).2.1
        have hgt := (cfilter_mem.mp h2).2.1
        exact lt_asymm hlt hgt
      have hrev_card : Erev.card = M_edges.card := by
        apply Finset.card_bij (fun e _ => (e.2, e.1))
        · intro e he
          rcases (cfilter_mem.mp he).2 with ⟨hgt, hzne, hna⟩
          exact cfilter_mem.mpr ⟨Finset.mem_univ _, hgt, hzne.symm, fun h => hna (G.symm.symm _ _ h)⟩
        · intro e1 _ e2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro e he
          rcases (cfilter_mem.mp he).2 with ⟨hlt, hzne, hna⟩
          exact ⟨(e.2, e.1), cfilter_mem.mpr ⟨Finset.mem_univ _, hlt, hzne.symm, fun h => hna (G.symm.symm _ _ h)⟩, rfl⟩
      rw [hpart, Finset.card_union_of_disjoint hdisj, hrev_card]
      dsimp only [t]; omega
    rw [hswap]
    calc
      ((Finset.univ : Finset (Fin n)).sum (fun v =>
        (Finset.univ : Finset (Fin q)).sum (fun i =>
          (@Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
            (fun _ => Classical.propDecidable _) T).card))) * m
        = (Finset.univ : Finset (Fin n)).sum (fun v =>
            (Finset.univ : Finset (Fin q)).sum (fun i =>
              (@Finset.filter (Fin q → Fin n) (fun a => i ≠ z v ∧ ¬ G.Adj v (a i))
                (fun _ => Classical.propDecidable _) T).card * m)) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_mul]
      _ ≤ (Finset.univ : Finset (Fin n)).sum (fun v =>
            (Finset.univ : Finset (Fin q)).sum (fun i =>
              (@Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
                (fun _ => Classical.propDecidable _) Finset.univ).card * T.card)) := by
            apply Finset.sum_le_sum
            intro v _
            apply Finset.sum_le_sum
            intro i _
            exact hterm v i
      _ = ((Finset.univ : Finset (Fin n)).sum (fun v =>
            (Finset.univ : Finset (Fin q)).sum (fun i =>
              (@Finset.filter (Fin n) (fun u => z u = i ∧ i ≠ z v ∧ ¬ G.Adj v u)
                (fun _ => Classical.propDecidable _) Finset.univ).card))) * T.card := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.sum_mul]
      _ = 2 * t * T.card := by rw [hdir]
  have hbad_miss : (T.filter (fun a => m ≤ miss a)).card * m ^ 2 ≤ 2 * t * T.card := by
    have hmarkov : (T.filter (fun a => m ≤ miss a)).card * m ≤ T.sum miss := by
      calc
        (T.filter (fun a => m ≤ miss a)).card * m
          = (T.filter (fun a => m ≤ miss a)).sum (fun _ => m) := by simp
        _ ≤ (T.filter (fun a => m ≤ miss a)).sum miss := by
            apply Finset.sum_le_sum
            intro a ha
            exact (Finset.mem_filter.mp ha).2
        _ ≤ T.sum miss := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    calc
      (T.filter (fun a => m ≤ miss a)).card * m ^ 2
        = ((T.filter (fun a => m ≤ miss a)).card * m) * m := by rw [sq, Nat.mul_assoc]
      _ ≤ (T.sum miss) * m := Nat.mul_le_mul_right _ hmarkov
      _ ≤ 2 * t * T.card := hsum_miss
  have hex_good : ∃ a ∈ T, cliqueP G a ∧ miss a < m := by
    let Bad := @Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a ∨ m ≤ miss a)
      (fun _ => Classical.propDecidable _) T
    have hBad_sub : Bad ⊆ (@Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a)
        (fun _ => Classical.propDecidable _) T) ∪ (T.filter (fun a => m ≤ miss a)) := by
      intro a ha
      rcases cfilter_mem.mp ha with ⟨haT, h1 | h2⟩
      · exact Finset.mem_union_left _ (cfilter_mem.mpr ⟨haT, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haT, h2⟩)
    have hBad_le : Bad.card * m ^ 2 ≤ 3 * t * T.card := by
      have hcu : Bad.card ≤ (@Finset.filter (Fin q → Fin n) (fun a => ¬ cliqueP G a)
          (fun _ => Classical.propDecidable _) T).card + (T.filter (fun a => m ≤ miss a)).card :=
        (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
      have hmul := Nat.mul_le_mul_right (m ^ 2) hcu
      rw [Nat.add_mul] at hmul
      have h3t : t * T.card + 2 * t * T.card = 3 * t * T.card := by
        calc
          t * T.card + 2 * t * T.card = (1 + 2) * (t * T.card) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          _ = 3 * t * T.card := by rw [Nat.mul_assoc]
      omega
    have hlt_card : Bad.card < T.card := by
      have hstrict : 3 * t * T.card < m ^ 2 * T.card := Nat.mul_lt_mul_of_pos_right ht hT_pos
      have hm2_pos : 0 < m ^ 2 := by rw [sq]; exact Nat.mul_pos hm_pos hm_pos
      have hmul_lt : Bad.card * m ^ 2 < T.card * m ^ 2 := by
        rw [Nat.mul_comm (m ^ 2) T.card] at hstrict
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hdiff_pos : 0 < (T \ Bad).card := by
      rw [Finset.card_sdiff_of_subset (cfilter_subset _ _)]
      dsimp only [Bad] at hlt_card
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hdiff_pos
    rcases Finset.mem_sdiff.mp ha with ⟨haT, haNotBad⟩
    refine ⟨a, haT, ?_, ?_⟩
    · by_contra hnc
      exact haNotBad (cfilter_mem.mpr ⟨haT, Or.inl hnc⟩)
    · by_contra hge
      exact haNotBad (cfilter_mem.mpr ⟨haT, Or.inr (Nat.le_of_not_lt hge)⟩)
  obtain ⟨a, haT, hclique, hmiss_lt⟩ := hex_good
  refine ⟨a, (hT_mem a).mp haT, hclique, ?_⟩
  let L := listsP G a
  by_cases hemp : ∃ v, L v = ∅
  · exact Or.inl hemp
  · right
    push_neg at hemp
    have hnonempty : ∀ v : Fin n, (L v).Nonempty := hemp
    have hL_sub : ∀ v : Fin n, L v ⊆ startP G a v := fun v => stepP_iter_subset G _ _ v
    have hL_fix : stepP G L = L := listsP_fixed G a
    let b := loadP L
    let D := (Finset.univ : Finset (Fin n)).sum (fun v => (L v \ {z v}).card)
    have hbD : b ≤ D := by
      apply Finset.sum_le_sum
      intro v _
      have h1 : (L v).card ≤ (L v \ {z v}).card + 1 := by
        have hs := Finset.card_sdiff_add_card_inter (L v) ({z v} : Finset (Fin q))
        have hi : (L v ∩ {z v}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        omega
      omega
    have hD_le_miss : D ≤ miss a := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.card_le_card
      intro i hi
      rcases Finset.mem_sdiff.mp hi with ⟨hiL, hiz⟩
      have hiS := hL_sub v hiL
      have hna : ¬ G.Adj v (a i) := (cfilter_mem.mp hiS).2
      exact cfilter_mem.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mp hiz, hna⟩
    have hDm : D ≤ m := by omega
    have hbm : b ≤ m := by omega
    refine ⟨hbm, ?_⟩
    let F : Fin q → Finset (Fin n) := fun i => (Finset.univ : Finset (Fin n)).filter (fun u => z u = i ∧ L u = {i})
    let R : Fin q → Finset (Fin n) := fun i => (Finset.univ : Finset (Fin n)).filter (fun u => z u = i ∧ L u ≠ {i})
    let S : Fin q → Finset (Fin n) := fun i => (Finset.univ : Finset (Fin n)).filter (fun v => z v ≠ i ∧ i ∈ L v)
    have hFR_part : ∀ i : Fin q, (F i).card + (R i).card = (part i).card := by
      intro i
      have hu : part i = F i ∪ R i := by
        ext u
        simp only [part, F, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hd : Disjoint (F i) (R i) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      rw [hu, Finset.card_union_of_disjoint hd]
    have hsum_S : (Finset.univ : Finset (Fin q)).sum (fun i => (S i).card) = D := by
      dsimp only [D]
      have h1 : ∀ i : Fin q, (S i).card = (Finset.univ : Finset (Fin n)).sum (fun v =>
          if z v ≠ i ∧ i ∈ L v then 1 else 0) := fun i => Finset.card_filter _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      have h2 : (L v \ {z v}).card = (Finset.univ : Finset (Fin q)).sum (fun i =>
          if i ∈ L v \ {z v} then 1 else 0) := by
        rw [← Finset.card_filter]
        congr 1; ext i; simp
      rw [h2]
      apply Finset.sum_congr rfl
      intro i _
      have hiff : (z v ≠ i ∧ i ∈ L v) ↔ i ∈ L v \ {z v} := by
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        tauto
      simp [hiff]
    have hR_le_part : ∀ i : Fin q, (R i).card ≤ (part i).sum (fun u => (L u \ {z u}).card) := by
      intro i
      calc
        (R i).card = (R i).sum (fun _ => 1) := by simp
        _ ≤ (R i).sum (fun u => (L u \ {z u}).card) := by
            apply Finset.sum_le_sum
            intro u hu
            rcases (Finset.mem_filter.mp hu).2 with ⟨hzu, hne⟩
            rw [hzu]
            by_contra h0
            have hc0 : (L u \ {i}).card = 0 := by omega
            have hsub_sing : L u ⊆ {i} := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc0)
            obtain ⟨c, hc⟩ := hnonempty u
            have hci : c = i := Finset.mem_singleton.mp (hsub_sing hc)
            subst hci
            apply hne
            apply Finset.Subset.antisymm hsub_sing
            exact Finset.singleton_subset_iff.mpr hc
        _ ≤ (part i).sum (fun u => (L u \ {z u}).card) := by
            apply Finset.sum_le_sum_of_subset
            intro u hu
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
    have hRS_le_D : ∀ i : Fin q, (R i).card + (S i).card ≤ D := by
      intro i
      have hS_le : (S i).card ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v ≠ i)).sum
          (fun v => (L v \ {z v}).card) := by
        calc
          (S i).card = (S i).sum (fun _ => 1) := by simp
          _ ≤ (S i).sum (fun v => (L v \ {z v}).card) := by
              apply Finset.sum_le_sum
              intro v hv
              rcases (Finset.mem_filter.mp hv).2 with ⟨hzv, hiL⟩
              have himem : i ∈ L v \ {z v} := Finset.mem_sdiff.mpr ⟨hiL, Finset.notMem_singleton.mpr hzv.symm⟩
              exact Finset.card_pos.mpr ⟨i, himem⟩
          _ ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v ≠ i)).sum (fun v => (L v \ {z v}).card) := by
              apply Finset.sum_le_sum_of_subset
              intro v hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.1⟩
      have hsplit : (part i).sum (fun u => (L u \ {z u}).card) +
          ((Finset.univ : Finset (Fin n)).filter (fun v => z v ≠ i)).sum (fun v => (L v \ {z v}).card) = D := by
        rw [← Finset.sum_union]
        · congr 1
          ext u
          simp only [part, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => em (z u = i)⟩
        · rw [Finset.disjoint_left]
          intro u h1 h2
          exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h1 := hR_le_part i
      omega
    have hsum_R : (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card) ≤ D := by
      calc
        (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card)
          ≤ (Finset.univ : Finset (Fin q)).sum (fun i => (part i).sum (fun u => (L u \ {z u}).card)) :=
              Finset.sum_le_sum (fun i _ => hR_le_part i)
        _ = D := by
            rw [← Finset.sum_biUnion]
            · congr 1
              ext u
              simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun _ => trivial, fun _ => ⟨z u, rfl⟩⟩
            · intro i1 _ i2 _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro u h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hFS_le_t : (Finset.univ : Finset (Fin q)).sum (fun i => (F i).card * (S i).card) ≤ t := by
      let pairs : Fin q → Finset (Fin n × Fin n) := fun i =>
        ((F i) ×ˢ (S i)).image (fun p => ordPair p.1 p.2)
      have hcard_p : ∀ i : Fin q, (pairs i).card = (F i).card * (S i).card := by
        intro i
        rw [Finset.card_image_of_injOn, Finset.card_product]
        intro p1 hp1 p2 hp2 heq
        rcases Finset.mem_product.mp hp1 with ⟨h1F, h1S⟩
        rcases Finset.mem_product.mp hp2 with ⟨h2F, h2S⟩
        have hz11 : z p1.1 = i := (Finset.mem_filter.mp h1F).2.1
        have hz12 : z p1.2 ≠ i := (Finset.mem_filter.mp h1S).2.1
        have hz21 : z p2.1 = i := (Finset.mem_filter.mp h2F).2.1
        have hz22 : z p2.2 ≠ i := (Finset.mem_filter.mp h2S).2.1
        dsimp only [ordPair] at heq
        split_ifs at heq with h1 h2 h2
        · exact heq
        · exfalso
          have hfst : p1.1 = p2.2 := congrArg Prod.fst heq
          exact hz22 (by rw [← hfst, hz11])
        · exfalso
          have hfst : p1.2 = p2.1 := congrArg Prod.fst heq
          exact hz12 (by rw [hfst, hz21])
        · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) pairs := by
        intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro e he1 he2
        rcases Finset.mem_image.mp he1 with ⟨p1, hp1, rfl⟩
        rcases Finset.mem_image.mp he2 with ⟨p2, hp2, heq⟩
        rcases Finset.mem_product.mp hp1 with ⟨h1F, h1S⟩
        rcases Finset.mem_product.mp hp2 with ⟨h2F, h2S⟩
        have hz11 : z p1.1 = i1 := (Finset.mem_filter.mp h1F).2.1
        have hL11 : L p1.1 = {i1} := (Finset.mem_filter.mp h1F).2.2
        have h12in : i1 ∈ L p1.2 := (Finset.mem_filter.mp h1S).2.2
        have hz21 : z p2.1 = i2 := (Finset.mem_filter.mp h2F).2.1
        have hL21 : L p2.1 = {i2} := (Finset.mem_filter.mp h2F).2.2
        have h22in : i2 ∈ L p2.2 := (Finset.mem_filter.mp h2S).2.2
        dsimp only [ordPair] at heq
        split_ifs at heq with h1 h2 h2
        · have hfst : p2.1 = p1.1 := congrArg Prod.fst heq
          exact hne (by rw [← hz11, ← hfst, hz21])
        · have hsnd : p2.2 = p1.1 := congrArg Prod.snd heq
          rw [hsnd, hL11, Finset.mem_singleton] at h22in
          exact hne h22in.symm
        · have hsnd : p2.1 = p1.2 := congrArg Prod.snd heq
          rw [← hsnd, hL21, Finset.mem_singleton] at h12in
          exact hne h12in
        · have hsnd : p2.1 = p1.1 := congrArg Prod.snd heq
          exact hne (by rw [← hz11, ← hsnd, hz21])
      have hsubM : (Finset.univ : Finset (Fin q)).biUnion pairs ⊆ M_edges := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨i, _, hei⟩
        rcases Finset.mem_image.mp hei with ⟨p, hp, rfl⟩
        rcases Finset.mem_product.mp hp with ⟨hF, hS⟩
        have hz1 : z p.1 = i := (Finset.mem_filter.mp hF).2.1
        have hL1 : L p.1 = {i} := (Finset.mem_filter.mp hF).2.2
        have hz2 : z p.2 ≠ i := (Finset.mem_filter.mp hS).2.1
        have hi2 : i ∈ L p.2 := (Finset.mem_filter.mp hS).2.2
        have hne : p.1 ≠ p.2 := fun h => hz2 (by rw [← h, hz1])
        have hnotadj : ¬ G.Adj p.1 p.2 := by
          intro hadj
          have hmem_step : i ∈ stepP G L p.2 := by rw [hL_fix]; exact hi2
          have hcond := (cfilter_mem.mp hmem_step).2
          exact hcond p.1 hadj hL1
        by_cases hlt : p.1 < p.2
        · rw [ordPair_of_lt hlt]
          exact cfilter_mem.mpr ⟨Finset.mem_univ _, hlt, by rw [hz1]; exact hz2.symm, hnotadj⟩
        · have hgt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
          rw [ordPair_of_not_lt hlt]
          exact cfilter_mem.mpr ⟨Finset.mem_univ _, hgt, by rw [hz1]; exact hz2, fun h => hnotadj (G.symm.symm _ _ h)⟩
      calc
        (Finset.univ : Finset (Fin q)).sum (fun i => (F i).card * (S i).card)
          = (Finset.univ : Finset (Fin q)).sum (fun i => (pairs i).card) := by
              apply Finset.sum_congr rfl; intro i _; exact (hcard_p i).symm
        _ = ((Finset.univ : Finset (Fin q)).biUnion pairs).card := (Finset.card_biUnion hdisj).symm
        _ ≤ M_edges.card := Finset.card_le_card hsubM
    have hRS_prod_bound : 2 * (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card * (S i).card) ≤ D ^ 2 := by
      have h4 : 4 * (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card * (S i).card) ≤ 2 * D ^ 2 := by
        calc
          4 * (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card * (S i).card)
            = (Finset.univ : Finset (Fin q)).sum (fun i => 4 * ((R i).card * (S i).card)) := Finset.mul_sum _ _ _
          _ ≤ (Finset.univ : Finset (Fin q)).sum (fun i => D * ((R i).card + (S i).card)) := by
              apply Finset.sum_le_sum
              intro i _
              calc
                4 * ((R i).card * (S i).card) ≤ ((R i).card + (S i).card) * ((R i).card + (S i).card) :=
                    nat_four_mul_le_sq_add _ _
                _ ≤ D * ((R i).card + (S i).card) := Nat.mul_le_mul_right _ (hRS_le_D i)
          _ = D * ((Finset.univ : Finset (Fin q)).sum (fun i => (R i).card) +
                   (Finset.univ : Finset (Fin q)).sum (fun i => (S i).card)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          _ ≤ D * (D + D) := Nat.mul_le_mul_left D (Nat.add_le_add hsum_R (le_of_eq hsum_S))
          _ = 2 * D ^ 2 := by rw [sq, Nat.mul_add, Nat.two_mul]
      omega
    have hmD : m * D ≤ t + D ^ 2 / 2 := by
      have h1 : m * D ≤ (Finset.univ : Finset (Fin q)).sum (fun i => (F i).card * (S i).card) +
          (Finset.univ : Finset (Fin q)).sum (fun i => (R i).card * (S i).card) := by
        rw [← hsum_S, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have hle : m ≤ (F i).card + (R i).card := by rw [hFR_part i]; exact ha i
        calc
          m * (S i).card ≤ ((F i).card + (R i).card) * (S i).card := Nat.mul_le_mul_right _ hle
          _ = (F i).card * (S i).card + (R i).card * (S i).card := Nat.add_mul _ _ _
      omega
    have hpara := parabola_mono m b D hbD hDm
    have hmb_add : m * b + m * (D - b) = m * D := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hbD]
    dsimp only [t, M_edges] at hmD
    dsimp only [b, L] at hpara hmb_add
    omega

private lemma part2 (q m s : Nat) (hq : 2 ≤ q) (hm : 2 ≤ m) (hs : s ≤ m) :
    let C := Fin q
    let V := C × Fin m
    ∃ G : SimpleGraph V, (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧
      (@Finset.filter (V × V) (fun e => e.1.1 < e.2.1 ∧ ¬ G.Adj e.1 e.2)
        (fun _ => Classical.propDecidable _) Finset.univ).card = m * s - s ^ 2 / 2 ∧
      (∃ a : C → V, cliqueP G a ∧ loadP (listsP G a) = s) ∧
      ∀ a : C → V, cliqueP G a → (∀ v, (listsP G a v).Nonempty) ∧ s ≤ loadP (listsP G a) := by
  let C := Fin q
  let V := C × Fin m
  let k0 : Nat := (s + 1) / 2
  let k1 : Nat := s / 2
  let c0 : C := ⟨0, by omega⟩
  let c1 : C := ⟨1, by omega⟩
  have hc01 : c0 ≠ c1 := by
    intro h
    have := congrArg Fin.val h
    simp [c0, c1] at this
  have hc0_lt_c1 : c0 < c1 := by
    show (0 : Nat) < 1
    omega
  have hk_sum : k0 + k1 = s := by omega
  have hk0_lt : k0 < m := by omega
  have hk1_lt : k1 < m := by omega
  have h2k0k1 : 2 * (k0 * k1) = s ^ 2 / 2 := by
    rw [sq]
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' s
    · have hk0e : k0 = r := by omega
      have hk1e : k1 = r := by omega
      rw [hk0e, hk1e]
      have hsq : 2 * r * (2 * r) = 2 * (2 * (r * r)) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
      rw [hsq, Nat.mul_div_right _ (by omega)]
    · have hk0o : k0 = r + 1 := by omega
      have hk1o : k1 = r := by omega
      rw [hk0o, hk1o]
      have hsq : (2 * r + 1) * (2 * r + 1) = 2 * (2 * ((r + 1) * r)) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        have : 2 * r * (2 * r) = 4 * (r * r) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
        omega
      rw [hsq]
      omega
  let badDir : V → V → Prop := fun u v =>
    u.1 = c0 ∧ v.1 = c1 ∧ ((u.2.val < k0 ∧ k1 ≤ v.2.val) ∨ (k0 ≤ u.2.val ∧ v.2.val < k1))
  let G : SimpleGraph V := {
    Adj := fun u v => u.1 ≠ v.1 ∧ ¬ badDir u v ∧ ¬ badDir v u
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩
  }
  have hcard_lt : ∀ k : Nat, k ≤ m →
      ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < k)).card = k := by
    intro k hk
    have hbij : ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < k)).card = (Finset.range k).card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x1 _ x2 _ h; exact Fin.ext h
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hcard_ge : ∀ k : Nat, k ≤ m →
      ((Finset.univ : Finset (Fin m)).filter (fun x => k ≤ x.val)).card = m - k := by
    intro k hk
    have hdisj : Disjoint ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < k))
        ((Finset.univ : Finset (Fin m)).filter (fun x => k ≤ x.val)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < k)) ∪
        ((Finset.univ : Finset (Fin m)).filter (fun x => k ≤ x.val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_lt k hk] at hsum
    omega
  have hmiss_card : (@Finset.filter (V × V) (fun e => e.1.1 < e.2.1 ∧ ¬ G.Adj e.1 e.2)
      (fun _ => Classical.propDecidable _) Finset.univ).card = m * s - s ^ 2 / 2 := by
    let A0 := (Finset.univ : Finset (Fin m)).filter (fun x => x.val < k0)
    let B0 := (Finset.univ : Finset (Fin m)).filter (fun x => k0 ≤ x.val)
    let A1 := (Finset.univ : Finset (Fin m)).filter (fun y => y.val < k1)
    let B1 := (Finset.univ : Finset (Fin m)).filter (fun y => k1 ≤ y.val)
    let P1 := (A0 ×ˢ B1).image (fun p => ((c0, p.1), (c1, p.2)))
    let P2 := (B0 ×ˢ A1).image (fun p => ((c0, p.1), (c1, p.2)))
    have hEq : @Finset.filter (V × V) (fun e => e.1.1 < e.2.1 ∧ ¬ G.Adj e.1 e.2)
        (fun _ => Classical.propDecidable _) Finset.univ = P1 ∪ P2 := by
      ext e
      simp only [cfilter_mem, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, P1, P2,
        Finset.mem_image, Finset.mem_product, A0, B0, A1, B1, G, badDir]
      constructor
      · rintro ⟨hlt, hna⟩
        have hne : e.1.1 ≠ e.2.1 := ne_of_lt hlt
        have hor : (e.1.1 = c0 ∧ e.2.1 = c1 ∧ ((e.1.2.val < k0 ∧ k1 ≤ e.2.2.val) ∨
            (k0 ≤ e.1.2.val ∧ e.2.2.val < k1))) ∨
            (e.2.1 = c0 ∧ e.1.1 = c1 ∧ ((e.2.2.val < k0 ∧ k1 ≤ e.1.2.val) ∨
            (k0 ≤ e.2.2.val ∧ e.1.2.val < k1))) := by
          by_contra h
          rcases not_or.mp h with ⟨h1, h2⟩
          exact hna ⟨hne, h1, h2⟩
        rcases hor with ⟨h1, h2, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨h2, h1, _⟩
        · left
          refine ⟨(e.1.2, e.2.2), ⟨hx, hy⟩, ?_⟩
          exact Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)
        · right
          refine ⟨(e.1.2, e.2.2), ⟨hx, hy⟩, ?_⟩
          exact Prod.ext (Prod.ext h1.symm rfl) (Prod.ext h2.symm rfl)
        · exfalso
          rw [h1, h2] at hlt
          exact lt_asymm hc0_lt_c1 hlt
      · rintro (⟨p, ⟨hx, hy⟩, rfl⟩ | ⟨p, ⟨hx, hy⟩, rfl⟩)
        · refine ⟨hc0_lt_c1, fun h => h.2.1 ⟨rfl, rfl, Or.inl ⟨hx, hy⟩⟩⟩
        · refine ⟨hc0_lt_c1, fun h => h.2.1 ⟨rfl, rfl, Or.inr ⟨hx, hy⟩⟩⟩
    have hdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p1, hp1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p2, hp2, heq⟩
      have h12 : p2.1 = p1.1 := congrArg (fun x : V × V => x.1.2) heq
      have hlt : p1.1.val < k0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have hge : k0 ≤ p2.1.val := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      rw [h12] at hge
      omega
    have hinj : Function.Injective (fun p : Fin m × Fin m => ((c0, p.1), (c1, p.2))) := by
      intro p1 p2 h
      exact Prod.ext (congrArg (fun x : V × V => x.1.2) h) (congrArg (fun x : V × V => x.2.2) h)
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
      hcard_lt k0 (by omega), hcard_ge k1 (by omega), hcard_ge k0 (by omega), hcard_lt k1 (by omega)]
    have h1 : k0 * (m - k1) + k0 * k1 = k0 * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (m - k0) * k1 + k0 * k1 = m * k1 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : k0 * m + m * k1 = m * s := by
      rw [Nat.mul_comm k0 m, ← Nat.mul_add, hk_sum]
    omega
  have hclique_char : ∀ a : C → V, cliqueP G a →
      (∀ v, (listsP G a v).Nonempty) ∧
      (loadP (listsP G a) = s ∨ loadP (listsP G a) = 2 * m - s) ∧
      ((∀ i : C, (a i).1 = i) → k0 ≤ (a c0).2.val → k1 ≤ (a c1).2.val → loadP (listsP G a) = s) := by
    intro a hcl
    let f : C → C := fun i => (a i).1
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact (hcl i j hne).1 hij
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    let g : Equiv.Perm C := Equiv.ofBijective f hfbij
    have hg_eq : ∀ i : C, (a i).1 = g i := fun _ => rfl
    let i0 : C := g.symm c0
    let i1 : C := g.symm c1
    have hi01 : i0 ≠ i1 := fun h => hc01 (by simpa [i0, i1] using congrArg g h)
    have ha0_1 : (a i0).1 = c0 := by rw [hg_eq]; exact g.apply_symm_apply c0
    have ha1_1 : (a i1).1 = c1 := by rw [hg_eq]; exact g.apply_symm_apply c1
    have hadj01 : G.Adj (a i0) (a i1) := hcl i0 i1 hi01
    have hnotbad : ¬ ((a i0).2.val < k0 ∧ k1 ≤ (a i1).2.val) ∧
        ¬ (k0 ≤ (a i0).2.val ∧ (a i1).2.val < k1) := by
      have hnb := hadj01.2.1
      dsimp only [badDir] at hnb
      constructor
      · intro h; exact hnb ⟨ha0_1, ha1_1, Or.inl h⟩
      · intro h; exact hnb ⟨ha0_1, ha1_1, Or.inr h⟩
    have hcases : (k0 ≤ (a i0).2.val ∧ k1 ≤ (a i1).2.val) ∨ ((a i0).2.val < k0 ∧ (a i1).2.val < k1) := by
      omega
    have hstart_other : ∀ (v : V), v.1 ≠ c0 → v.1 ≠ c1 → startP G a v = {g.symm v.1} := by
      intro v hv0 hv1
      ext i
      simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hna
        by_contra hne
        have hcol : v.1 ≠ (a i).1 := by
          intro h
          apply hne
          rw [hg_eq i] at h
          exact (g.symm_apply_eq.mpr h).symm
        apply hna
        refine ⟨hcol, ?_, ?_⟩
        · intro h; exact hv0 h.1
        · intro h; exact hv1 h.2.1
      · rintro rfl hadj
        have hcol : (a (g.symm v.1)).1 = v.1 := by rw [hg_eq]; exact g.apply_symm_apply v.1
        exact hadj.1 hcol.symm
    rcases hcases with ⟨h0ge, h1ge⟩ | ⟨h0lt, h1lt⟩
    · have hstart_c0_ge : ∀ x : Fin m, k0 ≤ x.val → startP G a (c0, x) = {i0} := by
        intro x hx
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          have hcol : c0 ≠ (a i).1 := by
            intro h; apply hne; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨_, hai1, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · dsimp only at h1; omega
            · have hii1 : i = i1 := by
                have : g i = c1 := by rw [← hg_eq]; exact hai1
                exact g.injective (this.trans (g.apply_symm_apply c1).symm)
              subst hii1; omega
          · rintro ⟨_, h01, _⟩; exact hc01 h01
        · rintro rfl hadj; exact hadj.1 ha0_1.symm
      have hstart_c1_ge : ∀ y : Fin m, k1 ≤ y.val → startP G a (c1, y) = {i1} := by
        intro y hy
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          have hcol : c1 ≠ (a i).1 := by
            intro h; apply hne; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨h10, _, _⟩; exact hc01 h10.symm
          · rintro ⟨hai0, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
            · have hii0 : i = i0 := by
                have : g i = c0 := by rw [← hg_eq]; exact hai0
                exact g.injective (this.trans (g.apply_symm_apply c0).symm)
              subst hii0; omega
            · dsimp only at h2; omega
        · rintro rfl hadj; exact hadj.1 ha1_1.symm
      have hstart_c0_lt : ∀ x : Fin m, x.val < k0 → startP G a (c0, x) = {i0, i1} := by
        intro x hx
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          rcases not_or.mp hne with ⟨hne1, hne2⟩
          have hcol : c0 ≠ (a i).1 := by
            intro h; apply hne1; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨_, hai1, _⟩
            apply hne2
            have : g i = c1 := by rw [← hg_eq]; exact hai1
            exact g.injective (this.trans (g.apply_symm_apply c1).symm)
          · rintro ⟨_, h01, _⟩; exact hc01 h01
        · rintro (rfl | rfl) hadj
          · exact hadj.1 ha0_1.symm
          · exact hadj.2.1 ⟨rfl, ha1_1, Or.inl ⟨hx, h1ge⟩⟩
      have hstart_c1_lt : ∀ y : Fin m, y.val < k1 → startP G a (c1, y) = {i0, i1} := by
        intro y hy
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          rcases not_or.mp hne with ⟨hne1, hne2⟩
          have hcol : c1 ≠ (a i).1 := by
            intro h; apply hne2; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨h10, _, _⟩; exact hc01 h10.symm
          · rintro ⟨hai0, _, _⟩
            apply hne1
            have : g i = c0 := by rw [← hg_eq]; exact hai0
            exact g.injective (this.trans (g.apply_symm_apply c0).symm)
        · rintro (rfl | rfl) hadj
          · exact hadj.2.2 ⟨ha0_1, rfl, Or.inr ⟨h0ge, hy⟩⟩
          · exact hadj.1 ha1_1.symm
      have hsing_char : ∀ (u : V) (i : C), startP G a u = {i} →
          u.1 = g i ∧ (i = i0 → k0 ≤ u.2.val) ∧ (i = i1 → k1 ≤ u.2.val) := by
        intro u i hsu
        by_cases hu0 : u.1 = c0
        · rcases u with ⟨uc, ux⟩
          dsimp only at hu0; subst hu0
          by_cases hx : k0 ≤ ux.val
          · rw [hstart_c0_ge ux hx] at hsu
            have hi : i = i0 := (Finset.singleton_injective hsu).symm
            subst hi
            exact ⟨(g.apply_symm_apply c0).symm, fun _ => hx, fun h => absurd h hi01⟩
          · exfalso
            rw [hstart_c0_lt ux (by omega)] at hsu
            have hcard := congrArg Finset.card hsu
            rw [Finset.card_pair hi01, Finset.card_singleton] at hcard
            omega
        · by_cases hu1 : u.1 = c1
          · rcases u with ⟨uc, uy⟩
            dsimp only at hu1; subst hu1
            by_cases hy : k1 ≤ uy.val
            · rw [hstart_c1_ge uy hy] at hsu
              have hi : i = i1 := (Finset.singleton_injective hsu).symm
              subst hi
              exact ⟨(g.apply_symm_apply c1).symm, fun h => absurd h hi01.symm, fun _ => hy⟩
            · exfalso
              rw [hstart_c1_lt uy (by omega)] at hsu
              have hcard := congrArg Finset.card hsu
              rw [Finset.card_pair hi01, Finset.card_singleton] at hcard
              omega
          · rw [hstart_other u hu0 hu1] at hsu
            have hi : i = g.symm u.1 := (Finset.singleton_injective hsu).symm
            subst hi
            refine ⟨(g.apply_symm_apply u.1).symm, ?_, ?_⟩
            · intro h; exfalso; exact hu0 (by simpa [i0] using congrArg g h)
            · intro h; exfalso; exact hu1 (by simpa [i1] using congrArg g h)
      have hfix : stepP G (startP G a) = startP G a := by
        funext v
        apply Finset.Subset.antisymm (stepP_subset G _ v)
        intro i hi
        refine cfilter_mem.mpr ⟨hi, fun u hadj hsu => ?_⟩
        obtain ⟨hu1, hu_k0, hu_k1⟩ := hsing_char u i hsu
        by_cases hv0 : v.1 = c0
        · rcases v with ⟨vc, vx⟩
          dsimp only at hv0; subst hv0
          by_cases hx : k0 ≤ vx.val
          · rw [hstart_c0_ge vx hx, Finset.mem_singleton] at hi
            subst hi
            rw [g.apply_symm_apply] at hu1
            exact hadj.1 hu1
          · rw [hstart_c0_lt vx (by omega), Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · rw [g.apply_symm_apply] at hu1; exact hadj.1 hu1
            · rw [g.apply_symm_apply] at hu1
              exact hadj.2.2 ⟨rfl, hu1, Or.inl ⟨by dsimp only; omega, hu_k1 rfl⟩⟩
        · by_cases hv1 : v.1 = c1
          · rcases v with ⟨vc, vy⟩
            dsimp only at hv1; subst hv1
            by_cases hy : k1 ≤ vy.val
            · rw [hstart_c1_ge vy hy, Finset.mem_singleton] at hi
              subst hi
              rw [g.apply_symm_apply] at hu1
              exact hadj.1 hu1
            · rw [hstart_c1_lt vy (by omega), Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · rw [g.apply_symm_apply] at hu1
                exact hadj.2.1 ⟨hu1, rfl, Or.inr ⟨hu_k0 rfl, by dsimp only; omega⟩⟩
              · rw [g.apply_symm_apply] at hu1; exact hadj.1 hu1
          · rw [hstart_other v hv0 hv1, Finset.mem_singleton] at hi
            subst hi
            rw [g.apply_symm_apply] at hu1
            exact hadj.1 hu1
      have hlists_eq : listsP G a = startP G a := stepP_iter_eq_of_fixed G _ hfix _
      have hne : ∀ v : V, (listsP G a v).Nonempty := by
        intro v
        rw [hlists_eq]
        by_cases hv0 : v.1 = c0
        · rcases v with ⟨vc, vx⟩; dsimp only at hv0; subst hv0
          by_cases hx : k0 ≤ vx.val
          · rw [hstart_c0_ge vx hx]; exact Finset.singleton_nonempty _
          · rw [hstart_c0_lt vx (by omega)]; exact ⟨i0, by simp⟩
        · by_cases hv1 : v.1 = c1
          · rcases v with ⟨vc, vy⟩; dsimp only at hv1; subst hv1
            by_cases hy : k1 ≤ vy.val
            · rw [hstart_c1_ge vy hy]; exact Finset.singleton_nonempty _
            · rw [hstart_c1_lt vy (by omega)]; exact ⟨i0, by simp⟩
          · rw [hstart_other v hv0 hv1]; exact Finset.singleton_nonempty _
      have hload : loadP (listsP G a) = s := by
        rw [hlists_eq]
        dsimp only [loadP]
        have hterm : ∀ v : V, (startP G a v).card - 1 =
            if (v.1 = c0 ∧ v.2.val < k0) ∨ (v.1 = c1 ∧ v.2.val < k1) then 1 else 0 := by
          intro v
          by_cases hv0 : v.1 = c0
          · rcases v with ⟨vc, vx⟩; dsimp only at hv0; subst hv0
            by_cases hx : vx.val < k0
            · rw [hstart_c0_lt vx hx, Finset.card_pair hi01]; simp [hx]
            · rw [hstart_c0_ge vx (by omega), Finset.card_singleton]; simp [hx, hc01]
          · by_cases hv1 : v.1 = c1
            · rcases v with ⟨vc, vy⟩; dsimp only at hv1; subst hv1
              by_cases hy : vy.val < k1
              · rw [hstart_c1_lt vy hy, Finset.card_pair hi01]; simp [hy]
              · rw [hstart_c1_ge vy (by omega), Finset.card_singleton]; simp [hy, hc01.symm]
            · rw [hstart_other v hv0 hv1, Finset.card_singleton]; simp [hv0, hv1]
        simp_rw [hterm]
        rw [← Finset.card_filter]
        let S0 := ((Finset.univ : Finset (Fin m)).filter (fun x => x.val < k0)).image (fun x => (c0, x))
        let S1 := ((Finset.univ : Finset (Fin m)).filter (fun y => y.val < k1)).image (fun y => (c1, y))
        have hEq : (Finset.univ : Finset V).filter (fun v => (v.1 = c0 ∧ v.2.val < k0) ∨ (v.1 = c1 ∧ v.2.val < k1)) =
            S0 ∪ S1 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1, Finset.mem_image]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨v.2, h2, Prod.ext h1.symm rfl⟩
            · right; exact ⟨v.2, h2, Prod.ext h1.symm rfl⟩
          · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact Or.inl ⟨rfl, hx⟩
            · exact Or.inr ⟨rfl, hy⟩
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
          exact hc01 (congrArg Prod.fst heq).symm
        rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          hcard_lt k0 (by omega), hcard_lt k1 (by omega), hk_sum]
      exact ⟨hne, Or.inl hload, fun _ _ _ => hload⟩
    · have hstart_c0_lt : ∀ x : Fin m, x.val < k0 → startP G a (c0, x) = {i0} := by
        intro x hx
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          have hcol : c0 ≠ (a i).1 := by
            intro h; apply hne; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨_, hai1, ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · have hii1 : i = i1 := by
                have : g i = c1 := by rw [← hg_eq]; exact hai1
                exact g.injective (this.trans (g.apply_symm_apply c1).symm)
              subst hii1; omega
            · dsimp only at h1; omega
          · rintro ⟨_, h01, _⟩; exact hc01 h01
        · rintro rfl hadj; exact hadj.1 ha0_1.symm
      have hstart_c1_lt : ∀ y : Fin m, y.val < k1 → startP G a (c1, y) = {i1} := by
        intro y hy
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          have hcol : c1 ≠ (a i).1 := by
            intro h; apply hne; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨h10, _, _⟩; exact hc01 h10.symm
          · rintro ⟨hai0, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩
            · dsimp only at h2; omega
            · have hii0 : i = i0 := by
                have : g i = c0 := by rw [← hg_eq]; exact hai0
                exact g.injective (this.trans (g.apply_symm_apply c0).symm)
              subst hii0; omega
        · rintro rfl hadj; exact hadj.1 ha1_1.symm
      have hstart_c0_ge : ∀ x : Fin m, k0 ≤ x.val → startP G a (c0, x) = {i0, i1} := by
        intro x hx
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          rcases not_or.mp hne with ⟨hne1, hne2⟩
          have hcol : c0 ≠ (a i).1 := by
            intro h; apply hne1; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨_, hai1, _⟩
            apply hne2
            have : g i = c1 := by rw [← hg_eq]; exact hai1
            exact g.injective (this.trans (g.apply_symm_apply c1).symm)
          · rintro ⟨_, h01, _⟩; exact hc01 h01
        · rintro (rfl | rfl) hadj
          · exact hadj.1 ha0_1.symm
          · exact hadj.2.1 ⟨rfl, ha1_1, Or.inr ⟨hx, h1lt⟩⟩
      have hstart_c1_ge : ∀ y : Fin m, k1 ≤ y.val → startP G a (c1, y) = {i0, i1} := by
        intro y hy
        ext i
        simp only [startP, cfilter_mem, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hna
          by_contra hne
          rcases not_or.mp hne with ⟨hne1, hne2⟩
          have hcol : c1 ≠ (a i).1 := by
            intro h; apply hne2; rw [hg_eq i] at h; exact (g.symm_apply_eq.mpr h).symm
          apply hna
          refine ⟨hcol, ?_, ?_⟩
          · rintro ⟨h10, _, _⟩; exact hc01 h10.symm
          · rintro ⟨hai0, _, _⟩
            apply hne1
            have : g i = c0 := by rw [← hg_eq]; exact hai0
            exact g.injective (this.trans (g.apply_symm_apply c0).symm)
        · rintro (rfl | rfl) hadj
          · exact hadj.2.2 ⟨ha0_1, rfl, Or.inl ⟨h0lt, hy⟩⟩
          · exact hadj.1 ha1_1.symm
      have hsing_char : ∀ (u : V) (i : C), startP G a u = {i} →
          u.1 = g i ∧ (i = i0 → u.2.val < k0) ∧ (i = i1 → u.2.val < k1) := by
        intro u i hsu
        by_cases hu0 : u.1 = c0
        · rcases u with ⟨uc, ux⟩
          dsimp only at hu0; subst hu0
          by_cases hx : ux.val < k0
          · rw [hstart_c0_lt ux hx] at hsu
            have hi : i = i0 := (Finset.singleton_injective hsu).symm
            subst hi
            exact ⟨(g.apply_symm_apply c0).symm, fun _ => hx, fun h => absurd h hi01⟩
          · exfalso
            rw [hstart_c0_ge ux (by omega)] at hsu
            have hcard := congrArg Finset.card hsu
            rw [Finset.card_pair hi01, Finset.card_singleton] at hcard
            omega
        · by_cases hu1 : u.1 = c1
          · rcases u with ⟨uc, uy⟩
            dsimp only at hu1; subst hu1
            by_cases hy : uy.val < k1
            · rw [hstart_c1_lt uy hy] at hsu
              have hi : i = i1 := (Finset.singleton_injective hsu).symm
              subst hi
              exact ⟨(g.apply_symm_apply c1).symm, fun h => absurd h hi01.symm, fun _ => hy⟩
            · exfalso
              rw [hstart_c1_ge uy (by omega)] at hsu
              have hcard := congrArg Finset.card hsu
              rw [Finset.card_pair hi01, Finset.card_singleton] at hcard
              omega
          · rw [hstart_other u hu0 hu1] at hsu
            have hi : i = g.symm u.1 := (Finset.singleton_injective hsu).symm
            subst hi
            refine ⟨(g.apply_symm_apply u.1).symm, ?_, ?_⟩
            · intro h; exfalso; exact hu0 (by simpa [i0] using congrArg g h)
            · intro h; exfalso; exact hu1 (by simpa [i1] using congrArg g h)
      have hfix : stepP G (startP G a) = startP G a := by
        funext v
        apply Finset.Subset.antisymm (stepP_subset G _ v)
        intro i hi
        refine cfilter_mem.mpr ⟨hi, fun u hadj hsu => ?_⟩
        obtain ⟨hu1, hu_k0, hu_k1⟩ := hsing_char u i hsu
        by_cases hv0 : v.1 = c0
        · rcases v with ⟨vc, vx⟩
          dsimp only at hv0; subst hv0
          by_cases hx : vx.val < k0
          · rw [hstart_c0_lt vx hx, Finset.mem_singleton] at hi
            subst hi
            rw [g.apply_symm_apply] at hu1
            exact hadj.1 hu1
          · rw [hstart_c0_ge vx (by omega), Finset.mem_insert, Finset.mem_singleton] at hi
            rcases hi with rfl | rfl
            · rw [g.apply_symm_apply] at hu1; exact hadj.1 hu1
            · rw [g.apply_symm_apply] at hu1
              exact hadj.2.2 ⟨rfl, hu1, Or.inr ⟨by dsimp only; omega, hu_k1 rfl⟩⟩
        · by_cases hv1 : v.1 = c1
          · rcases v with ⟨vc, vy⟩
            dsimp only at hv1; subst hv1
            by_cases hy : vy.val < k1
            · rw [hstart_c1_lt vy hy, Finset.mem_singleton] at hi
              subst hi
              rw [g.apply_symm_apply] at hu1
              exact hadj.1 hu1
            · rw [hstart_c1_ge vy (by omega), Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl
              · rw [g.apply_symm_apply] at hu1
                exact hadj.2.1 ⟨hu1, rfl, Or.inl ⟨hu_k0 rfl, by dsimp only; omega⟩⟩
              · rw [g.apply_symm_apply] at hu1; exact hadj.1 hu1
          · rw [hstart_other v hv0 hv1, Finset.mem_singleton] at hi
            subst hi
            rw [g.apply_symm_apply] at hu1
            exact hadj.1 hu1
      have hlists_eq : listsP G a = startP G a := stepP_iter_eq_of_fixed G _ hfix _
      have hne : ∀ v : V, (listsP G a v).Nonempty := by
        intro v
        rw [hlists_eq]
        by_cases hv0 : v.1 = c0
        · rcases v with ⟨vc, vx⟩; dsimp only at hv0; subst hv0
          by_cases hx : vx.val < k0
          · rw [hstart_c0_lt vx hx]; exact Finset.singleton_nonempty _
          · rw [hstart_c0_ge vx (by omega)]; exact ⟨i0, by simp⟩
        · by_cases hv1 : v.1 = c1
          · rcases v with ⟨vc, vy⟩; dsimp only at hv1; subst hv1
            by_cases hy : vy.val < k1
            · rw [hstart_c1_lt vy hy]; exact Finset.singleton_nonempty _
            · rw [hstart_c1_ge vy (by omega)]; exact ⟨i0, by simp⟩
          · rw [hstart_other v hv0 hv1]; exact Finset.singleton_nonempty _
      have hload : loadP (listsP G a) = 2 * m - s := by
        rw [hlists_eq]
        dsimp only [loadP]
        have hterm : ∀ v : V, (startP G a v).card - 1 =
            if (v.1 = c0 ∧ k0 ≤ v.2.val) ∨ (v.1 = c1 ∧ k1 ≤ v.2.val) then 1 else 0 := by
          intro v
          by_cases hv0 : v.1 = c0
          · rcases v with ⟨vc, vx⟩; dsimp only at hv0; subst hv0
            by_cases hx : k0 ≤ vx.val
            · rw [hstart_c0_ge vx hx, Finset.card_pair hi01]; simp [hx]
            · rw [hstart_c0_lt vx (by omega), Finset.card_singleton]; simp [hx, hc01]
          · by_cases hv1 : v.1 = c1
            · rcases v with ⟨vc, vy⟩; dsimp only at hv1; subst hv1
              by_cases hy : k1 ≤ vy.val
              · rw [hstart_c1_ge vy hy, Finset.card_pair hi01]; simp [hy]
              · rw [hstart_c1_lt vy (by omega), Finset.card_singleton]; simp [hy, hc01.symm]
            · rw [hstart_other v hv0 hv1, Finset.card_singleton]; simp [hv0, hv1]
        simp_rw [hterm]
        rw [← Finset.card_filter]
        let S0 := ((Finset.univ : Finset (Fin m)).filter (fun x => k0 ≤ x.val)).image (fun x => (c0, x))
        let S1 := ((Finset.univ : Finset (Fin m)).filter (fun y => k1 ≤ y.val)).image (fun y => (c1, y))
        have hEq : (Finset.univ : Finset V).filter (fun v => (v.1 = c0 ∧ k0 ≤ v.2.val) ∨ (v.1 = c1 ∧ k1 ≤ v.2.val)) =
            S0 ∪ S1 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S0, S1, Finset.mem_image]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · left; exact ⟨v.2, h2, Prod.ext h1.symm rfl⟩
            · right; exact ⟨v.2, h2, Prod.ext h1.symm rfl⟩
          · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact Or.inl ⟨rfl, hx⟩
            · exact Or.inr ⟨rfl, hy⟩
        have hdisj : Disjoint S0 S1 := by
          rw [Finset.disjoint_left]
          intro v h1 h2
          rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y, _, heq⟩
          exact hc01 (congrArg Prod.fst heq).symm
        rw [hEq, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),
          hcard_ge k0 (by omega), hcard_ge k1 (by omega)]
        omega
      refine ⟨hne, Or.inr hload, fun hid hge0 _ => ?_⟩
      exfalso
      have hi0eq : i0 = c0 := by
        have : g c0 = c0 := hid c0
        exact g.injective ((g.apply_symm_apply c0).trans this.symm)
      rw [hi0eq] at h0lt
      omega
  refine ⟨G, fun _ _ h => h.1, hmiss_card, ?_, ?_⟩
  · let a0 : C → V := fun i => (i, ⟨m - 1, by omega⟩)
    have hcl0 : cliqueP G a0 := by
      intro i j hij
      refine ⟨hij, ?_, ?_⟩
      · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ <;> dsimp only [a0] at * <;> omega
      · rintro ⟨_, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩ <;> dsimp only [a0] at * <;> omega
    have hch := hclique_char a0 hcl0
    refine ⟨a0, hcl0, hch.2.2 (fun _ => rfl) (by dsimp [a0]; omega) (by dsimp [a0]; omega)⟩
  · intro a hcl
    have hch := hclique_char a hcl
    refine ⟨hch.1, ?_⟩
    rcases hch.2.1 with h1 | h2 <;> omega

end PEqualNP.Outside.L_meta_69759

theorem PEqualNP.Outside.L_meta_69759 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let C := Fin q
  let colors := (Finset.univ : Finset C)
  let clique := fun {V : Type} (G : SimpleGraph V) (a : C → V) =>
    ∀ i j, i ≠ j → G.Adj (a i) (a j)
  let lists := fun {V : Type} [Fintype V] (G : SimpleGraph V) (a : C → V) =>
    let start := fun v : V => colors.filter (fun i => ¬G.Adj v (a i))
    let step := fun (L : V → Finset C) (v : V) => (L v).filter
      (fun i => ∀ u : V, G.Adj u v → L u ≠ {i})
    (step^[Fintype.card V*q]) start
  let load := fun {V : Type} [Fintype V] (L : V → Finset C) =>
    (Finset.univ : Finset V).sum (fun v => (L v).card - 1)
  (∀ (n m : Nat) (z : Fin n → C) (G : SimpleGraph (Fin n)),
    (∀ i, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card) →
    let t := ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ z e.1 ≠ z e.2 ∧ ¬G.Adj e.1 e.2)).card
    3*t < m^2 → ∃ a : C → Fin n, (∀ i, z (a i) = i) ∧ clique G a ∧
      ((∃ v, lists G a v = ∅) ∨
       (let b := load (lists G a)
        b ≤ m ∧ m*b ≤ t + b^2/2))) ∧
  ∀ m s : Nat, 2 ≤ m → s ≤ m →
    let V := C × Fin m
    ∃ G : SimpleGraph V, (∀ u v, G.Adj u v → u.1 ≠ v.1) ∧
      ((Finset.univ : Finset (V × V)).filter
        (fun e => e.1.1 < e.2.1 ∧ ¬G.Adj e.1 e.2)).card = m*s - s^2/2 ∧
      (∃ a : C → V, clique G a ∧ load (lists G a) = s) ∧
      ∀ a : C → V, clique G a → (∀ v, (lists G a v).Nonempty) ∧ s ≤ load (lists G a)) := by
  intro q hq
  dsimp only
  constructor
  · intro n m z G ha ht
    have ha' : ∀ i : Fin q, m ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => z v = i)).card := by
      intro i
      have h := ha i
      rw [Finset.filter_congr_decidable Finset.univ (fun v => z v = i) _] at h
      exact h
    exact PEqualNP.Outside.L_meta_69759.part1 q n m z G ha' ht
  · intro m s hm hs
    exact PEqualNP.Outside.L_meta_69759.part2 q m s hq hm hs
