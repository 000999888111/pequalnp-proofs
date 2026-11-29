import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2930

private def graph {n : Nat} {extra : Fin n → Nat}
    (w : (i : Fin n) → Fin (extra i + 2)) :
    Finset ((i : Fin n) × Fin (extra i + 2)) :=
  Finset.univ.image (fun i => ⟨i, w i⟩)

private lemma mem_graph {n : Nat} {extra : Fin n → Nat}
    (w : (i : Fin n) → Fin (extra i + 2))
    (i : Fin n) (x : Fin (extra i + 2)) :
    (⟨i, x⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ graph w ↔ w i = x := by
  simp only [graph, Finset.mem_image, Finset.mem_univ, true_and, Sigma.mk.inj_iff]
  constructor
  · rintro ⟨j, rfl, h⟩
    exact eq_of_heq h
  · rintro rfl
    exact ⟨i, rfl, HEq.rfl⟩

private lemma box_card {n : Nat} {extra : Fin n → Nat}
    (a0 a1 : (i : Fin n) → Fin (extra i + 2))
    (hne : ∀ i, a0 i ≠ a1 i) :
    (Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
      ∀ i, w i = a0 i ∨ w i = a1 i)).card = 2 ^ n := by
  let e : (Fin n → Bool) → ((i : Fin n) → Fin (extra i + 2)) :=
    fun t i => if t i then a1 i else a0 i
  have he_inj : Function.Injective e := by
    intro t1 t2 h
    funext i
    have hi := congrFun h i
    cases ht1 : t1 i <;> cases ht2 : t2 i <;> simp [e, ht1, ht2] at hi ⊢
    · exact absurd hi (hne i)
    · exact absurd hi.symm (hne i)
  have hEq :
      Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
        ∀ i, w i = a0 i ∨ w i = a1 i) =
      Finset.univ.image e := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      refine ⟨fun i => decide (w i = a1 i), ?_⟩
      funext i
      rcases hw i with h0 | h1
      · simp [e, h0, hne i]
      · simp [e, h1]
    · rintro ⟨t, rfl⟩ i
      cases ht : t i <;> simp [e, ht]
  rw [hEq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

private lemma prefix_deficit_bound {n : Nat} {extra : Fin n → Nat}
    (f : Finset ((i : Fin n) × Fin (extra i + 2)) → Nat) (B : Nat)
    (hsub : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y)
    (hinc : ∀ S, (∃ i u v, u ≠ v ∧ (⟨i, u⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ S ∧
      (⟨i, v⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ S) → B + 1 ≤ f S)
    (a0 a1 : (i : Fin n) → Fin (extra i + 2))
    (hne : ∀ i, a0 i ≠ a1 i) :
    ∀ (m : Nat) (A : Finset ((i : Fin n) → Fin (extra i + 2))) (hA : A.Nonempty),
      A.card = m →
      (∀ w ∈ A, ∀ i, w i = a0 i ∨ w i = a1 i) →
      (∀ w ∈ A, f (graph w) ≤ B) →
      f (A.inf' hA graph) + A.card ≤ B + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A hA hm hbox hfb
    by_cases h1 : A.card ≤ 1
    · have hc : A.card = 1 := le_antisymm h1 hA.card_pos
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
      simp only [Finset.inf'_singleton, Finset.card_singleton]
      have := hfb w (Finset.mem_singleton_self w)
      omega
    · have h2 : 1 < A.card := by omega
      obtain ⟨w1, hw1, w2, hw2, hwne⟩ := Finset.one_lt_card.mp h2
      have hex : ∃ i, w1 i ≠ w2 i := by
        by_contra h
        push Not at h
        exact hwne (funext h)
      obtain ⟨i0, hi0⟩ := hex
      let A0 := A.filter (fun w => w i0 = a0 i0)
      let A1 := A.filter (fun w => w i0 = a1 i0)
      have hA0_ne : A0.Nonempty := by
        rcases hbox w1 hw1 i0 with h10 | h11
        · exact ⟨w1, Finset.mem_filter.mpr ⟨hw1, h10⟩⟩
        · rcases hbox w2 hw2 i0 with h20 | h21
          · exact ⟨w2, Finset.mem_filter.mpr ⟨hw2, h20⟩⟩
          · exact absurd (h11.trans h21.symm) hi0
      have hA1_ne : A1.Nonempty := by
        rcases hbox w1 hw1 i0 with h10 | h11
        · rcases hbox w2 hw2 i0 with h20 | h21
          · exact absurd (h10.trans h20.symm) hi0
          · exact ⟨w2, Finset.mem_filter.mpr ⟨hw2, h21⟩⟩
        · exact ⟨w1, Finset.mem_filter.mpr ⟨hw1, h11⟩⟩
      have hdisj : Disjoint A0 A1 := by
        rw [Finset.disjoint_left]
        intro w h0 h1'
        exact hne i0 ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1').2)
      have hunion : A0 ∪ A1 = A := by
        ext w
        simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          rcases hbox w hw i0 with h0 | h1'
          · exact Or.inl ⟨hw, h0⟩
          · exact Or.inr ⟨hw, h1'⟩
      have hcard : A0.card + A1.card = A.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hA0_lt : A0.card < m := by
        have := hA1_ne.card_pos
        omega
      have hA1_lt : A1.card < m := by
        have := hA0_ne.card_pos
        omega
      have ih0 := ih A0.card hA0_lt A0 hA0_ne rfl
        (fun w hw => hbox w (Finset.mem_filter.mp hw).1)
        (fun w hw => hfb w (Finset.mem_filter.mp hw).1)
      have ih1 := ih A1.card hA1_lt A1 hA1_ne rfl
        (fun w hw => hbox w (Finset.mem_filter.mp hw).1)
        (fun w hw => hfb w (Finset.mem_filter.mp hw).1)
      let X := A0.inf' hA0_ne graph
      let Y := A1.inf' hA1_ne graph
      have hXY_inter : X ∩ Y = A.inf' hA graph := by
        ext v
        simp only [X, Y, Finset.mem_inter, Finset.mem_inf']
        constructor
        · rintro ⟨hX, hY⟩ w hw
          rw [← hunion, Finset.mem_union] at hw
          rcases hw with hw0 | hw1'
          · exact hX w hw0
          · exact hY w hw1'
        · intro hM
          exact ⟨fun w hw => hM w (Finset.mem_filter.mp hw).1,
                 fun w hw => hM w (Finset.mem_filter.mp hw).1⟩
      have hmem0 : (⟨i0, a0 i0⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ X := by
        rw [Finset.mem_inf']
        intro w hw
        exact (mem_graph w i0 (a0 i0)).mpr (Finset.mem_filter.mp hw).2
      have hmem1 : (⟨i0, a1 i0⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ Y := by
        rw [Finset.mem_inf']
        intro w hw
        exact (mem_graph w i0 (a1 i0)).mpr (Finset.mem_filter.mp hw).2
      have hXY_inc : B + 1 ≤ f (X ∪ Y) :=
        hinc (X ∪ Y) ⟨i0, a0 i0, a1 i0, hne i0,
          Finset.mem_union_left Y hmem0, Finset.mem_union_right X hmem1⟩
      have hsm := hsub X Y
      rw [hXY_inter] at hsm
      dsimp only [X, Y] at hsm hXY_inc
      omega

private lemma forward_dir {n k : Nat} (extra : Fin n → Nat) (b : Fin k → Nat)
    (hsum : (∑ j : Fin k, (b j + 1)) = 2 ^ n)
    (F : Fin k → Finset ((i : Fin n) × Fin (extra i + 2)) → Nat)
    (hsub : ∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y)
    (hrec : ∀ S : Finset ((i : Fin n) × Fin (extra i + 2)),
      (∃ j, F j S ≤ b j) ↔ ∃ w : (i : Fin n) → Fin (extra i + 2), ∀ v ∈ S, w v.1 = v.2) :
    ∀ j, 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card ∣ (b j + 1) := by
  have hinc : ∀ j S, (∃ i u v, u ≠ v ∧ (⟨i, u⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ S ∧
      (⟨i, v⟩ : (i : Fin n) × Fin (extra i + 2)) ∈ S) → b j + 1 ≤ F j S := by
    intro j S ⟨i, u, v, huv, hu, hv⟩
    by_contra hlt
    have hle : F j S ≤ b j := by omega
    obtain ⟨w, hw⟩ := (hrec S).mp ⟨j, hle⟩
    exact huv ((hw ⟨i, u⟩ hu).symm.trans (hw ⟨i, v⟩ hv))
  have hbox_eq : ∀ (a0 a1 : (i : Fin n) → Fin (extra i + 2)),
      (∀ i, a0 i ≠ a1 i) →
      ∀ j, (Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
        F j (graph w) ≤ b j ∧ ∀ i, w i = a0 i ∨ w i = a1 i)).card = b j + 1 := by
    intro a0 a1 hne
    let B := Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
      ∀ i, w i = a0 i ∨ w i = a1 i)
    let Aj : Fin k → Finset ((i : Fin n) → Fin (extra i + 2)) :=
      fun j => Finset.univ.filter (fun w => F j (graph w) ≤ b j ∧ ∀ i, w i = a0 i ∨ w i = a1 i)
    have hle_j : ∀ j, (Aj j).card ≤ b j + 1 := by
      intro j
      by_cases hneA : (Aj j).Nonempty
      · have hb := prefix_deficit_bound (F j) (b j) (hsub j) (hinc j) a0 a1 hne
          (Aj j).card (Aj j) hneA rfl
          (fun w hw => (Finset.mem_filter.mp hw).2.2)
          (fun w hw => (Finset.mem_filter.mp hw).2.1)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hneA, Finset.card_empty]
        omega
    have hB_sub : B ⊆ Finset.univ.biUnion Aj := by
      intro w hw
      have hcons : ∃ w' : (i : Fin n) → Fin (extra i + 2), ∀ v ∈ graph w, w' v.1 = v.2 :=
        ⟨w, fun v hv => by
          rcases v with ⟨i, x⟩
          exact (mem_graph w i x).mp hv⟩
      obtain ⟨j, hj⟩ := (hrec (graph w)).mpr hcons
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, hj, (Finset.mem_filter.mp hw).2⟩⟩
    have hge_sum : 2 ^ n ≤ ∑ j : Fin k, (Aj j).card := by
      calc 2 ^ n = B.card := (box_card a0 a1 hne).symm
        _ ≤ (Finset.univ.biUnion Aj).card := Finset.card_le_card hB_sub
        _ ≤ ∑ j : Fin k, (Aj j).card := Finset.card_biUnion_le
    have hsum_eq : ∑ j : Fin k, (Aj j).card = ∑ j : Fin k, (b j + 1) := by
      have hle_sum : ∑ j : Fin k, (Aj j).card ≤ ∑ j : Fin k, (b j + 1) :=
        Finset.sum_le_sum (fun j _ => hle_j j)
      omega
    intro j
    by_contra hne_j
    have hlt_j : (Aj j).card < b j + 1 := lt_of_le_of_ne (hle_j j) hne_j
    have hlt_sum : ∑ l : Fin k, (Aj l).card < ∑ l : Fin k, (b l + 1) :=
      Finset.sum_lt_sum (fun l _ => hle_j l) ⟨j, Finset.mem_univ j, hlt_j⟩
    omega
  intro j
  let Ibig := Finset.univ.filter (fun i : Fin n => 0 < extra i)
  let cnt : Finset (Fin n) → ((i : Fin n) → Fin (extra i + 2)) →
      ((i : Fin n) → Fin (extra i + 2)) → ((i : Fin n) → Fin (extra i + 2)) → Nat :=
    fun U val a0 a1 =>
      (Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
        F j (graph w) ≤ b j ∧ (∀ i ∈ U, w i = val i) ∧ (∀ i ∉ U, w i = a0 i ∨ w i = a1 i))).card
  have hcnt : ∀ U : Finset (Fin n), U ⊆ Ibig →
      ∀ (val a0 a1 : (i : Fin n) → Fin (extra i + 2)),
        (∀ i, a0 i ≠ a1 i) → 2 ^ U.card * cnt U val a0 a1 = b j + 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ val a0 a1 hne
      simp only [Finset.card_empty, pow_zero, one_mul, cnt, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, true_and, not_false_eq_true, true_implies]
      exact hbox_eq a0 a1 hne j
    | @insert i0 U hi0 ih =>
      intro hsubU val a0 a1 hne
      have hi0_big : 0 < extra i0 :=
        (Finset.mem_filter.mp (hsubU (Finset.mem_insert_self i0 U))).2
      have hU_sub : U ⊆ Ibig := fun i hi => hsubU (Finset.mem_insert_of_mem hi)
      have hcard3 : 3 ≤ extra i0 + 2 := by omega
      let e0 : Fin (extra i0 + 2) := ⟨0, by omega⟩
      let e1 : Fin (extra i0 + 2) := ⟨1, by omega⟩
      let e2 : Fin (extra i0 + 2) := ⟨2, by omega⟩
      have he01 : e0 ≠ e1 := by intro h; simp [e0, e1] at h
      have he02 : e0 ≠ e2 := by intro h; simp [e0, e2] at h
      have he12 : e1 ≠ e2 := by intro h; simp [e1, e2] at h
      have h3 : ∃ v1 v2 : Fin (extra i0 + 2), val i0 ≠ v1 ∧ val i0 ≠ v2 ∧ v1 ≠ v2 := by
        by_cases h0 : val i0 = e0
        · exact ⟨e1, e2, h0 ▸ he01, h0 ▸ he02, he12⟩
        · by_cases h1 : val i0 = e1
          · exact ⟨e0, e2, h1 ▸ he01.symm, h1 ▸ he12, he02⟩
          · exact ⟨e0, e1, h0, h1, he01⟩
      obtain ⟨v1, v2, hv01, hv02, hv12⟩ := h3
      let c : Fin (extra i0 + 2) → Nat := fun x =>
        cnt (insert i0 U) (Function.update val i0 x) a0 a1
      have hpair : ∀ x y : Fin (extra i0 + 2), x ≠ y →
          2 ^ U.card * (c x + c y) = b j + 1 := by
        intro x y hxy
        let a0' := Function.update a0 i0 x
        let a1' := Function.update a1 i0 y
        have hne' : ∀ i, a0' i ≠ a1' i := by
          intro i
          by_cases hi : i = i0
          · subst hi; simp [a0', a1', hxy]
          · simp [a0', a1', hi, hne i]
        have hsplit : c x + c y = cnt U val a0' a1' := by
          let Sx := Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
            F j (graph w) ≤ b j ∧ (∀ i ∈ insert i0 U, w i = Function.update val i0 x i) ∧
            (∀ i ∉ insert i0 U, w i = a0 i ∨ w i = a1 i))
          let Sy := Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
            F j (graph w) ≤ b j ∧ (∀ i ∈ insert i0 U, w i = Function.update val i0 y i) ∧
            (∀ i ∉ insert i0 U, w i = a0 i ∨ w i = a1 i))
          let Sxy := Finset.univ.filter (fun w : (i : Fin n) → Fin (extra i + 2) =>
            F j (graph w) ≤ b j ∧ (∀ i ∈ U, w i = val i) ∧
            (∀ i ∉ U, w i = a0' i ∨ w i = a1' i))
          change Sx.card + Sy.card = Sxy.card
          have hd : Disjoint Sx Sy := by
            rw [Finset.disjoint_left]
            intro w hx hy
            have h1 := (Finset.mem_filter.mp hx).2.2.1 i0 (Finset.mem_insert_self i0 U)
            have h2 := (Finset.mem_filter.mp hy).2.2.1 i0 (Finset.mem_insert_self i0 U)
            simp only [Function.update_self] at h1 h2
            exact hxy (h1.symm.trans h2)
          have hu : Sx ∪ Sy = Sxy := by
            ext w
            simp only [Sx, Sy, Sxy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨hF, h1, h2⟩ | ⟨hF, h1, h2⟩)
              · refine ⟨hF, fun i hi => ?_, fun i hi => ?_⟩
                · have hne_i : i ≠ i0 := fun h => hi0 (h ▸ hi)
                  simpa [hne_i] using h1 i (Finset.mem_insert_of_mem hi)
                · by_cases hi' : i = i0
                  · subst hi'
                    left
                    simpa [a0'] using h1 i (Finset.mem_insert_self i U)
                  · simpa [a0', a1', hi'] using h2 i (by simp [hi, hi'])
              · refine ⟨hF, fun i hi => ?_, fun i hi => ?_⟩
                · have hne_i : i ≠ i0 := fun h => hi0 (h ▸ hi)
                  simpa [hne_i] using h1 i (Finset.mem_insert_of_mem hi)
                · by_cases hi' : i = i0
                  · subst hi'
                    right
                    simpa [a1'] using h1 i (Finset.mem_insert_self i U)
                  · simpa [a0', a1', hi'] using h2 i (by simp [hi, hi'])
            · rintro ⟨hF, h1, h2⟩
              have hi0' := h2 i0 hi0
              simp only [a0', a1', Function.update_self] at hi0'
              rcases hi0' with hx | hy
              · left
                refine ⟨hF, fun i hi => ?_, fun i hi => ?_⟩
                · rcases Finset.mem_insert.mp hi with rfl | hiU
                  · simpa using hx
                  · have hne_i : i ≠ i0 := fun h => hi0 (h ▸ hiU)
                    simpa [hne_i] using h1 i hiU
                · have hne_i : i ≠ i0 := fun h => hi (h ▸ Finset.mem_insert_self i0 U)
                  have hiU : i ∉ U := fun h => hi (Finset.mem_insert_of_mem h)
                  simpa [a0', a1', hne_i] using h2 i hiU
              · right
                refine ⟨hF, fun i hi => ?_, fun i hi => ?_⟩
                · rcases Finset.mem_insert.mp hi with rfl | hiU
                  · simpa using hy
                  · have hne_i : i ≠ i0 := fun h => hi0 (h ▸ hiU)
                    simpa [hne_i] using h1 i hiU
                · have hne_i : i ≠ i0 := fun h => hi (h ▸ Finset.mem_insert_self i0 U)
                  have hiU : i ∉ U := fun h => hi (Finset.mem_insert_of_mem h)
                  simpa [a0', a1', hne_i] using h2 i hiU
          rw [← Finset.card_union_of_disjoint hd, hu]
        rw [hsplit]
        exact ih hU_sub val a0' a1' hne'
      have hp01 := hpair (val i0) v1 hv01
      have hp02 := hpair (val i0) v2 hv02
      have hp12 := hpair v1 v2 hv12
      have hpow : 0 < 2 ^ U.card := by positivity
      have heq01 : c (val i0) + c v1 = c (val i0) + c v2 :=
        Nat.eq_of_mul_eq_mul_left hpow (hp01.trans hp02.symm)
      have heq02 : c (val i0) + c v1 = c v1 + c v2 :=
        Nat.eq_of_mul_eq_mul_left hpow (hp01.trans hp12.symm)
      have hcv : c (val i0) = c v1 := by omega
      have hupd : c (val i0) = cnt (insert i0 U) val a0 a1 := by
        simp [c]
      rw [Finset.card_insert_of_notMem hi0, pow_succ, ← hupd]
      calc 2 ^ U.card * 2 * c (val i0) = 2 ^ U.card * (c (val i0) + c v1) := by
            rw [← hcv]; ring
        _ = b j + 1 := hp01
  let z0 : (i : Fin n) → Fin (extra i + 2) := fun _ => ⟨0, by omega⟩
  let z1 : (i : Fin n) → Fin (extra i + 2) := fun _ => ⟨1, by omega⟩
  have hz : ∀ i, z0 i ≠ z1 i := by intro i h; simp [z0, z1] at h
  exact ⟨cnt Ibig z0 z0 z1, (hcnt Ibig (Finset.Subset.refl _) z0 z0 z1 hz).symm⟩

private lemma prod_supermod {α : Type*} [DecidableEq α]
    (g h : Finset α → Nat)
    (hg_anti : ∀ A B, A ⊆ B → g B ≤ g A)
    (hh_anti : ∀ A B, A ⊆ B → h B ≤ h A)
    (hg_sup : ∀ X Y, g X + g Y ≤ g (X ∩ Y) + g (X ∪ Y))
    (hh_sup : ∀ X Y, h X + h Y ≤ h (X ∩ Y) + h (X ∪ Y)) :
    ∀ X Y, g X * h X + g Y * h Y ≤ g (X ∩ Y) * h (X ∩ Y) + g (X ∪ Y) * h (X ∪ Y) := by
  intro X Y
  have hgx : g (X ∪ Y) ≤ g X := hg_anti _ _ Finset.subset_union_left
  have hgy : g (X ∪ Y) ≤ g Y := hg_anti _ _ Finset.subset_union_right
  have hgi : g (X ∪ Y) ≤ g (X ∩ Y) := hg_anti _ _ (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hhx : h (X ∪ Y) ≤ h X := hh_anti _ _ Finset.subset_union_left
  have hhy : h (X ∪ Y) ≤ h Y := hh_anti _ _ Finset.subset_union_right
  have hhi : h (X ∪ Y) ≤ h (X ∩ Y) := hh_anti _ _ (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hgs := hg_sup X Y
  have hhs := hh_sup X Y
  zify at hgx hgy hgi hhx hhy hhi hgs hhs ⊢
  nlinarith

private lemma finset_prod_supermod {α β : Type*} [DecidableEq α]
    (I : Finset β) (g : β → Finset α → Nat)
    (hanti : ∀ i ∈ I, ∀ A B, A ⊆ B → g i B ≤ g i A)
    (hsup : ∀ i ∈ I, ∀ X Y, g i X + g i Y ≤ g i (X ∩ Y) + g i (X ∪ Y)) :
    (∀ A B, A ⊆ B → (∏ i ∈ I, g i B) ≤ (∏ i ∈ I, g i A)) ∧
    (∀ X Y, (∏ i ∈ I, g i X) + (∏ i ∈ I, g i Y) ≤
      (∏ i ∈ I, g i (X ∩ Y)) + (∏ i ∈ I, g i (X ∪ Y))) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ _ => by simp, fun _ _ => by simp⟩
  | @insert a s ha ih =>
    have hanti' : ∀ i ∈ s, ∀ A B, A ⊆ B → g i B ≤ g i A :=
      fun i hi => hanti i (Finset.mem_insert_of_mem hi)
    have hsup' : ∀ i ∈ s, ∀ X Y, g i X + g i Y ≤ g i (X ∩ Y) + g i (X ∪ Y) :=
      fun i hi => hsup i (Finset.mem_insert_of_mem hi)
    obtain ⟨ih_anti, ih_sup⟩ := ih hanti' hsup'
    refine ⟨fun A B hAB => ?_, fun X Y => ?_⟩
    · rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact Nat.mul_le_mul (hanti a (Finset.mem_insert_self a s) A B hAB) (ih_anti A B hAB)
    · simp only [Finset.prod_insert ha]
      exact prod_supermod (g a) (fun S => ∏ i ∈ s, g i S)
        (hanti a (Finset.mem_insert_self a s)) ih_anti
        (hsup a (Finset.mem_insert_self a s)) ih_sup X Y

private lemma partition_finset {α : Type*} [DecidableEq α] :
    ∀ {k : Nat} (U : Finset α) (q : Fin k → Nat),
      (∑ j : Fin k, q j) = U.card →
      ∃ P : Fin k → Finset α,
        (∀ j, (P j).card = q j) ∧ (∀ j, P j ⊆ U) ∧ (∀ u ∈ U, ∃ j, u ∈ P j) := by
  intro k
  induction k with
  | zero =>
    intro U q hq
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hq
    have hU : U = ∅ := Finset.card_eq_zero.mp hq.symm
    exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun u hu => by rw [hU] at hu; simp at hu⟩
  | succ k ih =>
    intro U q hq
    rw [Fin.sum_univ_succ] at hq
    have hle : q 0 ≤ U.card := by omega
    obtain ⟨P0, hP0_sub, hP0_card⟩ := Finset.exists_subset_card_eq hle
    have hrem : (∑ j : Fin k, q j.succ) = (U \ P0).card := by
      rw [Finset.card_sdiff_of_subset hP0_sub, hP0_card]
      omega
    obtain ⟨P', hP'_card, hP'_sub, hP'_cov⟩ := ih (U \ P0) (fun j => q j.succ) hrem
    refine ⟨Fin.cases P0 P', ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hP0_card
      · intro l; exact hP'_card l
    · intro j
      refine Fin.cases ?_ ?_ j
      · exact hP0_sub
      · intro l; exact (hP'_sub l).trans Finset.sdiff_subset
    · intro u hu
      by_cases h0 : u ∈ P0
      · exact ⟨0, h0⟩
      · obtain ⟨l, hl⟩ := hP'_cov u (Finset.mem_sdiff.mpr ⟨hu, h0⟩)
        exact ⟨l.succ, hl⟩

private lemma small_words_card {n : Nat} (extra : Fin n → Nat) :
    (Finset.univ.filter (fun w : Fin n → Bool => ∀ i, 0 < extra i → w i = false)).card =
      2 ^ (n - (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card) := by
  let Ismall := Finset.univ.filter (fun i : Fin n => extra i = 0)
  let Ibig := Finset.univ.filter (fun i : Fin n => 0 < extra i)
  have hpart : Ismall.card + Ibig.card = n := by
    have hd : Disjoint Ismall Ibig := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hu : Ismall ∪ Ibig = Finset.univ := by
      ext i
      simp only [Ismall, Ibig, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hsub_eq : Ismall.card = n - Ibig.card := by omega
  let e : ({ i : Fin n // i ∈ Ismall } → Bool) → (Fin n → Bool) :=
    fun f i => if h : i ∈ Ismall then f ⟨i, h⟩ else false
  have he_inj : Function.Injective e := by
    intro f1 f2 h
    funext ⟨i, hi⟩
    have := congrFun h i
    simpa [e, hi] using this
  have hEq :
      Finset.univ.filter (fun w : Fin n → Bool => ∀ i, 0 < extra i → w i = false) =
      Finset.univ.image e := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      refine ⟨fun x => w x.1, ?_⟩
      funext i
      by_cases hi : i ∈ Ismall
      · simp [e, hi]
      · simp only [e, hi, ↓reduceDIte]
        have hpos : 0 < extra i := by
          simp only [Ismall, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        exact (hw i hpos).symm
    · rintro ⟨f, rfl⟩ i hpos
      have hi : i ∉ Ismall := by
        simp only [Ismall, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      simp [e, hi]
  rw [hEq, Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, hsub_eq]

private lemma backward_dir {n k : Nat} (extra : Fin n → Nat) (b : Fin k → Nat)
    (hsum : (∑ j : Fin k, (b j + 1)) = 2 ^ n)
    (hdvd : ∀ j, 2 ^ (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card ∣ (b j + 1)) :
    ∃ F : Fin k → Finset ((i : Fin n) × Fin (extra i + 2)) → Nat,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset ((i : Fin n) × Fin (extra i + 2)),
        (∃ j, F j S ≤ b j) ↔ ∃ w : (i : Fin n) → Fin (extra i + 2), ∀ v ∈ S, w v.1 = v.2 := by
  let V := (i : Fin n) × Fin (extra i + 2)
  let Ibig := Finset.univ.filter (fun i : Fin n => 0 < extra i)
  let s := Ibig.card
  have hs_le : s ≤ n := by
    calc s ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  let q : Fin k → Nat := fun j => (b j + 1) / 2 ^ s
  have hqb : ∀ j, q j * 2 ^ s = b j + 1 := fun j => Nat.div_mul_cancel (hdvd j)
  let SmallWords : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun w => ∀ i, 0 < extra i → w i = false)
  have hSW_card : SmallWords.card = 2 ^ (n - s) := small_words_card extra
  have hq_sum : (∑ j : Fin k, q j) = SmallWords.card := by
    have h1 : (∑ j : Fin k, q j) * 2 ^ s = 2 ^ (n - s) * 2 ^ s := by
      rw [Finset.sum_mul]
      calc ∑ j : Fin k, q j * 2 ^ s = ∑ j : Fin k, (b j + 1) := by
            refine Finset.sum_congr rfl (fun j _ => hqb j)
        _ = 2 ^ n := hsum
        _ = 2 ^ ((n - s) + s) := by rw [Nat.sub_add_cancel hs_le]
        _ = 2 ^ (n - s) * 2 ^ s := by rw [pow_add]
    rw [hSW_card]
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ s) h1
  obtain ⟨P, hP_card, hP_sub, hP_cov⟩ := partition_finset SmallWords q hq_sum
  let okSmall : (Fin n → Bool) → Finset V → Bool :=
    fun w S => decide (∀ v ∈ S, extra v.1 = 0 → (if w v.1 then 1 else 0) = v.2.val)
  let survSmall : Fin k → Finset V → Nat :=
    fun j S => ((P j).filter (fun w => okSmall w S = true)).card
  let fac : Fin n → Finset V → Nat :=
    fun i S => 2 - min 2 ((S.filter (fun v => v.1 = i)).card)
  let surv : Fin k → Finset V → Nat :=
    fun j S => survSmall j S * ∏ i ∈ Ibig, fac i S
  have hsurv_le : ∀ j S, surv j S ≤ b j + 1 := by
    intro j S
    have h1 : survSmall j S ≤ q j := by
      calc survSmall j S ≤ (P j).card := Finset.card_filter_le _ _
        _ = q j := hP_card j
    have h2 : (∏ i ∈ Ibig, fac i S) ≤ 2 ^ s := by
      calc (∏ i ∈ Ibig, fac i S) ≤ ∏ _i ∈ Ibig, 2 :=
            Finset.prod_le_prod (fun i _ => by simp only [fac]; omega)
        _ = 2 ^ s := by simp [s]
    calc surv j S ≤ q j * 2 ^ s := Nat.mul_le_mul h1 h2
      _ = b j + 1 := hqb j
  have hss_anti : ∀ j A B, A ⊆ B → survSmall j B ≤ survSmall j A := by
    intro j A B hAB
    refine Finset.card_le_card ?_
    intro w hw
    simp only [Finset.mem_filter, okSmall, decide_eq_true_eq] at hw ⊢
    exact ⟨hw.1, fun v hv h0 => hw.2 v (hAB hv) h0⟩
  have hss_sup : ∀ j X Y, survSmall j X + survSmall j Y ≤
      survSmall j (X ∩ Y) + survSmall j (X ∪ Y) := by
    intro j X Y
    have hcard_eq : ∀ S, survSmall j S = ∑ w ∈ P j, if okSmall w S = true then 1 else 0 := by
      intro S; exact Finset.card_filter _ _
    rw [hcard_eq X, hcard_eq Y, hcard_eq (X ∩ Y), hcard_eq (X ∪ Y),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun w _ => ?_)
    have hI : okSmall w X = true ∨ okSmall w Y = true → okSmall w (X ∩ Y) = true := by
      simp only [okSmall, decide_eq_true_eq, Finset.mem_inter]
      rintro (hX | hY) v ⟨hvX, hvY⟩ h0
      · exact hX v hvX h0
      · exact hY v hvY h0
    have hU : okSmall w X = true → okSmall w Y = true → okSmall w (X ∪ Y) = true := by
      simp only [okSmall, decide_eq_true_eq, Finset.mem_union]
      intro hX hY v hv h0
      rcases hv with hvX | hvY
      · exact hX v hvX h0
      · exact hY v hvY h0
    cases hx : okSmall w X <;> cases hy : okSmall w Y
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hi := hI (Or.inr hy); simp [hi]
    · have hi := hI (Or.inl hx); simp [hi]
    · have hi := hI (Or.inl hx); have hu := hU hx hy; simp [hi, hu]
  have hfac_anti : ∀ i A B, A ⊆ B → fac i B ≤ fac i A := by
    intro i A B hAB
    have hc : (A.filter (fun v : V => v.1 = i)).card ≤ (B.filter (fun v : V => v.1 = i)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hAB)
    simp only [fac]; omega
  have hfac_sup : ∀ i X Y, fac i X + fac i Y ≤ fac i (X ∩ Y) + fac i (X ∪ Y) := by
    intro i X Y
    have hfilt_inter : (X ∩ Y).filter (fun v : V => v.1 = i) =
        X.filter (fun v : V => v.1 = i) ∩ Y.filter (fun v : V => v.1 = i) := by
      ext v; simp [and_assoc, and_left_comm, and_comm]
    have hfilt_union : (X ∪ Y).filter (fun v : V => v.1 = i) =
        X.filter (fun v : V => v.1 = i) ∪ Y.filter (fun v : V => v.1 = i) := by
      ext v; simp [or_and_right]
    have hmod : ((X ∩ Y).filter (fun v : V => v.1 = i)).card +
        ((X ∪ Y).filter (fun v : V => v.1 = i)).card =
        (X.filter (fun v : V => v.1 = i)).card + (Y.filter (fun v : V => v.1 = i)).card := by
      rw [hfilt_inter, hfilt_union, Finset.card_inter_add_card_union]
    have hle1 : ((X ∩ Y).filter (fun v : V => v.1 = i)).card ≤ (X.filter (fun v : V => v.1 = i)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
    have hle2 : ((X ∩ Y).filter (fun v : V => v.1 = i)).card ≤ (Y.filter (fun v : V => v.1 = i)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_right)
    simp only [fac]; omega
  obtain ⟨hprod_anti, hprod_sup⟩ :=
    finset_prod_supermod Ibig fac (fun i _ => hfac_anti i) (fun i _ => hfac_sup i)
  refine ⟨fun j S => (b j + 1) - surv j S, ?_, ?_⟩
  · intro j X Y
    have hs := prod_supermod (survSmall j) (fun S => ∏ i ∈ Ibig, fac i S)
      (hss_anti j) hprod_anti (hss_sup j) hprod_sup X Y
    have h1 := hsurv_le j X
    have h2 := hsurv_le j Y
    have h3 := hsurv_le j (X ∩ Y)
    have h4 := hsurv_le j (X ∪ Y)
    change ((b j + 1) - surv j (X ∩ Y)) + ((b j + 1) - surv j (X ∪ Y)) ≤
      ((b j + 1) - surv j X) + ((b j + 1) - surv j Y)
    change surv j X + surv j Y ≤ surv j (X ∩ Y) + surv j (X ∪ Y) at hs
    omega
  · intro S
    constructor
    · rintro ⟨j, hj⟩
      dsimp only at hj
      have hpos : 0 < surv j S := by
        have hle := hsurv_le j S
        omega
      have hpos_s : 0 < survSmall j S := Nat.pos_of_mul_pos_right hpos
      have hpos_p : 0 < ∏ i ∈ Ibig, fac i S := Nat.pos_of_mul_pos_left hpos
      obtain ⟨ws, hws⟩ := Finset.card_pos.mp hpos_s
      have hws_ok := (Finset.mem_filter.mp hws).2
      simp only [okSmall, decide_eq_true_eq] at hws_ok
      have hbig_le1 : ∀ i ∈ Ibig, (S.filter (fun v : V => v.1 = i)).card ≤ 1 := by
        intro i hi
        have hfi : 0 < fac i S := by
          by_contra h0
          have hfeq : fac i S = 0 := by omega
          have hp0 : (∏ l ∈ Ibig, fac l S) = 0 := Finset.prod_eq_zero hi hfeq
          omega
        simp only [fac] at hfi
        omega
      have hcons : ∀ i : Fin n, ∃ x : Fin (extra i + 2),
          ∀ x' : Fin (extra i + 2), (⟨i, x'⟩ : V) ∈ S → x' = x := by
        intro i
        by_cases h0 : extra i = 0
        · refine ⟨⟨if ws i then 1 else 0, by split_ifs <;> omega⟩, fun x' hx' => ?_⟩
          apply Fin.ext
          exact (hws_ok ⟨i, x'⟩ hx' h0).symm
        · have hi : i ∈ Ibig := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          have hle1 := hbig_le1 i hi
          by_cases hne : (S.filter (fun v : V => v.1 = i)).Nonempty
          · obtain ⟨⟨iv, xv⟩, hv⟩ := hne
            have hiv : iv = i := (Finset.mem_filter.mp hv).2
            subst hiv
            refine ⟨xv, fun x' hx' => ?_⟩
            have hmem1 : (⟨iv, xv⟩ : V) ∈ S.filter (fun v : V => v.1 = iv) := hv
            have hmem2 : (⟨iv, x'⟩ : V) ∈ S.filter (fun v : V => v.1 = iv) :=
              Finset.mem_filter.mpr ⟨hx', rfl⟩
            have heq : (⟨iv, x'⟩ : V) = ⟨iv, xv⟩ := Finset.card_le_one.mp hle1 _ hmem2 _ hmem1
            exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          · refine ⟨⟨0, by omega⟩, fun x' hx' => ?_⟩
            exfalso
            exact hne ⟨⟨i, x'⟩, Finset.mem_filter.mpr ⟨hx', rfl⟩⟩
      choose w hw using hcons
      refine ⟨w, fun v hv => ?_⟩
      cases v with
      | mk iv xv => exact (hw iv xv hv).symm
    · rintro ⟨w, hw⟩
      let ws : Fin n → Bool := fun i => if extra i = 0 then decide ((w i).val = 1) else false
      have hws_mem : ws ∈ SmallWords := by
        simp only [SmallWords, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hpos
        have hne0 : extra i ≠ 0 := by omega
        simp [ws, hne0]
      obtain ⟨j, hjP⟩ := hP_cov ws hws_mem
      refine ⟨j, ?_⟩
      have hws_ok : okSmall ws S = true := by
        simp only [okSmall, decide_eq_true_eq]
        intro v hv h0
        have hwv := hw v hv
        have hlt : v.2.val < 2 := by have := v.2.isLt; omega
        simp only [ws, h0, ↓reduceIte, hwv]
        by_cases hv1 : v.2.val = 1
        · simp [hv1]
        · have hv0 : v.2.val = 0 := by omega
          simp [hv0]
      have hpos_s : 0 < survSmall j S :=
        Finset.card_pos.mpr ⟨ws, Finset.mem_filter.mpr ⟨hjP, hws_ok⟩⟩
      have hpos_p : 0 < ∏ i ∈ Ibig, fac i S := by
        refine Finset.prod_pos (fun i _ => ?_)
        have hle1 : (S.filter (fun v : V => v.1 = i)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro v1 hv1 v2 hv2
          rcases Finset.mem_filter.mp hv1 with ⟨h1S, h1i⟩
          rcases Finset.mem_filter.mp hv2 with ⟨h2S, h2i⟩
          have hx1 := hw v1 h1S
          have hx2 := hw v2 h2S
          rcases v1 with ⟨i1, x1⟩
          rcases v2 with ⟨i2, x2⟩
          dsimp only at h1i h2i hx1 hx2
          subst h1i
          subst h2i
          rw [← hx1, hx2]
        simp only [fac]; omega
      have hpos : 0 < surv j S := Nat.mul_pos hpos_s hpos_p
      dsimp only
      omega

end PEqualNP.Outside.L_lib_2930

theorem PEqualNP.Outside.L_lib_2930 : (∀ n k : Nat, ∀ (extra : Fin n → Nat) (b : Fin k → Nat),
  let V := (i : Fin n) × Fin (extra i + 2)
  let W := (i : Fin n) → Fin (extra i + 2)
  let s := (Finset.univ.filter (fun i : Fin n => 0 < extra i)).card
  (∑ j : Fin k, (b j + 1)) = 2^n →
    ((∃ F : Fin k → Finset V → Nat,
      (∀ j X Y, F j (X ∩ Y) + F j (X ∪ Y) ≤ F j X + F j Y) ∧
      ∀ S : Finset V, (∃ j, F j S ≤ b j) ↔ ∃ w : W, ∀ v ∈ S, w v.1 = v.2) ↔
    ∀ j, 2^s ∣ (b j + 1))) := by
  intro n k extra b
  dsimp only
  intro hsum
  constructor
  · rintro ⟨F, hsub, hrec⟩
    exact PEqualNP.Outside.L_lib_2930.forward_dir extra b hsum F hsub hrec
  · intro hdvd
    exact PEqualNP.Outside.L_lib_2930.backward_dir extra b hsum hdvd
