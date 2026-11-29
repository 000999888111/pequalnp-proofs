import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61192

private def med {α : Type*} [LinearOrder α] (x y z : α) : α :=
  max (min x y) (min (max x y) z)

private lemma med_le_iff {α : Type*} [LinearOrder α] (x y z c : α) :
    med x y z ≤ c ↔ (x ≤ c ∧ y ≤ c) ∨ (x ≤ c ∧ z ≤ c) ∨ (y ≤ c ∧ z ≤ c) := by
  simp only [med, max_le_iff, min_le_iff]
  tauto

private lemma le_med_iff {α : Type*} [LinearOrder α] (x y z c : α) :
    c ≤ med x y z ↔ (c ≤ x ∧ c ≤ y) ∨ (c ≤ x ∧ c ≤ z) ∨ (c ≤ y ∧ c ≤ z) := by
  simp only [med, le_max_iff, le_min_iff]
  tauto

private lemma med_eq_of_le_le {α : Type*} [LinearOrder α] {x y z : α}
    (hx : x ≤ z) (hy : z ≤ y) : med x y z = z := by
  apply le_antisymm
  · exact (med_le_iff x y z z).mpr (Or.inr (Or.inl ⟨hx, le_rfl⟩))
  · exact (le_med_iff x y z z).mpr (Or.inr (Or.inr ⟨hy, le_rfl⟩))

private lemma med_eq_of_eq_left {α : Type*} [LinearOrder α] (x y z : α)
    (h : x = z) : med x y z = z := by
  subst h
  apply le_antisymm
  · exact (med_le_iff x y x x).mpr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
  · exact (le_med_iff x y x x).mpr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))

private lemma med_eq_of_eq_mid {α : Type*} [LinearOrder α] (x y z : α)
    (h : y = z) : med x y z = z := by
  subst h
  apply le_antisymm
  · exact (med_le_iff x y y y).mpr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩))
  · exact (le_med_iff x y y y).mpr (Or.inr (Or.inr ⟨le_rfl, le_rfl⟩))

private lemma wm_eq_of_two (x y z w : Bool)
    (h : (x = w ∧ y = w) ∨ (x = w ∧ z = w) ∨ (y = w ∧ z = w)) :
    ((x && y) || (x && z) || (y && z)) = w := by
  cases x <;> cases y <;> cases z <;> cases w <;> simp_all

private lemma exists_ne_of_three_le {n : Nat} (hn : 3 ≤ n) (u : Fin n) :
    ∃ a : Fin n, a ≠ u := by
  by_cases h0 : u.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this
    omega

private lemma exists_ne_two_of_three_le {n : Nat} (hn : 3 ≤ n) (u0 u1 : Fin n) :
    ∃ u2 : Fin n, u2 ≠ u0 ∧ u2 ≠ u1 := by
  by_cases h0 : 0 ≠ u0.val ∧ 0 ≠ u1.val
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · intro h; have := congrArg Fin.val h; dsimp only at this; omega
  · by_cases h1 : 1 ≠ u0.val ∧ 1 ≠ u1.val
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · intro h; have := congrArg Fin.val h; dsimp only at this; omega

private lemma private_card_le_cap {n dj : Nat} (hn : 3 ≤ n) (f : Fin n → Fin dj)
    [DecidablePred (fun u : Fin n => (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u))]
    [Decidable (dj = 1)] [Decidable (dj = 2)] :
    (Finset.univ.filter (fun u : Fin n =>
      (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u))).card ≤
      (if dj = 1 then 0 else if dj = 2 then 1 else 2) := by
  let P := fun u : Fin n => (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u)
  let T := Finset.univ.filter P
  have hmin_uniq : ∀ u1 u2 : Fin n,
      (∀ a, a ≠ u1 → f u1 < f a) → (∀ a, a ≠ u2 → f u2 < f a) → u1 = u2 := by
    intro u1 u2 h1 h2
    by_contra hne
    have lt1 : f u1 < f u2 := h1 u2 (Ne.symm hne)
    have lt2 : f u2 < f u1 := h2 u1 hne
    exact lt_asymm lt1 lt2
  have hmax_uniq : ∀ u1 u2 : Fin n,
      (∀ a, a ≠ u1 → f a < f u1) → (∀ a, a ≠ u2 → f a < f u2) → u1 = u2 := by
    intro u1 u2 h1 h2
    by_contra hne
    have lt1 : f u2 < f u1 := h1 u2 (Ne.symm hne)
    have lt2 : f u1 < f u2 := h2 u1 hne
    exact lt_asymm lt1 lt2
  split_ifs with hd1 hd2
  · have hT0 : T = ∅ := by
      ext u
      simp only [T, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      obtain ⟨a, ha⟩ := exists_ne_of_three_le hn u
      rintro (hmin | hmax)
      · have hlt := hmin a ha
        have h1 : (f u).val < dj := (f u).isLt
        have h2 : (f a).val < dj := (f a).isLt
        have h3 : (f u).val < (f a).val := hlt
        omega
      · have hlt := hmax a ha
        have h1 : (f u).val < dj := (f u).isLt
        have h2 : (f a).val < dj := (f a).isLt
        have h3 : (f a).val < (f u).val := hlt
        omega
    change T.card ≤ 0
    rw [hT0]
    simp
  · change T.card ≤ 1
    by_contra hgt
    have h1lt : 1 < T.card := by omega
    obtain ⟨u0, hu0, u1, hu1, hne⟩ := Finset.one_lt_card.mp h1lt
    have hP0 : P u0 := (Finset.mem_filter.mp hu0).2
    have hP1 : P u1 := (Finset.mem_filter.mp hu1).2
    obtain ⟨u2, h20, h21⟩ := exists_ne_two_of_three_le hn u0 u1
    have hbound : ∀ x : Fin n, (f x).val < 2 := by
      intro x
      have := (f x).isLt
      omega
    rcases hP0 with h0min | h0max <;> rcases hP1 with h1min | h1max
    · exact hne (hmin_uniq u0 u1 h0min h1min)
    · have lt1 : (f u0).val < (f u2).val := h0min u2 h20
      have lt2 : (f u2).val < (f u1).val := h1max u2 h21
      have := hbound u1
      omega
    · have lt1 : (f u1).val < (f u2).val := h1min u2 h21
      have lt2 : (f u2).val < (f u0).val := h0max u2 h20
      have := hbound u0
      omega
    · exact hne (hmax_uniq u0 u1 h0max h1max)
  · change T.card ≤ 2
    by_contra hgt
    have h2lt : 2 < T.card := by omega
    obtain ⟨u0, hu0, u1, hu1, hne01⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hcard_er : 0 < (T.erase u0 |>.erase u1).card := by
      have h1 : (T.erase u0).card = T.card - 1 := Finset.card_erase_of_mem hu0
      have hu1' : u1 ∈ T.erase u0 := Finset.mem_erase.mpr ⟨hne01.symm, hu1⟩
      have h2 : ((T.erase u0).erase u1).card = (T.erase u0).card - 1 :=
        Finset.card_erase_of_mem hu1'
      omega
    obtain ⟨u2, hu2⟩ := Finset.card_pos.mp hcard_er
    have hne21 : u2 ≠ u1 := (Finset.mem_erase.mp hu2).1
    have hu2' := (Finset.mem_erase.mp hu2).2
    have hne20 : u2 ≠ u0 := (Finset.mem_erase.mp hu2').1
    have hu2T : u2 ∈ T := (Finset.mem_erase.mp hu2').2
    have hP0 : P u0 := (Finset.mem_filter.mp hu0).2
    have hP1 : P u1 := (Finset.mem_filter.mp hu1).2
    have hP2 : P u2 := (Finset.mem_filter.mp hu2T).2
    rcases hP0 with h0min | h0max <;> rcases hP1 with h1min | h1max <;>
      rcases hP2 with h2min | h2max
    · exact hne01 (hmin_uniq u0 u1 h0min h1min)
    · exact hne01 (hmin_uniq u0 u1 h0min h1min)
    · exact hne20 (hmin_uniq u2 u0 h2min h0min)
    · exact hne21 (hmax_uniq u2 u1 h2max h1max)
    · exact hne21 (hmin_uniq u2 u1 h2min h1min)
    · exact hne20 (hmax_uniq u2 u0 h2max h0max)
    · exact hne01 (hmax_uniq u0 u1 h0max h1max)
    · exact hne01 (hmax_uniq u0 u1 h0max h1max)

private lemma exists_coord_code {n dj : Nat} (hdj : 0 < dj) (Tj : Finset (Fin n))
    [Decidable (dj = 1)] [Decidable (dj = 2)]
    (hcard : Tj.card ≤ (if dj = 1 then 0 else if dj = 2 then 1 else 2)) :
    ∃ f : Fin n → Fin dj, ∀ u ∈ Tj,
      (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u) := by
  have hle2 : Tj.card ≤ 2 := by
    split_ifs at hcard <;> omega
  by_cases h0 : Tj.card = 0
  · refine ⟨fun _ => ⟨0, hdj⟩, fun u hu => ?_⟩
    have hne : Tj.Nonempty := ⟨u, hu⟩
    have := hne.card_pos
    omega
  · by_cases h1 : Tj.card = 1
    · have h2le : 2 ≤ dj := by
        split_ifs at hcard <;> omega
      obtain ⟨u0, hu0⟩ := Finset.card_eq_one.mp h1
      refine ⟨fun a => if a = u0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, fun u hu => ?_⟩
      rw [hu0, Finset.mem_singleton] at hu
      subst hu
      left
      intro a ha
      simp only [↓reduceIte, ha]
      change (0 : Nat) < 1
      omega
    · have h2 : Tj.card = 2 := by omega
      have h3le : 3 ≤ dj := by
        split_ifs at hcard <;> omega
      obtain ⟨u0, u1, hne, hpair⟩ := Finset.card_eq_two.mp h2
      refine ⟨fun a => if a = u0 then ⟨0, by omega⟩ else if a = u1 then ⟨2, by omega⟩ else ⟨1, by omega⟩,
        fun u hu => ?_⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · left
        intro a ha
        simp only [↓reduceIte, ha]
        by_cases ha1 : a = u1
        · simp only [ha1, ↓reduceIte]
          change (0 : Nat) < 2
          omega
        · simp only [ha1, ↓reduceIte]
          change (0 : Nat) < 1
          omega
      · right
        intro a ha
        simp only [hne.symm, ↓reduceIte, ha]
        by_cases ha0 : a = u0
        · simp only [ha0, ↓reduceIte]
          change (0 : Nat) < 2
          omega
        · simp only [ha0, ↓reduceIte]
          change (1 : Nat) < 2
          omega

end PEqualNP.Outside.L_meta_61192

theorem PEqualNP.Outside.L_meta_61192 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ n c k : Nat, 3 ≤ n → let N := Fin n
  let C := Fin c
  let I := Fin k
  ∀ (d : C → Nat) (view : I → Finset C) (r : I → Nat), (∀ j, 0 < d j) →
    let S := (j : C) → Fin (d j)
    let sm := fun (a b e : S) (j : C) => max (min (a j) (b j)) (min (max (a j) (b j)) (e j))
    let wm := fun (a b e : Bool) => (a && b) || (a && e) || (b && e)
    let serves := fun (code : N → S) => ∀ g : N → I → Bool,
      ∃ R : I → S → Bool → Prop,
        (∀ i a b e x y z, R i a x → R i b y → R i e z → R i (sm a b e) (wm x y z)) ∧
        ∀ i u (E : Finset C), E.card ≤ r i → ∀ v : Bool,
          (∃ t, R i t v ∧ ∀ j ∈ view i, j ∉ E → t j = code u j) ↔ v = g u i
    let privateAt := fun (code : N → S) (u : N) (j : C) =>
      (∀ a, a ≠ u → code u j < code a j) ∨ (∀ a, a ≠ u → code a j < code u j)
    let cap := fun j : C => if d j = 1 then 0 else if d j = 2 then 1 else 2
    (∀ code, serves code ↔ ∀ i u, r i < ((view i).filter (privateAt code u)).card) ∧
    ((∃ code, serves code) ↔ ∃ T : C → Finset N,
      (∀ j, (T j).card ≤ cap j) ∧ ∀ i u, r i < ((view i).filter (fun j => u ∈ T j)).card)) := by
  let _ : ∀ q : Prop, Decidable q := Classical.propDecidable
  intro n c k hn N C I d view r hd S sm wm serves privateAt cap
  have hpart1 : ∀ code, serves code ↔ ∀ i u, r i < ((view i).filter (privateAt code u)).card := by
    intro code
    constructor
    · intro hserv i u
      by_contra hle
      have hcard : ((view i).filter (privateAt code u)).card ≤ r i := Nat.le_of_not_lt hle
      let g : N → I → Bool := fun a _ => decide (a = u)
      obtain ⟨R, hpres, hrec⟩ := hserv g
      have hex_t : ∀ a : N, ∃ t : S, R i t (g a i) ∧ ∀ j ∈ view i, t j = code a j := by
        intro a
        have h := (hrec i a ∅ (Nat.zero_le _) (g a i)).mpr rfl
        obtain ⟨t, htR, htag⟩ := h
        exact ⟨t, htR, fun j hj => htag j hj (Finset.notMem_empty j)⟩
      choose t_of htR htag using hex_t
      let E : Finset C := (view i).filter (privateAt code u)
      let M : Finset C := view i \ E
      have htu_R : R i (t_of u) true := by
        have h := htR u
        simp only [g, decide_true] at h
        exact h
      have hta_R : ∀ a : N, a ≠ u → R i (t_of a) false := by
        intro a ha
        have h := htR a
        simp only [g, decide_eq_false ha] at h
        exact h
      have hglue : ∀ A : Finset C, A ⊆ M →
          ∃ t : S, R i t false ∧ ∀ j ∈ A, t j = code u j := by
        intro A
        induction A using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨a, ha⟩ := PEqualNP.Outside.L_meta_61192.exists_ne_of_three_le hn u
          exact ⟨t_of a, hta_R a ha, fun j hj => absurd hj (Finset.notMem_empty j)⟩
        | @insert j A hjA ih =>
          intro hsub
          have hjM : j ∈ M := hsub (Finset.mem_insert_self j A)
          have hAM : A ⊆ M := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          obtain ⟨t, ht_R, ht_ag⟩ := ih hAM
          have hj_view : j ∈ view i := (Finset.mem_sdiff.mp hjM).1
          have hj_notE : j ∉ E := (Finset.mem_sdiff.mp hjM).2
          have hj_notpriv : ¬ privateAt code u j := by
            intro hp
            exact hj_notE (Finset.mem_filter.mpr ⟨hj_view, hp⟩)
          have hnot_min : ¬ (∀ a, a ≠ u → code u j < code a j) :=
            fun h => hj_notpriv (Or.inl h)
          have hnot_max : ¬ (∀ a, a ≠ u → code a j < code u j) :=
            fun h => hj_notpriv (Or.inr h)
          push Not at hnot_min hnot_max
          obtain ⟨a, ha_ne, ha_le⟩ := hnot_min
          obtain ⟨b, hb_ne, hb_le⟩ := hnot_max
          let sj : S := sm (t_of a) (t_of b) (t_of u)
          have hsj_R : R i sj false := by
            have h := hpres i (t_of a) (t_of b) (t_of u) false false true
              (hta_R a ha_ne) (hta_R b hb_ne) htu_R
            simpa [wm, sj] using h
          have hsj_j : sj j = code u j := by
            change PEqualNP.Outside.L_meta_61192.med (t_of a j) (t_of b j) (t_of u j) = code u j
            rw [htag a j hj_view, htag b j hj_view, htag u j hj_view]
            exact PEqualNP.Outside.L_meta_61192.med_eq_of_le_le ha_le hb_le
          let t' : S := sm t sj (t_of u)
          have ht'_R : R i t' false := by
            have h := hpres i t sj (t_of u) false false true ht_R hsj_R htu_R
            simpa [wm, t'] using h
          refine ⟨t', ht'_R, fun m hm => ?_⟩
          have hm_view : m ∈ view i := (Finset.mem_sdiff.mp (hsub hm)).1
          have htu_m : t_of u m = code u m := htag u m hm_view
          rw [Finset.mem_insert] at hm
          rcases hm with rfl | hmA
          · change PEqualNP.Outside.L_meta_61192.med (t m) (sj m) (t_of u m) = code u m
            rw [htu_m]
            exact PEqualNP.Outside.L_meta_61192.med_eq_of_eq_mid _ _ _ hsj_j
          · change PEqualNP.Outside.L_meta_61192.med (t m) (sj m) (t_of u m) = code u m
            rw [htu_m]
            exact PEqualNP.Outside.L_meta_61192.med_eq_of_eq_left _ _ _ (ht_ag m hmA)
      obtain ⟨t, ht_R, ht_M⟩ := hglue M (Finset.Subset.refl M)
      have hfalse_eq : false = g u i :=
        (hrec i u E hcard false).mp
          ⟨t, ht_R, fun j hjv hjnotE => ht_M j (Finset.mem_sdiff.mpr ⟨hjv, hjnotE⟩)⟩
      simp only [g, decide_true] at hfalse_eq
      exact Bool.false_ne_true hfalse_eq
    · intro hpriv g
      let R : I → S → Bool → Prop := fun i t v =>
        ∀ u : N, ∀ j ∈ view i,
          ((∀ a, a ≠ u → code u j < code a j) → t j ≤ code u j → v = g u i) ∧
          ((∀ a, a ≠ u → code a j < code u j) → code u j ≤ t j → v = g u i)
      refine ⟨R, ?_, ?_⟩
      · intro i a b e x y z hax hby hez u j hj
        constructor
        · intro hmin hle
          have htri := (PEqualNP.Outside.L_meta_61192.med_le_iff (a j) (b j) (e j) (code u j)).mp hle
          apply PEqualNP.Outside.L_meta_61192.wm_eq_of_two
          rcases htri with ⟨ha, hb⟩ | ⟨ha, he⟩ | ⟨hb, he⟩
          · exact Or.inl ⟨(hax u j hj).1 hmin ha, (hby u j hj).1 hmin hb⟩
          · exact Or.inr (Or.inl ⟨(hax u j hj).1 hmin ha, (hez u j hj).1 hmin he⟩)
          · exact Or.inr (Or.inr ⟨(hby u j hj).1 hmin hb, (hez u j hj).1 hmin he⟩)
        · intro hmax hge
          have htri := (PEqualNP.Outside.L_meta_61192.le_med_iff (a j) (b j) (e j) (code u j)).mp hge
          apply PEqualNP.Outside.L_meta_61192.wm_eq_of_two
          rcases htri with ⟨ha, hb⟩ | ⟨ha, he⟩ | ⟨hb, he⟩
          · exact Or.inl ⟨(hax u j hj).2 hmax ha, (hby u j hj).2 hmax hb⟩
          · exact Or.inr (Or.inl ⟨(hax u j hj).2 hmax ha, (hez u j hj).2 hmax he⟩)
          · exact Or.inr (Or.inr ⟨(hby u j hj).2 hmax hb, (hez u j hj).2 hmax he⟩)
      · intro i u E hE v
        constructor
        · rintro ⟨t, htR, htag⟩
          have hlt : E.card < ((view i).filter (privateAt code u)).card :=
            lt_of_le_of_lt hE (hpriv i u)
          have hnot_sub : ¬ ((view i).filter (privateAt code u) ⊆ E) := by
            intro hsub
            exact not_lt_of_ge (Finset.card_le_card hsub) hlt
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨j, hjf, hjnotE⟩ := hnot_sub
          rcases Finset.mem_filter.mp hjf with ⟨hjv, hjpriv⟩
          have htjeq : t j = code u j := htag j hjv hjnotE
          rcases hjpriv with hmin | hmax
          · exact (htR u j hjv).1 hmin (le_of_eq htjeq)
          · exact (htR u j hjv).2 hmax (le_of_eq htjeq.symm)
        · intro hv
          subst hv
          refine ⟨code u, ?_, fun j _ _ => rfl⟩
          intro u' j _
          constructor
          · intro hmin hle
            by_cases heq : u = u'
            · subst heq; rfl
            · exact absurd (hmin u heq) (not_lt_of_ge hle)
          · intro hmax hge
            by_cases heq : u = u'
            · subst heq; rfl
            · exact absurd (hmax u heq) (not_lt_of_ge hge)
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨code, hserv⟩
    have hpriv := (hpart1 code).mp hserv
    let T : C → Finset N := fun j => Finset.univ.filter (fun u => privateAt code u j)
    refine ⟨T, ?_, ?_⟩
    · intro j
      exact PEqualNP.Outside.L_meta_61192.private_card_le_cap hn (fun u => code u j)
    · intro i u
      have hfilt : (view i).filter (fun j => u ∈ T j) = (view i).filter (privateAt code u) := by
        ext j
        simp only [Finset.mem_filter, T, Finset.mem_univ, true_and]
      rw [hfilt]
      exact hpriv i u
  · rintro ⟨T, hTcap, hTr⟩
    have hex : ∀ j : C, ∃ f : N → Fin (d j), ∀ u ∈ T j,
        (∀ a, a ≠ u → f u < f a) ∨ (∀ a, a ≠ u → f a < f u) :=
      fun j => PEqualNP.Outside.L_meta_61192.exists_coord_code (hd j) (T j) (hTcap j)
    choose f_of hf_of using hex
    let code : N → S := fun u j => f_of j u
    refine ⟨code, (hpart1 code).mpr ?_⟩
    intro i u
    have hsub : (view i).filter (fun j => u ∈ T j) ⊆ (view i).filter (privateAt code u) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjv, hju⟩
      exact Finset.mem_filter.mpr ⟨hjv, hf_of j u hju⟩
    exact lt_of_lt_of_le (hTr i u) (Finset.card_le_card hsub)
