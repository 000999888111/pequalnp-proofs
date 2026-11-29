import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2354

theorem exists_max {n : ℕ} (le : Fin n → Fin n → Prop) (hr : ∀ x, le x x)
    (ht : ∀ x y z, le x y → le y z → le x z)
    (ha : ∀ x y, le x y → le y x → x = y) (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, le x y → y = x := by
  classical
  obtain ⟨x, hx, hmax⟩ :=
    Finset.exists_max_image S (fun x => (S.filter (fun y => le y x)).card) hS
  refine ⟨x, hx, fun y hy hxy => ?_⟩
  by_contra hne
  have hsub : S.filter (fun y' => le y' x) ⊆ S.filter (fun y' => le y' y) := by
    intro a hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨hA.1, ht _ _ _ hA.2 hxy⟩
  have hss : S.filter (fun y' => le y' x) ⊂ S.filter (fun y' => le y' y) := by
    refine (Finset.ssubset_iff_of_subset hsub).2 ⟨y, ?_, ?_⟩
    · exact Finset.mem_filter.2 ⟨hy, hr y⟩
    · intro h
      exact hne ((ha x y hxy (Finset.mem_filter.1 h).2).symm)
  have h1 := Finset.card_lt_card hss
  have h2 := hmax y hy
  omega

theorem sep {n b : ℕ} (w : Fin n → ℕ) (T z : ℕ) (q : Fin b → Fin n) (ans : Fin b → Option Bool)
    (I J DI DJ Cx : Finset (Fin n)) (x : Fin n) (hx : ¬(x ∈ I ↔ x ∈ J)) (hxC : x ∈ Cx)
    (h1 : Cx ⊆ DI) (h2 : ∀ y ∈ Cx, y ≠ x → y ∈ DJ)
    (Sx N EI EJ : Finset (Fin b)) (hS : ∀ i, i ∈ Sx ↔ q i = x) (hN : ∀ i, i ∈ N ↔ ans i = none)
    (hEI : ∀ i, i ∈ EI ↔ ∃ v, ans i = some v ∧ ¬(v = true ↔ q i ∈ I))
    (hEJ : ∀ i, i ∈ EJ ↔ ∃ v, ans i = some v ∧ ¬(v = true ↔ q i ∈ J))
    (cN : N.card ≤ z) (cI : ∑ y ∈ DI, w y + EI.card ≤ T) (cJ : ∑ y ∈ DJ, w y + EJ.card ≤ T)
    (hcop : ∑ y ∈ Cx, w y ≤ T → 2 * (T - ∑ y ∈ Cx, w y) + w x + z + 1 ≤ Sx.card) : False := by
  have hm1 : ∑ y ∈ Cx, w y ≤ ∑ y ∈ DI, w y := Finset.sum_le_sum_of_subset h1
  have hm2 : ∑ y ∈ Cx, w y ≤ w x + ∑ y ∈ DJ, w y := by
    rw [← Finset.add_sum_erase Cx w hxC]
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (fun y hy =>
      h2 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy))) _
  have hc : Sx.card ≤ N.card + EI.card + EJ.card := by
    have hsub : Sx ⊆ N ∪ EI ∪ EJ := by
      intro i hi
      have hqi := (hS i).1 hi
      rw [Finset.mem_union, Finset.mem_union, hN, hEI, hEJ, hqi]
      cases h : ans i with
      | none => left; left; rfl
      | some v =>
        by_cases hv : (v = true ↔ x ∈ I)
        · right; exact ⟨v, rfl, fun h' => hx (hv.symm.trans h')⟩
        · left; right; exact ⟨v, rfl, hv⟩
    calc Sx.card ≤ (N ∪ EI ∪ EJ).card := Finset.card_le_card hsub
      _ ≤ (N ∪ EI).card + EJ.card := Finset.card_union_le _ _
      _ ≤ N.card + EI.card + EJ.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  have h3 := hcop (by omega)
  omega

theorem build {n b : ℕ} (T z : ℕ) (q : Fin b → Fin n) (I J : Finset (Fin n)) (x : Fin n)
    (hagree : ∀ y, y ≠ x → (y ∈ I ↔ y ∈ J)) (sI sJ : ℕ) (Sx : Finset (Fin b))
    (hS : ∀ i, i ∈ Sx ↔ q i = x) (hlt : Sx.card ≤ z + (T - sI) + (T - sJ))
    (hsI : sI ≤ T) (hsJ : sJ ≤ T) :
    ∃ ans : Fin b → Option Bool, ∀ (N EI EJ : Finset (Fin b)), (∀ i, i ∈ N ↔ ans i = none) →
      (∀ i, i ∈ EI ↔ ∃ v, ans i = some v ∧ ¬(v = true ↔ q i ∈ I)) →
      (∀ i, i ∈ EJ ↔ ∃ v, ans i = some v ∧ ¬(v = true ↔ q i ∈ J)) →
      N.card ≤ z ∧ sI + EI.card ≤ T ∧ sJ + EJ.card ≤ T := by
  obtain ⟨N0, hN0, hN0c⟩ := Finset.exists_subset_card_eq
    (show min Sx.card z ≤ Sx.card from Nat.min_le_left _ _)
  have hc1 : (Sx \ N0).card = Sx.card - N0.card := Finset.card_sdiff_of_subset hN0
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq
    (show min (Sx \ N0).card (T - sJ) ≤ (Sx \ N0).card from Nat.min_le_left _ _)
  have hc2 : ((Sx \ N0) \ A).card = (Sx \ N0).card - A.card := Finset.card_sdiff_of_subset hA
  obtain ⟨ans, hans⟩ : ∃ ans : Fin b → Option Bool, ∀ i, ans i =
      if i ∈ N0 then none else if i ∈ A then some (decide (q i ∈ I))
        else some (decide (q i ∈ J)) := ⟨_, fun _ => rfl⟩
  refine ⟨ans, ?_⟩
  intro N EI EJ hN hEI hEJ
  have hNsub : N ⊆ N0 := by
    intro i hi
    have h := (hN i).1 hi
    by_contra hin
    rw [hans i, if_neg hin] at h
    split_ifs at h
  have hEJsub : EJ ⊆ A := by
    intro i hi
    obtain ⟨v, hv, hne⟩ := (hEJ i).1 hi
    by_contra hiA
    rw [hans i] at hv
    by_cases hiN : i ∈ N0
    · rw [if_pos hiN] at hv
      cases hv
    · rw [if_neg hiN, if_neg hiA] at hv
      have hv' : decide (q i ∈ J) = v := Option.some.inj hv
      exact hne (by rw [← hv']; exact decide_eq_true_iff)
  have hEIsub : EI ⊆ (Sx \ N0) \ A := by
    intro i hi
    obtain ⟨v, hv, hne⟩ := (hEI i).1 hi
    rw [hans i] at hv
    have hiN : i ∉ N0 := by
      intro hiN
      rw [if_pos hiN] at hv
      cases hv
    rw [if_neg hiN] at hv
    have hiA : i ∉ A := by
      intro hiA
      rw [if_pos hiA] at hv
      have hv' : decide (q i ∈ I) = v := Option.some.inj hv
      exact hne (by rw [← hv']; exact decide_eq_true_iff)
    rw [if_neg hiA] at hv
    have hv' : decide (q i ∈ J) = v := Option.some.inj hv
    have hiS : i ∈ Sx := by
      by_contra hiS
      have hq : q i ≠ x := fun h => hiS ((hS i).2 h)
      exact hne (by rw [← hv', hagree _ hq]; exact decide_eq_true_iff)
    exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hiS, hiN⟩, hiA⟩
  have e1 := Finset.card_le_card hNsub
  have e2 := Finset.card_le_card hEJsub
  have e3 := Finset.card_le_card hEIsub
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem err_iff {P : Prop} [d : Decidable P] (a : Option Bool) :
    (a ≠ none ∧ a ≠ some (decide P)) ↔ ∃ v, a = some v ∧ ¬(v = true ↔ P) := by
  cases a with
  | none => simp
  | some v =>
    by_cases hP : P <;> cases v <;> simp [hP]

theorem copies_iff {P : Prop} [d : Decidable P] (a c : ℕ) :
    (if P then a else 0) ≤ c ↔ (P → a ≤ c) := by
  by_cases hP : P
  · rw [if_pos hP]; exact ⟨fun h _ => h, fun h => h hP⟩
  · rw [if_neg hP]; exact ⟨fun _ h => absurd h hP, fun _ => Nat.zero_le _⟩

theorem main {n b : ℕ} (le : Fin n → Fin n → Prop)
    (hr : ∀ x, le x x) (ht : ∀ x y z, le x y → le y z → le x z)
    (ha : ∀ x y, le x y → le y x → x = y)
    (L K H : Finset (Fin n))
    (hL : ∀ x y, le x y → y ∈ L → x ∈ L) (hK : ∀ x y, le x y → y ∈ K → x ∈ K)
    (hH : ∀ x y, le x y → y ∈ H → x ∈ H) (hLK : L ⊆ K) (hKH : K ⊆ H)
    (w : Fin n → ℕ) (T z : ℕ) (q : Fin b → Fin n)
    (D : Finset (Fin n) → Finset (Fin n)) (hD : ∀ I y, y ∈ D I ↔ ¬(y ∈ I ↔ y ∈ K))
    (C : Fin n → Finset (Fin n))
    (hC : ∀ x y, y ∈ C x ↔ ((x ∈ K ∧ y ∈ K ∧ le x y) ∨ (x ∉ K ∧ y ∉ K ∧ le y x)))
    (S : Fin n → Finset (Fin b)) (hS : ∀ x i, i ∈ S x ↔ q i = x)
    (N : (Fin b → Option Bool) → Finset (Fin b)) (hN : ∀ ans i, i ∈ N ans ↔ ans i = none)
    (E : Finset (Fin n) → (Fin b → Option Bool) → Finset (Fin b))
    (hE : ∀ I ans i, i ∈ E I ans ↔ ∃ v, ans i = some v ∧ ¬(v = true ↔ q i ∈ I)) :
    (∀ (I J : Finset (Fin n)) (ans : Fin b → Option Bool),
      ((∀ x y, le x y → y ∈ I → x ∈ I) ∧ L ⊆ I ∧ I ⊆ H ∧ ∑ y ∈ D I, w y ≤ T) →
      ((∀ x y, le x y → y ∈ J → x ∈ J) ∧ L ⊆ J ∧ J ⊆ H ∧ ∑ y ∈ D J, w y ≤ T) →
      ((N ans).card ≤ z ∧ ∑ y ∈ D I, w y + (E I ans).card ≤ T) →
      ((N ans).card ≤ z ∧ ∑ y ∈ D J, w y + (E J ans).card ≤ T) → I = J) ↔
    ∀ x, x ∈ H → x ∉ L → ∑ y ∈ C x, w y ≤ T →
      2 * (T - ∑ y ∈ C x, w y) + w x + z + 1 ≤ (S x).card := by
  constructor
  · intro uniq x hxH hxL hm
    by_contra hlt
    have hlt' : (S x).card < 2 * (T - ∑ y ∈ C x, w y) + w x + z + 1 := Nat.lt_of_not_le hlt
    classical
    obtain ⟨I, hI⟩ : ∃ I : Finset (Fin n), ∀ y, y ∈ I ↔ ¬(y ∈ K ↔ y ∈ C x) :=
      ⟨Finset.univ.filter (fun y => ¬(y ∈ K ↔ y ∈ C x)), fun y => by simp⟩
    obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin n), ∀ y, y ∈ J ↔ ¬(y ∈ K ↔ (y ∈ C x ∧ y ≠ x)) :=
      ⟨Finset.univ.filter (fun y => ¬(y ∈ K ↔ (y ∈ C x ∧ y ≠ x))), fun y => by simp⟩
    have hxC : x ∈ C x := by
      by_cases hxK : x ∈ K
      · exact (hC x x).2 (Or.inl ⟨hxK, hxK, hr x⟩)
      · exact (hC x x).2 (Or.inr ⟨hxK, hxK, hr x⟩)
    have hDI : D I = C x := by
      ext y; rw [hD, hI]; tauto
    have hDJ : D J = (C x).erase x := by
      ext y; rw [hD, hJ, Finset.mem_erase]; tauto
    have hsum : w x + ∑ y ∈ (C x).erase x, w y = ∑ y ∈ C x, w y :=
      Finset.add_sum_erase _ _ hxC
    have hagree : ∀ y, y ≠ x → (y ∈ I ↔ y ∈ J) := by
      intro y hy; rw [hI, hJ]; tauto
    have hxIJ : ¬(x ∈ I ↔ x ∈ J) := by
      rw [hI, hJ]; tauto
    have hokIJ : ((∀ a c, le a c → c ∈ I → a ∈ I) ∧ L ⊆ I ∧ I ⊆ H) ∧
        ((∀ a c, le a c → c ∈ J → a ∈ J) ∧ L ⊆ J ∧ J ⊆ H) := by
      by_cases hxK : x ∈ K
      · have hI' : ∀ y, y ∈ I ↔ (y ∈ K ∧ ¬ le x y) := by
          intro y; rw [hI, hC]; tauto
        have hJ' : ∀ y, y ∈ J ↔ (y ∈ K ∧ (le x y → y = x)) := by
          intro y; rw [hJ, hC]; tauto
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · intro a c hac hc
          rw [hI'] at hc ⊢
          exact ⟨hK a c hac hc.1, fun h => hc.2 (ht _ _ _ h hac)⟩
        · intro y hy
          rw [hI']
          exact ⟨hLK hy, fun h => hxL (hL x y h hy)⟩
        · intro y hy
          rw [hI'] at hy
          exact hKH hy.1
        · intro a c hac hc
          rw [hJ'] at hc ⊢
          refine ⟨hK a c hac hc.1, fun h => ?_⟩
          have hcx := hc.2 (ht _ _ _ h hac)
          rw [hcx] at hac
          exact ha a x hac h
        · intro y hy
          rw [hJ']
          exact ⟨hLK hy, fun h => absurd (hL x y h hy) hxL⟩
        · intro y hy
          rw [hJ'] at hy
          exact hKH hy.1
      · have hI' : ∀ y, y ∈ I ↔ (y ∈ K ∨ le y x) := by
          intro y; rw [hI, hC]; tauto
        have hJ' : ∀ y, y ∈ J ↔ (y ∈ K ∨ (le y x ∧ y ≠ x)) := by
          intro y; rw [hJ, hC]; tauto
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
        · intro a c hac hc
          rw [hI'] at hc ⊢
          rcases hc with hc | hc
          · exact Or.inl (hK a c hac hc)
          · exact Or.inr (ht _ _ _ hac hc)
        · intro y hy
          rw [hI']
          exact Or.inl (hLK hy)
        · intro y hy
          rw [hI'] at hy
          rcases hy with hy | hy
          · exact hKH hy
          · exact hH y x hy hxH
        · intro a c hac hc
          rw [hJ'] at hc ⊢
          rcases hc with hc | ⟨hc, hne⟩
          · exact Or.inl (hK a c hac hc)
          · refine Or.inr ⟨ht _ _ _ hac hc, fun hax => hne ?_⟩
            rw [hax] at hac
            exact ha c x hc hac
        · intro y hy
          rw [hJ']
          exact Or.inl (hLK hy)
        · intro y hy
          rw [hJ'] at hy
          rcases hy with hy | hy
          · exact hKH hy
          · exact hH y x hy.1 hxH
    obtain ⟨ans, hans⟩ := build T z q I J x hagree (∑ y ∈ D I, w y) (∑ y ∈ D J, w y) (S x)
      (hS x) (by rw [hDI, hDJ]; omega) (by rw [hDI]; exact hm) (by rw [hDJ]; omega)
    obtain ⟨cN, cI, cJ⟩ := hans (N ans) (E I ans) (E J ans) (hN ans) (hE I ans) (hE J ans)
    have hEq := uniq I J ans ⟨hokIJ.1.1, hokIJ.1.2.1, hokIJ.1.2.2, by rw [hDI]; exact hm⟩
      ⟨hokIJ.2.1, hokIJ.2.2.1, hokIJ.2.2.2, by rw [hDJ]; omega⟩ ⟨cN, cI⟩ ⟨cN, cJ⟩
    exact hxIJ (by rw [hEq])
  · intro hcop I J ans ⟨hI, hLI, hIH, _⟩ ⟨hJ, hLJ, hJH, _⟩ ⟨cN, cI⟩ ⟨_, cJ⟩
    by_contra hne
    have sepA : ∀ (I J : Finset (Fin n)), (∀ a c, le a c → c ∈ I → a ∈ I) → L ⊆ I → J ⊆ H →
        ∑ y ∈ D I, w y + (E I ans).card ≤ T → ∑ y ∈ D J, w y + (E J ans).card ≤ T →
        ∀ x, x ∈ K → x ∉ I → x ∈ J →
        (∀ y, y ∈ K → ¬(y ∈ I ↔ y ∈ J) → le x y → y = x) → False := by
      intro I J hI hLI hJH cI cJ x hxK hxI hxJ hmax
      refine sep w T z q ans I J (D I) (D J) (C x) x (fun h => hxI (h.2 hxJ))
        ((hC x x).2 (Or.inl ⟨hxK, hxK, hr x⟩)) ?_ ?_
        (S x) (N ans) (E I ans) (E J ans) (hS x) (hN ans) (hE I ans) (hE J ans) cN cI cJ
        (hcop x (hJH hxJ) (fun h => hxI (hLI h)))
      · intro y hy
        rcases (hC x y).1 hy with ⟨_, hyK, hxy⟩ | ⟨hxnK, _, _⟩
        · exact (hD I y).2 (fun h => hxI (hI x y hxy (h.2 hyK)))
        · exact absurd hxK hxnK
      · intro y hy hney
        rcases (hC x y).1 hy with ⟨_, hyK, hxy⟩ | ⟨hxnK, _, _⟩
        · have hyI : y ∉ I := fun h => hxI (hI x y hxy h)
          refine (hD J y).2 (fun h => ?_)
          have hyJ := h.2 hyK
          exact hney (hmax y hyK (fun h' => hyI (h'.2 hyJ)) hxy)
        · exact absurd hxK hxnK
    have sepB : ∀ (I J : Finset (Fin n)), (∀ a c, le a c → c ∈ I → a ∈ I) → I ⊆ H →
        ∑ y ∈ D I, w y + (E I ans).card ≤ T → ∑ y ∈ D J, w y + (E J ans).card ≤ T →
        ∀ x, x ∉ K → x ∈ I → x ∉ J →
        (∀ y, y ∉ K → ¬(y ∈ I ↔ y ∈ J) → le y x → y = x) → False := by
      intro I J hI hIH cI cJ x hxK hxI hxJ hmin
      refine sep w T z q ans I J (D I) (D J) (C x) x (fun h => hxJ (h.1 hxI))
        ((hC x x).2 (Or.inr ⟨hxK, hxK, hr x⟩)) ?_ ?_
        (S x) (N ans) (E I ans) (E J ans) (hS x) (hN ans) (hE I ans) (hE J ans) cN cI cJ
        (hcop x (hIH hxI) (fun h => hxK (hLK h)))
      · intro y hy
        rcases (hC x y).1 hy with ⟨hxK', _, _⟩ | ⟨_, hyK, hyx⟩
        · exact absurd hxK' hxK
        · exact (hD I y).2 (fun h => hyK (h.1 (hI y x hyx hxI)))
      · intro y hy hney
        rcases (hC x y).1 hy with ⟨hxK', _, _⟩ | ⟨_, hyK, hyx⟩
        · exact absurd hxK' hxK
        · have hyI : y ∈ I := hI y x hyx hxI
          refine (hD J y).2 (fun h => ?_)
          have hyJ : y ∈ J := by
            by_contra hyJ
            exact hney (hmin y hyK (fun h' => hyJ (h'.1 hyI)) hyx)
          exact hyK (h.1 hyJ)
    classical
    by_cases hA : ∃ x, x ∈ K ∧ ¬(x ∈ I ↔ x ∈ J)
    · obtain ⟨x0, hx0K, hx0⟩ := hA
      obtain ⟨x, hxS, hmax⟩ := exists_max le hr ht ha
        (K.filter (fun x => ¬(x ∈ I ↔ x ∈ J))) ⟨x0, Finset.mem_filter.2 ⟨hx0K, hx0⟩⟩
      rw [Finset.mem_filter] at hxS
      have hmax' : ∀ y, y ∈ K → ¬(y ∈ I ↔ y ∈ J) → le x y → y = x :=
        fun y hyK hy hxy => hmax y (Finset.mem_filter.2 ⟨hyK, hy⟩) hxy
      by_cases hxI : x ∈ I
      · have hxJ : x ∉ J := fun h => hxS.2 ⟨fun _ => h, fun _ => hxI⟩
        exact sepA J I hJ hLJ hIH cJ cI x hxS.1 hxJ hxI
          (fun y hyK hy => hmax' y hyK (fun h => hy h.symm))
      · have hxJ : x ∈ J := by
          by_contra h
          exact hxS.2 ⟨fun h' => absurd h' hxI, fun h' => absurd h' h⟩
        exact sepA I J hI hLI hJH cI cJ x hxS.1 hxI hxJ hmax'
    · have hex : ∃ x0, ¬(x0 ∈ I ↔ x0 ∈ J) := by
        by_contra h
        exact hne (Finset.ext (fun y => by
          by_contra hy
          exact h ⟨y, hy⟩))
      obtain ⟨x0, hx0⟩ := hex
      have hx0K : x0 ∉ K := fun h => hA ⟨x0, h, hx0⟩
      obtain ⟨x, hxS, hmin⟩ := exists_max (fun a c => le c a) hr
        (fun a c d h1 h2 => ht d c a h2 h1) (fun a c h1 h2 => ha a c h2 h1)
        (Finset.univ.filter (fun x => x ∉ K ∧ ¬(x ∈ I ↔ x ∈ J)))
        ⟨x0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0K, hx0⟩⟩
      rw [Finset.mem_filter] at hxS
      have hmin' : ∀ y, y ∉ K → ¬(y ∈ I ↔ y ∈ J) → le y x → y = x :=
        fun y hyK hy hyx => hmin y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyK, hy⟩) hyx
      by_cases hxI : x ∈ I
      · have hxJ : x ∉ J := fun h => hxS.2.2 ⟨fun _ => h, fun _ => hxI⟩
        exact sepB I J hI hIH cI cJ x hxS.2.1 hxI hxJ hmin'
      · have hxJ : x ∈ J := by
          by_contra h
          exact hxS.2.2 ⟨fun h' => absurd h' hxI, fun h' => absurd h' h⟩
        exact sepB J I hJ hJH cJ cI x hxS.2.1 hxJ hxI
          (fun y hyK hy => hmin' y hyK (fun h => hy h.symm))

end PEqualNP.Outside.L_lib_2354

theorem PEqualNP.Outside.L_lib_2354 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let X := Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ (L K H : U), ideal L → ideal K → ideal H → L ⊆ K → K ⊆ H →
  ∀ (w : X → Nat) (T z : Nat),
    let spent := fun (I : U) => ∑ x ∈ (I \ K) ∪ (K \ I), w x
    let ok := fun (I : U) => ideal I ∧ L ⊆ I ∧ I ⊆ H ∧ spent I ≤ T
    let cone := fun (x : X) => if x ∈ K then K.filter (fun y => le x y)
      else (Finset.univ \ K).filter (fun y => le y x)
    let mass := fun x => ∑ y ∈ cone x, w y
    let copies := fun (x : X) => if x ∈ H \ L ∧ mass x ≤ T then
      2*(T-mass x) + w x + z + 1 else 0
    ∀ (b : Nat) (q : Fin b → X),
      let compatible := fun (I : U) (ans : Fin b → Option Bool) =>
        (Finset.univ.filter (fun i : Fin b => ans i = none)).card ≤ z ∧
        spent I + (Finset.univ.filter (fun i : Fin b =>
          ans i ≠ none ∧ ans i ≠ some (decide (q i ∈ I)))).card ≤ T
      (∀ (I J : U) (ans : Fin b → Option Bool), ok I → ok J →
        compatible I ans → compatible J ans → I = J) ↔
      ∀ x : X, copies x ≤ (Finset.univ.filter (fun i : Fin b => q i = x)).card) := by
  intro n le hr ht ha X U ideal L K H hL hK hH hLK hKH w T z spent ok cone mass copies b q compatible
  letI iP : ∀ P : Prop, Decidable P := Classical.propDecidable
  have key := PEqualNP.Outside.L_lib_2354.main le hr ht ha L K H hL hK hH hLK hKH w T z q
    (fun I => (I \ K) ∪ (K \ I))
    (by intro I y; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto)
    cone
    (by
      intro x y
      by_cases h : x ∈ K
      · simp only [cone, if_pos h, Finset.mem_filter]; tauto
      · simp only [cone, if_neg h, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto)
    (fun x => Finset.univ.filter (fun i : Fin b => q i = x))
    (by intro x i; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun ans => Finset.univ.filter (fun i : Fin b => ans i = none))
    (by intro ans i; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun I ans => Finset.univ.filter (fun i : Fin b =>
      ans i ≠ none ∧ ans i ≠ some (decide (q i ∈ I))))
    (by
      intro I ans i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact PEqualNP.Outside.L_lib_2354.err_iff _)
  refine key.trans ?_
  apply forall_congr'
  intro x
  simp only [copies, PEqualNP.Outside.L_lib_2354.copies_iff, and_imp]
  have hsd : x ∈ H \ L ↔ x ∈ H ∧ x ∉ L := Finset.mem_sdiff
  constructor
  · intro h hx hm
    exact h (hsd.1 hx).1 (hsd.1 hx).2 hm
  · intro h hxH hxL hm
    exact h (hsd.2 ⟨hxH, hxL⟩) hm
