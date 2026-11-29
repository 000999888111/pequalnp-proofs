import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2855_aux

abbrev Port (v h : Nat) := Fin v ⊕ Fin h

abbrev Rules (v h : Nat) := Port v h → Port v h → Nat → Nat → Prop

def live {v h : Nat} (S : Finset (Fin v)) (A : Finset (Fin h)) : Port v h → Prop :=
  Sum.elim (fun i => i ∈ S) (fun i => i ∈ A)

def Fits {v h : Nat} (D : Fin h → Finset Nat) (R : Rules v h) (x : Fin v → Nat)
    (S : Finset (Fin v)) (A : Finset (Fin h)) : Prop :=
  ∃ y : Fin h → Nat, (∀ i ∈ A, y i ∈ D i) ∧
      ∀ p q, live S A p → live S A q → R p q (Sum.elim x y p) (Sum.elim x y q)

def excess {h : Nat} (D : Fin h → Finset Nat) (A : Finset (Fin h)) : Nat :=
  ∑ i ∈ A, ((D i).card - 2)

theorem remove_small {v h : Nat} (D : Fin h → Finset Nat) (R : Rules v h)
    (x : Fin v → Nat) (A : Finset (Fin h)) (i : Fin h) (hi : i ∈ A)
    (small : (D i).card ≤ 2) :
    (¬ Fits D R x ∅ A) ∨
      ∃ R' : Rules v h, ∀ S : Finset (Fin v), Fits D R x S A ↔ Fits D R' x S (A.erase i) := by
  classical
  let E : Finset Nat := (D i).filter (fun a : Nat => R (.inr i) (.inr i) a a)
  have hAccept (a : Nat) : a ∈ E ↔ a ∈ D i ∧ R (.inr i) (.inr i) a a := by
    exact Finset.mem_filter
  by_cases hE : ∃ a : Nat, a ∈ E
  · right
    obtain ⟨a, ha⟩ := hE
    let compatible (p : Port v h) (u c : Nat) : Prop :=
      R (.inr i) p c u ∧ R p (.inr i) u c
    let R' : Rules v h := fun (p q : Port v h) (u w : Nat) =>
      R p q u w ∧ ∃ c : Nat, c ∈ E ∧ compatible p u c ∧ compatible q w c
    refine ⟨R', ?_⟩
    intro S
    have hiLive : live S A (.inr i) := hi
    have hLift (p : Port v h) (hp : live S (A.erase i) p) : live S A p := by
      cases p with
      | inl j => exact hp
      | inr j =>
        change j ∈ A.erase i at hp
        exact (Finset.mem_erase.mp hp).2
    have hErase (p : Port v h) (hp : live S A p) (hn : p ≠ .inr i) :
        live S (A.erase i) p := by
      cases p with
      | inl j => exact hp
      | inr j =>
        have hji : j ≠ i := by
          intro he
          exact hn (congrArg (Sum.inr : Fin h → Port v h) he)
        exact Finset.mem_erase.mpr ⟨hji, hp⟩
    constructor
    · rintro ⟨y, hy, hRules⟩
      refine ⟨y, ?_, ?_⟩
      · intro j hj
        exact hy j (Finset.mem_erase.mp hj).2
      · intro p q hp hq
        have hpA : live S A p := hLift p hp
        have hqA : live S A q := hLift q hq
        exact ⟨hRules p q hpA hqA, y i,
          (hAccept (y i)).mpr ⟨hy i hi, hRules (.inr i) (.inr i) hiLive hiLive⟩,
          ⟨hRules (.inr i) p hiLive hpA, hRules p (.inr i) hpA hiLive⟩,
          ⟨hRules (.inr i) q hiLive hqA, hRules q (.inr i) hqA hiLive⟩⟩
    · rintro ⟨y, hy, hRules⟩
      let good (p : Port v h) (c : Nat) : Prop := compatible p (Sum.elim x y p) c
      have hKeep (p q : Port v h) (hp : live S (A.erase i) p)
          (hq : live S (A.erase i) q) :
          R p q (Sum.elim x y p) (Sum.elim x y q) ∧
            ∃ c : Nat, c ∈ E ∧ good p c ∧ good q c :=
        hRules p q hp hq
      have hCommon : ∃ c : Nat, c ∈ E ∧
          ∀ p : Port v h, live S (A.erase i) p → good p c := by
        by_cases hall : ∀ p : Port v h, live S (A.erase i) p → good p a
        · exact ⟨a, ha, hall⟩
        · have hReject : ∃ p : Port v h, live S (A.erase i) p ∧ ¬ good p a := by
            by_contra hn
            apply hall
            intro p hp
            by_contra hbad
            exact hn ⟨p, hp, hbad⟩
          obtain ⟨p, hp, hpa⟩ := hReject
          obtain ⟨b, hb, hpb, _⟩ := (hKeep p p hp hp).2
          have hab : a ≠ b := by
            intro he
            subst b
            exact hpa hpb
          have hSubset : ({a, b} : Finset Nat) ⊆ D i := by
            intro c hc
            rcases Finset.mem_insert.mp hc with he | hc
            · rw [he]
              exact ((hAccept a).mp ha).1
            · have he : c = b := Finset.mem_singleton.mp hc
              rw [he]
              exact ((hAccept b).mp hb).1
          have hD : ({a, b} : Finset Nat) = D i := by
            apply Finset.eq_of_subset_of_card_le hSubset
            rw [Finset.card_pair hab]
            exact small
          refine ⟨b, hb, ?_⟩
          intro q hq
          obtain ⟨c, hc, hpc, hqc⟩ := (hKeep p q hp hq).2
          have hcD : c ∈ D i := ((hAccept c).mp hc).1
          rw [← hD] at hcD
          rcases Finset.mem_insert.mp hcD with he | hcB
          · exact False.elim (hpa (he ▸ hpc))
          · have he : c = b := Finset.mem_singleton.mp hcB
            exact he ▸ hqc
      obtain ⟨c, hc, hcGood⟩ := hCommon
      let y' : Fin h → Nat := Function.update y i c
      have hy'i : y' i = c := by simp [y']
      have hVal (p : Port v h) (hn : p ≠ .inr i) :
          Sum.elim x y' p = Sum.elim x y p := by
        cases p with
        | inl j => rfl
        | inr j =>
          have hji : j ≠ i := by
            intro he
            exact hn (congrArg (Sum.inr : Fin h → Port v h) he)
          change y' j = y j
          simp [y', Function.update_of_ne hji]
      refine ⟨y', ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [hy'i]
          exact ((hAccept c).mp hc).1
        · rw [show y' j = y j by simp [y', Function.update_of_ne hji]]
          exact hy j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · intro p q hp hq
        by_cases hpi : p = .inr i
        · subst p
          by_cases hqi : q = .inr i
          · subst q
            change R (.inr i) (.inr i) (y' i) (y' i)
            rw [hy'i]
            exact ((hAccept c).mp hc).2
          · change R (.inr i) q (y' i) (Sum.elim x y' q)
            rw [hy'i, hVal q hqi]
            exact (hcGood q (hErase q hq hqi)).1
        · by_cases hqi : q = .inr i
          · subst q
            change R p (.inr i) (Sum.elim x y' p) (y' i)
            rw [hVal p hpi, hy'i]
            exact (hcGood p (hErase p hp hpi)).2
          · rw [hVal p hpi, hVal q hqi]
            exact (hKeep p q (hErase p hp hpi) (hErase q hq hqi)).1
  · left
    rintro ⟨y, hy, hRules⟩
    have hiLive : live (∅ : Finset (Fin v)) A (.inr i) := hi
    exact hE ⟨y i, (hAccept (y i)).mpr
      ⟨hy i hi, hRules (.inr i) (.inr i) hiLive hiLive⟩⟩

theorem large_step {v h : Nat} (D : Fin h → Finset Nat) (R : Rules v h)
    (x : Fin v → Nat) (A : Finset (Fin h))
    (hLarge : ∀ i ∈ A, 2 < (D i).card)
    (bad : ¬ Fits D R x Finset.univ A) :
    (∃ S, S.card ≤ 2 ∧ ¬ Fits D R x S A) ∨
      ∃ D' : Fin h → Finset Nat,
        excess D' A < excess D A ∧ ¬ Fits D' R x Finset.univ A ∧
          ∀ S, ¬ Fits D' R x S A →
            ∃ T, T.card ≤ S.card + 1 ∧ ¬ Fits D R x T A := by
  classical
  let compatible (j : Fin v) (i : Fin h) (a : Nat) : Prop :=
    R (.inl j) (.inr i) (x j) a ∧ R (.inr i) (.inl j) a (x j)
  by_cases excluded : ∃ (j : Fin v) (i : Fin h), i ∈ A ∧
      ∃ a ∈ D i, ¬ compatible j i a
  · obtain ⟨j, i, hi, a, ha, hExcluded⟩ := excluded
    let F := (D i).filter (compatible j i)
    let D' (k : Fin h) := if k = i then F else D k
    have hsub : F ⊆ D i := by
      intro b hb
      exact (Finset.mem_filter.mp hb).1
    have haF : a ∉ F := fun hb => hExcluded (Finset.mem_filter.mp hb).2
    have hcard : F.card < (D i).card := by
      have hins : insert a F ⊆ D i := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ha
        · exact hsub hb
      have hle := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem haF] at hle
      omega
    have hterm : (D' i).card - 2 < (D i).card - 2 := by
      have hLarge_i := hLarge i hi
      simp only [D', if_pos rfl]
      omega
    have hdecrease : excess D' A < excess D A := by
      unfold excess
      apply Finset.sum_lt_sum
      · intro k hk
        by_cases heq : k = i
        · subst k
          exact hterm.le
        · simp [D', heq]
      · exact ⟨i, hi, hterm⟩
    have transport (S U : Finset (Fin v)) (hSU : S ⊆ U) (hj : j ∈ U) :
        Fits D R x U A → Fits D' R x S A := by
      rintro ⟨y, hy, hR⟩
      refine ⟨y, ?_, ?_⟩
      · intro k hk
        by_cases heq : k = i
        · subst k
          simp only [D', if_pos rfl]
          apply Finset.mem_filter.mpr
          exact ⟨hy i hk, hR (.inl j) (.inr i) hj hk,
            hR (.inr i) (.inl j) hk hj⟩
        · simpa only [D', if_neg heq] using hy k hk
      · have hlive (p : Port v h) : live S A p → live U A p := by
          cases p with
          | inl k => exact fun hp => hSU hp
          | inr k => exact fun hp => hp
        intro p q hp hq
        exact hR p q (hlive p hp) (hlive q hq)
    have restore (S : Finset (Fin v)) : Fits D' R x S A → Fits D R x S A := by
      rintro ⟨y, hy, hR⟩
      refine ⟨y, ?_, hR⟩
      intro k hk
      by_cases heq : k = i
      · subst k
        have hyF : y i ∈ F := by simpa only [D', if_pos rfl] using hy i hk
        exact hsub hyF
      · simpa only [D', if_neg heq] using hy k hk
    refine Or.inr ⟨D', hdecrease, fun hf => bad (restore Finset.univ hf), ?_⟩
    intro S hbad
    refine ⟨insert j S, ?_, ?_⟩
    · by_cases hj : j ∈ S
      · rw [Finset.insert_eq_of_mem hj] <;> omega
      · rw [Finset.card_insert_of_notMem hj] <;> exact le_rfl
    · intro hf
      apply hbad
      exact transport S (insert j S) (by
        intro k hk
        exact Finset.mem_insert_of_mem hk) (by simp) hf
  · have hall (j : Fin v) (i : Fin h) (hi : i ∈ A) (a : Nat) (ha : a ∈ D i) :
        compatible j i a := by
      by_contra hc
      exact excluded ⟨j, i, hi, a, ha, hc⟩
    by_cases hidden : Fits D R x ∅ A
    · by_cases visible : ∀ j k : Fin v, R (.inl j) (.inl k) (x j) (x k)
      · exfalso
        apply bad
        obtain ⟨y, hy, hR⟩ := hidden
        refine ⟨y, hy, ?_⟩
        intro p q hp hq
        cases p with
        | inl j =>
          cases q with
          | inl k => exact visible j k
          | inr k => exact (hall j k hq (y k) (hy k hq)).1
        | inr j =>
          cases q with
          | inl k => exact (hall k j hp (y j) (hy j hp)).2
          | inr k => exact hR (.inr j) (.inr k) hp hq
      · push_neg at visible
        obtain ⟨j, k, hjk⟩ := visible
        refine Or.inl ⟨{j, k}, ?_, ?_⟩
        · by_cases heq : j = k
          · subst k
            simp
          · have hmem : j ∉ ({k} : Finset (Fin v)) := by simpa using heq
            change (insert j ({k} : Finset (Fin v))).card ≤ 2
            rw [Finset.card_insert_of_notMem hmem] <;> simp
        · rintro ⟨y, hy, hR⟩
          apply hjk
          exact hR (.inl j) (.inl k)
            (show j ∈ ({j, k} : Finset (Fin v)) by simp)
            (show k ∈ ({j, k} : Finset (Fin v)) by simp)
    · exact Or.inl ⟨∅, by simp, hidden⟩

theorem upper_bound :
    ∀ (v h : Nat) (D : Fin h → Finset Nat)
      (R : (Fin v ⊕ Fin h) → (Fin v ⊕ Fin h) → Nat → Nat → Prop),
      let w := 2 + ∑ i : Fin h, ((D i).card - 2)
      ∀ x : Fin v → Nat,
        let fits := fun (S : Finset (Fin v)) =>
          ∃ y : Fin h → Nat, (∀ i, y i ∈ D i) ∧
            ∀ p q : Fin v ⊕ Fin h,
              Sum.elim (fun i => i ∈ S) (fun _ => True) p →
              Sum.elim (fun i => i ∈ S) (fun _ => True) q →
              R p q (Sum.elim x y p) (Sum.elim x y q)
        fits Finset.univ ↔ (∀ S : Finset (Fin v), S.card ≤ w → fits S) := by
  intro v h D R
  dsimp only
  intro x
  have restrictVisible (D : Fin h → Finset Nat) (R : Rules v h)
      (A : Finset (Fin h)) (S T : Finset (Fin v)) (hST : S ⊆ T) :
      Fits D R x T A → Fits D R x S A := by
    rintro ⟨y, hy, hr⟩
    have hlive (p : Port v h) : live S A p → live T A p := by
      intro hp
      cases p with
      | inl i => exact hST hp
      | inr i => exact hp
    exact ⟨y, hy, fun p q hp hq => hr p q (hlive p hp) (hlive q hq)⟩
  have witness :
      ∀ n : Nat, ∀ (D : Fin h → Finset Nat) (R : Rules v h) (A : Finset (Fin h)),
        excess D A + A.card = n → ¬ Fits D R x Finset.univ A →
        ∃ S : Finset (Fin v), S.card ≤ 2 + excess D A ∧ ¬ Fits D R x S A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D R A hn bad
      by_cases hSmall : ∃ i ∈ A, (D i).card ≤ 2
      · obtain ⟨i, hi, small⟩ := hSmall
        rcases remove_small D R x A i hi small with hEmpty | ⟨R', hproject⟩
        · exact ⟨∅, by simp, hEmpty⟩
        · have hsum := Finset.sum_erase_add A (fun j => (D j).card - 2) hi
          have he : excess D (A.erase i) = excess D A := by
            simpa only [excess, Nat.sub_eq_zero_of_le small, Nat.add_zero] using hsum
          have hc : (A.erase i).card < A.card := Finset.card_erase_lt_of_mem hi
          have hlt : excess D (A.erase i) + (A.erase i).card < n := by omega
          have hbad : ¬ Fits D R' x Finset.univ (A.erase i) :=
            fun hfit => bad ((hproject Finset.univ).mpr hfit)
          obtain ⟨S, hS, hreject⟩ := ih _ hlt D R' (A.erase i) rfl hbad
          exact ⟨S, by simpa only [he] using hS,
            fun hfit => hreject ((hproject S).mp hfit)⟩
      · have hLarge : ∀ i ∈ A, 2 < (D i).card := by
          intro i hi
          exact Nat.lt_of_not_ge (fun small => hSmall ⟨i, hi, small⟩)
        rcases large_step D R x A hLarge bad with ⟨S, hS, hreject⟩ |
          ⟨D', he, hbad, hlift⟩
        · exact ⟨S, by omega, hreject⟩
        · have hlt : excess D' A + A.card < n := by omega
          obtain ⟨S, hS, hreject⟩ := ih _ hlt D' R A rfl hbad
          obtain ⟨T, hT, hrejectT⟩ := hlift S hreject
          exact ⟨T, by omega, hrejectT⟩
  have full (S : Finset (Fin v)) :
      Fits D R x S Finset.univ ↔
        ∃ y : Fin h → Nat, (∀ i, y i ∈ D i) ∧
          ∀ p q : Port v h,
            Sum.elim (fun i => i ∈ S) (fun _ => True) p →
            Sum.elim (fun i => i ∈ S) (fun _ => True) q →
            R p q (Sum.elim x y p) (Sum.elim x y q) := by
    have hlive (p : Port v h) :
        live S (Finset.univ : Finset (Fin h)) p ↔
          Sum.elim (fun i => i ∈ S) (fun _ => True) p := by
      cases p <;> simp [live]
    constructor
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, fun i => hy i (Finset.mem_univ i),
        fun p q hp hq => hr p q ((hlive p).mpr hp) ((hlive q).mpr hq)⟩
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, fun i _ => hy i,
        fun p q hp hq => hr p q ((hlive p).mp hp) ((hlive q).mp hq)⟩
  constructor
  · intro hfit S _
    exact (full S).mp
      (restrictVisible D R Finset.univ S Finset.univ (fun i _ => Finset.mem_univ i)
        ((full Finset.univ).mpr hfit))
  · intro hall
    apply (full Finset.univ).mp
    by_contra bad
    obtain ⟨S, hS, hreject⟩ := witness _ D R Finset.univ rfl bad
    exact hreject ((full S).mpr (hall S (by simpa only [excess] using hS)))

open scoped BigOperators in
theorem sharp :
    ∀ (h : Nat) (d : Fin h → Nat), (∀ i, 2 ≤ d i) →
    let w := 2 + ∑ i : Fin h, (d i - 2)
    let V := Fin w
    let H := Fin h
    let P := V ⊕ H
    ∃ R : P → P → Nat → Nat → Prop,
      (∀ i j : H, 1 < max i.val j.val - min i.val j.val →
        ∀ a b, R (.inr i) (.inr j) a b) ∧
      ∀ x : V → Bool,
        ((∃ y : H → Nat, (∀ i, y i < d i) ∧
          ∀ p q, R p q (Sum.elim (fun i => (x i).toNat) y p)
            (Sum.elim (fun i => (x i).toNat) y q)) ↔ ∃ i, x i = true) := by
  classical
  have bit (b : Bool) : b.toNat = 1 ↔ b = true := by cases b <;> decide
  intro h d hd
  cases h with
  | zero =>
    dsimp only
    simp only [Fin.sum_univ_zero, Nat.add_zero]
    let R : (Fin 2 ⊕ Fin 0) → (Fin 2 ⊕ Fin 0) → Nat → Nat → Prop
      | .inl i, .inl j, a, b => i = 0 → j = 1 → a = 1 ∨ b = 1
      | _, _, _, _ => True
    refine ⟨R, fun i => Fin.elim0 i, ?_⟩
    intro x
    constructor
    · rintro ⟨y, _, hy⟩
      have hor : (x 0).toNat = 1 ∨ (x 1).toNat = 1 :=
        hy (.inl 0) (.inl 1) rfl rfl
      exact hor.elim (fun h => ⟨0, (bit _).mp h⟩) (fun h => ⟨1, (bit _).mp h⟩)
    · rintro ⟨i, hi⟩
      refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
      have hbit : (x 0).toNat = 1 ∨ (x 1).toNat = 1 := by
        have hlt := i.isLt
        by_cases hz : i.val = 0
        · have hzero : i = 0 := Fin.ext hz
          exact Or.inl ((bit _).mpr (by simpa only [hzero] using hi))
        · have ho : i = 1 := Fin.ext (by change i.val = 1; omega)
          exact Or.inr ((bit _).mpr (by simpa only [ho] using hi))
      intro p q
      cases p <;> cases q <;> try exact True.intro
      rename_i u v
      change u = 0 → v = 1 → (x u).toNat = 1 ∨ (x v).toNat = 1
      intro hu hv
      rw [hu, hv]
      exact hbit
  | succ n =>
    dsimp only
    let V := Fin (2 + ∑ i : Fin (n + 1), (d i - 2))
    let Pin := Bool ⊕ (Σ i : Fin (n + 1), Fin (d i - 2))
    let e : Pin ≃ V := Fintype.equivFinOfCardEq (by
      simp only [Pin, Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma,
        Fintype.card_fin])
    let needs : Fin (n + 1) → Nat → Pin → Prop
      | i, a, .inl false => i.val = 0 ∧ a = 0
      | i, a, .inl true => i.val = n ∧ a = 1
      | i, a, .inr ⟨j, t⟩ => i = j ∧ a = t.val + 2
    let R : (V ⊕ Fin (n + 1)) → (V ⊕ Fin (n + 1)) → Nat → Nat → Prop
      | .inl u, .inr i, a, b => needs i b (e.symm u) → a = 1
      | .inr i, .inr j, a, b => i.val + 1 = j.val → a = 1 → b ≠ 0
      | _, _, _, _ => True
    refine ⟨R, ?_, ?_⟩
    · intro i j hfar a b
      change i.val + 1 = j.val → a = 1 → b ≠ 0
      intro hij
      have hle : i.val ≤ j.val := by omega
      rw [max_eq_right hle, min_eq_left hle] at hfar
      omega
    · intro x
      constructor
      · rintro ⟨y, hy, hr⟩
        have on (i : Fin (n + 1)) (p : Pin) (hp : needs i (y i) p) :
            x (e p) = true := by
          have hv := hr (.inl (e p)) (.inr i)
          change (needs i (y i) (e.symm (e p)) → (x (e p)).toNat = 1) at hv
          exact (bit _).mp (hv (by simpa only [Equiv.symm_apply_apply] using hp))
        by_contra hoff
        have blocked (i : Fin (n + 1)) (p : Pin) : ¬ needs i (y i) p :=
          fun hp => hoff ⟨e p, on i p hp⟩
        have small (i : Fin (n + 1)) : y i ≤ 1 := by
          by_contra hh
          have hi := hy i
          let t : Fin (d i - 2) := ⟨y i - 2, by omega⟩
          exact blocked i (.inr ⟨i, t⟩) ⟨rfl, by change y i = y i - 2 + 2; omega⟩
        have trail : ∀ m (hm : m < n + 1), y ⟨m, hm⟩ = 1 := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hn : y ⟨0, hm⟩ ≠ 0 :=
              fun hz => blocked ⟨0, hm⟩ (.inl false) ⟨rfl, hz⟩
            have hs := small ⟨0, hm⟩
            omega
          | succ m ih =>
            intro hm
            let i : Fin (n + 1) := ⟨m, by omega⟩
            let j : Fin (n + 1) := ⟨m + 1, hm⟩
            have step := hr (.inr i) (.inr j)
            change i.val + 1 = j.val → y i = 1 → y j ≠ 0 at step
            have hn := step rfl (ih i.isLt)
            have hs := small j
            change y j = 1
            omega
        exact blocked ⟨n, by omega⟩ (.inl true) ⟨rfl, trail n (by omega)⟩
      · have valid (y : Fin (n + 1) → Nat) (hy : ∀ i, y i < d i)
            (hstep : ∀ i j : Fin (n + 1), i.val + 1 = j.val → y i = 1 → y j ≠ 0)
            (hpin : ∀ i p, needs i (y i) p → x (e p) = true) :
            ∃ y : Fin (n + 1) → Nat, (∀ i, y i < d i) ∧
              ∀ p q, R p q (Sum.elim (fun i => (x i).toNat) y p)
                (Sum.elim (fun i => (x i).toNat) y q) := by
          refine ⟨y, hy, ?_⟩
          intro p q
          cases p <;> cases q <;> try exact True.intro
          · rename_i u i
            intro hu
            have hb := hpin i (e.symm u) hu
            rw [Equiv.apply_symm_apply] at hb
            exact (bit _).mpr hb
          · exact hstep _ _
        rintro ⟨u, hu⟩
        have hx : x (e (e.symm u)) = true := by simpa only [Equiv.apply_symm_apply] using hu
        revert hx
        cases e.symm u with
        | inl b =>
          cases b
          · intro hx
            refine valid (fun _ => 0) (fun i => by have := hd i; omega) ?_ ?_
            · intro i j _ ha
              change (0 : Nat) = 1 at ha
              omega
            · rintro i (b | ⟨j, t⟩) hh
              · cases b
                · exact hx
                · change i.val = n ∧ (0 : Nat) = 1 at hh
                  omega
              · change i = j ∧ (0 : Nat) = t.val + 2 at hh
                omega
          · intro hx
            refine valid (fun _ => 1) (fun i => by have := hd i; omega) ?_ ?_
            · intro i j _ _
              decide
            · rintro i (b | ⟨j, t⟩) hh
              · cases b
                · change i.val = 0 ∧ (1 : Nat) = 0 at hh
                  omega
                · exact hx
              · change i = j ∧ (1 : Nat) = t.val + 2 at hh
                omega
        | inr p =>
          rcases p with ⟨k, t⟩
          intro hx
          let y (i : Fin (n + 1)) : Nat :=
            if i.val < k.val then 1 else if i.val = k.val then t.val + 2 else 0
          have one (i : Fin (n + 1)) (hi : y i = 1) : i.val < k.val := by
            unfold y at hi
            split_ifs at hi <;> omega
          have zero (i : Fin (n + 1)) (hi : y i = 0) : k.val < i.val := by
            unfold y at hi
            split_ifs at hi <;> omega
          refine valid y ?_ (fun i j hij hi hj => by have := one i hi; have := zero j hj; omega) ?_
          · intro i
            have hdi := hd i
            have ht := t.isLt
            unfold y
            split_ifs with hlt heq
            · omega
            · have hik : i = k := Fin.ext heq
              subst i
              omega
            · omega
          · rintro i (b | ⟨j, s⟩) hh
            · cases b
              · change i.val = 0 ∧ y i = 0 at hh
                have := zero i hh.2
                omega
              · change i.val = n ∧ y i = 1 at hh
                have := one i hh.2
                have := k.isLt
                omega
            · change i = j ∧ y i = s.val + 2 at hh
              obtain ⟨hij, hv⟩ := hh
              subst j
              have hik : i = k := Fin.ext (by
                unfold y at hv
                split_ifs at hv <;> omega)
              subst i
              have hs : s = t := Fin.ext (by
                have hyk : y k = t.val + 2 := by simp [y]
                omega)
              simpa only [hs] using hx

end PEqualNP.Outside.L_lib_2855_aux

open PEqualNP.Outside.L_lib_2855_aux in
theorem PEqualNP.Outside.L_lib_2855 : ((
∀ (v h : Nat) (D : Fin h → Finset Nat)
  (R : (Fin v ⊕ Fin h) → (Fin v ⊕ Fin h) → Nat → Nat → Prop),
  let w := 2 + ∑ i : Fin h, ((D i).card - 2)
  ∀ x : Fin v → Nat,
    let fits := fun (S : Finset (Fin v)) =>
      ∃ y : Fin h → Nat, (∀ i, y i ∈ D i) ∧
        ∀ p q : Fin v ⊕ Fin h,
          Sum.elim (fun i => i ∈ S) (fun _ => True) p →
          Sum.elim (fun i => i ∈ S) (fun _ => True) q →
          R p q (Sum.elim x y p) (Sum.elim x y q)
    fits Finset.univ ↔ (∀ S : Finset (Fin v), S.card ≤ w → fits S)
) ∧ (
∀ (h : Nat) (d : Fin h → Nat), (∀ i, 2 ≤ d i) →
  let w := 2 + ∑ i : Fin h, (d i - 2)
  let V := Fin w
  let H := Fin h
  let P := V ⊕ H
  ∃ R : P → P → Nat → Nat → Prop,
    (∀ i j : H, 1 < max i.val j.val - min i.val j.val →
      ∀ a b, R (.inr i) (.inr j) a b) ∧
    ∀ x : V → Bool,
      ((∃ y : H → Nat, (∀ i, y i < d i) ∧
        ∀ p q, R p q (Sum.elim (fun i => (x i).toNat) y p)
          (Sum.elim (fun i => (x i).toNat) y q)) ↔ ∃ i, x i = true)
)) := by
  exact ⟨upper_bound, sharp⟩
