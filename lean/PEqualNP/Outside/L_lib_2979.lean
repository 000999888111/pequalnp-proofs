import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_2979_aux

open Classical in
private lemma main_thm (n d : ℕ) (hd : 0 < d)
    (part : Fin n → Fin d) (rank : Fin d → ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, ∀ i : Fin d,
      (S ∩ (Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card = rank i ∧
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card < S.card)
    (hFne : F.Nonempty)
    (hline_le2 : ∀ C : Finset (Finset (Fin n)), C ⊆ F →
      (∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)) → C.card ≤ 2) :
    let V := Fin n
    let Edge := {v : V × V // part v.1 < part v.2}
    let O := Edge → Bool
    let ind := fun (A : Finset Edge) (S : Finset V) =>
      ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
    let alpha := fun (A : Finset Edge) =>
      ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
    let test := fun (S : Finset V) =>
      (Finset.univ : Finset Edge).filter (fun e => e.val.1 ∉ S ∨ e.val.2 ∉ S)
    let src := fun (o : O) (A : Finset Edge) =>
      n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
    let line := fun (C : Finset (Finset V)) =>
      ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
    let promised := fun (A : Finset Edge) => ∃ S ∈ F, ind A S ∧ S.card = alpha A
    let X := {S : Finset V // S ∈ F}
    let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
    let matching := fun (M : Finset (X × X)) =>
      (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
    let nu := ((Finset.univ : Finset (Finset (X × X))).filter matching).sup Finset.card
    let cap := fun B : ℕ => min F.card (min (2 * B) (B + nu))
    let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
    let trans := ∀ x y : X, ∃ f : X ≃ X, f x = y ∧ ∀ a b, adj (f a) (f b) ↔ adj a b
    (∀ B : ℕ, IsGreatest {z : ℕ | ∃ M : Finset O, M.card ≤ B ∧
      z = (F.filter (fun S => win M (test S))).card} (cap B)) ∧
    (trans → ∀ B : ℕ,
      IsGreatest {p : ℚ | ∃ k : ℕ, 0 < k ∧ ∃ menus : Fin k → Finset O,
        (∀ i, (menus i).card ≤ B) ∧ ∀ A, promised A →
          p * (k : ℚ) ≤ (((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card : ℚ)}
        ((cap B : ℚ) / (F.card : ℚ))) := by
  intro V Edge O ind alpha test src line promised X adj matching nu cap win trans
  let shore : Fin d → Finset V := fun i => (Finset.univ : Finset V).filter (fun v => part v = i)
  let head : O → Edge → V := fun o e => if o e then e.val.1 else e.val.2
  have hsrc_set : ∀ (o : O) (A : Finset Edge),
      let Src := (Finset.univ : Finset V) \ (A.image (head o))
      Src.card = src o A ∧ ind A Src := by
    intro o A
    dsimp only
    constructor
    · rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    · intro e he
      have hmem : head o e ∈ A.image (head o) := Finset.mem_image_of_mem _ he
      cases ho : o e
      · right
        intro h2
        rw [Finset.mem_sdiff] at h2
        apply h2.2
        dsimp [head] at hmem
        rw [ho] at hmem
        exact hmem
      · left
        intro h1
        rw [Finset.mem_sdiff] at h1
        apply h1.2
        dsimp [head] at hmem
        rw [ho] at hmem
        exact hmem
  have hcard_le_alpha : ∀ (A : Finset Edge) (U : Finset V), ind A U → U.card ≤ alpha A := by
    intro A U hU
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩)
  have hsrc_le_alpha : ∀ (o : O) (A : Finset Edge), src o A ≤ alpha A := by
    intro o A
    obtain ⟨hcard, hind⟩ := hsrc_set o A
    rw [← hcard]
    exact hcard_le_alpha A _ hind
  have huniq_test : ∀ S ∈ F, ∀ U : Finset V, ind (test S) U → S.card ≤ U.card → U = S := by
    intro S hSF U hU hcard
    have hsub : U ⊆ S := by
      intro x hxU
      by_contra hxS
      have hU_shore : U ⊆ shore (part x) := by
        intro y hyU
        simp only [shore, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let e : Edge := ⟨(y, x), hlt⟩
          have he : e ∈ test S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hxS⟩
          rcases hU e he with h1 | h2
          · exact h1 hyU
          · exact h2 hxU
        · let e : Edge := ⟨(x, y), hgt⟩
          have he : e ∈ test S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hxS⟩
          rcases hU e he with h1 | h2
          · exact h1 hxU
          · exact h2 hyU
      have hlt_shore : (shore (part x)).card < S.card := (hF S hSF (part x)).2
      have hle_shore : U.card ≤ (shore (part x)).card := Finset.card_le_card hU_shore
      omega
    exact Finset.eq_of_subset_of_card_le hsub hcard
  have halpha_test : ∀ S ∈ F, alpha (test S) = S.card := by
    intro S hSF
    have hindS : ind (test S) S := fun e he => (Finset.mem_filter.mp he).2
    have hge : S.card ≤ alpha (test S) := hcard_le_alpha (test S) S hindS
    have hle : alpha (test S) ≤ S.card := by
      apply Finset.sup_le
      intro U hU
      have hindU : ind (test S) U := (Finset.mem_filter.mp hU).2
      by_cases hUle : U.card ≤ S.card
      · exact hUle
      · have hEq := huniq_test S hSF U hindU (by omega)
        rw [hEq]
    omega
  have hpromised_test : ∀ S ∈ F, promised (test S) := by
    intro S hSF
    exact ⟨S, hSF, fun e he => (Finset.mem_filter.mp he).2, (halpha_test S hSF).symm⟩
  have hsrc_eq_head : ∀ S ∈ F, ∀ o : O, src o (test S) = S.card →
      ∀ e ∈ test S, head o e ∉ S := by
    intro S hSF o hsrc e he
    obtain ⟨hcard, hind⟩ := hsrc_set o (test S)
    have hEq : (Finset.univ : Finset V) \ ((test S).image (head o)) = S :=
      huniq_test S hSF _ hind (by omega)
    intro hmemS
    rw [← hEq, Finset.mem_sdiff] at hmemS
    exact hmemS.2 (Finset.mem_image_of_mem _ he)
  have hline_orient : ∀ C : Finset (Finset V), line C →
      ∃ o : O, ∀ S ∈ C, ∀ A : Finset Edge, ind A S → S.card = alpha A → src o A = alpha A := by
    intro C hline
    by_cases hCempty : C = ∅
    · refine ⟨fun _ => true, fun S hS => ?_⟩
      rw [hCempty] at hS; exact False.elim (Finset.notMem_empty S hS)
    · obtain ⟨i, hi⟩ := hline
      obtain ⟨S0, hS0⟩ := Finset.nonempty_iff_ne_empty.mpr hCempty
      let tier : V → ℕ := fun v =>
        if part v = i then 1 else if v ∈ S0 then 0 else 2
      let o : O := fun e => decide (tier e.val.2 < tier e.val.1)
      refine ⟨o, fun S hS A hA hcardA => ?_⟩
      have hhead_not : ∀ e ∈ A, head o e ∉ S := by
        intro e he
        have hind_e : e.val.1 ∉ S ∨ e.val.2 ∉ S := hA e he
        have hlt_p : part e.val.1 < part e.val.2 := e.property
        have hne_p : part e.val.1 ≠ part e.val.2 := ne_of_lt hlt_p
        have hagree : ∀ v : V, part v ≠ i → (v ∈ S ↔ v ∈ S0) := fun v hv => hi S hS S0 hS0 v hv
        have htier0 : ∀ v : V, tier v = 0 → v ∈ S := by
          intro v hv
          dsimp [tier] at hv
          by_cases hp : part v = i
          · simp only [hp, ↓reduceIte] at hv; omega
          · simp only [hp, ↓reduceIte] at hv
            by_cases h0 : v ∈ S0
            · exact (hagree v hp).mpr h0
            · simp only [h0, ↓reduceIte] at hv; omega
        have htier2 : ∀ v : V, tier v = 2 → v ∉ S := by
          intro v hv
          dsimp [tier] at hv
          by_cases hp : part v = i
          · simp only [hp, ↓reduceIte] at hv; omega
          · simp only [hp, ↓reduceIte] at hv
            by_cases h0 : v ∈ S0
            · simp only [h0, ↓reduceIte] at hv; omega
            · exact fun h => h0 ((hagree v hp).mp h)
        have htier_le2 : ∀ v : V, tier v ≤ 2 := by
          intro v; dsimp [tier]; split_ifs <;> omega
        have hnot_both1 : ¬ (tier e.val.1 = 1 ∧ tier e.val.2 = 1) := by
          rintro ⟨h1, h2⟩
          have hp1 : part e.val.1 = i := by
            dsimp [tier] at h1; by_cases hp : part e.val.1 = i
            · exact hp
            · simp only [hp, ↓reduceIte] at h1; by_cases h0 : e.val.1 ∈ S0 <;> simp [h0] at h1
          have hp2 : part e.val.2 = i := by
            dsimp [tier] at h2; by_cases hp : part e.val.2 = i
            · exact hp
            · simp only [hp, ↓reduceIte] at h2; by_cases h0 : e.val.2 ∈ S0 <;> simp [h0] at h2
          exact hne_p (hp1.trans hp2.symm)
        have hnot_both0 : ¬ (tier e.val.1 = 0 ∧ tier e.val.2 = 0) := by
          rintro ⟨h1, h2⟩
          rcases hind_e with h | h
          · exact h (htier0 _ h1)
          · exact h (htier0 _ h2)
        dsimp [head, o]
        by_cases hlt : tier e.val.2 < tier e.val.1
        · simp only [hlt, decide_true, ↓reduceIte]
          have h1le := htier_le2 e.val.1
          by_cases h12 : tier e.val.1 = 2
          · exact htier2 _ h12
          · have h11 : tier e.val.1 = 1 := by omega
            have h20 : tier e.val.2 = 0 := by omega
            have h2in : e.val.2 ∈ S := htier0 _ h20
            rcases hind_e with h | h
            · exact h
            · exact False.elim (h h2in)
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          have h2le := htier_le2 e.val.2
          by_cases h22 : tier e.val.2 = 2
          · exact htier2 _ h22
          · by_cases h21 : tier e.val.2 = 1
            · have h10 : tier e.val.1 = 0 := by
                have := htier_le2 e.val.1
                by_contra hne0
                have : tier e.val.1 = 1 := by omega
                exact hnot_both1 ⟨this, h21⟩
              have h1in : e.val.1 ∈ S := htier0 _ h10
              rcases hind_e with h | h
              · exact False.elim (h h1in)
              · exact h
            · have h20 : tier e.val.2 = 0 := by omega
              have h10 : tier e.val.1 = 0 := by omega
              exact False.elim (hnot_both0 ⟨h10, h20⟩)
      have hsub_Src : S ⊆ (Finset.univ : Finset V) \ (A.image (head o)) := by
        intro v hv
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ v, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨e, heA, rfl⟩
        exact hhead_not e heA hv
      obtain ⟨hcard_src, _⟩ := hsrc_set o A
      have hge : S.card ≤ src o A := by
        rw [← hcard_src]; exact Finset.card_le_card hsub_Src
      have hle : src o A ≤ alpha A := hsrc_le_alpha o A
      omega
  have horient_line : ∀ (C : Finset (Finset V)), C ⊆ F →
      (∃ o : O, ∀ S ∈ C, src o (test S) = S.card) → line C := by
    rintro C hCF ⟨o, ho⟩
    have hpair : ∀ S ∈ C, ∀ T ∈ C, ∀ i j : Fin d, i ≠ j →
        (∃ x, part x = i ∧ ¬ (x ∈ S ↔ x ∈ T)) →
        (∃ y, part y = j ∧ ¬ (y ∈ S ↔ y ∈ T)) → False := by
      intro S hSC T hTC i j hij hdiffi hdiffj
      have hex_both : ∀ k : Fin d, (∃ x, part x = k ∧ ¬ (x ∈ S ↔ x ∈ T)) →
          (∃ x, part x = k ∧ x ∈ S ∧ x ∉ T) ∧ (∃ x, part x = k ∧ x ∉ S ∧ x ∈ T) := by
        intro k ⟨x0, hx0p, hx0d⟩
        have hcardS : (S ∩ shore k).card = rank k := (hF S (hCF hSC) k).1
        have hcardT : (T ∩ shore k).card = rank k := (hF T (hCF hTC) k).1
        have hne_set : S ∩ shore k ≠ T ∩ shore k := by
          intro heq
          have hmem : x0 ∈ S ∩ shore k ↔ x0 ∈ T ∩ shore k := by rw [heq]
          have hx0sh : x0 ∈ shore k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0p⟩
          simp only [Finset.mem_inter, hx0sh, and_true] at hmem
          exact hx0d hmem
        have h1 : ((S ∩ shore k) \ (T ∩ shore k)).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          exact hne_set (Finset.eq_of_subset_of_card_le h (by omega))
        have h2 : ((T ∩ shore k) \ (S ∩ shore k)).Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
          exact hne_set (Finset.eq_of_subset_of_card_le h (by omega)).symm
        obtain ⟨a, ha⟩ := h1
        obtain ⟨b, hb⟩ := h2
        rw [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_inter] at ha hb
        have hap : part a = k := (Finset.mem_filter.mp ha.1.2).2
        have hbp : part b = k := (Finset.mem_filter.mp hb.1.2).2
        refine ⟨⟨a, hap, ha.1.1, fun haT => ha.2 ⟨haT, ha.1.2⟩⟩,
                ⟨b, hbp, fun hbS => hb.2 ⟨hbS, hb.1.2⟩, hb.1.1⟩⟩
      obtain ⟨⟨x1, hx1p, hx1S, hx1T⟩, ⟨x2, hx2p, hx2S, hx2T⟩⟩ := hex_both i hdiffi
      obtain ⟨⟨y1, hy1p, hy1S, hy1T⟩, ⟨y2, hy2p, hy2S, hy2T⟩⟩ := hex_both j hdiffj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · let e : Edge := ⟨(x1, y2), by rw [hx1p, hy2p]; exact hlt⟩
        have heS : e ∈ test S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hy2S⟩
        have heT : e ∈ test T := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hx1T⟩
        have hnsS := hsrc_eq_head S (hCF hSC) o (ho S hSC) e heS
        have hnsT := hsrc_eq_head T (hCF hTC) o (ho T hTC) e heT
        dsimp [head, e] at hnsS hnsT
        cases hoe : o e
        · rw [hoe] at hnsT; exact hnsT hy2T
        · rw [hoe] at hnsS; exact hnsS hx1S
      · let e : Edge := ⟨(y1, x2), by rw [hy1p, hx2p]; exact hgt⟩
        have heS : e ∈ test S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr hx2S⟩
        have heT : e ∈ test T := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl hy1T⟩
        have hnsS := hsrc_eq_head S (hCF hSC) o (ho S hSC) e heS
        have hnsT := hsrc_eq_head T (hCF hTC) o (ho T hTC) e heT
        dsimp [head, e] at hnsS hnsT
        cases hoe : o e
        · rw [hoe] at hnsT; exact hnsT hx2T
        · rw [hoe] at hnsS; exact hnsS hy1S
    by_cases hall : ∀ S ∈ C, ∀ T ∈ C, ∀ v : V, v ∈ S ↔ v ∈ T
    · exact ⟨⟨0, hd⟩, fun S hS T hT v _ => hall S hS T hT v⟩
    · push Not at hall
      obtain ⟨S1, hS1, S2, hS2, u0, hu0_raw⟩ := hall
      have hu0 : ¬ (u0 ∈ S1 ↔ u0 ∈ S2) := fun h => by
        rcases hu0_raw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 (h.mp h1)
        · exact h1 (h.mpr h2)
      refine ⟨part u0, fun S hS T hT v hv => ?_⟩
      have hagree_S1 : ∀ U ∈ C, ∀ w : V, part w ≠ part u0 → (w ∈ U ↔ w ∈ S1) := by
        intro U hU w hwp
        by_contra hdiff
        have hdiff_S1S2 : ∃ x, part x = part u0 ∧ ¬ (x ∈ S1 ↔ x ∈ S2) := ⟨u0, rfl, hu0⟩
        have hagree_S1S2_w : w ∈ S1 ↔ w ∈ S2 := by
          by_contra hdiffw
          exact hpair S1 hS1 S2 hS2 (part u0) (part w) hwp.symm hdiff_S1S2 ⟨w, rfl, hdiffw⟩
        have hdiff_US2_w : ∃ y, part y = part w ∧ ¬ (y ∈ U ↔ y ∈ S2) :=
          ⟨w, rfl, fun h => hdiff (h.trans hagree_S1S2_w.symm)⟩
        have hagree_US1_u0 : u0 ∈ U ↔ u0 ∈ S1 := by
          by_contra hdiffu
          exact hpair U hU S1 hS1 (part w) (part u0) hwp ⟨w, rfl, hdiff⟩ ⟨u0, rfl, hdiffu⟩
        have hdiff_US2_u0 : ∃ x, part x = part u0 ∧ ¬ (x ∈ U ↔ x ∈ S2) :=
          ⟨u0, rfl, fun h => hu0 (hagree_US1_u0.symm.trans h)⟩
        exact hpair U hU S2 hS2 (part u0) (part w) hwp.symm hdiff_US2_u0 hdiff_US2_w
      exact (hagree_S1 S hS v hv).trans (hagree_S1 T hT v hv).symm
  have hcov_upper : ∀ (B : ℕ) (M : Finset O), M.card ≤ B →
      (F.filter (fun S => win M (test S))).card ≤ cap B := by
    intro B M hMB
    let Cov := F.filter (fun S => win M (test S))
    have hleF : Cov.card ≤ F.card := Finset.card_le_card (Finset.filter_subset _ _)
    let owner : Finset V → O := fun S =>
      if h : ∃ o ∈ M, src o (test S) = alpha (test S) then h.choose else fun _ => true
    have howner_mem : ∀ S ∈ Cov, owner S ∈ M := by
      intro S hS
      have hw : ∃ o ∈ M, src o (test S) = alpha (test S) := (Finset.mem_filter.mp hS).2
      dsimp [owner]; simp only [hw, ↓reduceDIte]; exact hw.choose_spec.1
    have howner_src : ∀ S ∈ Cov, src (owner S) (test S) = S.card := by
      intro S hS
      have hSF : S ∈ F := (Finset.mem_filter.mp hS).1
      have hw : ∃ o ∈ M, src o (test S) = alpha (test S) := (Finset.mem_filter.mp hS).2
      dsimp [owner]; simp only [hw, ↓reduceDIte]
      rw [hw.choose_spec.2, halpha_test S hSF]
    let bin : O → Finset (Finset V) := fun o => Cov.filter (fun S => owner S = o)
    have hbin_subF : ∀ o, bin o ⊆ F := fun o =>
      Finset.Subset.trans (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hbin_line : ∀ o, line (bin o) := by
      intro o
      apply horient_line (bin o) (hbin_subF o)
      refine ⟨o, fun S hS => ?_⟩
      have hSC : S ∈ Cov := (Finset.mem_filter.mp hS).1
      have hoEq : owner S = o := (Finset.mem_filter.mp hS).2
      rw [← hoEq]; exact howner_src S hSC
    have hbin_le2 : ∀ o, (bin o).card ≤ 2 := fun o => hline_le2 (bin o) (hbin_subF o) (hbin_line o)
    have hbin_disj : ∀ o1 o2 : O, o1 ≠ o2 → Disjoint (bin o1) (bin o2) := by
      intro o1 o2 hne
      rw [Finset.disjoint_left]
      intro S h1 h2
      have e1 : owner S = o1 := (Finset.mem_filter.mp h1).2
      have e2 : owner S = o2 := (Finset.mem_filter.mp h2).2
      exact hne (e1.symm.trans e2)
    have hCov_bi : Cov = M.biUnion bin := by
      ext S
      simp only [Finset.mem_biUnion, bin, Finset.mem_filter]
      constructor
      · intro hS; exact ⟨owner S, howner_mem S hS, hS, rfl⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    have hCov_sum : Cov.card = ∑ o ∈ M, (bin o).card := by
      rw [hCov_bi, Finset.card_biUnion]
      intro o1 _ o2 _ hne; exact hbin_disj o1 o2 hne
    have hle2B : Cov.card ≤ 2 * B := by
      have h1 : ∑ o ∈ M, (bin o).card ≤ ∑ _o ∈ M, 2 := Finset.sum_le_sum (fun o _ => hbin_le2 o)
      rw [Finset.sum_const] at h1
      have h2 : M.card • 2 = 2 * M.card := by rw [nsmul_eq_mul, Nat.cast_id]; omega
      omega
    let M2 := M.filter (fun o => (bin o).card = 2)
    let M1 := M.filter (fun o => (bin o).card ≠ 2)
    have hM_split : M.card = M2.card + M1.card := by
      have hdisj : Disjoint M2 M1 := by
        rw [Finset.disjoint_left]; intro o h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : M2 ∪ M1 = M := by
        ext o; simp only [M2, M1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hc : (bin o).card = 2; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hCov_split : Cov.card ≤ M.card + M2.card := by
      have hdisj : Disjoint M2 M1 := by
        rw [Finset.disjoint_left]; intro o h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : M2 ∪ M1 = M := by
        ext o; simp only [M2, M1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hc : (bin o).card = 2; exact Or.inl ⟨h, hc⟩; exact Or.inr ⟨h, hc⟩
      rw [hCov_sum, ← hunion, Finset.sum_union hdisj]
      have hs2 : ∑ o ∈ M2, (bin o).card = 2 * M2.card := by
        have hEq : ∑ o ∈ M2, (bin o).card = ∑ _o ∈ M2, 2 :=
          Finset.sum_congr rfl (fun o ho => (Finset.mem_filter.mp ho).2)
        rw [hEq, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]; omega
      have hs1 : ∑ o ∈ M1, (bin o).card ≤ M1.card := by
        have hle1 : ∑ o ∈ M1, (bin o).card ≤ ∑ _o ∈ M1, 1 := Finset.sum_le_sum (fun o ho => by
          have h2 := hbin_le2 o
          have hne := (Finset.mem_filter.mp ho).2
          omega)
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hle1
        exact hle1
      rw [hunion]
      omega
    have hex_pair : ∀ o ∈ M2, ∃ x y : X, x ≠ y ∧ bin o = {x.val, y.val} := by
      intro o ho
      have hc2 : (bin o).card = 2 := (Finset.mem_filter.mp ho).2
      obtain ⟨S1, S2, hne, hEq⟩ := Finset.card_eq_two.mp hc2
      have hS1F : S1 ∈ F := hbin_subF o (by rw [hEq]; simp)
      have hS2F : S2 ∈ F := hbin_subF o (by rw [hEq]; simp)
      exact ⟨⟨S1, hS1F⟩, ⟨S2, hS2F⟩, fun h => hne (congrArg Subtype.val h), hEq⟩
    let eOf : O → X × X := fun o =>
      if h : o ∈ M2 then ((hex_pair o h).choose, (hex_pair o h).choose_spec.choose)
      else (⟨hFne.choose, hFne.choose_spec⟩, ⟨hFne.choose, hFne.choose_spec⟩)
    have heOf_spec : ∀ o (ho : o ∈ M2),
        (eOf o).1 ≠ (eOf o).2 ∧ bin o = {(eOf o).1.val, (eOf o).2.val} := by
      intro o ho
      dsimp [eOf]; simp only [ho, ↓reduceDIte]
      exact (hex_pair o ho).choose_spec.choose_spec
    have heOf_inj : Set.InjOn eOf M2 := by
      intro o1 ho1 o2 ho2 heq
      by_contra hne
      have h1 : (eOf o1).1.val ∈ bin o1 := by rw [(heOf_spec o1 ho1).2]; simp
      have h2 : (eOf o1).1.val ∈ bin o2 := by rw [heq, (heOf_spec o2 ho2).2]; simp
      exact Finset.disjoint_left.mp (hbin_disj o1 o2 hne) h1 h2
    let Mmatch : Finset (X × X) := M2.image eOf
    have hMmatch_valid : matching Mmatch := by
      constructor
      · intro e he
        rcases Finset.mem_image.mp he with ⟨o, ho, rfl⟩
        obtain ⟨hne, hbinEq⟩ := heOf_spec o ho
        refine ⟨hne, ?_⟩
        rw [← hbinEq]; exact hbin_line o
      · intro e he f hf hne_ef
        rcases Finset.mem_image.mp he with ⟨o1, ho1, rfl⟩
        rcases Finset.mem_image.mp hf with ⟨o2, ho2, rfl⟩
        have hne_o : o1 ≠ o2 := fun h => hne_ef (by rw [h])
        have hd12 := hbin_disj o1 o2 hne_o
        have h11 : (eOf o1).1.val ∈ bin o1 := by rw [(heOf_spec o1 ho1).2]; simp
        have h12 : (eOf o1).2.val ∈ bin o1 := by rw [(heOf_spec o1 ho1).2]; simp
        have h21 : (eOf o2).1.val ∈ bin o2 := by rw [(heOf_spec o2 ho2).2]; simp
        have h22 : (eOf o2).2.val ∈ bin o2 := by rw [(heOf_spec o2 ho2).2]; simp
        refine ⟨fun h => Finset.disjoint_left.mp hd12 h11 (by rw [h]; exact h21),
                fun h => Finset.disjoint_left.mp hd12 h11 (by rw [h]; exact h22),
                fun h => Finset.disjoint_left.mp hd12 h12 (by rw [h]; exact h21),
                fun h => Finset.disjoint_left.mp hd12 h12 (by rw [h]; exact h22)⟩
    have hM2_le_nu : M2.card ≤ nu := by
      have hcard : Mmatch.card = M2.card := Finset.card_image_of_injOn heOf_inj
      rw [← hcard]
      exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ Mmatch, hMmatch_valid⟩)
    dsimp only [cap, Cov] at hleF hle2B hCov_split ⊢
    omega
  have hex_opt_family : ∀ B : ℕ, ∃ D : Finset (Finset X),
      D.card ≤ B ∧
      (∀ C ∈ D, (∃ x : X, C = {x}) ∨ (∃ x y : X, adj x y ∧ C = {x, y})) ∧
      (D.biUnion id).card = cap B := by
    intro B
    have hmatch_ne : ((Finset.univ : Finset (Finset (X × X))).filter matching).Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, ?_, ?_⟩⟩
      · intro e he; exact False.elim (Finset.notMem_empty e he)
      · intro e he; exact False.elim (Finset.notMem_empty e he)
    obtain ⟨Mmax, hMmax_mem, hMmax_card⟩ := Finset.exists_mem_eq_sup _ hmatch_ne Finset.card
    have hMmax : matching Mmax := (Finset.mem_filter.mp hMmax_mem).2
    have hnu_eq : Mmax.card = nu := hMmax_card.symm
    let k := min B nu
    have hk_le : k ≤ Mmax.card := by omega
    obtain ⟨Msub, hMsub_sub, hMsub_card⟩ := Finset.exists_subset_card_eq hk_le
    have hMsub : matching Msub := ⟨fun e he => hMmax.1 e (hMsub_sub he),
      fun e he f hf hne => hMmax.2 e (hMsub_sub he) f (hMsub_sub hf) hne⟩
    let Upairs : Finset X := Msub.biUnion (fun e => ({e.1, e.2} : Finset X))
    have hUpairs_card : Upairs.card = 2 * k := by
      rw [Finset.card_biUnion]
      · have h2 : ∀ e ∈ Msub, ({e.1, e.2} : Finset X).card = 2 := by
          intro e he
          exact Finset.card_pair (hMsub.1 e he).1
        rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        omega
      · intro e he f hf hne
        have hdis := hMsub.2 e he f hf hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · exact hdis.1 h
        · exact hdis.2.1 h
        · exact hdis.2.2.1 h
        · exact hdis.2.2.2 h
    have hXcard : Fintype.card X = F.card := Fintype.card_coe F
    have hUpairs_leF : 2 * k ≤ F.card := by
      have := Finset.card_le_univ Upairs
      omega
    have h2k_le_cap : 2 * k ≤ cap B := by dsimp [cap, k]; omega
    let r := cap B - 2 * k
    have hr_le_rem : r ≤ ((Finset.univ : Finset X) \ Upairs).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hXcard]
      dsimp [r, cap]; omega
    obtain ⟨Using, hUsing_sub, hUsing_card⟩ := Finset.exists_subset_card_eq hr_le_rem
    have hdisj_PS : Disjoint Upairs Using := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (hUsing_sub hx2)).2 hx1
    let D : Finset (Finset X) :=
      (Msub.image (fun e => ({e.1, e.2} : Finset X))) ∪ (Using.image (fun x => ({x} : Finset X)))
    refine ⟨D, ?_, ?_, ?_⟩
    · have hu := Finset.card_union_le (Msub.image (fun e => ({e.1, e.2} : Finset X)))
        (Using.image (fun x => ({x} : Finset X)))
      have h1 : (Msub.image (fun e => ({e.1, e.2} : Finset X))).card ≤ k := by
        rw [← hMsub_card]; exact Finset.card_image_le
      have h2 : (Using.image (fun x => ({x} : Finset X))).card ≤ r := by
        rw [← hUsing_card]; exact Finset.card_image_le
      have hkr : k + r ≤ B := by dsimp [r, cap, k]; omega
      dsimp only [D]
      omega
    · intro C hC
      rcases Finset.mem_union.mp hC with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨e, he, rfl⟩
        exact Or.inr ⟨e.1, e.2, hMsub.1 e he, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩
        exact Or.inl ⟨x, rfl⟩
    · have hbi : D.biUnion id = Upairs ∪ Using := by
        ext x
        simp only [D, Upairs, Finset.mem_biUnion, id_eq, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨C, (⟨e, he, rfl⟩ | ⟨y, hy, rfl⟩), hxC⟩
          · exact Or.inl ⟨e, he, hxC⟩
          · rw [Finset.mem_singleton.mp hxC]; exact Or.inr hy
        · rintro (⟨e, he, hxe⟩ | hxU)
          · exact ⟨{e.1, e.2}, Or.inl ⟨e, he, rfl⟩, hxe⟩
          · exact ⟨{x}, Or.inr ⟨x, hxU, rfl⟩, Finset.mem_singleton_self x⟩
      rw [hbi, Finset.card_union_of_disjoint hdisj_PS, hUpairs_card, hUsing_card]
      dsimp [r]; omega
  have hrealize_family : ∀ (D : Finset (Finset X)),
      (∀ C ∈ D, (∃ x : X, C = {x}) ∨ (∃ x y : X, adj x y ∧ C = {x, y})) →
      ∃ M : Finset O, M.card ≤ D.card ∧
        ∀ x ∈ D.biUnion id, ∀ A : Finset Edge, ind A x.val → x.val.card = alpha A → win M A := by
    intro D hD
    have hCline : ∀ C ∈ D, line (C.image Subtype.val) := by
      intro C hC
      rcases hD C hC with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
      · refine ⟨⟨0, hd⟩, fun S hS T hT v _ => ?_⟩
        simp only [Finset.image_singleton, Finset.mem_singleton] at hS hT
        rw [hS, hT]
      · have himg : ({x, y} : Finset X).image Subtype.val = {x.val, y.val} := by
          ext S; simp
        rw [himg]; exact hxy.2
    let pickO : Finset X → O := fun C =>
      if h : line (C.image Subtype.val) then (hline_orient (C.image Subtype.val) h).choose else fun _ => true
    refine ⟨D.image pickO, Finset.card_image_le, fun x hx A hindA hcardA => ?_⟩
    rcases Finset.mem_biUnion.mp hx with ⟨C, hCD, hxC⟩
    have hlC : line (C.image Subtype.val) := hCline C hCD
    refine ⟨pickO C, Finset.mem_image_of_mem _ hCD, ?_⟩
    dsimp [pickO]; simp only [hlC, ↓reduceDIte]
    exact (hline_orient (C.image Subtype.val) hlC).choose_spec x.val (Finset.mem_image_of_mem _ hxC) A hindA hcardA
  have hpart1 : ∀ B : ℕ, IsGreatest {z : ℕ | ∃ M : Finset O, M.card ≤ B ∧
      z = (F.filter (fun S => win M (test S))).card} (cap B) := by
    intro B
    refine ⟨?_, ?_⟩
    · obtain ⟨D, hDB, hDspec, hDcard⟩ := hex_opt_family B
      obtain ⟨M, hMD, hMwin⟩ := hrealize_family D hDspec
      have hMB : M.card ≤ B := le_trans hMD hDB
      refine ⟨M, hMB, ?_⟩
      have hle : (F.filter (fun S => win M (test S))).card ≤ cap B := hcov_upper B M hMB
      have hge : cap B ≤ (F.filter (fun S => win M (test S))).card := by
        rw [← hDcard]
        have himg_sub : (D.biUnion id).image Subtype.val ⊆ F.filter (fun S => win M (test S)) := by
          intro S hS
          rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
          refine Finset.mem_filter.mpr ⟨x.2, ?_⟩
          exact hMwin x hx (test x.val) (fun e he => (Finset.mem_filter.mp he).2) (halpha_test x.val x.2).symm
        have hinj : Function.Injective (Subtype.val : X → Finset V) := Subtype.val_injective
        rw [← Finset.card_image_of_injective (D.biUnion id) hinj]
        exact Finset.card_le_card himg_sub
      omega
    · rintro z ⟨M, hMB, rfl⟩
      exact hcov_upper B M hMB
  refine ⟨hpart1, fun htrans B => ?_⟩
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  have hFposQ : (0 : ℚ) < (F.card : ℚ) := by exact_mod_cast hFpos
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hDB, hDspec, hDcard⟩ := hex_opt_family B
    let CovX : Finset X := D.biUnion id
    let G : Finset (Equiv.Perm X) :=
      Finset.univ.filter (fun g : Equiv.Perm X => ∀ a b : X, adj (g a) (g b) ↔ adj a b)
    have h1G : (1 : Equiv.Perm X) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => Iff.rfl⟩
    have hGpos : 0 < G.card := Finset.card_pos.mpr ⟨1, h1G⟩
    have hmulG : ∀ g h : Equiv.Perm X, g ∈ G → h ∈ G → g * h ∈ G := by
      intro g h hg hh
      have hg' := (Finset.mem_filter.mp hg).2
      have hh' := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
      change adj (g (h a)) (g (h b)) ↔ adj a b
      exact (hg' (h a) (h b)).trans (hh' a b)
    have hinvG : ∀ g : Equiv.Perm X, g ∈ G → g⁻¹ ∈ G := by
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b => ?_⟩
      have h1 := hg' (g⁻¹ a) (g⁻¹ b)
      have ha : g (g⁻¹ a) = a := g.apply_symm_apply a
      have hb : g (g⁻¹ b) = b := g.apply_symm_apply b
      rw [ha, hb] at h1
      exact h1.symm
    have hmenu_g : ∀ g ∈ G, ∃ M : Finset O, M.card ≤ B ∧
        ∀ x ∈ CovX, ∀ A : Finset Edge, ind A (g x).val → (g x).val.card = alpha A → win M A := by
      intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      let Dg : Finset (Finset X) := D.image (fun C => C.image g)
      have hDg_spec : ∀ C ∈ Dg, (∃ x : X, C = {x}) ∨ (∃ x y : X, adj x y ∧ C = {x, y}) := by
        intro C hC
        rcases Finset.mem_image.mp hC with ⟨C0, hC0, rfl⟩
        rcases hDspec C0 hC0 with ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩
        · exact Or.inl ⟨g x, by simp⟩
        · refine Or.inr ⟨g x, g y, (hg' x y).mpr hxy, ?_⟩
          ext z; simp
      obtain ⟨M, hMDg, hMwin⟩ := hrealize_family Dg hDg_spec
      refine ⟨M, le_trans hMDg (le_trans Finset.card_image_le hDB), fun x hx A hindA hcardA => ?_⟩
      apply hMwin (g x) _ A hindA hcardA
      rcases Finset.mem_biUnion.mp hx with ⟨C0, hC0, hxC0⟩
      exact Finset.mem_biUnion.mpr ⟨C0.image g, Finset.mem_image_of_mem _ hC0, Finset.mem_image_of_mem _ hxC0⟩
    have hcnt_eq : ∀ y1 y2 : X,
        (G.filter (fun g => g⁻¹ y1 ∈ CovX)).card = (G.filter (fun g => g⁻¹ y2 ∈ CovX)).card := by
      intro y1 y2
      obtain ⟨f, hfy, hfadj⟩ := htrans y1 y2
      have hfG : f ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfadj⟩
      have hf_invG : f⁻¹ ∈ G := hinvG f hfG
      have hbi : G.filter (fun g => g⁻¹ y2 ∈ CovX) =
          (G.filter (fun g => g⁻¹ y1 ∈ CovX)).image (fun g => f * g) := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hhG, hhy2⟩
          refine ⟨f⁻¹ * h, ⟨hmulG f⁻¹ h hf_invG hhG, ?_⟩, ?_⟩
          · have hinv : (f⁻¹ * h)⁻¹ y1 = h⁻¹ y2 := by
              change h.symm (f y1) = h.symm y2
              rw [hfy]
            rw [hinv]; exact hhy2
          · simp
        · rintro ⟨g, ⟨hgG, hgy1⟩, rfl⟩
          refine ⟨hmulG f g hfG hgG, ?_⟩
          have hinv : (f * g)⁻¹ y2 = g⁻¹ y1 := by
            change g.symm (f.symm y2) = g.symm y1
            rw [← hfy, Equiv.symm_apply_apply]
          rw [hinv]; exact hgy1
      rw [hbi, Finset.card_image_of_injective _ (fun g1 g2 h => mul_left_cancel h)]
    let y0 : X := ⟨hFne.choose, hFne.choose_spec⟩
    let cnt := (G.filter (fun g => g⁻¹ y0 ∈ CovX)).card
    have hdouble : F.card * cnt = G.card * cap B := by
      have h1 : F.card * cnt = ∑ y : X, (G.filter (fun g => g⁻¹ y ∈ CovX)).card := by
        have hEq : ∑ y : X, (G.filter (fun g => g⁻¹ y ∈ CovX)).card = ∑ _y : X, cnt :=
          Finset.sum_congr rfl (fun y _ => hcnt_eq y y0)
        rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
      have h2 : ∑ y : X, (G.filter (fun g => g⁻¹ y ∈ CovX)).card =
          ∑ g ∈ G, (Finset.univ.filter (fun y : X => g⁻¹ y ∈ CovX)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      have h3 : ∀ g ∈ G, (Finset.univ.filter (fun y : X => g⁻¹ y ∈ CovX)).card = cap B := by
        intro g _
        have heq : Finset.univ.filter (fun y : X => g⁻¹ y ∈ CovX) = CovX.image g := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hy
            exact ⟨g⁻¹ y, hy, g.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            have : g⁻¹ (g x) = x := g.symm_apply_apply x
            rw [this]; exact hx
        rw [heq, Finset.card_image_of_injective _ g.injective, hDcard]
      rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have hGcard : Fintype.card {g : Equiv.Perm X // g ∈ G} = G.card := Fintype.card_coe G
    let eG : Fin G.card ≃ {g : Equiv.Perm X // g ∈ G} := (Fintype.equivFinOfCardEq hGcard).symm
    let menus : Fin G.card → Finset O := fun i => (hmenu_g (eG i).1 (eG i).2).choose
    refine ⟨G.card, hGpos, menus, fun i => (hmenu_g (eG i).1 (eG i).2).choose_spec.1, fun A hA => ?_⟩
    obtain ⟨S, hSF, hindA, hcardA⟩ := hA
    let y : X := ⟨S, hSF⟩
    have hcnt_le : cnt ≤ (Finset.univ.filter (fun i : Fin G.card => win (menus i) A)).card := by
      dsimp only [cnt]
      rw [← hcnt_eq y y0]
      let f : Fin G.card → Equiv.Perm X := fun i => (eG i).1
      have hsub : (G.filter (fun g => g⁻¹ y ∈ CovX)).card ≤
          (Finset.univ.filter (fun i : Fin G.card => (eG i).1⁻¹ y ∈ CovX)).card := by
        apply Finset.card_le_card_of_injOn (fun g =>
          if h : g ∈ G then eG.symm ⟨g, h⟩ else ⟨0, hGpos⟩)
        · intro g hg
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          simp only [hg.1, ↓reduceDIte, Equiv.apply_symm_apply]
          exact hg.2
        · intro g1 hg1 g2 hg2 heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hg1 hg2
          simp only [hg1.1, hg2.1, ↓reduceDIte] at heq
          exact congrArg Subtype.val (eG.symm.injective heq)
      have hwin_sub : Finset.univ.filter (fun i : Fin G.card => (eG i).1⁻¹ y ∈ CovX) ⊆
          Finset.univ.filter (fun i : Fin G.card => win (menus i) A) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hspec := (hmenu_g (eG i).1 (eG i).2).choose_spec.2
        have hgy : (eG i).1 ((eG i).1⁻¹ y) = y := (eG i).1.apply_symm_apply y
        have hres := hspec ((eG i).1⁻¹ y) hi A (by rw [hgy]; exact hindA) (by rw [hgy]; exact hcardA)
        exact hres
      exact le_trans hsub (Finset.card_le_card hwin_sub)
    have hdoubleQ : (F.card : ℚ) * (cnt : ℚ) = (G.card : ℚ) * (cap B : ℚ) := by
      exact_mod_cast hdouble
    have hcntQ : (cnt : ℚ) ≤ (((Finset.univ : Finset (Fin G.card)).filter (fun i => win (menus i) A)).card : ℚ) := by
      exact_mod_cast hcnt_le
    have hdiv_eq : (cap B : ℚ) / (F.card : ℚ) * (G.card : ℚ) = (cnt : ℚ) := by
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hFposQ)]
      linarith
    linarith
  · rintro p ⟨k, hkpos, menus, hmenusB, hwin⟩
    have hkposQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hkpos
    have hsum_le : ∑ S ∈ F, p * (k : ℚ) ≤
        ∑ S ∈ F, (((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) (test S))).card : ℚ) :=
      Finset.sum_le_sum (fun S hSF => hwin (test S) (hpromised_test S hSF))
    have hlhs : ∑ _S ∈ F, p * (k : ℚ) = (F.card : ℚ) * (p * (k : ℚ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hrhs_nat : ∑ S ∈ F, ((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) (test S))).card ≤
        k * cap B := by
      have hswap : ∑ S ∈ F, ((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) (test S))).card =
          ∑ i : Fin k, (F.filter (fun S => win (menus i) (test S))).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      have hle : ∑ i : Fin k, (F.filter (fun S => win (menus i) (test S))).card ≤ ∑ _i : Fin k, cap B :=
        Finset.sum_le_sum (fun i _ => hcov_upper B (menus i) (hmenusB i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hle
      exact hle
    have hcast_sum : ∀ (T : Finset (Finset V)) (g : Finset V → ℕ),
        ∑ S ∈ T, (g S : ℚ) = ((∑ S ∈ T, g S : ℕ) : ℚ) := by
      intro T g
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]
    have hrhsQ : ∑ S ∈ F, (((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) (test S))).card : ℚ) ≤
        (k : ℚ) * (cap B : ℚ) := by
      rw [hcast_sum]
      exact_mod_cast hrhs_nat
    have hineq : p * (F.card : ℚ) ≤ (cap B : ℚ) := by nlinarith
    exact (le_div_iff₀ hFposQ).mpr hineq

end PEqualNP.Outside.L_lib_2979_aux

theorem PEqualNP.Outside.L_lib_2979 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n d : Nat, 0 < d →
  ∀ (part : Fin n → Fin d) (rank : Fin d → Nat) (F : Finset (Finset (Fin n))),
  let V := Fin n
  let Edge := {v : V × V // part v.1 < part v.2}
  let O := Edge → Bool
  let shore := fun i => (Finset.univ : Finset V).filter (fun v => part v = i)
  let ind := fun (A : Finset Edge) (S : Finset V) =>
    ∀ e ∈ A, e.val.1 ∉ S ∨ e.val.2 ∉ S
  let alpha := fun (A : Finset Edge) =>
    ((Finset.univ : Finset (Finset V)).filter (ind A)).sup Finset.card
  let test := fun (S : Finset V) =>
    (Finset.univ : Finset Edge).filter (fun e => e.val.1 ∉ S ∨ e.val.2 ∉ S)
  let src := fun (o : O) (A : Finset Edge) =>
    n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
  let line := fun (C : Finset (Finset V)) =>
    ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
  let promised := fun (A : Finset Edge) => ∃ S ∈ F, ind A S ∧ S.card = alpha A
  (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore i).card = rank i ∧ (shore i).card < S.card) →
  F.Nonempty → (∀ C : Finset (Finset V), C ⊆ F → line C → C.card ≤ 2) →
  let X := {S : Finset V // S ∈ F}
  let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
  let matching := fun (M : Finset (X × X)) =>
    (∀ e ∈ M, adj e.1 e.2) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
  let nu := ((Finset.univ : Finset (Finset (X × X))).filter matching).sup Finset.card
  let cap := fun B : Nat => min F.card (min (2*B) (B+nu))
  let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
  let trans := ∀ x y : X, ∃ f : X ≃ X, f x = y ∧ ∀ a b, adj (f a) (f b) ↔ adj a b
  (∀ B : Nat, IsGreatest {z : Nat | ∃ M : Finset O, M.card ≤ B ∧
    z = (F.filter (fun S => win M (test S))).card} (cap B)) ∧
  (trans → ∀ B : Nat,
    IsGreatest {p : ℚ | ∃ k : Nat, 0 < k ∧ ∃ menus : Fin k → Finset O,
      (∀ i, (menus i).card ≤ B) ∧ ∀ A, promised A →
        p * (k : ℚ) ≤ (((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card : ℚ)}
      ((cap B : ℚ) / (F.card : ℚ))) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n d hd part rank F V Edge O shore ind alpha test src line promised hF hFne hline2
    X adj matching nu cap win trans
  dsimp only [V, Edge, O, shore, ind, alpha, test, src, line, promised, X, adj, matching, nu, cap, win, trans] at hF hline2 ⊢
  have hmain := PEqualNP.Outside.L_lib_2979_aux.main_thm n d hd part rank F
    (fun S hS i => by convert hF S hS i) hFne hline2
  dsimp only at hmain
  refine ⟨fun B => ?_, fun htr B => ?_⟩
  · have h1 := hmain.1 B
    refine ⟨?_, ?_⟩
    · obtain ⟨M, hMB, hEq⟩ := h1.1
      exact ⟨M, hMB, by convert hEq⟩
    · rintro z ⟨M, hMB, rfl⟩
      have hle := h1.2 ⟨M, hMB, rfl⟩
      convert hle
  · have h2 := hmain.2 (by
      intro x y
      obtain ⟨f, hfx, hfadj⟩ := htr x y
      exact ⟨f, hfx, fun a b => by convert hfadj a b⟩) B
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hkpos, menus, hmenusB, hwin⟩ := h2.1
      refine ⟨k, hkpos, menus, hmenusB, fun A hA => ?_⟩
      have hw := hwin A (by
        rcases hA with ⟨S, hSF, hindA, hcardA⟩
        exact ⟨S, hSF, hindA, by convert hcardA⟩)
      convert hw
    · rintro p ⟨k, hkpos, menus, hmenusB, hwin⟩
      have h2ub := h2.2
      have hle := h2ub (a := p) ⟨k, hkpos, menus, hmenusB, fun A hA => by
        have hw := hwin A (by
          rcases hA with ⟨S, hSF, hindA, hcardA⟩
          exact ⟨S, hSF, hindA, by convert hcardA⟩)
        convert hw⟩
      convert hle
