import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

namespace PEqualNP.Outside.L_lib_2977_aux

open Classical in
private lemma main_thm (n d : ℕ) (hd : 0 < d)
    (part : Fin n → Fin d) (rank : Fin d → ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, ∀ i : Fin d,
      (S ∩ (Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card = rank i ∧
      ((Finset.univ : Finset (Fin n)).filter (fun v => part v = i)).card < S.card) :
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
    (∀ C : Finset (Finset V), C ⊆ F →
      ((∃ o : O, ∀ S ∈ C, src o (test S) = S.card) ↔ line C)) ∧
    (∀ B : ℕ,
      (∃ M : Finset O, M.card ≤ B ∧ ∀ A, promised A → ∃ o ∈ M, src o A = alpha A) ↔
      ∃ D : Finset (Finset (Finset V)), D.card ≤ B ∧ (∀ C ∈ D, C ⊆ F ∧ line C) ∧
        ∀ S ∈ F, ∃ C ∈ D, S ∈ C) := by
  intro V Edge O ind alpha test src line promised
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
            · simp only [hp, ↓reduceIte] at h1; split_ifs at h1 <;> omega
          have hp2 : part e.val.2 = i := by
            dsimp [tier] at h2; by_cases hp : part e.val.2 = i
            · exact hp
            · simp only [hp, ↓reduceIte] at h2; split_ifs at h2 <;> omega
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
  have hpart1 : ∀ C : Finset (Finset V), C ⊆ F →
      ((∃ o : O, ∀ S ∈ C, src o (test S) = S.card) ↔ line C) := by
    intro C hCF
    constructor
    · rintro ⟨o, ho⟩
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
      · push_neg at hall
        obtain ⟨S1, hS1, S2, hS2, u0, hu0_raw⟩ := hall
        have hu0 : ¬ (u0 ∈ S1 ↔ u0 ∈ S2) := fun h => by
          rcases hu0_raw with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (h.mp h1)
          · exact h1 (h.mpr h2)
        refine ⟨part u0, fun S hS T hT v hv => ?_⟩
        have hagree_S1 : ∀ U ∈ C, ∀ w : V, part w ≠ part u0 → (w ∈ U ↔ w ∈ S1) := by
          intro U hU w hwp
          by_contra hdiff
          have hdiff_S1S2 : ∃ x, part x = part u0 ∧ ¬ (x ∈ S1 ↔ x ∈ S2) :=
            ⟨u0, rfl, hu0⟩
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
    · intro hline
      obtain ⟨o, ho⟩ := hline_orient C hline
      refine ⟨o, fun S hSC => ?_⟩
      have hSF := hCF hSC
      have hEq := ho S hSC (test S) (fun e he => (Finset.mem_filter.mp he).2) (halpha_test S hSF).symm
      rw [hEq, halpha_test S hSF]
  refine ⟨hpart1, fun B => ?_⟩
  constructor
  · rintro ⟨M, hMB, hMcov⟩
    let covOf : O → Finset (Finset V) := fun o => F.filter (fun S => src o (test S) = S.card)
    let D : Finset (Finset (Finset V)) := M.image covOf
    refine ⟨D, le_trans Finset.card_image_le hMB, ?_, ?_⟩
    · intro C hCD
      rcases Finset.mem_image.mp hCD with ⟨o, _, rfl⟩
      have hsub : covOf o ⊆ F := Finset.filter_subset _ _
      refine ⟨hsub, (hpart1 (covOf o) hsub).mp ?_⟩
      exact ⟨o, fun S hS => (Finset.mem_filter.mp hS).2⟩
    · intro S hSF
      obtain ⟨o, hoM, hsrco⟩ := hMcov (test S) (hpromised_test S hSF)
      rw [halpha_test S hSF] at hsrco
      exact ⟨covOf o, Finset.mem_image_of_mem _ hoM, Finset.mem_filter.mpr ⟨hSF, hsrco⟩⟩
  · rintro ⟨D, hDB, hDspec, hDcov⟩
    let pickO : Finset (Finset V) → O := fun C =>
      if h : line C then (hline_orient C h).choose else fun _ => true
    let M : Finset O := D.image pickO
    refine ⟨M, le_trans Finset.card_image_le hDB, ?_⟩
    intro A ⟨S, hSF, hindA, hcardA⟩
    obtain ⟨C, hCD, hSC⟩ := hDcov S hSF
    have hlineC : line C := (hDspec C hCD).2
    refine ⟨pickO C, Finset.mem_image_of_mem _ hCD, ?_⟩
    dsimp [pickO]
    simp only [hlineC, ↓reduceDIte]
    exact (hline_orient C hlineC).choose_spec S hSC A hindA hcardA

end PEqualNP.Outside.L_lib_2977_aux

theorem PEqualNP.Outside.L_lib_2977 :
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
  (∀ C : Finset (Finset V), C ⊆ F →
    ((∃ o : O, ∀ S ∈ C, src o (test S) = S.card) ↔ line C)) ∧
  (∀ B : Nat,
    (∃ M : Finset O, M.card ≤ B ∧ ∀ A, promised A → ∃ o ∈ M, src o A = alpha A) ↔
    ∃ D : Finset (Finset (Finset V)), D.card ≤ B ∧ (∀ C ∈ D, C ⊆ F ∧ line C) ∧
      ∀ S ∈ F, ∃ C ∈ D, S ∈ C) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n d hd part rank F V Edge O shore ind alpha test src line promised hF
  dsimp only [V, Edge, O, shore, ind, alpha, test, src, line, promised] at hF ⊢
  have hmain := PEqualNP.Outside.L_lib_2977_aux.main_thm n d hd part rank F (by
    intro S hS i; convert hF S hS i)
  dsimp only at hmain
  refine ⟨fun C hC => ?_, fun B => ?_⟩
  · refine Iff.trans ?_ (hmain.1 C hC)
    constructor
    · rintro ⟨o, ho⟩; exact ⟨o, fun S hS => by convert ho S hS⟩
    · rintro ⟨o, ho⟩; exact ⟨o, fun S hS => by convert ho S hS⟩
  · refine Iff.trans ?_ (hmain.2 B)
    constructor
    · rintro ⟨M, hM, hcov⟩
      refine ⟨M, hM, fun A hA => ?_⟩
      obtain ⟨o, hoM, hsrc⟩ := hcov A (by
        rcases hA with ⟨S, hSF, hindA, hcardA⟩
        exact ⟨S, hSF, hindA, by convert hcardA⟩)
      exact ⟨o, hoM, by convert hsrc⟩
    · rintro ⟨M, hM, hcov⟩
      refine ⟨M, hM, fun A hA => ?_⟩
      obtain ⟨o, hoM, hsrc⟩ := hcov A (by
        rcases hA with ⟨S, hSF, hindA, hcardA⟩
        exact ⟨S, hSF, hindA, by convert hcardA⟩)
      exact ⟨o, hoM, by convert hsrc⟩
