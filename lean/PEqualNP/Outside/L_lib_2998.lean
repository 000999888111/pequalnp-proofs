import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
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
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Convert
import Mathlib.Tactic.CongrExclamation

-- Orientation/test correspondence adapted from public PR #66873, commit a39f560.
namespace PEqualNP.Outside.L_lib_2998
open Classical in
private lemma graphTools (n d : ℕ) (hd : 0 < d)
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
    let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
    (∀ S ∈ F, ind (test S) S ∧ alpha (test S) = S.card) ∧
    (∀ (M : Finset O) (U : Finset X), (∀ x ∈ U, win M (test x.val)) →
      ∃ P : Finset (X × X), matching P ∧ U.card ≤ M.card+P.card ∧
        ∀ e∈P,e.1∈U ∧ e.2∈U) ∧
    ∀ D : Finset (Finset X),
      (∀ C ∈ D, (∃ x : X, C={x}) ∨ ∃ x y : X, adj x y ∧ C={x,y}) →
      ∃ M : Finset O, M.card≤D.card ∧
        ∀ x∈D.biUnion id, ∀ A : Finset Edge, ind A x.val → x.val.card=alpha A → win M A := by
  intro V Edge O ind alpha test src line promised X adj matching win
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
  refine ⟨fun S h => ⟨fun e he => (Finset.mem_filter.mp he).2,halpha_test S h⟩,?_,?_⟩
  · intro M U hit
    let Cov : Finset (Finset V) := U.image Subtype.val
    have subF : Cov ⊆ F := by rintro S h; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h; exact x.property
    have winCov (S) (hs : S∈Cov) : win M (test S) := by
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      exact hit x hx
    let owner : Finset V → O := fun S =>
      if h : ∃ o ∈ M, src o (test S) = alpha (test S) then h.choose else fun _ => true
    have howner_mem : ∀ S ∈ Cov, owner S ∈ M := by
      intro S hS
      have hw : ∃ o ∈ M, src o (test S) = alpha (test S) := winCov S hS
      dsimp [owner]; simp only [hw, ↓reduceDIte]; exact hw.choose_spec.1
    have howner_src : ∀ S ∈ Cov, src (owner S) (test S) = S.card := by
      intro S hS
      have hSF : S ∈ F := subF hS
      have hw : ∃ o ∈ M, src o (test S) = alpha (test S) := winCov S hS
      dsimp [owner]; simp only [hw, ↓reduceDIte]
      rw [hw.choose_spec.2, halpha_test S hSF]
    let bin : O → Finset (Finset V) := fun o => Cov.filter (fun S => owner S = o)
    have hbin_subF : ∀ o, bin o ⊆ F := fun o =>
      Finset.Subset.trans (Finset.filter_subset _ _) subF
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
    have hc : Mmatch.card=M2.card := Finset.card_image_of_injOn heOf_inj
    have hu : Cov.card=U.card := Finset.card_image_of_injective U Subtype.val_injective
    refine ⟨Mmatch,hMmatch_valid,by omega,?_⟩
    intro e he
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp he
    have incl (x : X) (hx : x.val∈bin o) : x∈U := by
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (show x.val∈Cov from (Finset.mem_filter.mp hx).1)
      exact (Subtype.ext eq : y=x) ▸ hy
    exact ⟨incl _ (by rw [(heOf_spec o ho).2]; simp), incl _ (by rw [(heOf_spec o ho).2]; simp)⟩
  ·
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

namespace Equitable
open Finset SimpleGraph
private theorem connectedGap {W : Type} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (connected : G.Connected) (red : W → Bool)
    (apart : ∀ a b, G.Adj a b → red a ≠ red b) (deg : ∀ a, G.degree a ≤ 2) :
    (univ.filter (fun a => red a = true)).card ≤ (univ.filter (fun a => red a = false)).card + 1 := by
  classical
  let A := univ.filter (fun a => red a = true)
  let B := univ.filter (fun a => red a = false)
  have bip : G.IsBipartiteWith (A : Set W) (B : Set W) := by
    constructor
    · rw [Set.disjoint_left]
      intro a ha hb
      simp [A] at ha
      simp [B,ha] at hb
    · intro a b h
      have ne := apart a b h
      cases aa : red a <;> cases bb : red b <;> simp_all [A,B]
  have coverage : A ∪ B = univ := by
    ext a
    cases h : red a <;> simp [A,B,h]
  have ab : Disjoint A B := Finset.disjoint_coe.mp bip.disjoint
  have count := Finset.card_union_of_disjoint ab
  rw [coverage,Finset.card_univ] at count
  have ed := G.isBipartiteWith_sum_degrees_eq_card_edges' bip
  have es : G.edgeFinset.card ≤ B.card*2 := by
    rw [←ed]
    simpa using (Finset.sum_le_sum (s:=B) (g:=fun _ => 2) (fun a _ => deg a))
  have cg := connected.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,←G.edgeFinset_card] at cg
  change A.card ≤ B.card + 1
  omega

private theorem degreeFromSlots {W V : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (members : W → Finset V) (size : ∀ t, (members t).card ≤ 2)
    (hit : ∀ u v, G.Adj u v → ∃ x, x ∈ members u ∧ x ∈ members v)
    (uncrowded : ∀ u a b, G.Adj u a → G.Adj u b → a≠b → Disjoint (members a) (members b)) :
    ∀ u, G.degree u ≤ 2 := by
  classical
  intro u
  let choose (v : G.neighborSet u) := (hit u v.val v.property).choose
  let send (v : G.neighborSet u) : ↥(members u) :=
    ⟨choose v,(hit u v.val v.property).choose_spec.1⟩
  have inj : Function.Injective send := by
    intro a b eq
    by_contra ne
    have dis := uncrowded u a.val b.val a.property b.property (fun he => ne (Subtype.ext he))
    have v1 := (hit u a.val a.property).choose_spec.2
    have eqv := congrArg Subtype.val eq
    have v2 := (hit u b.val b.property).choose_spec.2
    change choose a=choose b at eqv
    change choose b ∈ members b.val at v2
    rw [←eqv] at v2
    exact Finset.disjoint_left.mp dis v1 v2
  have bound := Fintype.card_le_of_injective send inj
  rw [←SimpleGraph.card_neighborSet_eq_degree]
  exact bound.trans (by simpa using size u)


private theorem heavyBlock {W V : Type} [Fintype W] (red : W → Bool)
    (members : W → Finset V) (size : ∀ t, (members t).card ≤ 2)
    (proper : ∀ a b, a ≠ b → red a = red b → Disjoint (members a) (members b))
    (heavy : (univ.filter (fun a => red a = false)).card < (univ.filter (fun a => red a = true)).card) :
    ∃ block : Finset W,
      (block.filter (fun a => red a = true)).card = (block.filter (fun a => red a = false)).card+1 ∧
      ∀ a b, red a ≠ red b → ¬Disjoint (members a) (members b) → (a ∈ block ↔ b ∈ block) := by
  classical
  let G : SimpleGraph W :=
    { Adj := fun a b => red a ≠ red b ∧ ¬ Disjoint (members a) (members b)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun d => h.2 d.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  letI := Fintype.ofFinite G.ConnectedComponent
  let cell (C : G.ConnectedComponent) := univ.filter (fun a => G.connectedComponentMk a=C)
  let mass (C : G.ConnectedComponent) (color : Bool) := ((cell C).filter (fun a => red a=color)).card
  have sum (color : Bool) : ∑ C, mass C color = (univ.filter (fun a => red a=color)).card := by
    let S := univ.filter (fun a => red a=color)
    have h := Finset.card_eq_sum_card_fiberwise (s:=S) (t:=univ) (f:=G.connectedComponentMk)
      (fun a _ => Finset.mem_univ _)
    simpa [mass,cell,S,Finset.filter_filter,and_comm] using h.symm
  have existsC : ∃ C, mass C false < mass C true := by
    by_contra! h
    have bad := Finset.sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum,sum] at bad
    omega
  obtain ⟨C,good⟩ := existsC
  letI := Fintype.ofFinite ↥C
  let H := C.toSimpleGraph
  let sub (a : C) := members a.val
  have degree := degreeFromSlots H sub (fun a => size a.val)
    (by
      intro u v adj
      change G.Adj u.val v.val at adj
      exact Finset.not_disjoint_iff.mp adj.2)
    (by
      intro u a b ha hb ne
      change G.Adj u.val a.val at ha
      change G.Adj u.val b.val at hb
      apply proper a.val b.val (fun eq => ne (Subtype.ext eq))
      have ha' := ha.1
      have hb' := hb.1
      cases hu : red u.val <;> cases aa : red a.val <;> cases bb : red b.val <;> simp_all)
  have gap := connectedGap H C.connected_toSimpleGraph (fun u => red u.val)
    (fun a b (adj : G.Adj a.val b.val) => adj.1) degree
  have counts (color : Bool) : (univ.filter (fun u : C => red u.val = color)).card = mass C color := by
    apply Finset.card_bij (fun u _ => u.val)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,u.property⟩,(Finset.mem_filter.mp hu).2⟩
    · intro u _ v _ eq; exact Subtype.ext eq
    · intro u hu
      obtain ⟨hc,col⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u,(Finset.mem_filter.mp hc).2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,col⟩,rfl⟩
  rw [counts,counts] at gap
  refine ⟨cell C,show mass C true=mass C false+1 by omega,?_⟩
  intro a b ne conflict
  have eq := C.mem_supp_congr_adj (show G.Adj a b from ⟨ne,conflict⟩)
  simpa [cell,SimpleGraph.ConnectedComponent.mem_supp_iff] using eq

private def rowSet {T : Type} [Fintype T] {k : Nat} (c : T → Fin k) (i : Fin k) :=
  Finset.univ.filter (fun u => c u=i)

private theorem coloredBlock {T V : Type} [Fintype T] {k : Nat}
    (members : T → Finset V) (size : ∀ x, (members x).card ≤ 2)
    (c : T → Fin k) (pr : ∀ a b, a ≠ b → c a=c b → Disjoint (members a) (members b))
    (i j : Fin k) (ij : i≠j) (lt : (rowSet c j).card < (rowSet c i).card) :
    ∃ S : Finset T,
      (S.filter (fun t => c t=i)).card = (S.filter (fun t => c t=j)).card+1 ∧
      (∀ a b, c a=i → c b=j → ¬Disjoint (members a) (members b) → (a∈S ↔ b∈S)) := by
  classical
  let W := {t : T // c t=i ∨ c t=j}
  let red (u : W) := decide (c u.val=i)
  have rtrue (a : W) : red a=true ↔ c a.val=i := by simp [red]
  have rfalse (a : W) : red a=false ↔ c a.val=j := by
    simp only [red,decide_eq_false_iff_not]
    rcases a.property with h|h <;> simp [h,ij,Ne.symm ij]
  have good {b : Bool} {v : Fin k} (cond : ∀ u : W, red u=b ↔ c u.val=v) (incl : v=i ∨ v=j) :
      (univ.filter (fun u : W => red u=b)).card = (rowSet c v).card := by
    apply Finset.card_bij (fun u _ => u.val)
    · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cond u).mp (Finset.mem_filter.mp hu).2⟩
    · intro u _ t _ h; exact Subtype.ext h
    · intro t ht
      have h := (Finset.mem_filter.mp ht).2
      let u : W := ⟨t,by change c t=i ∨ c t=j; simpa only [h] using incl⟩
      exact ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(cond _).mpr h⟩,rfl⟩
  obtain ⟨D,gap,closed⟩ := heavyBlock red (fun u => members u.val) (fun u => size _)
    (by
      intro u v ne eq
      apply pr _ _ (fun h => ne (Subtype.ext h))
      cases h : red u with
      | true => exact ((rtrue _).mp h).trans ((rtrue _).mp (eq.symm.trans h)).symm
      | false => exact ((rfalse _).mp h).trans ((rfalse _).mp (eq.symm.trans h)).symm)
    (by rw [good rfalse (Or.inr rfl),good rtrue (Or.inl rfl)]; exact lt)
  let emb : W ↪ T := ⟨Subtype.val,Subtype.val_injective⟩
  have num {b : Bool} {v : Fin k} (cond : ∀ u : W, red u=b ↔ c u.val=v) :
      ((D.map emb).filter (fun t => c t=v)).card = (D.filter (fun u => red u=b)).card := by
    rw [Finset.filter_map,Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro u _
    exact (cond u).symm
  refine ⟨D.map emb,by rw [num rtrue,num rfalse,gap],?_⟩
  intro a b hi hj hit
  let u : W := ⟨a,Or.inl hi⟩
  let v : W := ⟨b,Or.inr hj⟩
  have nu : red u=true := (rtrue _).mpr hi
  have nv : red v=false := (rfalse _).mpr hj
  have edge := closed u v (by simp [nu,nv]) hit
  have pulled (x : W) : x.val ∈ D.map emb ↔ x ∈ D := Finset.mem_map' (f:=emb)
  exact (pulled u).trans (edge.trans (pulled v).symm)

private theorem trade {T V : Type} [Fintype T] {k : Nat} (members : T → Finset V)
    (size : ∀ x, (members x).card ≤ 2) (c : T → Fin k)
    (pr : ∀ a b, a ≠ b → c a=c b → Disjoint (members a) (members b))
    (i j : Fin k) (ij : i≠j) (lt : (rowSet c j).card < (rowSet c i).card) :
    ∃ c' : T → Fin k,
      (∀ a b, a≠b → c' a=c' b → Disjoint (members a) (members b)) ∧
      (rowSet c' i).card+1 = (rowSet c i).card ∧
      (rowSet c' j).card = (rowSet c j).card+1 ∧
      ∀ r, r≠i → r≠j → rowSet c' r = rowSet c r := by
  classical
  obtain ⟨S,gap,closed⟩ := coloredBlock members size c pr i j ij lt
  let p := Equiv.swap i j
  let c' (a : T) := if a ∈ S then p (c a) else c a
  have single {a b : T} (ne : a≠b) (ha : a ∈ S) (hb : b ∉ S) (eq : p (c a)=c b) :
      Disjoint (members a) (members b) := by
    by_contra bad
    by_cases ai : c a=i
    · have bj : c b=j := by simpa [p,ai] using eq.symm
      exact hb ((closed _ _ ai bj bad).mp ha)
    by_cases aj : c a=j
    · have bi : c b=i := by simpa [p,aj] using eq.symm
      exact hb ((closed b a bi aj (fun d => bad d.symm)).mpr ha)
    exact bad (pr _ _ ne (by simpa [p,Equiv.swap_apply_of_ne_of_ne ai aj] using eq))
  have stable : ∀ a b, a≠b → c' a=c' b → Disjoint (members a) (members b) := by
    intro a b ne he
    by_cases ha : a∈S <;> by_cases hb : b∈S <;> simp only [c',ha,hb,ite_true,ite_false] at he
    · exact pr _ _ ne (p.injective he)
    · exact single ne ha hb he
    · exact (single ne.symm hb ha he.symm).symm
    · exact pr _ _ ne he
  have count (f : T → Fin k) (r : Fin k) :
      (rowSet f r).card = (S.filter (fun t => f t=r)).card + (Sᶜ.filter (fun t => f t=r)).card := by
    unfold rowSet
    rw [←Finset.union_compl S,Finset.filter_union,Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun u hu hv => (Finset.mem_compl.mp (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hu).1)
  have left (r : Fin k) : S.filter (fun a => c' a=r) = S.filter (fun a => c a=p r) := by
    apply Finset.filter_congr
    intro a ha
    simp only [c',ha,ite_true]
    constructor
    · intro he; rw [←he]; simp [p]
    · intro he; rw [he]; simp [p]
  have right (r : Fin k) : Sᶜ.filter (fun a => c' a=r) = Sᶜ.filter (fun a => c a=r) := by
    apply Finset.filter_congr
    intro a ha
    simp [c',Finset.mem_compl.mp ha]
  refine ⟨c',stable,?_,?_,?_⟩
  · rw [count c',count c,left,right]
    simp only [p,Equiv.swap_apply_left]
    omega
  · rw [count c',count c,left,right]
    simp only [p,Equiv.swap_apply_right]
    omega
  · intro r hi hj
    ext a
    simp only [rowSet,mem_filter,mem_univ,true_and]
    by_cases ha : a∈S
    · simp only [c',ha,ite_true]
      have hr : p r=r := Equiv.swap_apply_of_ne_of_ne hi hj
      conv_lhs => rw [←hr]
      exact p.injective.eq_iff
    · simp [c',ha]

theorem balance {T V : Type} [Fintype T] {k B : Nat}
    (members : T → Finset V) (size : ∀ t, (members t).card ≤ 2) (c : T → Fin k)
    (pr : ∀ a b, a≠b → c a=c b → Disjoint (members a) (members b))
    (bound : Fintype.card T ≤ k*B) :
    ∃ d : T → Fin k, (∀ a b, a≠b → d a=d b → Disjoint (members a) (members b)) ∧
      ∀ r, (univ.filter (fun a => d a=r)).card ≤ B := by
  classical
  let cost (f : T → Fin k) := ∑ i, ((rowSet f i).card-B)
  let possible (m : Nat) := ∃ f : T → Fin k, (∀ a b, a≠b → f a=f b → Disjoint (members a) (members b)) ∧ cost f=m
  have start : ∃ m, possible m := ⟨cost c,c,pr,rfl⟩
  obtain ⟨f,hf,minimal⟩ := Nat.find_spec start
  refine ⟨f,hf,?_⟩
  intro i
  change (rowSet f i).card ≤ B
  by_contra! over
  have total : ∑ r, (rowSet f r).card = Fintype.card T := by
    simpa [rowSet] using (Finset.card_eq_sum_card_fiberwise (s:=(univ : Finset T)) (t:=univ) (f:=f) (fun _ _ => Finset.mem_univ _)).symm
  have under : ∃ j, (rowSet f j).card < B := by
    by_contra! no
    have strict := Finset.sum_lt_sum (s:=univ) (f:=fun _ : Fin k => B) (g:=fun r => (rowSet f r).card)
      (fun j _ => no j) ⟨i,Finset.mem_univ _,over⟩
    rw [total] at strict
    simp at strict
    omega
  obtain ⟨j,under⟩ := under
  have ne : i≠j := by rintro rfl; omega
  obtain ⟨g,hg,hi,hj,rest⟩ := trade members size f hf i j ne (by omega)
  have smaller : cost g < cost f := by
    apply Finset.sum_lt_sum
    · intro r _
      by_cases ri : r=i
      · subst r; omega
      by_cases rj : r=j
      · subst r; omega
      rw [rest _ ri rj]
    · exact ⟨i,Finset.mem_univ _,by omega⟩
  have lo := Nat.find_min' start (show possible (cost g) from ⟨g,hg,rfl⟩)
  omega


end Equitable
open Finset
open scoped Classical

private noncomputable def seedsOf {I X : Type} [Fintype I] (rows : I → Finset X) (x : X) :=
  Finset.univ.filter (fun i => x∈rows i)

private theorem tally {I X : Type} [Fintype I] [Fintype X] (rows : I → Finset X) :
    ∑ i,(rows i).card = ∑ x,(seedsOf rows x).card := by
  classical
  calc
    _ = ∑ i, ∑ x : X, (if x ∈ rows i then 1 else 0 : Nat) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.card_filter]
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [seedsOf,Finset.card_filter]

private def ValidPairs {X : Type} (adj : X→X→Prop) (P : Finset (X×X)) :=
  (∀ e∈P, adj e.1 e.2) ∧ ∀ e∈P, ∀ f∈P, e≠f →
    e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2

private def ends {X : Type} [DecidableEq X] (e : X×X) : Finset X := {e.1,e.2}

private noncomputable def used {I X : Type} [Fintype I] (P : I→Finset (X×X)) (x : X) :=
  Finset.univ.filter (fun i => ∃ e∈P i, e.1=x ∨ e.2=x)

private theorem selectPairs {X O : Type} [Fintype X] {k B : Nat} (adj : X→X→Prop)
    (win : Finset O → X → Prop) (demand : X → Nat)
    (localRow : ∀ (M : Finset O) (U : Finset X), (∀ x∈U,win M x) → ∃ P, ValidPairs adj P ∧
      U.card≤M.card+P.card ∧ ∀ e∈P,e.1∈U ∧ e.2∈U)
    (menus : Fin k → Finset O) (mb : ∀ i,(menus i).card≤B)
    (success : ∀ x, demand x≤(Finset.univ.filter (fun i=>win (menus i) x)).card) :
    ∃ P : Fin k → Finset (X×X), (∀ i, ValidPairs adj (P i)) ∧
      (∀ x,(used P x).card≤demand x) ∧ ∑ x,demand x≤k*B+∑ i,(P i).card := by
  classical
  choose chosen sub size using fun x => Finset.exists_subset_card_eq (success x)
  let row (i : Fin k) := Finset.univ.filter (fun x : X => i∈chosen x)
  have mem (i : Fin k) (x : X) : x∈row i ↔ i∈chosen x := by simp [row]
  have tall (x : X) : seedsOf row x=chosen x := by ext i; simp [seedsOf,mem]
  have ok (i : Fin k) (x : X) (hx : x∈row i) : win (menus i) x :=
    (Finset.mem_filter.mp (sub x ((mem i x).mp hx))).2
  choose P valid cap inc using fun i => localRow (menus i) (row i) (ok i)
  refine ⟨P,valid,?_,?_⟩
  · intro x
    rw [←size x]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨e,he,h|h⟩ := (Finset.mem_filter.mp hi).2
    · exact (mem i x).mp (h ▸ (inc i e he).1)
    · exact (mem i x).mp (h ▸ (inc i e he).2)
  · calc
      ∑ x,demand x = ∑ i,(row i).card := by rw [tally]; simp only [tall,size]
      _ ≤ ∑ i,(B+(P i).card) := Finset.sum_le_sum fun i _ =>
        (cap i).trans (Nat.add_le_add_right (mb i) _)
      _ = _ := by simp [Finset.sum_add_distrib]

private theorem ends_disjoint {X : Type} {adj : X→X→Prop} {E : Finset (X×X)}
    (valid : ValidPairs adj E) {e f : X×X} (he : e∈E) (hf : f∈E) (hne : e≠f) :
    Disjoint (ends e) (ends f) := by
  classical
  obtain ⟨a,b,c,d⟩ := valid.2 e he f hf hne
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [ends,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with he|hf <;> contradiction

private abbrev Token {k : Nat} {X : Type} (P : Fin k→Finset (X×X)) (one : Fin k→Finset X) :=
  (i : Fin k) × ((↥(P i)) ⊕ (↥(one i)))

private noncomputable def members {X : Type} {k : Nat} {P : Fin k→Finset (X×X)}
    {one : Fin k→Finset X} : Token P one → Finset X
  | ⟨_,.inl e⟩ => ends e.val
  | ⟨_,.inr x⟩ => {x.val}

private def balancedType :=
  ∀ (T X : Type) [Fintype T] [Fintype X] (k B : Nat) (mem : T→Finset X)
    (old : T→Fin k), (∀ t,(mem t).card≤2) →
    (∀ a b, a≠b → old a=old b → Disjoint (mem a) (mem b)) →
    Fintype.card T≤k*B → ∃ c : T→Fin k,
      (∀ a b, a≠b → c a=c b → Disjoint (mem a) (mem b)) ∧
      ∀ i, (Finset.univ.filter (fun t=>c t=i)).card≤B

private theorem schedule {X : Type} [Fintype X] {k B : Nat} (bal : balancedType)
    (adj : X→X→Prop) (irr : ∀ x y, adj x y → x≠y)
    (demand : X → Nat) (dk : ∀ x,demand x≤k) (P : Fin k→Finset (X×X))
    (valid : ∀ i,ValidPairs adj (P i)) (quota : ∀ x,(used P x).card≤demand x)
    (budget : ∑ x,demand x≤k*B+∑ i,(P i).card) :
    ∃ D : Fin k→Finset (Finset X), (∀ i,(D i).card≤B) ∧
      (∀ i s, s∈D i → (∃ x : X,s={x}) ∨ ∃ x y,adj x y ∧ s={x,y}) ∧
      ∀ x, demand x≤(seedsOf (fun i=>(D i).biUnion id) x).card := by
  classical
  have pick (x : X) := Finset.exists_subsuperset_card_eq (Finset.subset_univ (used P x))
    (quota x) (show demand x ≤ (Finset.univ : Finset (Fin k)).card by simpa using dk x)
  choose seats incl _ sizes using pick
  let row (i : Fin k) := Finset.univ.filter (fun x : X => i∈seats x)
  let paired (i : Fin k) := (P i).biUnion ends
  let one (i : Fin k) := row i \ paired i
  have ep (i : Fin k) (x : X) : x∈paired i ↔ i∈used P x := by
    simp [paired,used,ends,eq_comm]
  have sub (i : Fin k) : paired i ⊆ row i := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,incl x ((ep i x).mp hx)⟩
  have card_pair (i : Fin k) : (paired i).card = 2*(P i).card := by
    unfold paired
    rw [Finset.card_biUnion (fun e he f hf hn => ends_disjoint (valid i) he hf hn)]
    calc
      ∑ e∈P i,(ends e).card = ∑ _e∈P i,2 := Finset.sum_congr rfl fun e he => by
        simp [ends,irr _ _ ((valid i).1 e he)]
      _ = _ := by simp [Nat.mul_comm]
  have card_row (i : Fin k) : (P i).card+(one i).card+(P i).card=(row i).card := by
    have h := Finset.card_sdiff_add_card_eq_card (sub i)
    change (one i).card+(paired i).card=(row i).card at h
    rw [card_pair] at h
    omega
  have tall (x : X) : seedsOf row x=seats x := by ext i; simp [seedsOf,row]
  let T := Token P one
  let mem : T → Finset X := members
  have count : Fintype.card T≤k*B := by
    have e : Fintype.card T=∑ i,((P i).card+(one i).card) := by
      simp only [T,Token,Fintype.card_sigma,Fintype.card_sum,Fintype.card_coe]
    have z : Fintype.card T+∑ i,(P i).card=∑ x,demand x := by
      rw [e,← Finset.sum_add_distrib]
      simp only [card_row,tally,tall,sizes]
    omega
  have small (t : T) : (mem t).card≤2 := by
    rcases t with ⟨i,e|x⟩
    · exact Finset.card_le_two
    · simp [mem,members]
  have free (i : Fin k) (x : one i) : x.val∉paired i := (Finset.mem_sdiff.mp x.property).2
  have pins (i : Fin k) (e : P i) : ends e.val⊆paired i := fun _ hx =>
    Finset.mem_biUnion.mpr ⟨e.val,e.property,hx⟩
  have sep (a b : T) (ne : a≠b) (eq : a.1=b.1) : Disjoint (mem a) (mem b) := by
    rcases a with ⟨i,e|x⟩ <;> rcases b with ⟨j,f|y⟩ <;> change i=j at eq <;> subst j
    · apply ends_disjoint (valid i) e.property f.property
      intro h
      exact ne (by have h' : e=f := Subtype.ext h; cases h';rfl)
    · apply Finset.disjoint_left.mpr
      intro z hz hz'
      have zy : z=y.val := Finset.mem_singleton.mp hz'
      exact free i y (zy ▸ pins i e hz)
    · apply Finset.disjoint_left.mpr
      intro z hz hz'
      have zx : z=x.val := Finset.mem_singleton.mp hz
      exact free i x (zx ▸ pins i f hz')
    · apply Finset.disjoint_left.mpr
      intro z hz hz'
      have xy : x=y := Subtype.ext ((Finset.mem_singleton.mp hz).symm.trans (Finset.mem_singleton.mp hz'))
      exact ne (by cases xy;rfl)
  obtain ⟨c,sep',cap⟩ := bal T X k B mem Sigma.fst small sep count
  let group (i : Fin k) := Finset.univ.filter (fun t : T => c t=i)
  let D (i : Fin k) := (group i).image mem
  refine ⟨D,fun i=> Finset.card_image_le.trans (cap i),?_,?_⟩
  · intro i s hs
    obtain ⟨⟨j,e|x⟩,_,rfl⟩ := Finset.mem_image.mp hs
    · exact Or.inr ⟨e.val.1,e.val.2,(valid j).1 _ e.property,rfl⟩
    · exact Or.inl ⟨x.val,rfl⟩
  · intro x
    let hits := Finset.univ.filter (fun t : T => x∈mem t)
    have enough : seats x ⊆ hits.image Sigma.fst := by
      intro i hi
      by_cases hp : x∈paired i
      · obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp hp
        let t : T := ⟨i,.inl ⟨e,he⟩⟩
        exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
      · have ho : x∈one i := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hp⟩
        let t : T := ⟨i,.inr ⟨x,ho⟩⟩
        exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton_self _⟩,rfl⟩
    have unique : Set.InjOn c hits := by
      intro a ha b hb eq
      by_contra ne
      exact Finset.disjoint_left.mp (sep' a b ne eq) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have covered : hits.image c ⊆ seedsOf (fun i => (D i).biUnion id) x := by
      intro i hi
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨mem t, Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩,(Finset.mem_filter.mp ht).2⟩⟩
    calc
      demand x = (seats x).card := (sizes _).symm
      _ ≤ (hits.image Sigma.fst).card := Finset.card_le_card enough
      _ ≤ hits.card := Finset.card_image_le
      _ = (hits.image c).card := (Finset.card_image_of_injOn unique).symm
      _ ≤ _ := Finset.card_le_card covered

private theorem normIte {α : Sort u} {p : Prop} [d : Decidable p] (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable p)]

private theorem normFilter {α : Type*} (p : α → Prop) [d : DecidablePred p] (s : Finset α) :
    @Finset.filter α p d s = @Finset.filter α p (fun a => Classical.propDecidable (p a)) s := by
  rw [Subsingleton.elim d (fun a => Classical.propDecidable (p a))]

private theorem normInsert {α : Type*} [d : DecidableEq α] (a : α) (s : Finset α) :
    @Insert.insert α (Finset α) (@Finset.instInsert α d) a s =
    @Insert.insert α (Finset α) (@Finset.instInsert α (fun x y=>Classical.propDecidable (x=y))) a s := by
  rw [Subsingleton.elim d (fun x y=>Classical.propDecidable (x=y))]

private theorem normImage {α β : Type*} [d : DecidableEq β] (f : α→β) (s : Finset α) :
    @Finset.image α β d f s = @Finset.image α β (fun x y=>Classical.propDecidable (x=y)) f s := by
  rw [Subsingleton.elim d (fun x y=>Classical.propDecidable (x=y))]

private theorem normUnion {α β : Type*} [d : DecidableEq β] (s : Finset α) (f : α→Finset β) :
    @Finset.biUnion α β d s f = @Finset.biUnion α β (fun x y=>Classical.propDecidable (x=y)) s f := by
  rw [Subsingleton.elim d (fun x y=>Classical.propDecidable (x=y))]

private theorem seedMem {I X : Type} [Fintype I] (rows : I→Finset X) {i x} (h : i∈seedsOf rows x) :
    x∈rows i := (Finset.mem_filter.mp h).2

private theorem fromBalance : balancedType := by
  intro T X _ _ k B mem c small sep bound
  obtain ⟨d,ok,cap⟩ := Equitable.balance mem small c sep bound
  exact ⟨d,ok,fun i=>by simpa only [normFilter] using cap i⟩

open Classical in
private lemma core (bal : balancedType) (n d : ℕ) (hd : 0 < d)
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
    let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
    ∀ k B : Nat, ∀ demand : X → Nat, (∀ x, demand x≤k) →
      ((∃ menus : Fin k → Finset O, (∀ i, (menus i).card≤B) ∧
        ∀ A (x : X), ind A x.val → x.val.card=alpha A →
          demand x ≤ (Finset.univ.filter (fun i=>win (menus i) A)).card) ↔
       ∃ P : Fin k → Finset (X×X), (∀ i,ValidPairs adj (P i)) ∧
         (∀ x,(used P x).card≤demand x) ∧
         ∑ x,demand x≤k*B+∑ i,(P i).card) := by
  intro V Edge O ind alpha test src line promised X adj matching win
  have tools := graphTools n d hd part rank F hF hFne hline_le2
  obtain ⟨testOK,localRow,realize⟩ := tools
  intro k B demand dk
  constructor
  · rintro ⟨menus,caps,good⟩
    have hits (x : X) := good (test x.val) x (testOK _ x.property).1 (testOK _ x.property).2.symm
    apply selectPairs adj (fun M x => win M (test x.val)) demand localRow menus caps
    intro x
    simpa only [normFilter] using hits x
  · rintro ⟨P,valid,quotas,size⟩
    obtain ⟨D,caps,shapes,counts⟩ := schedule bal adj (fun _ _ h=>h.1) demand dk P valid quotas size
    choose menus cost ok using fun i => realize (D i) (by simpa only [adj,line,normInsert] using shapes i)
    refine ⟨menus,fun i=>(cost i).trans (caps i),?_⟩
    intro A x hA score
    apply (counts x).trans
    apply Finset.card_le_card
    intro i hi
    have hx := seedMem _ hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,ok i x (by simpa only [normUnion] using hx) A hA score⟩

end PEqualNP.Outside.L_lib_2998

open PEqualNP.Outside.L_lib_2998 in
theorem PEqualNP.Outside.L_lib_2998 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  let src := fun (o : O) (A : Finset Edge) =>
    n - (A.image (fun e => if o e then e.val.1 else e.val.2)).card
  let line := fun (C : Finset (Finset V)) =>
    ∃ i : Fin d, ∀ S ∈ C, ∀ T ∈ C, ∀ v, part v ≠ i → (v ∈ S ↔ v ∈ T)
  (∀ S ∈ F, ∀ i : Fin d, (S ∩ shore i).card = rank i ∧ (shore i).card < S.card) →
  F.Nonempty → (∀ C : Finset (Finset V), C ⊆ F → line C → C.card ≤ 2) →
  let X := {S : Finset V // S ∈ F}
  let adj := fun (x y : X) => x ≠ y ∧ line {x.val, y.val}
  let win := fun (M : Finset O) (A : Finset Edge) => ∃ o ∈ M, src o A = alpha A
  ∀ k B : Nat, ∀ demand : X → Nat, (∀ x, demand x ≤ k) →
    ((∃ menus : Fin k → Finset O, (∀ i, (menus i).card ≤ B) ∧
      ∀ (A : Finset Edge) (x : X), ind A x.val → x.val.card = alpha A →
        demand x ≤ ((Finset.univ : Finset (Fin k)).filter (fun i => win (menus i) A)).card) ↔
    ∃ pairs : Fin k → Finset (X × X),
      (∀ i, (∀ e ∈ pairs i, adj e.1 e.2) ∧ ∀ e ∈ pairs i, ∀ f ∈ pairs i, e ≠ f →
        e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2) ∧
      (∀ x, ((Finset.univ : Finset (Fin k)).filter
        (fun i => ∃ e ∈ pairs i, e.1 = x ∨ e.2 = x)).card ≤ demand x) ∧
      (Finset.univ : Finset X).sum demand ≤ k*B + (Finset.univ : Finset (Fin k)).sum (fun i => (pairs i).card)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n d hd part rank F V Edge O shore ind alpha src line hF hFne hline X adj win k B demand dk
  have hf := core fromBalance n d hd part rank F (fun S hs i => by convert hF S hs i) hFne hline
  dsimp only at hf
  have result := hf k B demand dk
  simpa only [V,Edge,O,shore,ind,alpha,src,line,X,adj,win,ValidPairs,used,normIte,normFilter,normImage,normInsert] using result
