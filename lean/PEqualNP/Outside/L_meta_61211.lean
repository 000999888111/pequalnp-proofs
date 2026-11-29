import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_61211_aux

open Classical in
private lemma card_perm_maps_to_block {m t : ℕ} (ht : t ≤ m)
    (S T : Finset (Fin m)) (hT : T.card = t) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S)).card ≤
    t.factorial * (m - t).factorial := by
  by_cases hS : S.card = t
  · let Valid := Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
      Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S)
    let Sc : Finset (Fin m) := Finset.univ \ S
    let Tc : Finset (Fin m) := Finset.univ \ T
    have hSc : Sc.card = m - t := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) S
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      dsimp [Sc]; omega
    have hTc : Tc.card = m - t := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) T
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this
      dsimp [Tc]; omega
    let E1 := {x : Fin m // x ∈ S} ≃ {y : Fin m // y ∈ T}
    let E2 := {x : Fin m // x ∈ Sc} ≃ {y : Fin m // y ∈ Tc}
    let toPair : (σ : Equiv.Perm (Fin m)) → σ ∈ Valid → E1 × E2 := fun σ hσ =>
      have hpre : ∀ x : Fin m, σ x ∈ T ↔ x ∈ S := by
        intro x
        have heq := (Finset.mem_filter.mp hσ).2
        have hx : x ∈ Finset.univ.filter (fun x : Fin m => σ x ∈ T) ↔ x ∈ S := by rw [heq]
        simpa using hx
      let f1 : E1 := Equiv.ofBijective (fun x => ⟨σ x.1, (hpre x.1).mpr x.2⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h =>
          Subtype.ext (σ.injective (congrArg Subtype.val h)),
          by rw [Fintype.card_coe, Fintype.card_coe, hS, hT]⟩)
      let f2 : E2 := Equiv.ofBijective (fun x => ⟨σ x.1,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
            (Finset.mem_sdiff.mp x.2).2 ((hpre x.1).mp h)⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h =>
          Subtype.ext (σ.injective (congrArg Subtype.val h)),
          by rw [Fintype.card_coe, Fintype.card_coe, hSc, hTc]⟩)
      (f1, f2)
    have hdef1 : E1 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])).symm
    have hdef2 : E2 :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])).trans
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])).symm
    let mapFn : Equiv.Perm (Fin m) → E1 × E2 := fun σ =>
      if hσ : σ ∈ Valid then toPair σ hσ else (hdef1, hdef2)
    have hle : Valid.card ≤ (Finset.univ : Finset (E1 × E2)).card := by
      apply Finset.card_le_card_of_injOn mapFn
      · intro σ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro σ1 h1 σ2 h2 heq
        simp only [Finset.mem_coe] at h1 h2
        dsimp [mapFn] at heq; simp only [h1, h2, ↓reduceDIte] at heq
        apply Equiv.ext; intro x
        by_cases hxS : x ∈ S
        · have h1' := congrArg (fun p : E1 × E2 => (p.1 ⟨x, hxS⟩).1) heq
          dsimp only [toPair] at h1'
          rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply] at h1'
          exact h1'
        · have hxSc : x ∈ Sc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
          have h2' := congrArg (fun p : E1 × E2 => (p.2 ⟨x, hxSc⟩).1) heq
          dsimp only [toPair] at h2'
          rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply] at h2'
          exact h2'
    have hE1 : Fintype.card E1 = t.factorial := by
      have e : {x : Fin m // x ∈ S} ≃ Fin t := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS])
      have e' : {y : Fin m // y ∈ T} ≃ Fin t := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
      rw [Fintype.card_equiv (e.trans e'.symm), Fintype.card_coe, hS]
    have hE2 : Fintype.card E2 = (m - t).factorial := by
      have e : {x : Fin m // x ∈ Sc} ≃ Fin (m - t) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc])
      have e' : {y : Fin m // y ∈ Tc} ≃ Fin (m - t) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc])
      rw [Fintype.card_equiv (e.trans e'.symm), Fintype.card_coe, hSc]
    rw [Finset.card_univ, Fintype.card_prod, hE1, hE2] at hle
    exact hle
  · have hemp : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
        Finset.univ.filter (fun x : Fin m => σ x ∈ T) = S) = ∅ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hEq
      have hcard : (Finset.univ.filter (fun x : Fin m => σ x ∈ T)).card = T.card := by
        have himg : Finset.univ.filter (fun x : Fin m => σ x ∈ T) = T.image σ.symm := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx; exact ⟨σ x, hx, σ.symm_apply_apply x⟩
          · rintro ⟨y, hy, rfl⟩; simpa using hy
        rw [himg, Finset.card_image_of_injective _ σ.symm.injective]
      rw [hEq, hT] at hcard
      exact hS hcard
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

private lemma no_col2_triangle {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (a b c : Fin n) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    ¬ (∃ f : Fin n → Fin 2, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j) := by
  rintro ⟨f, hf⟩
  have h1 := hf a ha b hb hab
  have h2 := hf b hb c hc hbc
  have h3 := hf a ha c hc hac
  have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → x ≠ z → False := by decide
  exact this (f a) (f b) (f c) h1 h2 h3

open Classical in
private lemma refine_surj_col3 {n : ℕ} (hn : 4 ≤ n) (H : SimpleGraph (Fin n))
    (f : Fin n → Fin 3) (hf : ∀ i j, H.Adj i j → f i ≠ f j) :
    ∃ g : Fin n → Fin 3, (∀ i j, H.Adj i j → g i ≠ g j) ∧ Function.Surjective g := by
  have hstep : ∀ (g : Fin n → Fin 3), (∀ i j, H.Adj i j → g i ≠ g j) →
      ∀ c : Fin 3, (∀ v, g v ≠ c) →
      ∃ g' : Fin n → Fin 3, (∀ i j, H.Adj i j → g' i ≠ g' j) ∧
        (Finset.univ.image g).card < (Finset.univ.image g').card := by
    intro g hg c hnc
    have hex2 : ∃ u : Fin n, 2 ≤ (Finset.univ.filter (fun v : Fin n => g v = g u)).card := by
      by_contra hlt
      push Not at hlt
      have hle1 : ∀ c' : Fin 3, (Finset.univ.filter (fun v : Fin n => g v = c')).card ≤ 1 := by
        intro c'
        by_cases hemp : (Finset.univ.filter (fun v : Fin n => g v = c')) = ∅
        · rw [hemp]; simp
        · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have hgu : g u = c' := (Finset.mem_filter.mp hu).2
          rw [← hgu]; have := hlt u; omega
      have hbi : (Finset.univ : Finset (Fin n)) =
          (Finset.univ : Finset (Fin 3)).biUnion (fun c' => Finset.univ.filter (fun v : Fin n => g v = c')) := by
        ext v; simp
      have hcard : n ≤ 3 := by
        have h1 : (Finset.univ : Finset (Fin n)).card ≤
            ∑ c' : Fin 3, (Finset.univ.filter (fun v : Fin n => g v = c')).card := by
          conv_lhs => rw [hbi]
          exact Finset.card_biUnion_le
        have h2 := Finset.sum_le_sum (fun c' (_ : c' ∈ Finset.univ) => hle1 c')
        simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h1 h2
        omega
      omega
    obtain ⟨u, hu2⟩ := hex2
    let g' : Fin n → Fin 3 := fun v => if v = u then c else g v
    refine ⟨g', ?_, ?_⟩
    · intro i j hij
      dsimp [g']
      by_cases hi : i = u <;> by_cases hj : j = u
      · rw [hi, hj] at hij; exact False.elim (H.loopless.irrefl u hij)
      · simp only [hi, hj, ↓reduceIte]; exact (hnc j).symm
      · simp only [hi, hj, ↓reduceIte]; exact hnc i
      · simp only [hi, hj, ↓reduceIte]; exact hg i j hij
    · have hsub : Finset.univ.image g ⊆ (Finset.univ.image g').erase c := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
        refine Finset.mem_erase.mpr ⟨hnc v, Finset.mem_image.mpr ?_⟩
        by_cases hvu : g v = g u
        · have hne_er : ((Finset.univ.filter (fun w : Fin n => g w = g u)).erase u).Nonempty := by
            apply Finset.card_pos.mp
            have hu_mem : u ∈ Finset.univ.filter (fun w : Fin n => g w = g u) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩
            rw [Finset.card_erase_of_mem hu_mem]
            omega
          obtain ⟨w, hw⟩ := hne_er
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          have hgw : g w = g u := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
          exact ⟨w, Finset.mem_univ w, by simp [g', hwu, hgw, hvu]⟩
        · have hvu' : v ≠ u := fun h => hvu (congrArg g h)
          exact ⟨v, Finset.mem_univ v, by simp [g', hvu']⟩
      have hc_mem : c ∈ Finset.univ.image g' :=
        Finset.mem_image.mpr ⟨u, Finset.mem_univ u, by simp [g']⟩
      have hle := Finset.card_le_card hsub
      have hcer := Finset.card_erase_of_mem hc_mem
      have hpos : 0 < (Finset.univ.image g').card := Finset.card_pos.mpr ⟨c, hc_mem⟩
      omega
  have hiter : ∀ k (g : Fin n → Fin 3), (∀ i j, H.Adj i j → g i ≠ g j) →
      3 - (Finset.univ.image g).card ≤ k →
      ∃ g' : Fin n → Fin 3, (∀ i j, H.Adj i j → g' i ≠ g' j) ∧ Function.Surjective g' := by
    intro k
    induction k with
    | zero =>
      intro g hg hk
      have hcard3 : (Finset.univ.image g).card = 3 := by
        have hle := Finset.card_le_univ (Finset.univ.image g)
        rw [Fintype.card_fin] at hle; omega
      have hall : Finset.univ.image g = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard3, Fintype.card_fin])
      refine ⟨g, hg, fun c => ?_⟩
      have hc : c ∈ Finset.univ.image g := by rw [hall]; exact Finset.mem_univ c
      rcases Finset.mem_image.mp hc with ⟨v, _, hv⟩
      exact ⟨v, hv⟩
    | succ k ih =>
      intro g hg hk
      by_cases hsurj : Function.Surjective g
      · exact ⟨g, hg, hsurj⟩
      · have hex_miss : ∃ c : Fin 3, ∀ v, g v ≠ c := by
          dsimp [Function.Surjective] at hsurj; push Not at hsurj; exact hsurj
        obtain ⟨c, hnc⟩ := hex_miss
        obtain ⟨g1, hg1, hlt⟩ := hstep g hg c hnc
        exact ih g1 hg1 (by omega)
  exact hiter 3 f hf (by omega)

open Classical in
private lemma col3_of_le5_edges {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k →
    ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ 5 →
    ∃ f : Fin n → Fin 3, ∀ i ∈ U, ∀ j ∈ U, H.Adj i j → f i ≠ f j := by
  intro k
  induction k with
  | zero =>
    intro U hU _
    have hemp : U = ∅ := Finset.card_eq_zero.mp hU
    subst hemp
    exact ⟨fun _ => 0, fun _ hi => by simp at hi⟩
  | succ k ih =>
    intro U hU hE5
    have hlow : ∃ v ∈ U, (U.filter (fun w => H.Adj v w)).card ≤ 2 := by
      by_contra hge3
      push Not at hge3
      have hU4 : 4 ≤ U.card := by
        have hne : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v0, hv0⟩ := hne
        have hdeg := hge3 v0 hv0
        have hsub : insert v0 (U.filter (fun w => H.Adj v0 w)) ⊆ U := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv0
          · exact (Finset.mem_filter.mp hx').1
        have hnot : v0 ∉ U.filter (fun w => H.Adj v0 w) := by
          simp [H.loopless.irrefl v0]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hc
        omega
      let Dir := (U ×ˢ U).filter (fun p => H.Adj p.1 p.2)
      let Undir := (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)
      have hDir_eq : Dir.card = 2 * Undir.card := by
        let Up := (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)
        let Dn := (U ×ˢ U).filter (fun p => p.2 < p.1 ∧ H.Adj p.1 p.2)
        have hdisj : Disjoint Up Dn := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have a1 := (Finset.mem_filter.mp h1).2.1
          have a2 := (Finset.mem_filter.mp h2).2.1
          omega
        have hunion : Up ∪ Dn = Dir := by
          ext ⟨a, b⟩
          simp only [Up, Dn, Dir, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
          constructor
          · rintro (⟨h, _, hadj⟩ | ⟨h, _, hadj⟩) <;> exact ⟨h, hadj⟩
          · rintro ⟨h, hadj⟩
            have hne : a ≠ b := H.ne_of_adj hadj
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact Or.inl ⟨h, hlt, hadj⟩
            · exact Or.inr ⟨h, hgt, hadj⟩
        have hDn_card : Dn.card = Up.card := by
          have himg : Dn = Up.image Prod.swap := by
            ext ⟨a, b⟩
            simp only [Dn, Up, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
            constructor
            · rintro ⟨⟨ha, hb⟩, hba, hab⟩
              exact ⟨(b, a), ⟨⟨hb, ha⟩, hba, H.symm.symm _ _ hab⟩, rfl⟩
            · rintro ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hxy, hadj⟩, heq⟩
              cases heq
              exact ⟨⟨hy, hx⟩, hxy, H.symm.symm _ _ hadj⟩
          rw [himg, Finset.card_image_of_injective _ Prod.swap_injective]
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hDn_card]; ring
      have hDir_sum : Dir.card = ∑ v ∈ U, (U.filter (fun w => H.Adj v w)).card := by
        have hbi : Dir = U.biUnion (fun v => (U.filter (fun w => H.Adj v w)).image (fun w => (v, w))) := by
          ext ⟨a, b⟩
          simp only [Dir, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩
          · rintro ⟨a', ha', b', ⟨hb', hab'⟩, heq⟩; cases heq; exact ⟨⟨ha', hb'⟩, hab'⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
        · intro v1 _ v2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
      have hsum_ge : 3 * U.card ≤ ∑ v ∈ U, (U.filter (fun w => H.Adj v w)).card := by
        have h := Finset.sum_le_sum (fun v hv => show 3 ≤ (U.filter (fun w => H.Adj v w)).card by have := hge3 v hv; omega)
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h
        omega
      have hUndir_le : Undir.card ≤ 5 := hE5
      omega
    obtain ⟨v, hvU, hvdeg⟩ := hlow
    let U' := U.erase v
    have hU'card : U'.card = k := by rw [Finset.card_erase_of_mem hvU, hU]; omega
    have hU'E : ((U' ×ˢ U').filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card ≤ 5 := by
      refine le_trans (Finset.card_le_card ?_) hE5
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hp' := Finset.mem_product.mp hm.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_of_mem_erase hp'.1, Finset.mem_of_mem_erase hp'.2⟩, hm.2⟩
    obtain ⟨f', hf'⟩ := ih U' hU'card hU'E
    let used : Finset (Fin 3) := (U.filter (fun w => H.Adj v w)).image f'
    have hused_le : used.card ≤ 2 := le_trans Finset.card_image_le hvdeg
    have hex_free : ∃ c : Fin 3, c ∉ used := by
      by_contra hall
      push Not at hall
      have hu : used = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hu, Finset.card_univ, Fintype.card_fin] at hused_le
      omega
    obtain ⟨c, hc⟩ := hex_free
    refine ⟨fun x => if x = v then c else f' x, ?_⟩
    intro i hi j hj hij
    by_cases hiv : i = v <;> by_cases hjv : j = v
    · rw [hiv, hjv] at hij; exact False.elim (H.loopless.irrefl v hij)
    · subst hiv; simp only [↓reduceIte, hjv]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hij⟩, heq.symm⟩)
    · subst hjv; simp only [hiv, ↓reduceIte]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, H.symm.symm _ _ hij⟩, heq⟩)
    · simp only [hiv, hjv, ↓reduceIte]
      exact hf' i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j (Finset.mem_erase.mpr ⟨hjv, hj⟩) hij

open Classical in
private lemma main_thm (n : Nat) (hn : 4 ≤ n) :
    let V := Fin n
    let proper := fun (G : SimpleGraph V) (U : Finset V) (q : Nat) =>
      ∃ f : V → Fin q, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j
    let pass := fun (G : SimpleGraph V) (A : Finset V) =>
      (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ proper G (Finset.univ \ A) 2
    let cert := fun (H : SimpleGraph V) (F : Finset (Finset V)) =>
      ∀ G : SimpleGraph V, ¬ proper G Finset.univ 2 →
        (∀ i j, H.Adj i j → G.Adj i j) → (∀ A ∈ F, ¬ pass G A) →
        ¬ proper G Finset.univ 3
    let edges := fun (H : SimpleGraph V) =>
      (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
    (∀ (H : SimpleGraph V) (F : Finset (Finset V)), cert H F → proper H Finset.univ 3 →
      let touched := (Finset.univ.filter (fun i : V => ∃ j, H.Adj i j)).card
      let k := (n - touched) / 3
      0 < k → (3 * k).choose k ≤ 3 * F.card) ∧
    (∀ H : SimpleGraph V, cert H ∅ ↔ ¬ proper H Finset.univ 3) ∧
    (∀ H : SimpleGraph V, cert H ∅ → 6 ≤ edges H) ∧
    (∃ H : SimpleGraph V, cert H ∅ ∧ edges H = 6) := by
  intro V proper pass cert edges
  have hpart2 : ∀ H : SimpleGraph V, cert H ∅ ↔ ¬ proper H Finset.univ 3 := by
    intro H
    constructor
    · intro hcert hcol3
      obtain ⟨f, hf⟩ := hcol3
      obtain ⟨g, hg, hsurj⟩ := refine_surj_col3 hn H f (fun i j hij => hf i (Finset.mem_univ _) j (Finset.mem_univ _) hij)
      let G : SimpleGraph V :=
        { Adj := fun i j => g i ≠ g j
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun _ h => h rfl⟩ }
      have hG3 : proper G Finset.univ 3 := ⟨g, fun _ _ _ _ h => h⟩
      have hHG : ∀ i j, H.Adj i j → G.Adj i j := hg
      obtain ⟨v0, hv0⟩ := hsurj 0
      obtain ⟨v1, hv1⟩ := hsurj 1
      obtain ⟨v2, hv2⟩ := hsurj 2
      have hGnot2 : ¬ proper G Finset.univ 2 :=
        no_col2_triangle G Finset.univ v0 v1 v2 (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
          (by dsimp [G]; rw [hv0, hv1]; decide)
          (by dsimp [G]; rw [hv1, hv2]; decide)
          (by dsimp [G]; rw [hv0, hv2]; decide)
      exact hcert G hGnot2 hHG (fun A hA => by simp at hA) hG3
    · intro hnot3 G _ hHG _ hG3
      obtain ⟨f, hf⟩ := hG3
      exact hnot3 ⟨f, fun i hi j hj hij => hf i hi j hj (hHG i j hij)⟩
  refine ⟨?_, hpart2, ?_, ?_⟩
  · intro H F hcert hH3 touched k hkpos
    obtain ⟨fH, hfH⟩ := hH3
    let Tset : Finset V := Finset.univ.filter (fun i : V => ∃ j, H.Adj i j)
    let Unt : Finset V := Finset.univ \ Tset
    have hUnt_card : Unt.card = n - touched := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) Tset
      simp only [Finset.univ_inter, Finset.card_univ, V, Fintype.card_fin] at this
      dsimp [Unt, touched, Tset] at this ⊢; omega
    have h3kle : 3 * k ≤ Unt.card := by dsimp [k] at *; omega
    obtain ⟨U0, hU0sub, hU0card⟩ := Finset.exists_subset_card_eq h3kle
    have hU0_unt : ∀ v ∈ U0, ∀ w : V, ¬ H.Adj v w := by
      intro v hv w hvw
      have hvU := hU0sub hv
      exact (Finset.mem_sdiff.mp hvU).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, w, hvw⟩)
    let e : Fin (3 * k) ≃ {v : V // v ∈ U0} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU0card])).symm
    let blk : Fin (3 * k) → Fin 3 := fun x =>
      if x.val < k then 0 else if x.val < 2 * k then 1 else 2
    let Tblk : Fin 3 → Finset (Fin (3 * k)) := fun c => Finset.univ.filter (fun y => blk y = c)
    have hTblk_card : ∀ c : Fin 3, (Tblk c).card = k := by
      intro c
      let fn : Fin k → Fin (3 * k) := fun j => ⟨c.val * k + j.val, by
        have hc : c.val ≤ 2 := by omega
        have hj : j.val < k := j.isLt
        nlinarith⟩
      have hinj : Function.Injective fn := by
        intro j1 j2 heq
        have := congrArg Fin.val heq; dsimp [fn] at this; exact Fin.ext (by omega)
      have himg : Tblk c = Finset.univ.image fn := by
        ext y
        simp only [Tblk, blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hy
          fin_cases c
          · have hy1 : y.val < k := by
              by_contra h1; by_cases h2 : y.val < 2 * k <;> simp [h1, h2] at hy
            exact ⟨⟨y.val, hy1⟩, Fin.ext (by dsimp [fn]; omega)⟩
          · have hy1 : ¬ (y.val < k) ∧ y.val < 2 * k := by
              by_cases h1 : y.val < k
              · simp [h1] at hy
              · by_cases h2 : y.val < 2 * k
                · exact ⟨h1, h2⟩
                · simp [h1, h2] at hy
            exact ⟨⟨y.val - k, by omega⟩, Fin.ext (by dsimp [fn]; omega)⟩
          · have hy1 : ¬ (y.val < k) ∧ ¬ (y.val < 2 * k) := by
              by_cases h1 : y.val < k
              · simp [h1] at hy
              · by_cases h2 : y.val < 2 * k
                · simp [h1, h2] at hy
                · exact ⟨h1, h2⟩
            exact ⟨⟨y.val - 2 * k, by omega⟩, Fin.ext (by dsimp [fn]; omega)⟩
        · rintro ⟨j, rfl⟩
          fin_cases c
          · dsimp [fn]; split_ifs <;> omega
          · dsimp [fn]; split_ifs <;> omega
          · dsimp [fn]; split_ifs <;> omega
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let GOf : Equiv.Perm (Fin (3 * k)) → SimpleGraph V := fun σ =>
      { Adj := fun u v => H.Adj u v ∨
          ∃ (hu : u ∈ U0) (hv : v ∈ U0), blk (σ (e.symm ⟨u, hu⟩)) ≠ blk (σ (e.symm ⟨v, hv⟩))
        symm := ⟨fun u v h => by
          rcases h with h | ⟨hu, hv, hne⟩
          · exact Or.inl (H.symm.symm _ _ h)
          · exact Or.inr ⟨hv, hu, hne.symm⟩⟩
        loopless := ⟨fun u h => by
          rcases h with h | ⟨_, _, hne⟩
          · exact H.loopless.irrefl u h
          · exact hne rfl⟩ }
    have hG_col3 : ∀ σ, proper (GOf σ) Finset.univ 3 := by
      intro σ
      refine ⟨fun v => if hv : v ∈ U0 then blk (σ (e.symm ⟨v, hv⟩)) else fH v, ?_⟩
      rintro i _ j _ (hij | ⟨hi, hj, hne⟩)
      · have hni : i ∉ U0 := fun h => hU0_unt i h j hij
        have hnj : j ∉ U0 := fun h => hU0_unt j h i (H.symm.symm _ _ hij)
        simp only [hni, hnj, ↓reduceDIte]
        exact hfH i (Finset.mem_univ _) j (Finset.mem_univ _) hij
      · simp only [hi, hj, ↓reduceDIte]; exact hne
    have hG_not2 : ∀ σ, ¬ proper (GOf σ) Finset.univ 2 := by
      intro σ
      let x0 : Fin (3 * k) := σ.symm ⟨0, by omega⟩
      let x1 : Fin (3 * k) := σ.symm ⟨k, by omega⟩
      let x2 : Fin (3 * k) := σ.symm ⟨2 * k, by omega⟩
      have hb0 : blk (σ x0) = 0 := by dsimp [x0, blk]; simp [hkpos]
      have hb1 : blk (σ x1) = 1 := by
        dsimp [x1, blk]
        have h1 : ¬ (k < k) := by omega
        have h2 : k < 2 * k := by omega
        simp [h1, h2]
      have hb2 : blk (σ x2) = 2 := by
        dsimp [x2, blk]
        have h1 : ¬ (2 * k < k) := by omega
        have h2 : ¬ (2 * k < 2 * k) := by omega
        simp [h1, h2]
      exact no_col2_triangle (GOf σ) Finset.univ (e x0).1 (e x1).1 (e x2).1
        (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
        (Or.inr ⟨(e x0).2, (e x1).2, by simp [hb0, hb1]⟩)
        (Or.inr ⟨(e x1).2, (e x2).2, by simp [hb1, hb2]⟩)
        (Or.inr ⟨(e x0).2, (e x2).2, by simp [hb0, hb2]⟩)
    have hex_A : ∀ σ : Equiv.Perm (Fin (3 * k)), ∃ A ∈ F, pass (GOf σ) A := by
      intro σ
      by_contra hno
      push Not at hno
      exact hcert (GOf σ) (hG_not2 σ) (fun _ _ h => Or.inl h) hno (hG_col3 σ)
    have hpass_iff : ∀ (σ : Equiv.Perm (Fin (3 * k))) (A : Finset V),
        pass (GOf σ) A →
        ∃ c : Fin 3, Finset.univ.filter (fun x : Fin (3 * k) => σ x ∈ Tblk c) =
          Finset.univ.filter (fun x : Fin (3 * k) => (e x).1 ∈ A) := by
      intro σ A ⟨hind, hcol2⟩
      let SA : Finset (Fin (3 * k)) := Finset.univ.filter (fun x : Fin (3 * k) => (e x).1 ∈ A)
      have hsame_blk : ∀ x ∈ SA, ∀ y ∈ SA, blk (σ x) = blk (σ y) := by
        intro x hx y hy
        by_contra hne
        have hxA : (e x).1 ∈ A := (Finset.mem_filter.mp hx).2
        have hyA : (e y).1 ∈ A := (Finset.mem_filter.mp hy).2
        exact hind _ hxA _ hyA (Or.inr ⟨(e x).2, (e y).2, by simpa using hne⟩)
      have hex_blk : ∃ c : Fin 3, ∀ x ∈ SA, blk (σ x) = c := by
        by_cases hemp : SA = ∅
        · exact ⟨0, fun x hx => by rw [hemp] at hx; simp at hx⟩
        · obtain ⟨x0, hx0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          exact ⟨blk (σ x0), fun x hx => hsame_blk x hx x0 hx0⟩
      obtain ⟨c, hc⟩ := hex_blk
      refine ⟨c, ?_⟩
      ext x
      simp only [Tblk, SA, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hbx
        by_contra hxnot
        have hne_c : ∀ c' : Fin 3, c' ≠ c → ∃ z : Fin (3 * k), blk (σ z) = c' ∧ (e z).1 ∉ A := by
          intro c' hc'
          have hneT : (Tblk c').Nonempty := Finset.card_pos.mp (by rw [hTblk_card c']; omega)
          obtain ⟨y, hy⟩ := hneT
          refine ⟨σ.symm y, by simpa [Tblk] using hy, ?_⟩
          intro hzA
          have h1 := hc (σ.symm y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA⟩)
          have h2 : blk y = c' := (Finset.mem_filter.mp hy).2
          rw [Equiv.apply_symm_apply] at h1
          exact hc' (h2.symm.trans h1)
        have hother : ∃ c1 c2 : Fin 3, c1 ≠ c ∧ c2 ≠ c ∧ c1 ≠ c2 := by
          fin_cases c
          · exact ⟨1, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 2, by decide, by decide, by decide⟩
          · exact ⟨0, 1, by decide, by decide, by decide⟩
        obtain ⟨c1, c2, h1c, h2c, h12⟩ := hother
        obtain ⟨z1, hz1b, hz1n⟩ := hne_c c1 h1c
        obtain ⟨z2, hz2b, hz2n⟩ := hne_c c2 h2c
        exact no_col2_triangle (GOf σ) (Finset.univ \ A) (e x).1 (e z1).1 (e z2).1
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxnot⟩)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz1n⟩)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz2n⟩)
          (Or.inr ⟨(e x).2, (e z1).2, by simp [hbx, hz1b, h1c.symm]⟩)
          (Or.inr ⟨(e z1).2, (e z2).2, by simp [hz1b, hz2b, h12]⟩)
          (Or.inr ⟨(e x).2, (e z2).2, by simp [hbx, hz2b, h2c.symm]⟩) hcol2
      · intro hxA
        exact hc x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA⟩)
    have hpass_card : ∀ A : Finset V,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * k)) => pass (GOf σ) A)).card ≤
        3 * (k.factorial * (2 * k).factorial) := by
      intro A
      let SA : Finset (Fin (3 * k)) := Finset.univ.filter (fun x : Fin (3 * k) => (e x).1 ∈ A)
      have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * k)) => pass (GOf σ) A) ⊆
          (Finset.univ : Finset (Fin 3)).biUnion (fun c =>
            Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * k)) =>
              Finset.univ.filter (fun x : Fin (3 * k) => σ x ∈ Tblk c) = SA)) := by
        intro σ hσ
        obtain ⟨c, hc⟩ := hpass_iff σ A (Finset.mem_filter.mp hσ).2
        exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hc⟩⟩
      have h1 := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have h2 : ∀ c ∈ (Finset.univ : Finset (Fin 3)),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * k)) =>
            Finset.univ.filter (fun x : Fin (3 * k) => σ x ∈ Tblk c) = SA)).card ≤
          k.factorial * (2 * k).factorial := by
        intro c _
        have hb := card_perm_maps_to_block (m := 3 * k) (t := k) (by omega) SA (Tblk c) (hTblk_card c)
        have hsub2 : 3 * k - k = 2 * k := by omega
        rwa [hsub2] at hb
      have h3 := Finset.sum_le_sum h2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h3
      exact le_trans h1 h3
    have hcov : (Finset.univ : Finset (Equiv.Perm (Fin (3 * k)))) ⊆
        F.biUnion (fun A => Finset.univ.filter (fun σ : Equiv.Perm (Fin (3 * k)) => pass (GOf σ) A)) := by
      intro σ _
      obtain ⟨A, hAF, hAp⟩ := hex_A σ
      exact Finset.mem_biUnion.mpr ⟨A, hAF, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hAp⟩⟩
    have htot : (3 * k).factorial ≤ F.card * (3 * (k.factorial * (2 * k).factorial)) := by
      have h1 := le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
      have h2 := Finset.sum_le_sum (fun A (_ : A ∈ F) => hpass_card A)
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at h2
      exact le_trans h1 h2
    have hchoose : (3 * k).choose k * (k.factorial * (2 * k).factorial) = (3 * k).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
      have hsub : 3 * k - k = 2 * k := by omega
      rw [hsub] at h; linarith
    have hpos : 0 < k.factorial * (2 * k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (2 * k))
    have hrew : (3 * k).choose k * (k.factorial * (2 * k).factorial) ≤
        (3 * F.card) * (k.factorial * (2 * k).factorial) := by
      have h1 : (3 * F.card) * (k.factorial * (2 * k).factorial) =
          F.card * (3 * (k.factorial * (2 * k).factorial)) := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hrew hpos
  · intro H hcert
    have hnot3 : ¬ proper H Finset.univ 3 := (hpart2 H).mp hcert
    by_contra hlt
    have hle5 : edges H ≤ 5 := by omega
    have heq : ((Finset.univ ×ˢ Finset.univ : Finset (V × V)).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)).card = edges H := by
      dsimp [edges]
    exact hnot3 (col3_of_le5_edges H n Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) (by rw [heq]; exact hle5))
  · let H4 : SimpleGraph V :=
      { Adj := fun i j => i ≠ j ∧ i.val < 4 ∧ j.val < 4
        symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
        loopless := ⟨fun _ ⟨h, _, _⟩ => h rfl⟩ }
    refine ⟨H4, (hpart2 H4).mpr ?_, ?_⟩
    · rintro ⟨f, hf⟩
      let v0 : V := ⟨0, by omega⟩
      let v1 : V := ⟨1, by omega⟩
      let v2 : V := ⟨2, by omega⟩
      let v3 : V := ⟨3, by omega⟩
      have h01 : (f v0).val ≠ (f v1).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v1 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v1] at this; omega, by dsimp [v0]; omega, by dsimp [v1]; omega⟩)
      have h02 : (f v0).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v2 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v2] at this; omega, by dsimp [v0]; omega, by dsimp [v2]; omega⟩)
      have h03 : (f v0).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v0 (Finset.mem_univ _) v3 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v0, v3] at this; omega, by dsimp [v0]; omega, by dsimp [v3]; omega⟩)
      have h12 : (f v1).val ≠ (f v2).val := Fin.val_ne_of_ne (hf v1 (Finset.mem_univ _) v2 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v1, v2] at this; omega, by dsimp [v1]; omega, by dsimp [v2]; omega⟩)
      have h13 : (f v1).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v1 (Finset.mem_univ _) v3 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v1, v3] at this; omega, by dsimp [v1]; omega, by dsimp [v3]; omega⟩)
      have h23 : (f v2).val ≠ (f v3).val := Fin.val_ne_of_ne (hf v2 (Finset.mem_univ _) v3 (Finset.mem_univ _) ⟨by intro h; have := congrArg Fin.val h; dsimp [v2, v3] at this; omega, by dsimp [v2]; omega, by dsimp [v3]; omega⟩)
      have hb0 := (f v0).isLt; have hb1 := (f v1).isLt; have hb2 := (f v2).isLt; have hb3 := (f v3).isLt
      omega
    · let v0 : V := ⟨0, by omega⟩
      let v1 : V := ⟨1, by omega⟩
      let v2 : V := ⟨2, by omega⟩
      let v3 : V := ⟨3, by omega⟩
      have hset : Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ H4.Adj p.1 p.2) =
          {(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, H4]
        constructor
        · rintro ⟨hlt, _, ha4, hb4⟩
          have hab : a.val < b.val := hlt
          have hcases : (a.val = 0 ∧ b.val = 1) ∨ (a.val = 0 ∧ b.val = 2) ∨ (a.val = 0 ∧ b.val = 3) ∨
              (a.val = 1 ∧ b.val = 2) ∨ (a.val = 1 ∧ b.val = 3) ∨ (a.val = 2 ∧ b.val = 3) := by omega
          rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
          · exact Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩))))
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨Fin.mk_lt_mk.mpr (by omega),
            by intro h; have := congrArg Fin.val h; dsimp [v0, v1, v2, v3] at this; omega,
            by dsimp [v0, v1, v2, v3]; omega, by dsimp [v0, v1, v2, v3]; omega⟩
      have hedge_eq : edges H4 = ({(v0, v1), (v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)} : Finset (V × V)).card := by
        dsimp [edges]; congr 1; convert hset
      rw [hedge_eq]
      have hne1 : (v0, v1) ∉ ({(v0, v2), (v0, v3), (v1, v2), (v1, v3), (v2, v3)} : Finset (V × V)) := by
        simp [V, v0, v1, v2, v3]
      have hne2 : (v0, v2) ∉ ({(v0, v3), (v1, v2), (v1, v3), (v2, v3)} : Finset (V × V)) := by
        simp [V, v0, v1, v2, v3]
      have hne3 : (v0, v3) ∉ ({(v1, v2), (v1, v3), (v2, v3)} : Finset (V × V)) := by
        simp [V, v0, v1, v2, v3]
      have hne4 : (v1, v2) ∉ ({(v1, v3), (v2, v3)} : Finset (V × V)) := by
        simp [V, v0, v1, v2, v3]
      have hne5 : (v1, v3) ∉ ({(v2, v3)} : Finset (V × V)) := by
        simp [V, v0, v1, v2, v3]
      rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
          Finset.card_insert_of_notMem hne3, Finset.card_insert_of_notMem hne4,
          Finset.card_insert_of_notMem hne5, Finset.card_singleton]

end PEqualNP.Outside.L_meta_61211_aux

theorem PEqualNP.Outside.L_meta_61211 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let V := Fin n
  let proper := fun (G : SimpleGraph V) (U : Finset V) (q : Nat) =>
    ∃ f : V → Fin q, ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → f i ≠ f j
  let pass := fun (G : SimpleGraph V) (A : Finset V) =>
    (∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j) ∧ proper G (Finset.univ \ A) 2
  let cert := fun (H : SimpleGraph V) (F : Finset (Finset V)) =>
    ∀ G : SimpleGraph V, ¬ proper G Finset.univ 2 →
      (∀ i j, H.Adj i j → G.Adj i j) → (∀ A ∈ F, ¬ pass G A) →
      ¬ proper G Finset.univ 3
  let edges := fun (H : SimpleGraph V) =>
    (Finset.univ.filter (fun p : V × V => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  (∀ (H : SimpleGraph V) (F : Finset (Finset V)), cert H F → proper H Finset.univ 3 →
    let touched := (Finset.univ.filter (fun i : V => ∃ j, H.Adj i j)).card
    let k := (n - touched)/3
    0 < k → (3*k).choose k ≤ 3*F.card) ∧
  (∀ H : SimpleGraph V, cert H ∅ ↔ ¬ proper H Finset.univ 3) ∧
  (∀ H : SimpleGraph V, cert H ∅ → 6 ≤ edges H) ∧
  (∃ H : SimpleGraph V, cert H ∅ ∧ edges H = 6) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro n hn V proper pass cert edges
  dsimp only [V, proper, pass, cert, edges]
  have h := PEqualNP.Outside.L_meta_61211_aux.main_thm n hn
  dsimp only at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H F hc hp hk; convert h.1 H F (by convert hc) (by convert hp) (by convert hk)
  · intro H; exact Iff.trans (by constructor <;> (intro x; convert x)) (Iff.trans (h.2.1 H) (by constructor <;> (intro x; convert x)))
  · intro H hc; convert h.2.2.1 H (by convert hc)
  · obtain ⟨H, hc, he⟩ := h.2.2.2; exact ⟨H, by convert hc, by convert he⟩
