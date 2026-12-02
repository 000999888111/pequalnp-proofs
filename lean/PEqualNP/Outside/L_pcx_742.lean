import PEqualNP.Defs
import PEqualNP.Defs.ProofComplexity
import PEqualNP.Outside.L_clb_081

namespace PEqualNP.Outside.L_pcx_742_aux

-- Count maximal Boolean-lattice chains using permutations.

lemma card_perm_fiber_map {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f g : α → β) :
    (Finset.univ.filter (fun p : Equiv.Perm α => ∀ x : α, g (p x) = f x)).card =
      if ∀ b : β, (Finset.univ.filter (fun x => f x = b)).card =
                  (Finset.univ.filter (fun x => g x = b)).card
      then ∏ b : β, ((Finset.univ.filter (fun x => f x = b)).card).factorial
      else 0 := by
  by_cases heq : ∀ b : β, (Finset.univ.filter (fun x => f x = b)).card =
      (Finset.univ.filter (fun x => g x = b)).card
  · simp only [heq, implies_true, ↓reduceIte]
    let Dom := { p : Equiv.Perm α // ∀ x : α, g (p x) = f x }
    let Cod := ∀ b : β, { x : α // f x = b } ≃ { y : α // g y = b }
    let toCod : Dom → Cod := fun p b =>
      { toFun := fun x => ⟨p.1 x.1, (p.2 x.1).trans x.2⟩
        invFun := fun y => ⟨p.1.symm y.1, by
          have h := p.2 (p.1.symm y.1)
          simp only [Equiv.apply_symm_apply] at h
          exact h.symm.trans y.2⟩
        left_inv := fun x => Subtype.ext (p.1.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (p.1.apply_symm_apply y.1) }
    let fromCod : Cod → Dom := fun φ =>
      ⟨{ toFun := fun x => (φ (f x) ⟨x, rfl⟩).1
         invFun := fun y => ((φ (g y)).symm ⟨y, rfl⟩).1
         left_inv := fun x => by
           dsimp only
           have hg : g (φ (f x) ⟨x, rfl⟩).1 = f x := (φ (f x) ⟨x, rfl⟩).2
           have hcast : ∀ (b1 b2 : β) (hb : b1 = b2) (z : { y : α // g y = b1 }),
               ((φ b1).symm z).1 = ((φ b2).symm ⟨z.1, z.2.trans hb⟩).1 := by
             intro b1 b2 hb z; subst hb; rfl
           rw [hcast (g (φ (f x) ⟨x, rfl⟩).1) (f x) hg ⟨(φ (f x) ⟨x, rfl⟩).1, rfl⟩]
           change ((φ (f x)).symm (φ (f x) ⟨x, rfl⟩)).1 = x
           rw [Equiv.symm_apply_apply]
         right_inv := fun y => by
           dsimp only
           have hf : f ((φ (g y)).symm ⟨y, rfl⟩).1 = g y := ((φ (g y)).symm ⟨y, rfl⟩).2
           have hcast : ∀ (b1 b2 : β) (hb : b1 = b2) (z : { x : α // f x = b1 }),
               (φ b1 z).1 = (φ b2 ⟨z.1, z.2.trans hb⟩).1 := by
             intro b1 b2 hb z; subst hb; rfl
           rw [hcast (f ((φ (g y)).symm ⟨y, rfl⟩).1) (g y) hf ⟨((φ (g y)).symm ⟨y, rfl⟩).1, rfl⟩]
           change (φ (g y) ((φ (g y)).symm ⟨y, rfl⟩)).1 = y
           rw [Equiv.apply_symm_apply] },
       fun x => (φ (f x) ⟨x, rfl⟩).2⟩
    let eqv : Dom ≃ Cod :=
      { toFun := toCod
        invFun := fromCod
        left_inv := fun p => by apply Subtype.ext; ext x; rfl
        right_inv := fun φ => by funext b; ext x; rcases x with ⟨x, hx⟩; subst hx; rfl }
    have hcard_dom : (Finset.univ.filter (fun p : Equiv.Perm α => ∀ x : α, g (p x) = f x)).card =
        Fintype.card Dom := (Fintype.card_subtype _).symm
    rw [hcard_dom, Fintype.card_congr eqv, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro b _
    have hc1 : Fintype.card { x : α // f x = b } = (Finset.univ.filter (fun x => f x = b)).card :=
      Fintype.card_subtype _
    have hc2 : Fintype.card { y : α // g y = b } = (Finset.univ.filter (fun x => g x = b)).card :=
      Fintype.card_subtype _
    have hce : Fintype.card { x : α // f x = b } = Fintype.card { y : α // g y = b } := by
      rw [hc1, hc2, heq b]
    let efg : { x : α // f x = b } ≃ { y : α // g y = b } := Fintype.equivOfCardEq hce
    have hperm : Fintype.card ({ x : α // f x = b } ≃ { y : α // g y = b }) =
        Fintype.card (Equiv.Perm { x : α // f x = b }) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) efg.symm)
    rw [hperm, Fintype.card_perm, hc1, heq b]
  · simp only [heq, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    apply heq
    intro b
    apply Finset.card_bij (fun x _ => p x)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, (hp x).trans hx.2⟩
    · intro x _ y _ hxy; exact p.injective hxy
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨p.symm y, ?_, p.apply_symm_apply y⟩
      rw [Finset.mem_filter]
      have h := hp (p.symm y)
      simp only [Equiv.apply_symm_apply] at h
      exact ⟨Finset.mem_univ _, h.symm.trans hy.2⟩

lemma choose_le_middle_aux (n : ℕ) : ∀ k : ℕ, k ≤ n → n.choose k ≤ n.choose (n / 2) := by
  have hup : ∀ t : ℕ, ∀ k : ℕ, k + t = n / 2 → n.choose k ≤ n.choose (n / 2) := by
    intro t
    induction t with
    | zero => intro k hk; rw [Nat.add_zero] at hk; rw [hk]
    | succ t ih =>
      intro k hk
      have hstep : n.choose k ≤ n.choose (k + 1) := by
        have hmul := Nat.choose_succ_right_eq n k
        have hle : k + 1 ≤ n - k := by omega
        have h1 : n.choose k * (k + 1) ≤ n.choose (k + 1) * (k + 1) := by
          rw [hmul]; exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)
      exact le_trans hstep (ih (k + 1) (by omega))
  have hdn : ∀ t : ℕ, ∀ k : ℕ, k = n / 2 + t → k ≤ n → n.choose k ≤ n.choose (n / 2) := by
    intro t
    induction t with
    | zero => intro k hk _; rw [Nat.add_zero] at hk; rw [hk]
    | succ t ih =>
      intro k hk hkn
      have hstep : n.choose k ≤ n.choose (n / 2 + t) := by
        have hmul := Nat.choose_succ_right_eq n (n / 2 + t)
        have hle : n - (n / 2 + t) ≤ (n / 2 + t) + 1 := by omega
        have hk' : k = (n / 2 + t) + 1 := by omega
        rw [hk']
        have h1 : n.choose ((n / 2 + t) + 1) * ((n / 2 + t) + 1) ≤
            n.choose (n / 2 + t) * ((n / 2 + t) + 1) := by
          rw [hmul]; exact Nat.mul_le_mul_left _ hle
        exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos _)
      exact le_trans hstep (ih (n / 2 + t) rfl (by omega))
  intro k hkn
  by_cases h : k ≤ n / 2
  · exact hup (n / 2 - k) k (by omega)
  · exact hdn (k - n / 2) k (by omega) hkn

lemma sperner_bound (n : ℕ) (A : Finset (Finset (Fin n)))
    (hanti : ∀ S ∈ A, ∀ T ∈ A, S ⊆ T → S = T) :
    A.card ≤ Nat.choose n (n / 2) := by
  let P : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun S =>
    Finset.univ.filter (fun π => (Finset.univ.filter (fun i : Fin n => i.val < S.card)).image π = S)
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Finset (Fin n))) P := by
    intro S hS T hT hne
    change Disjoint (P S) (P T)
    rw [Finset.disjoint_left]
    intro π hπS hπT
    have heqS := (Finset.mem_filter.mp hπS).2
    have heqT := (Finset.mem_filter.mp hπT).2
    by_cases hle : S.card ≤ T.card
    · have hsub : S ⊆ T := by
        rw [← heqS, ← heqT]
        apply Finset.image_subset_image
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, lt_of_lt_of_le hi.2 hle⟩
      exact hne (hanti S hS T hT hsub)
    · have hsub : T ⊆ S := by
        rw [← heqS, ← heqT]
        apply Finset.image_subset_image
        intro i hi
        rw [Finset.mem_filter] at hi ⊢
        exact ⟨Finset.mem_univ _, by omega⟩
      exact hne (hanti T hT S hS hsub).symm
  have hcardP : ∀ S : Finset (Fin n), (P S).card = S.card.factorial * (n - S.card).factorial := by
    intro S
    have hSle : S.card ≤ n := by
      calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
        _ = n := Fintype.card_fin n
    have hfilt : P S = Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
        ∀ i : Fin n, decide (π i ∈ S) = decide (i.val < S.card)) := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq i
        have hmem : π i ∈ S ↔ i.val < S.card := by
          conv_lhs => rw [← heq]
          simp [π.injective.eq_iff]
        by_cases hi : i.val < S.card
        · rw [decide_eq_true (hmem.mpr hi), decide_eq_true hi]
        · rw [decide_eq_false (fun h => hi (hmem.mp h)), decide_eq_false hi]
      · intro hiff
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have h := hiff i
          rw [decide_eq_true hi, decide_eq_true_eq] at h
          exact h
        · intro hy
          refine ⟨π.symm y, ?_, π.apply_symm_apply y⟩
          have h := hiff (π.symm y)
          simp only [Equiv.apply_symm_apply, decide_eq_true hy] at h
          exact of_decide_eq_true h.symm
    have hcf := card_perm_fiber_map (fun i : Fin n => decide (i.val < S.card)) (fun y : Fin n => decide (y ∈ S))
    trans (if ∀ b : Bool, (Finset.univ.filter (fun x : Fin n => decide (x.val < S.card) = b)).card =
                          (Finset.univ.filter (fun x : Fin n => decide (x ∈ S) = b)).card
           then ∏ b : Bool, ((Finset.univ.filter (fun x : Fin n => decide (x.val < S.card) = b)).card).factorial
           else 0)
    · rw [hfilt]
      convert hcf
    have hfT : (Finset.univ.filter (fun i : Fin n => decide (i.val < S.card) = true)).card = S.card := by
      have hbij : (Finset.univ.filter (fun i : Fin n => decide (i.val < S.card) = true)).card =
          (Finset.range S.card).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          have := (Finset.mem_filter.mp hi).2
          rw [decide_eq_true_eq] at this
          exact Finset.mem_range.mpr this
        · intro i1 _ i2 _ heq; exact Fin.ext heq
        · intro t ht
          rw [Finset.mem_range] at ht
          refine ⟨⟨t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ht]⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hgT : (Finset.univ.filter (fun y : Fin n => decide (y ∈ S) = true)).card = S.card := by
      have heq : Finset.univ.filter (fun y : Fin n => decide (y ∈ S) = true) = S := by
        ext y; simp
      rw [heq]
    have hcomp : ∀ (p : Fin n → Bool),
        (Finset.univ.filter (fun i : Fin n => p i = true)).card +
        (Finset.univ.filter (fun i : Fin n => p i = false)).card = n := by
      intro p
      have hd : Disjoint (Finset.univ.filter (fun i : Fin n => p i = true))
          (Finset.univ.filter (fun i : Fin n => p i = false)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        rw [hp1] at hp2; exact absurd hp2 (by decide)
      have hu : Finset.univ.filter (fun i : Fin n => p i = true) ∪
          Finset.univ.filter (fun i : Fin n => p i = false) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases p i <;> simp
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    have hfF : (Finset.univ.filter (fun i : Fin n => decide (i.val < S.card) = false)).card = n - S.card := by
      have := hcomp (fun i : Fin n => decide (i.val < S.card))
      omega
    have hgF : (Finset.univ.filter (fun y : Fin n => decide (y ∈ S) = false)).card = n - S.card := by
      have := hcomp (fun y : Fin n => decide (y ∈ S))
      omega
    have hall : ∀ b : Bool,
        (Finset.univ.filter (fun i : Fin n => decide (i.val < S.card) = b)).card =
        (Finset.univ.filter (fun y : Fin n => decide (y ∈ S) = b)).card := by
      intro b; cases b
      · rw [hfF, hgF]
      · rw [hfT, hgT]
    simp only [hall, implies_true, ↓reduceIte, Fintype.prod_bool, hgT, hgF]
  have hlym : (∑ S ∈ A, S.card.factorial * (n - S.card).factorial) ≤ n.factorial := by
    calc (∑ S ∈ A, S.card.factorial * (n - S.card).factorial)
        = ∑ S ∈ A, (P S).card := Finset.sum_congr rfl (fun S _ => (hcardP S).symm)
      _ = (A.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_le_univ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hmul : A.card * n.factorial ≤ Nat.choose n (n / 2) * n.factorial := by
    calc A.card * n.factorial
        = ∑ _ ∈ A, n.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ S ∈ A, Nat.choose n (n / 2) * (S.card.factorial * (n - S.card).factorial) := by
          apply Finset.sum_le_sum
          intro S _
          have hSle : S.card ≤ n := by
            calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
              _ = n := Fintype.card_fin n
          have hch := Nat.choose_mul_factorial_mul_factorial hSle
          have hmid := choose_le_middle_aux n S.card hSle
          calc n.factorial = n.choose S.card * (S.card.factorial * (n - S.card).factorial) := by
                rw [← mul_assoc]; exact hch.symm
            _ ≤ n.choose (n / 2) * (S.card.factorial * (n - S.card).factorial) :=
                Nat.mul_le_mul_right _ hmid
      _ = Nat.choose n (n / 2) * ∑ S ∈ A, S.card.factorial * (n - S.card).factorial :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Nat.choose n (n / 2) * n.factorial := Nat.mul_le_mul_left _ hlym
  exact Nat.le_of_mul_le_mul_right hmul (Nat.factorial_pos n)

-- Renaming and width-three compilation for the two local predicates.
def mapClause {α β : Type} [DecidableEq β] (f : α → β) (cl : PEqualNP.ProofComplexity.Clause α) :
    PEqualNP.ProofComplexity.Clause β :=
  cl.image (fun l => (f l.1, l.2))

lemma mapClause_card_of_inj {α β : Type} [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (cl : PEqualNP.ProofComplexity.Clause α) :
    (mapClause f cl).card = cl.card := by
  apply Finset.card_image_of_injective
  intro l1 l2 h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (hf h1) h2

lemma clauseSat_mapClause {α β : Type} [DecidableEq β] (f : α → β) (a : β → Bool)
    (cl : PEqualNP.ProofComplexity.Clause α) :
    PEqualNP.ProofComplexity.ClauseSat a (mapClause f cl) ↔
      PEqualNP.ProofComplexity.ClauseSat (fun x => a (f x)) cl := by
  unfold PEqualNP.ProofComplexity.ClauseSat mapClause
  constructor
  · rintro ⟨l, hl, hsat⟩
    rcases Finset.mem_image.mp hl with ⟨l0, hl0, rfl⟩
    exact ⟨l0, hl0, hsat⟩
  · rintro ⟨l0, hl0, hsat⟩
    exact ⟨(f l0.1, l0.2), Finset.mem_image.mpr ⟨l0, hl0, rfl⟩, hsat⟩

lemma satisfies_mapFormula {α β : Type} [DecidableEq β]
    [DecidableEq (PEqualNP.ProofComplexity.Clause β)]
    (f : α → β) (a : β → Bool) (F : Finset (PEqualNP.ProofComplexity.Clause α)) :
    PEqualNP.ProofComplexity.Satisfies a (↑(F.image (mapClause f)) : Set _) ↔
      PEqualNP.ProofComplexity.Satisfies (fun x => a (f x)) (↑F : Set _) := by
  unfold PEqualNP.ProofComplexity.Satisfies
  simp only [Finset.mem_coe, Finset.mem_image]
  constructor
  · intro h cl hcl
    exact (clauseSat_mapClause f a cl).mp (h (mapClause f cl) ⟨cl, hcl, rfl⟩)
  · rintro h _ ⟨cl, hcl, rfl⟩
    exact (clauseSat_mapClause f a cl).mpr (h cl hcl)

lemma split_to_three_cnf :
    ∀ e : ℕ, ∀ (Y : Type) [DecidableEq Y] (F : Finset (PEqualNP.ProofComplexity.Clause Y)),
      (∑ cl ∈ F, (cl.card - 3)) ≤ e →
      ∃ (a : ℕ) (F' : Finset (PEqualNP.ProofComplexity.Clause (Sum Y (Fin a)))),
        (∀ cl ∈ F', cl.card ≤ 3) ∧
        ∀ y : Y → Bool,
          PEqualNP.ProofComplexity.Satisfies y (↑F : Set _) ↔
            ∃ u : Fin a → Bool, PEqualNP.ProofComplexity.Satisfies (Sum.elim y u) (↑F' : Set _) := by
  intro e
  induction e with
  | zero =>
    intro Y _ F he
    refine ⟨0, F.image (mapClause Sum.inl), ?_, ?_⟩
    · intro cl hcl
      rcases Finset.mem_image.mp hcl with ⟨cl0, hcl0, rfl⟩
      rw [mapClause_card_of_inj Sum.inl Sum.inl_injective]
      have hle : cl0.card - 3 ≤ ∑ c ∈ F, (c.card - 3) :=
        Finset.single_le_sum (f := fun c : PEqualNP.ProofComplexity.Clause Y => c.card - 3)
          (fun _ _ => Nat.zero_le _) hcl0
      omega
    · intro y
      constructor
      · intro h
        refine ⟨Fin.elim0, ?_⟩
        rw [satisfies_mapFormula]
        exact h
      · rintro ⟨u, hu⟩
        rw [satisfies_mapFormula] at hu
        exact hu
  | succ e ih =>
    intro Y _ F he
    by_cases hall : ∀ cl ∈ F, cl.card ≤ 3
    · have h0 : (∑ cl ∈ F, (cl.card - 3)) ≤ 0 := by
        have : ∀ cl ∈ F, cl.card - 3 = 0 := fun cl hcl => by have := hall cl hcl; omega
        rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
      exact ih Y F (by omega)
    · have hex : ∃ cl0 ∈ F, 4 ≤ cl0.card := by
        by_contra h
        apply hall
        intro cl hcl
        by_contra hgt
        exact h ⟨cl, hcl, by omega⟩
      rcases hex with ⟨cl0, hcl0, hcard4⟩
      have hne1 : cl0.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne1 with ⟨l1, hl1⟩
      have hne2 : (cl0.erase l1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hl1]; omega
      rcases hne2 with ⟨l2, hl2⟩
      have hl12 : l2 ≠ l1 := (Finset.mem_erase.mp hl2).1
      have hl20 : l2 ∈ cl0 := (Finset.mem_erase.mp hl2).2
      let rest : PEqualNP.ProofComplexity.Clause Y := (cl0.erase l1).erase l2
      have hrest_card : rest.card = cl0.card - 2 := by
        dsimp only [rest]
        rw [Finset.card_erase_of_mem hl2, Finset.card_erase_of_mem hl1]
        omega
      let lift : PEqualNP.ProofComplexity.Literal Y → PEqualNP.ProofComplexity.Literal (Sum Y (Fin 1)) :=
        fun l => (Sum.inl l.1, l.2)
      let c1 : PEqualNP.ProofComplexity.Clause (Sum Y (Fin 1)) :=
        {lift l1, lift l2, (Sum.inr 0, true)}
      let c2 : PEqualNP.ProofComplexity.Clause (Sum Y (Fin 1)) :=
        insert (Sum.inr 0, false) (mapClause Sum.inl rest)
      let F_er := (F.erase cl0).image (mapClause (Sum.inl : Y → Sum Y (Fin 1)))
      let F1 : Finset (PEqualNP.ProofComplexity.Clause (Sum Y (Fin 1))) :=
        insert c1 (insert c2 F_er)
      have hc1_card : c1.card ≤ 3 := by
        dsimp only [c1]
        have h1 := Finset.card_insert_le (lift l1) ({lift l2, (Sum.inr (0 : Fin 1), true)} : Finset _)
        have h2 := Finset.card_insert_le (lift l2) ({(Sum.inr (0 : Fin 1), true)} : Finset _)
        have h3 : ({(Sum.inr (0 : Fin 1), true)} : Finset (PEqualNP.ProofComplexity.Literal (Sum Y (Fin 1)))).card = 1 :=
          Finset.card_singleton _
        omega
      have hc2_card : c2.card ≤ cl0.card - 1 := by
        dsimp only [c2]
        calc (insert (Sum.inr (0 : Fin 1), false) (mapClause Sum.inl rest)).card
            ≤ (mapClause Sum.inl rest).card + 1 := Finset.card_insert_le _ _
          _ = rest.card + 1 := by rw [mapClause_card_of_inj Sum.inl Sum.inl_injective]
          _ = cl0.card - 1 := by omega
      have hsum1 : (∑ cl ∈ F1, (cl.card - 3)) ≤ e := by
        have hF_er_sum : (∑ cl ∈ F_er, (cl.card - 3)) = ∑ cl ∈ F.erase cl0, (cl.card - 3) := by
          dsimp only [F_er]
          rw [Finset.sum_image]
          · apply Finset.sum_congr rfl
            intro cl _
            rw [mapClause_card_of_inj Sum.inl Sum.inl_injective]
          · intro a _ b _ hab
            ext l
            have h1 : (Sum.inl l.1, l.2) ∈ mapClause (Sum.inl : Y → Sum Y (Fin 1)) a ↔
                (Sum.inl l.1, l.2) ∈ mapClause (Sum.inl : Y → Sum Y (Fin 1)) b := by rw [hab]
            simp only [mapClause, Finset.mem_image, Prod.mk.injEq, Sum.inl.injEq] at h1
            constructor
            · intro ha
              rcases h1.mp ⟨l, ha, rfl, rfl⟩ with ⟨l', hl', h1', h2'⟩
              have : l' = l := Prod.ext h1' h2'
              rwa [← this]
            · intro hb
              rcases h1.mpr ⟨l, hb, rfl, rfl⟩ with ⟨l', hl', h1', h2'⟩
              have : l' = l := Prod.ext h1' h2'
              rwa [← this]
        have hF_split : (∑ cl ∈ F, (cl.card - 3)) =
            (cl0.card - 3) + ∑ cl ∈ F.erase cl0, (cl.card - 3) :=
          (Finset.add_sum_erase F (fun cl => cl.card - 3) hcl0).symm
        have hle1 : (∑ cl ∈ F1, (cl.card - 3)) ≤ (c1.card - 3) + (∑ cl ∈ insert c2 F_er, (cl.card - 3)) := by
          dsimp only [F1]
          by_cases hm : c1 ∈ insert c2 F_er
          · rw [Finset.insert_eq_of_mem hm]; omega
          · rw [Finset.sum_insert hm]
        have hle2 : (∑ cl ∈ insert c2 F_er, (cl.card - 3)) ≤ (c2.card - 3) + (∑ cl ∈ F_er, (cl.card - 3)) := by
          by_cases hm : c2 ∈ F_er
          · rw [Finset.insert_eq_of_mem hm]; omega
          · rw [Finset.sum_insert hm]
        omega
      have hequi1 : ∀ y : Y → Bool,
          PEqualNP.ProofComplexity.Satisfies y (↑F : Set _) ↔
            ∃ b : Fin 1 → Bool, PEqualNP.ProofComplexity.Satisfies (Sum.elim y b) (↑F1 : Set _) := by
        intro y
        constructor
        · intro hy
          have hsat0 : PEqualNP.ProofComplexity.ClauseSat y cl0 := hy cl0 (Finset.mem_coe.mpr hcl0)
          have hsat_er : ∀ b : Fin 1 → Bool,
              PEqualNP.ProofComplexity.Satisfies (Sum.elim y b) (↑F_er : Set _) := by
            intro b
            rw [satisfies_mapFormula]
            intro cl hcl
            exact hy cl (Finset.mem_coe.mpr (Finset.mem_of_mem_erase (Finset.mem_coe.mp hcl)))
          by_cases h12 : y l1.1 = l1.2 ∨ y l2.1 = l2.2
          · refine ⟨fun _ => false, ?_⟩
            intro cl hcl
            rw [Finset.mem_coe] at hcl
            rcases Finset.mem_insert.mp hcl with rfl | hcl
            · rcases h12 with h1 | h2
              · exact ⟨lift l1, by simp [c1], h1⟩
              · exact ⟨lift l2, by simp [c1], h2⟩
            · rcases Finset.mem_insert.mp hcl with rfl | hcl
              · exact ⟨(Sum.inr 0, false), Finset.mem_insert_self _ _, rfl⟩
              · exact hsat_er (fun _ => false) cl (Finset.mem_coe.mpr hcl)
          · rcases hsat0 with ⟨l, hl, hyl⟩
            have hl_rest : l ∈ rest := by
              have hne1' : l ≠ l1 := fun h => h12 (Or.inl (h ▸ hyl))
              have hne2' : l ≠ l2 := fun h => h12 (Or.inr (h ▸ hyl))
              exact Finset.mem_erase.mpr ⟨hne2', Finset.mem_erase.mpr ⟨hne1', hl⟩⟩
            refine ⟨fun _ => true, ?_⟩
            intro cl hcl
            rw [Finset.mem_coe] at hcl
            rcases Finset.mem_insert.mp hcl with rfl | hcl
            · exact ⟨(Sum.inr 0, true), by simp [c1], rfl⟩
            · rcases Finset.mem_insert.mp hcl with rfl | hcl
              · refine ⟨lift l, Finset.mem_insert_of_mem ?_, hyl⟩
                exact Finset.mem_image.mpr ⟨l, hl_rest, rfl⟩
              · exact hsat_er (fun _ => true) cl (Finset.mem_coe.mpr hcl)
        · rintro ⟨b, hb⟩ cl hcl
          rw [Finset.mem_coe] at hcl
          by_cases heqc : cl = cl0
          · rw [heqc]
            cases hb0 : b 0
            · have hc1 := hb c1 (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
              rcases hc1 with ⟨l, hl, hsat⟩
              simp only [c1, Finset.mem_insert, Finset.mem_singleton] at hl
              rcases hl with rfl | rfl | rfl
              · exact ⟨l1, hl1, hsat⟩
              · exact ⟨l2, hl20, hsat⟩
              · simp [hb0] at hsat
            · have hc2 := hb c2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
              rcases hc2 with ⟨l, hl, hsat⟩
              rcases Finset.mem_insert.mp hl with rfl | hl
              · simp [hb0] at hsat
              · rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
                have hl'0 : l' ∈ cl0 :=
                  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl')
                exact ⟨l', hl'0, hsat⟩
          · have hmem : cl ∈ F.erase cl0 := Finset.mem_erase.mpr ⟨heqc, hcl⟩
            have hsat_er : PEqualNP.ProofComplexity.Satisfies (Sum.elim y b) (↑F_er : Set _) := by
              intro c hc
              rw [Finset.mem_coe] at hc
              exact hb c (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)))
            rw [satisfies_mapFormula] at hsat_er
            exact hsat_er cl (Finset.mem_coe.mpr hmem)
      rcases ih (Sum Y (Fin 1)) F1 hsum1 with ⟨a', F2, hF2_card, hF2_sat⟩
      let reidx : Sum (Sum Y (Fin 1)) (Fin a') ≃ Sum Y (Fin (a' + 1)) :=
        { toFun := fun s => match s with
            | Sum.inl (Sum.inl y) => Sum.inl y
            | Sum.inl (Sum.inr _) => Sum.inr ⟨0, Nat.succ_pos a'⟩
            | Sum.inr i => Sum.inr ⟨i.val + 1, by omega⟩
          invFun := fun s => match s with
            | Sum.inl y => Sum.inl (Sum.inl y)
            | Sum.inr i => if h : i.val = 0 then Sum.inl (Sum.inr 0)
                           else Sum.inr ⟨i.val - 1, by have := i.isLt; omega⟩
          left_inv := fun s => by
            rcases s with (y | i) | i
            · rfl
            · fin_cases i; simp
            · simp
          right_inv := fun s => by
            rcases s with y | i
            · rfl
            · by_cases hi : i.val = 0
              · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext hi.symm
              · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
      refine ⟨a' + 1, F2.image (mapClause reidx), ?_, ?_⟩
      · intro cl hcl
        rcases Finset.mem_image.mp hcl with ⟨cl', hcl', rfl⟩
        rw [mapClause_card_of_inj reidx reidx.injective]
        exact hF2_card cl' hcl'
      · intro y
        rw [hequi1 y]
        constructor
        · rintro ⟨b, hb⟩
          rcases (hF2_sat (Sum.elim y b)).mp hb with ⟨u', hu'⟩
          let u : Fin (a' + 1) → Bool := fun i =>
            if h : i.val = 0 then b 0 else u' ⟨i.val - 1, by have := i.isLt; omega⟩
          refine ⟨u, ?_⟩
          rw [satisfies_mapFormula]
          have hfn : (fun x => Sum.elim y u (reidx x)) = Sum.elim (Sum.elim y b) u' := by
            funext x
            rcases x with (yv | i) | i
            · rfl
            · fin_cases i; simp [reidx, u]
            · simp [reidx, u]
          rw [hfn]
          exact hu'
        · rintro ⟨u, hu⟩
          rw [satisfies_mapFormula] at hu
          let b : Fin 1 → Bool := fun _ => u ⟨0, Nat.succ_pos a'⟩
          let u' : Fin a' → Bool := fun i => u ⟨i.val + 1, by omega⟩
          refine ⟨b, (hF2_sat (Sum.elim y b)).mpr ⟨u', ?_⟩⟩
          have hfn : (fun x => Sum.elim y u (reidx x)) = Sum.elim (Sum.elim y b) u' := by
            funext x
            rcases x with (yv | i) | i
            · rfl
            · fin_cases i; simp [reidx, b]
            · simp [reidx, u']
          rwa [← hfn]

lemma exists_three_cnf {X : Type} [Fintype X] [DecidableEq X] (φ : (X → Bool) → Prop) :
    ∃ (a : ℕ) (F : Finset (PEqualNP.ProofComplexity.Clause (Sum X (Fin a)))),
      (∀ cl ∈ F, cl.card ≤ 3) ∧
      ∀ x : X → Bool, φ x ↔
        ∃ u : Fin a → Bool, PEqualNP.ProofComplexity.Satisfies (Sum.elim x u) (↑F : Set _) := by
  classical
  let bad : Finset (X → Bool) := Finset.univ.filter (fun y => ¬ φ y)
  let ruleOut : (X → Bool) → PEqualNP.ProofComplexity.Clause X := fun y =>
    Finset.univ.image (fun v : X => (v, !(y v)))
  let F0 : Finset (PEqualNP.ProofComplexity.Clause X) := bad.image ruleOut
  have hF0 : ∀ x : X → Bool, φ x ↔ PEqualNP.ProofComplexity.Satisfies x (↑F0 : Set _) := by
    intro x
    unfold PEqualNP.ProofComplexity.Satisfies
    simp only [F0, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro hx _ ⟨y, hy, rfl⟩
      have hne : x ≠ y := fun h => (Finset.mem_filter.mp hy).2 (h ▸ hx)
      have hex : ∃ v : X, x v ≠ y v := by
        by_contra h
        apply hne
        funext v
        by_contra hv
        exact h ⟨v, hv⟩
      rcases hex with ⟨v, hv⟩
      refine ⟨(v, !(y v)), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩
      cases hxv : x v <;> cases hyv : y v <;> simp [hxv, hyv] at hv ⊢
    · intro hsat
      by_contra hnx
      have hxbad : x ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnx⟩
      rcases hsat (ruleOut x) ⟨x, hxbad, rfl⟩ with ⟨l, hl, hxl⟩
      rcases Finset.mem_image.mp hl with ⟨v, _, rfl⟩
      cases hxv : x v <;> simp [hxv] at hxl
  rcases split_to_three_cnf (∑ cl ∈ F0, (cl.card - 3)) X F0 le_rfl with ⟨a, F, hcard, hsat⟩
  exact ⟨a, F, hcard, fun x => (hF0 x).trans (hsat x)⟩

end PEqualNP.Outside.L_pcx_742_aux

open PEqualNP.Outside.L_pcx_742_aux in
theorem PEqualNP.Outside.L_pcx_742 : ∀ (d paddingLeft paddingRight : ℕ),
  let w := d + 1
  let D := 2 ^ w
  let L := (12 * w * D * (D + 2) + 1) * w
  let leftLen := L + paddingLeft
  let rightLen := L + paddingRight
  let n := leftLen + rightLen
  let pos := fun k : ℕ => (⟨k % n, Nat.mod_lt _ (Nat.add_pos_left (Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos (12 * w * D * (D + 2))) (Nat.succ_pos d)) paddingLeft) rightLen)⟩ : Fin n)
  let Raw := fun len : ℕ => Fin len × (Fin (w + 1) → Bool)
  let oddCount := fun (P : Raw leftLen → Bool) (Q : Raw rightLen → Bool) =>
    let good := fun x : Fin n → Bool =>
      (∀ i : Fin leftLen, P (i, fun j => x (pos (i.val + j.val))) = true) ∧
      ∀ i : Fin rightLen, Q (i, fun j => x (pos (leftLen + i.val + j.val))) = true
    (Finset.univ.filter good).card.testBit 0
  ∀ (shared bridges : ℕ) (narrow : Bool),
    let V := fun size : ℕ => Sum (Raw leftLen) (Sum (Fin shared) (Fin size))
    (∃ (a b : ℕ)
       (F : Finset (PEqualNP.ProofComplexity.Clause (V a)))
       (G : Finset (PEqualNP.ProofComplexity.Clause (V b)))
       (C : Fin bridges → PEqualNP.ProofComplexity.Clause (V a))
       (E : Fin bridges → PEqualNP.ProofComplexity.Clause (V b)),
      (narrow = true →
        (∀ cl ∈ F, cl.card ≤ 3) ∧ (∀ cl ∈ G, cl.card ≤ 3) ∧
        ∀ i : Fin bridges, ∃ (j : Fin a) (k : Fin b),
          C i = {(Sum.inr (Sum.inr j), true)} ∧ E i = {(Sum.inr (Sum.inr k), true)}) ∧
      ∀ P Q : Raw leftLen → Bool,
        (∀ R : Raw rightLen → Bool, oddCount P R = oddCount Q R) ↔
        ∃ (z : Fin shared → Bool) (u : Fin a → Bool) (v : Fin b → Bool),
          let left := Sum.elim P (Sum.elim z u)
          let right := Sum.elim Q (Sum.elim z v)
          PEqualNP.ProofComplexity.Satisfies left (↑F : Set _) ∧
          PEqualNP.ProofComplexity.Satisfies right (↑G : Set _) ∧
          ∀ i : Fin bridges, PEqualNP.ProofComplexity.ClauseSat left (C i) ∨
            PEqualNP.ProofComplexity.ClauseSat right (E i)) ↔
    2 ^ (D * D) ≤ 2 ^ shared * Nat.choose bridges (bridges / 2) := by
  intro d paddingLeft paddingRight w D L leftLen rightLen n pos Raw oddCount shared bridges narrow V
  let Vector := Fin (D * D) → Bool
  obtain ⟨first, _, hsurjF, _, _, hsep, _⟩ :=
    PEqualNP.Outside.L_clb_081 d paddingLeft paddingRight
  constructor
  · rintro ⟨a, b, F, G, C, E, _, hiff⟩
    classical
    let sec : Vector → (Raw leftLen → Bool) := fun x => Classical.choose (hsurjF x)
    have hsec : ∀ x : Vector, first (sec x) = x := fun x => Classical.choose_spec (hsurjF x)
    have hdiag : ∀ x : Vector,
        ∃ (z : Fin shared → Bool) (u : Fin a → Bool) (v : Fin b → Bool),
          PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec x) (Sum.elim z u)) (↑F : Set _) ∧
          PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec x) (Sum.elim z v)) (↑G : Set _) ∧
          ∀ i : Fin bridges,
            PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec x) (Sum.elim z u)) (C i) ∨
            PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec x) (Sum.elim z v)) (E i) := by
      intro x
      exact (hiff (sec x) (sec x)).mp (fun _ => rfl)
    let zOf : Vector → (Fin shared → Bool) := fun x => Classical.choose (hdiag x)
    let uOf : Vector → (Fin a → Bool) := fun x => Classical.choose (Classical.choose_spec (hdiag x))
    let vOf : Vector → (Fin b → Bool) := fun x =>
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hdiag x)))
    have hspec : ∀ x : Vector,
        PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec x) (Sum.elim (zOf x) (uOf x))) (↑F : Set _) ∧
        PEqualNP.ProofComplexity.Satisfies (Sum.elim (sec x) (Sum.elim (zOf x) (vOf x))) (↑G : Set _) ∧
        ∀ i : Fin bridges,
          PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec x) (Sum.elim (zOf x) (uOf x))) (C i) ∨
          PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec x) (Sum.elim (zOf x) (vOf x))) (E i) :=
      fun x => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hdiag x)))
    let mask : Vector → Finset (Fin bridges) := fun x =>
      Finset.univ.filter (fun i : Fin bridges =>
        PEqualNP.ProofComplexity.ClauseSat (Sum.elim (sec x) (Sum.elim (zOf x) (uOf x))) (C i))
    have hno_sub : ∀ x y : Vector, zOf x = zOf y → mask x ⊆ mask y → x = y := by
      intro x y hz hsub
      have hacc : ∀ R : Raw rightLen → Bool, oddCount (sec y) R = oddCount (sec x) R := by
        rw [hiff (sec y) (sec x)]
        refine ⟨zOf x, uOf y, vOf x, ?_, ?_, ?_⟩
        · rw [hz]; exact (hspec y).1
        · exact (hspec x).2.1
        · intro i
          by_cases hi : i ∈ mask x
          · left
            have hiy : i ∈ mask y := hsub hi
            rw [hz]
            exact (Finset.mem_filter.mp hiy).2
          · right
            rcases (hspec x).2.2 i with hC | hE
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hC⟩) hi
            · exact hE
      have heq := (hsep (sec y) (sec x)).mpr hacc
      rw [hsec y, hsec x] at heq
      exact heq.symm
    let fib : (Fin shared → Bool) → Finset Vector := fun z =>
      Finset.univ.filter (fun x : Vector => zOf x = z)
    have hfib_le : ∀ z : Fin shared → Bool, (fib z).card ≤ Nat.choose bridges (bridges / 2) := by
      intro z
      have hinj : ((fib z).image mask).card = (fib z).card := by
        apply Finset.card_image_of_injOn
        intro x hx y hy hxy
        exact hno_sub x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
          (by rw [hxy])
      rw [← hinj]
      apply sperner_bound bridges ((fib z).image mask)
      intro S hS T hT hST
      rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hT with ⟨y, hy, rfl⟩
      have hxy := hno_sub x y ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hST
      rw [hxy]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin shared → Bool))) fib := by
      intro z1 _ z2 _ hne
      change Disjoint (fib z1) (fib z2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
    have hbi : (Finset.univ : Finset Vector) = (Finset.univ : Finset (Fin shared → Bool)).biUnion fib := by
      ext x; simp [fib]
    calc 2 ^ (D * D)
        = (Finset.univ : Finset Vector).card := by simp [Vector]
      _ = ∑ z : Fin shared → Bool, (fib z).card := by rw [hbi, Finset.card_biUnion hdisj]
      _ ≤ ∑ _ : Fin shared → Bool, Nat.choose bridges (bridges / 2) :=
          Finset.sum_le_sum (fun z _ => hfib_le z)
      _ = 2 ^ shared * Nat.choose bridges (bridges / 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          simp
  · intro hbound
    classical
    let Mid := { M : Finset (Fin bridges) // M.card = bridges / 2 }
    have hMid_card : Fintype.card Mid = Nat.choose bridges (bridges / 2) := by
      rw [Fintype.card_subtype]
      have hpow : (Finset.univ.filter (fun M : Finset (Fin bridges) => M.card = bridges / 2)) =
          Finset.powersetCard (bridges / 2) (Finset.univ : Finset (Fin bridges)) := by
        ext M
        simp [Finset.mem_powersetCard]
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hTarg_card : Fintype.card ((Fin shared → Bool) × Mid) =
        2 ^ shared * Nat.choose bridges (bridges / 2) := by
      rw [Fintype.card_prod, hMid_card]
      simp
    have hVec_card : Fintype.card Vector = 2 ^ (D * D) := by simp [Vector]
    let eVec : Vector ≃ Fin (2 ^ (D * D)) := Fintype.equivFinOfCardEq hVec_card
    let eTarg : ((Fin shared → Bool) × Mid) ≃ Fin (2 ^ shared * Nat.choose bridges (bridges / 2)) :=
      Fintype.equivFinOfCardEq hTarg_card
    let code : Vector → (Fin shared → Bool) × Mid := fun x =>
      eTarg.symm ⟨(eVec x).val, lt_of_lt_of_le (eVec x).isLt hbound⟩
    have hcode_inj : Function.Injective code := by
      intro x y hxy
      have h1 := congrArg eTarg hxy
      simp only [code, Equiv.apply_symm_apply] at h1
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact eVec.injective (Fin.ext h2)
    let Base := Sum (Raw leftLen) (Sum (Fin shared) (Fin bridges))
    let φL : (Base → Bool) → Prop := fun s =>
      (∀ j : Fin shared, s (Sum.inr (Sum.inl j)) = (code (first (fun p => s (Sum.inl p)))).1 j) ∧
      ∀ i : Fin bridges, s (Sum.inr (Sum.inr i)) = decide (i ∈ (code (first (fun p => s (Sum.inl p)))).2.1)
    let φR : (Base → Bool) → Prop := fun s =>
      (∀ j : Fin shared, s (Sum.inr (Sum.inl j)) = (code (first (fun p => s (Sum.inl p)))).1 j) ∧
      ∀ i : Fin bridges, s (Sum.inr (Sum.inr i)) = !decide (i ∈ (code (first (fun p => s (Sum.inl p)))).2.1)
    rcases exists_three_cnf φL with ⟨a_aux, FL, hFL_card, hFL_sat⟩
    rcases exists_three_cnf φR with ⟨b_aux, FR, hFR_card, hFR_sat⟩
    let reidxL : Sum Base (Fin a_aux) ≃ V (bridges + a_aux) :=
      { toFun := fun s => match s with
          | Sum.inl (Sum.inl p) => Sum.inl p
          | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl j)
          | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr ⟨i.val, by omega⟩)
          | Sum.inr k => Sum.inr (Sum.inr ⟨bridges + k.val, by omega⟩)
        invFun := fun s => match s with
          | Sum.inl p => Sum.inl (Sum.inl p)
          | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr (Sum.inl j))
          | Sum.inr (Sum.inr t) =>
              if h : t.val < bridges then Sum.inl (Sum.inr (Sum.inr ⟨t.val, h⟩))
              else Sum.inr ⟨t.val - bridges, by have := t.isLt; omega⟩
        left_inv := fun s => by
          rcases s with (p | (j | i)) | k
          · rfl
          · rfl
          · simp [i.isLt]
          · have h : ¬ bridges + k.val < bridges := by omega
            simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun s => by
          rcases s with p | (j | t)
          · rfl
          · rfl
          · by_cases h : t.val < bridges
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; congr 1; congr 1; apply Fin.ext; dsimp only; omega }
    let reidxR : Sum Base (Fin b_aux) ≃ V (bridges + b_aux) :=
      { toFun := fun s => match s with
          | Sum.inl (Sum.inl p) => Sum.inl p
          | Sum.inl (Sum.inr (Sum.inl j)) => Sum.inr (Sum.inl j)
          | Sum.inl (Sum.inr (Sum.inr i)) => Sum.inr (Sum.inr ⟨i.val, by omega⟩)
          | Sum.inr k => Sum.inr (Sum.inr ⟨bridges + k.val, by omega⟩)
        invFun := fun s => match s with
          | Sum.inl p => Sum.inl (Sum.inl p)
          | Sum.inr (Sum.inl j) => Sum.inl (Sum.inr (Sum.inl j))
          | Sum.inr (Sum.inr t) =>
              if h : t.val < bridges then Sum.inl (Sum.inr (Sum.inr ⟨t.val, h⟩))
              else Sum.inr ⟨t.val - bridges, by have := t.isLt; omega⟩
        left_inv := fun s => by
          rcases s with (p | (j | i)) | k
          · rfl
          · rfl
          · simp [i.isLt]
          · have h : ¬ bridges + k.val < bridges := by omega
            simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun s => by
          rcases s with p | (j | t)
          · rfl
          · rfl
          · by_cases h : t.val < bridges
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; congr 1; congr 1; apply Fin.ext; dsimp only; omega }
    let F : Finset (PEqualNP.ProofComplexity.Clause (V (bridges + a_aux))) := FL.image (mapClause reidxL)
    let G : Finset (PEqualNP.ProofComplexity.Clause (V (bridges + b_aux))) := FR.image (mapClause reidxR)
    let C : Fin bridges → PEqualNP.ProofComplexity.Clause (V (bridges + a_aux)) :=
      fun i => {(Sum.inr (Sum.inr ⟨i.val, by omega⟩), true)}
    let E : Fin bridges → PEqualNP.ProofComplexity.Clause (V (bridges + b_aux)) :=
      fun i => {(Sum.inr (Sum.inr ⟨i.val, by omega⟩), true)}
    refine ⟨bridges + a_aux, bridges + b_aux, F, G, C, E, ?_, ?_⟩
    · intro _
      refine ⟨?_, ?_, ?_⟩
      · intro cl hcl
        dsimp only [F] at hcl
        rcases Finset.mem_image.mp hcl with ⟨cl0, hcl0, rfl⟩
        rw [mapClause_card_of_inj reidxL reidxL.injective]
        exact hFL_card cl0 hcl0
      · intro cl hcl
        dsimp only [G] at hcl
        rcases Finset.mem_image.mp hcl with ⟨cl0, hcl0, rfl⟩
        rw [mapClause_card_of_inj reidxR reidxR.injective]
        exact hFR_card cl0 hcl0
      · intro i
        exact ⟨⟨i.val, by omega⟩, ⟨i.val, by omega⟩, rfl, rfl⟩
    · intro P Q
      rw [← hsep P Q]
      constructor
      · intro heq
        let z : Fin shared → Bool := (code (first P)).1
        let mL : Fin bridges → Bool := fun i => decide (i ∈ (code (first P)).2.1)
        let mR : Fin bridges → Bool := fun i => !decide (i ∈ (code (first Q)).2.1)
        have hφL : φL (Sum.elim P (Sum.elim z mL)) := ⟨fun _ => rfl, fun _ => rfl⟩
        have hφR : φR (Sum.elim Q (Sum.elim z mR)) := by
          refine ⟨fun j => ?_, fun _ => rfl⟩
          dsimp only [Sum.elim_inr, Sum.elim_inl, z]
          rw [heq]
        rcases (hFL_sat (Sum.elim P (Sum.elim z mL))).mp hφL with ⟨uAux, huAux⟩
        rcases (hFR_sat (Sum.elim Q (Sum.elim z mR))).mp hφR with ⟨vAux, hvAux⟩
        let u : Fin (bridges + a_aux) → Bool := fun t =>
          if h : t.val < bridges then mL ⟨t.val, h⟩ else uAux ⟨t.val - bridges, by have := t.isLt; omega⟩
        let v : Fin (bridges + b_aux) → Bool := fun t =>
          if h : t.val < bridges then mR ⟨t.val, h⟩ else vAux ⟨t.val - bridges, by have := t.isLt; omega⟩
        refine ⟨z, u, v, ?_, ?_, ?_⟩
        · dsimp only [F]
          rw [satisfies_mapFormula]
          have hfn : (fun s => Sum.elim P (Sum.elim z u) (reidxL s)) =
              Sum.elim (Sum.elim P (Sum.elim z mL)) uAux := by
            funext s
            rcases s with (p | (j | i)) | k
            · rfl
            · rfl
            · simp [reidxL, u, i.isLt]
            · have h : ¬ bridges + k.val < bridges := by omega
              simp only [reidxL, Equiv.coe_fn_mk, Sum.elim_inr, u, h, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          rw [hfn]; exact huAux
        · dsimp only [G]
          rw [satisfies_mapFormula]
          have hfn : (fun s => Sum.elim Q (Sum.elim z v) (reidxR s)) =
              Sum.elim (Sum.elim Q (Sum.elim z mR)) vAux := by
            funext s
            rcases s with (p | (j | i)) | k
            · rfl
            · rfl
            · simp [reidxR, v, i.isLt]
            · have h : ¬ bridges + k.val < bridges := by omega
              simp only [reidxR, Equiv.coe_fn_mk, Sum.elim_inr, v, h, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          rw [hfn]; exact hvAux
        · intro i
          by_cases hi : i ∈ (code (first P)).2.1
          · left
            refine ⟨(Sum.inr (Sum.inr ⟨i.val, by omega⟩), true), Finset.mem_singleton_self _, ?_⟩
            simp [u, mL, i.isLt, hi]
          · right
            refine ⟨(Sum.inr (Sum.inr ⟨i.val, by omega⟩), true), Finset.mem_singleton_self _, ?_⟩
            simp [v, mR, i.isLt, ← heq, hi]
      · rintro ⟨z, u, v, hF, hG, hbr⟩
        dsimp only [F] at hF
        dsimp only [G] at hG
        rw [satisfies_mapFormula] at hF hG
        let mL : Fin bridges → Bool := fun i => u ⟨i.val, by omega⟩
        let uAux : Fin a_aux → Bool := fun k => u ⟨bridges + k.val, by omega⟩
        let mR : Fin bridges → Bool := fun i => v ⟨i.val, by omega⟩
        let vAux : Fin b_aux → Bool := fun k => v ⟨bridges + k.val, by omega⟩
        have hfnL : (fun s => Sum.elim P (Sum.elim z u) (reidxL s)) =
            Sum.elim (Sum.elim P (Sum.elim z mL)) uAux := by
          funext s
          rcases s with (p | (j | i)) | k <;> rfl
        have hfnR : (fun s => Sum.elim Q (Sum.elim z v) (reidxR s)) =
            Sum.elim (Sum.elim Q (Sum.elim z mR)) vAux := by
          funext s
          rcases s with (p | (j | i)) | k <;> rfl
        rw [hfnL] at hF
        rw [hfnR] at hG
        have hφL : φL (Sum.elim P (Sum.elim z mL)) := (hFL_sat _).mpr ⟨uAux, hF⟩
        have hφR : φR (Sum.elim Q (Sum.elim z mR)) := (hFR_sat _).mpr ⟨vAux, hG⟩
        have hz_eq : (code (first P)).1 = (code (first Q)).1 := by
          funext j
          exact (hφL.1 j).symm.trans (hφR.1 j)
        have hsub : (code (first Q)).2.1 ⊆ (code (first P)).2.1 := by
          intro i hiQ
          rcases hbr i with hC | hE
          · rcases hC with ⟨l, hl, hsat⟩
            rw [Finset.mem_singleton.mp hl] at hsat
            have hu_eq : mL i = true := hsat
            have hmem := hφL.2 i
            dsimp only [Sum.elim_inr, Sum.elim_inl] at hmem
            rw [hu_eq] at hmem
            exact of_decide_eq_true hmem.symm
          · rcases hE with ⟨l, hl, hsat⟩
            rw [Finset.mem_singleton.mp hl] at hsat
            have hv_eq : mR i = true := hsat
            have hmem := hφR.2 i
            change mR i = !decide (i ∈ (code (first Q)).2.1) at hmem
            rw [hv_eq, decide_eq_true hiQ] at hmem
            exact absurd hmem (by decide)
        have hM_eq : (code (first Q)).2.1 = (code (first P)).2.1 := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [(code (first P)).2.2, (code (first Q)).2.2]
        have hcode_eq : code (first P) = code (first Q) :=
          Prod.ext hz_eq (Subtype.ext hM_eq.symm)
        exact hcode_inj hcode_eq
