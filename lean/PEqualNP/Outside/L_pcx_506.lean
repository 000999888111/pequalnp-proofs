import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_506_aux

open Classical

private noncomputable def joinP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private noncomputable def meetP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private noncomputable def tilde {α : Type*} [Fintype α]
    (P X : Finset α) : Finset α :=
  Finset.univ.filter (fun e => if e ∈ P then e ∈ X else e ∉ X)

private lemma mem_tilde {α : Type*} [Fintype α] (P X : Finset α) (e : α) :
    e ∈ tilde P X ↔ if e ∈ P then e ∈ X else e ∉ X := by
  simp [tilde]

private lemma tilde_tilde {α : Type*} [Fintype α] (P X : Finset α) :
    tilde P (tilde P X) = X := by
  ext e
  by_cases hP : e ∈ P <;> simp [mem_tilde, hP]

private lemma tilde_joinP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) :
    tilde P (joinP P X Y) = tilde P X ∪ tilde P Y := by
  ext e
  by_cases hP : e ∈ P <;> simp [mem_tilde, joinP, hP] <;> tauto

private lemma tilde_meetP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) :
    tilde P (meetP P X Y) = tilde P X ∩ tilde P Y := by
  ext e
  by_cases hP : e ∈ P <;> simp [mem_tilde, meetP, hP, not_or]

private lemma sublattice_union_mem {α : Type*} [DecidableEq α]
    (L : Finset (Finset α)) (hU : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L)
    (S : Finset (Finset α)) (hS_ne : S.Nonempty) (hSL : S ⊆ L) :
    S.biUnion id ∈ L := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS_ne Finset.not_nonempty_empty
  | @insert A T hAT ih =>
      have hAL : A ∈ L := hSL (Finset.mem_insert_self A T)
      by_cases hT : T.Nonempty
      · have hTL : T ⊆ L := fun X hX => hSL (Finset.mem_insert_of_mem hX)
        have h1 : (insert A T).biUnion id = A ∪ T.biUnion id := by
          ext x
          simp
        rw [h1]
        exact hU A hAL (T.biUnion id) (ih hT hTL)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        simpa using hAL

private lemma sublattice_inter_mem {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset (Finset α)) (hI : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L)
    (S : Finset (Finset α)) (hS_ne : S.Nonempty) (hSL : S ⊆ L) :
    Finset.univ.filter (fun e : α => ∀ W ∈ S, e ∈ W) ∈ L := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS_ne Finset.not_nonempty_empty
  | @insert A T hAT ih =>
      have hAL : A ∈ L := hSL (Finset.mem_insert_self A T)
      by_cases hT : T.Nonempty
      · have hTL : T ⊆ L := fun X hX => hSL (Finset.mem_insert_of_mem hX)
        have h1 : Finset.univ.filter (fun e : α => ∀ W ∈ insert A T, e ∈ W) =
            A ∩ Finset.univ.filter (fun e : α => ∀ W ∈ T, e ∈ W) := by
          ext e
          simp
        rw [h1]
        exact hI A hAL _ (ih hT hTL)
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        have h1 : Finset.univ.filter (fun e : α => ∀ W ∈ insert A (∅ : Finset (Finset α)), e ∈ W) = A := by
          ext e
          simp
        rw [h1]
        exact hAL

private lemma sublattice_char {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset (Finset α)) (hL_ne : L.Nonempty)
    (hU : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L)
    (hI : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L)
    (Z : Finset α) :
    Z ∈ L ↔
      (∀ e, (∀ W ∈ L, e ∈ W) → e ∈ Z) ∧
      (∀ e, (∀ W ∈ L, e ∉ W) → e ∉ Z) ∧
      (∀ e1 e2, (∀ W ∈ L, e1 ∈ W → e2 ∈ W) → e1 ∈ Z → e2 ∈ Z) := by
  constructor
  · intro hZL
    exact ⟨fun e h => h Z hZL, fun e h => h Z hZL, fun e1 e2 h => h Z hZL⟩
  · rintro ⟨hIn, hOut, hImp⟩
    by_cases hZ_empty : Z = ∅
    · subst hZ_empty
      have heq : Finset.univ.filter (fun e : α => ∀ W ∈ L, e ∈ W) = ∅ := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact Finset.notMem_empty e (hIn e hall)
      rw [← heq]
      exact sublattice_inter_mem L hI L hL_ne (Finset.Subset.refl L)
    · by_cases hZ_univ : Z = Finset.univ
      · subst hZ_univ
        have heq : L.biUnion id = Finset.univ := by
          ext e
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
          by_contra hno
          push Not at hno
          exact hOut e hno (Finset.mem_univ e)
        rw [← heq]
        exact sublattice_union_mem L hU L hL_ne (Finset.Subset.refl L)
      · have hZ_ne : Z.Nonempty := Finset.nonempty_iff_ne_empty.mpr hZ_empty
        have hZc_ne : (Finset.univ \ Z).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h
          apply hZ_univ
          ext e
          simp only [Finset.mem_univ, iff_true]
          by_contra he
          have : e ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩
          rw [h] at this
          exact Finset.notMem_empty e this
        have hsep : ∀ e ∈ Z, ∀ e' ∈ Finset.univ \ Z, ∃ W ∈ L, e ∈ W ∧ e' ∉ W := by
          intro e he e' he'
          have hne' : e' ∉ Z := (Finset.mem_sdiff.mp he').2
          by_contra hno
          push Not at hno
          exact hne' (hImp e e' hno he)
        let U : α → Finset α := fun e =>
          if he : e ∈ Z then
            let S := (Finset.univ \ Z).image (fun e' =>
              if he' : e' ∈ Finset.univ \ Z then Classical.choose (hsep e he e' he') else ∅)
            Finset.univ.filter (fun x : α => ∀ W ∈ S, x ∈ W)
          else ∅
        have hUL : ∀ e ∈ Z, U e ∈ L := by
          intro e he
          let S := (Finset.univ \ Z).image (fun e' =>
            if he' : e' ∈ Finset.univ \ Z then Classical.choose (hsep e he e' he') else ∅)
          have hSne : S.Nonempty := hZc_ne.image _
          have hSL : S ⊆ L := by
            intro W hW
            rcases Finset.mem_image.mp hW with ⟨e', he', rfl⟩
            simp only [he', ↓reduceDIte]
            exact (Classical.choose_spec (hsep e he e' he')).1
          have hUeq : U e = Finset.univ.filter (fun x : α => ∀ W ∈ S, x ∈ W) := by
            simp [U, he, S]
          rw [hUeq]
          exact sublattice_inter_mem L hI S hSne hSL
        have hU_mem : ∀ e ∈ Z, e ∈ U e := by
          intro e he
          simp only [U, he, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image]
          rintro W ⟨e', he', rfl⟩
          simp only [he', ↓reduceDIte]
          exact (Classical.choose_spec (hsep e he e' he')).2.1
        have hU_sub : ∀ e ∈ Z, U e ⊆ Z := by
          intro e he x hx
          by_contra hxZ
          have hxZc : x ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxZ⟩
          simp only [U, he, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image] at hx
          have hWx := hx (Classical.choose (hsep e he x hxZc))
            ⟨x, hxZc, by simp [hxZc]⟩
          exact (Classical.choose_spec (hsep e he x hxZc)).2.2 hWx
        have hZ_eq : Z = (Z.image U).biUnion id := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
          constructor
          · intro hx
            exact ⟨U x, ⟨x, hx, rfl⟩, hU_mem x hx⟩
          · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
            exact hU_sub e he hx
        rw [hZ_eq]
        refine sublattice_union_mem L hU (Z.image U) (hZ_ne.image U) ?_
        intro W hW
        rcases Finset.mem_image.mp hW with ⟨e, he, rfl⟩
        exact hUL e he

private def legalOf (b : Nat) (X : Finset (Fin b × Fin b)) : Prop :=
  ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i, j) ∈ X ↔ σ i = j

private noncomputable def graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => σ e.1 = e.2)

private lemma mem_graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    (i, j) ∈ graphOf σ ↔ σ i = j := by
  simp [graphOf]

private lemma graphOf_legal {b : Nat} (σ : Equiv.Perm (Fin b)) : legalOf b (graphOf σ) :=
  ⟨σ, mem_graphOf σ⟩

private lemma eq_graphOf_of_legal {b : Nat} {X : Finset (Fin b × Fin b)} {σ : Equiv.Perm (Fin b)}
    (h : ∀ i j, (i, j) ∈ X ↔ σ i = j) : X = graphOf σ := by
  ext ⟨i, j⟩
  rw [h i j, mem_graphOf]

private lemma graphOf_inj {b : Nat} : Function.Injective (@graphOf b) := by
  intro σ1 σ2 heq
  apply Equiv.ext
  intro i
  have h := congrArg (fun X => (i, σ1 i) ∈ X) heq
  simp [mem_graphOf] at h
  exact h.symm

private def isPiece {b : Nat} (P : Finset (Fin b × Fin b))
    (F : Finset (Finset (Fin b × Fin b))) : Prop :=
  F.Nonempty ∧ (∀ X ∈ F, legalOf b X) ∧
  ∀ X ∈ F, ∀ Y ∈ F, joinP P X Y ∈ F ∧ meetP P X Y ∈ F

private def isValidPart {b k : Nat} (P : Finset (Fin b × Fin b))
    (F : Fin k → Finset (Finset (Fin b × Fin b))) : Prop :=
  (∀ X, legalOf b X → ∃! i, X ∈ F i) ∧ ∀ i, isPiece P (F i)

private noncomputable def boardP (b : Nat) (A : Fin b → Finset (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => e.1 ∈ A e.2)

private noncomputable def costOf (b : Nat) (A : Fin b → Finset (Fin b)) : Nat :=
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset (Fin b × Fin b)), isValidPart (boardP b A) F}

private noncomputable def totalOf (b : Nat) (w : Finset (Fin b) → Nat) : Nat :=
  Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
    costOf b A * Finset.univ.prod (fun j => w (A j)))

private lemma costOf_attained (b : Nat) (A : Fin b → Finset (Fin b)) :
    1 ≤ costOf b A ∧
    ∃ F : Fin (costOf b A) → Finset (Finset (Fin b × Fin b)), isValidPart (boardP b A) F := by
  have hne : {k : Nat | ∃ F : Fin k → Finset (Finset (Fin b × Fin b)),
      isValidPart (boardP b A) F}.Nonempty := by
    let eP : Fin (b.factorial) ≃ Equiv.Perm (Fin b) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_perm])).symm
    refine ⟨b.factorial, fun i => {graphOf (eP i)}, ?_, ?_⟩
    · intro X hX
      rcases hX with ⟨σ, hσ⟩
      have hXeq : X = graphOf σ := eq_graphOf_of_legal hσ
      subst hXeq
      refine ⟨eP.symm σ, ?_, ?_⟩
      · simp
      · intro i hi
        simp only [Finset.mem_singleton] at hi
        exact eP.eq_symm_apply.mpr (graphOf_inj hi).symm
    · intro i
      refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
      · intro X hX
        rw [Finset.mem_singleton] at hX
        exact hX ▸ graphOf_legal (eP i)
      · intro X hX Y hY
        rw [Finset.mem_singleton] at hX hY
        subst hX
        subst hY
        have h1 : joinP (boardP b A) (graphOf (eP i)) (graphOf (eP i)) = graphOf (eP i) := by
          ext e
          by_cases h : e ∈ boardP b A <;> simp [joinP]
        have h2 : meetP (boardP b A) (graphOf (eP i)) (graphOf (eP i)) = graphOf (eP i) := by
          ext e
          by_cases h : e ∈ boardP b A <;> simp [meetP]
        simp [h1, h2]
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨F, hF⟩
  have hpos : 1 ≤ costOf b A := by
    rcases hF.1 (graphOf (1 : Equiv.Perm (Fin b))) (graphOf_legal 1) with ⟨i, _, _⟩
    have hlt := i.isLt
    change i.val < costOf b A at hlt
    omega
  exact ⟨hpos, F, hF⟩

private def blockIdx {n b : Nat} (_hb : 0 < b) (t : Fin (n / b)) (r : Fin b) : Fin n :=
  ⟨t.val * b + r.val, by
    have h1 : t.val + 1 ≤ n / b := t.isLt
    have h2 : (t.val + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b h1
    have h3 : (n / b) * b ≤ n := by
      have hdiv := Nat.div_add_mod n b
      have hcomm : b * (n / b) = (n / b) * b := Nat.mul_comm b (n / b)
      omega
    have h4 : t.val * b + r.val < (t.val + 1) * b := by
      rw [Nat.add_mul, one_mul]
      omega
    omega⟩

private def remIdx {n b : Nat} (l : Fin (n % b)) : Fin n :=
  ⟨(n / b) * b + l.val, by
    have hdiv := Nat.div_add_mod n b
    have hcomm : b * (n / b) = (n / b) * b := Nat.mul_comm b (n / b)
    omega⟩

private def splitEquiv (n b : Nat) (hb : 0 < b) :
    Fin n ≃ (Fin (n / b) × Fin b) ⊕ Fin (n % b) where
  toFun i :=
    if h : i.val < (n / b) * b then
      Sum.inl (⟨i.val / b, by
        by_contra hge
        have h1 : n / b ≤ i.val / b := Nat.le_of_not_lt hge
        have h2 : (n / b) * b ≤ (i.val / b) * b := Nat.mul_le_mul_right b h1
        have h3 : (i.val / b) * b ≤ i.val := by
          have := Nat.div_add_mod i.val b
          have := Nat.mul_comm b (i.val / b)
          omega
        omega⟩, ⟨i.val % b, Nat.mod_lt _ hb⟩)
    else
      Sum.inr ⟨i.val - (n / b) * b, by
        have hdiv := Nat.div_add_mod n b
        have hcomm : b * (n / b) = (n / b) * b := Nat.mul_comm b (n / b)
        omega⟩
  invFun
    | Sum.inl (t, r) => blockIdx hb t r
    | Sum.inr l => remIdx l
  left_inv i := by
    by_cases h : i.val < (n / b) * b
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp [blockIdx]
      have hdiv := Nat.div_add_mod i.val b
      have hcomm : b * (i.val / b) = (i.val / b) * b := Nat.mul_comm b (i.val / b)
      omega
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      dsimp [remIdx]
      omega
  right_inv x := by
    rcases x with ⟨t, r⟩ | l
    · have hlt : t.val * b + r.val < (n / b) * b := by
        have h1 : (t.val + 1) * b ≤ (n / b) * b := Nat.mul_le_mul_right b t.isLt
        rw [Nat.add_mul, one_mul] at h1
        omega
      simp only [blockIdx, hlt, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · dsimp
        apply Fin.ext
        dsimp
        have h1 : (t.val * b + r.val) / b = t.val + r.val / b := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.add_comm]
        have h2 : r.val / b = 0 := Nat.div_eq_of_lt r.isLt
        omega
      · dsimp
        apply Fin.ext
        dsimp
        rw [Nat.add_comm (t.val * b), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · have hge : ¬ ((n / b) * b + l.val < (n / b) * b) := by omega
      simp only [remIdx, hge, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

private noncomputable def allocOf (n b : Nat) (hb : 0 < b) (σ : Equiv.Perm (Fin n)) :
    (Fin (n / b) → Finset (Fin n)) × (Fin (n % b) → Fin n) :=
  (fun t => Finset.univ.image (fun r : Fin b => σ (blockIdx hb t r)),
   fun l => σ (remIdx l))

private lemma allocOf_fiber_card (n b : Nat) (hb : 0 < b)
    (α : (Fin (n / b) → Finset (Fin n)) × (Fin (n % b) → Fin n))
    (hα : α ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).image (allocOf n b hb)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => allocOf n b hb σ = α)).card =
      (b.factorial) ^ (n / b) := by
  rcases Finset.mem_image.mp hα with ⟨σ0, _, rfl⟩
  let buildPerm : (Fin (n / b) → Equiv.Perm (Fin b)) → Equiv.Perm (Fin n) := fun τ =>
    let localPerm : Equiv.Perm ((Fin (n / b) × Fin b) ⊕ Fin (n % b)) :=
      { toFun := fun x =>
          match x with
          | Sum.inl (t, r) => Sum.inl (t, τ t r)
          | Sum.inr l => Sum.inr l
        invFun := fun x =>
          match x with
          | Sum.inl (t, r) => Sum.inl (t, (τ t).symm r)
          | Sum.inr l => Sum.inr l
        left_inv := fun x => by rcases x with ⟨t, r⟩ | l <;> simp
        right_inv := fun x => by rcases x with ⟨t, r⟩ | l <;> simp }
    σ0 * ((splitEquiv n b hb).trans (localPerm.trans (splitEquiv n b hb).symm))
  have hbuild_block : ∀ τ t r, buildPerm τ (blockIdx hb t r) = σ0 (blockIdx hb t (τ t r)) := by
    intro τ t r
    have h1 : splitEquiv n b hb (blockIdx hb t r) = Sum.inl (t, r) :=
      (splitEquiv n b hb).right_inv (Sum.inl (t, r))
    dsimp [buildPerm]
    rw [h1]
    rfl
  have hbuild_rem : ∀ τ (l : Fin (n % b)), buildPerm τ (remIdx l) = σ0 (remIdx l) := by
    intro τ l
    have h1 : splitEquiv n b hb (remIdx l) = Sum.inr l :=
      (splitEquiv n b hb).right_inv (Sum.inr l)
    dsimp [buildPerm]
    rw [h1]
    rfl
  have hcard_eq :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => allocOf n b hb σ = allocOf n b hb σ0)).card =
      (Finset.univ : Finset (Fin (n / b) → Equiv.Perm (Fin b))).card := by
    symm
    refine Finset.card_bij (fun τ _ => buildPerm τ) ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Prod.ext
      · funext t
        ext y
        simp only [allocOf, Finset.mem_image, Finset.mem_univ, true_and, hbuild_block]
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨τ t r, rfl⟩
        · rintro ⟨r, rfl⟩
          exact ⟨(τ t).symm r, by simp⟩
      · funext l
        exact hbuild_rem τ l
    · intro τ1 _ τ2 _ heq
      funext t
      apply Equiv.ext
      intro r
      have h1 := congrFun (congrArg Equiv.toFun heq) (blockIdx hb t r)
      dsimp at h1
      rw [hbuild_block, hbuild_block] at h1
      have h2 := σ0.injective h1
      have h3 : (splitEquiv n b hb) (blockIdx hb t (τ1 t r)) =
          (splitEquiv n b hb) (blockIdx hb t (τ2 t r)) := congrArg (splitEquiv n b hb) h2
      have hr1 : splitEquiv n b hb (blockIdx hb t (τ1 t r)) = Sum.inl (t, τ1 t r) :=
        (splitEquiv n b hb).right_inv (Sum.inl (t, τ1 t r))
      have hr2 : splitEquiv n b hb (blockIdx hb t (τ2 t r)) = Sum.inl (t, τ2 t r) :=
        (splitEquiv n b hb).right_inv (Sum.inl (t, τ2 t r))
      rw [hr1, hr2] at h3
      exact (Prod.mk.inj (Sum.inl.inj h3)).2
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hblock_img : ∀ t r, ∃ r' : Fin b, σ (blockIdx hb t r) = σ0 (blockIdx hb t r') := by
        intro t r
        have h1 := congrFun (congrArg Prod.fst hσ) t
        have hmem : σ (blockIdx hb t r) ∈ (allocOf n b hb σ0).1 t := by
          rw [← h1]
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
        exact ⟨r', hr'.symm⟩
      let f : Fin (n / b) → Fin b → Fin b := fun t r => Classical.choose (hblock_img t r)
      have hf : ∀ t r, σ (blockIdx hb t r) = σ0 (blockIdx hb t (f t r)) :=
        fun t r => Classical.choose_spec (hblock_img t r)
      have hfinj : ∀ t, Function.Injective (f t) := by
        intro t r1 r2 heq
        have h1 : σ (blockIdx hb t r1) = σ (blockIdx hb t r2) := by
          rw [hf t r1, hf t r2, heq]
        have h2 := σ.injective h1
        have h3 := congrArg (splitEquiv n b hb) h2
        have hr1 : splitEquiv n b hb (blockIdx hb t r1) = Sum.inl (t, r1) :=
          (splitEquiv n b hb).right_inv (Sum.inl (t, r1))
        have hr2 : splitEquiv n b hb (blockIdx hb t r2) = Sum.inl (t, r2) :=
          (splitEquiv n b hb).right_inv (Sum.inl (t, r2))
        rw [hr1, hr2] at h3
        cases h3
        rfl
      let τ : Fin (n / b) → Equiv.Perm (Fin b) :=
        fun t => Equiv.ofBijective (f t) (Finite.injective_iff_bijective.mp (hfinj t))
      refine ⟨τ, Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro i
      have hi : i = (splitEquiv n b hb).symm (splitEquiv n b hb i) :=
        ((splitEquiv n b hb).symm_apply_apply i).symm
      rw [hi]
      rcases splitEquiv n b hb i with ⟨t, r⟩ | l
      · change buildPerm τ (blockIdx hb t r) = σ (blockIdx hb t r)
        rw [hbuild_block]
        exact (hf t r).symm
      · change buildPerm τ (remIdx l) = σ (remIdx l)
        rw [hbuild_rem]
        exact (congrFun (congrArg Prod.snd hσ) l).symm
  rw [hcard_eq]
  simp [Fintype.card_fun, Fintype.card_perm]

private lemma allocs_card_mul (n b : Nat) (hb : 0 < b) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).image (allocOf n b hb)).card *
      (b.factorial) ^ (n / b) = n.factorial := by
  let Allocs := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (allocOf n b hb)
  have hfib : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
      ∑ α ∈ Allocs, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => allocOf n b hb σ = α)).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro σ _
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_congr rfl (fun α hα => allocOf_fiber_card n b hb α hα),
    Finset.sum_const, smul_eq_mul] at hfib
  simpa [Fintype.card_perm] using hfib.symm

private lemma exists_good_board (b : Nat) (hb : 0 < b) (w : Finset (Fin b) → Nat)
    (hM : 0 < Finset.univ.sum w) (n d : Nat)
    (hbud : n.factorial * (totalOf b w) ^ (n / b) ≤
      2 ^ d * (b.factorial * (Finset.univ.sum w) ^ b) ^ (n / b)) :
    ∃ (typeOf : Fin n → Finset (Fin b)) (r : Nat)
      (F : Fin r → Finset (Finset (Fin n × Fin n))),
      (∀ j, 0 < w (typeOf j)) ∧
      1 ≤ r ∧ r ≤ 2 ^ d ∧
      isValidPart
        (Finset.univ.filter (fun e : Fin n × Fin n =>
          (⟨e.1.val % b, Nat.mod_lt _ hb⟩ : Fin b) ∈ typeOf e.2)) F := by
  let M := Finset.univ.sum w
  let q := n / b
  let rem := n % b
  let Allocs := (Finset.univ : Finset (Equiv.Perm (Fin n))).image (allocOf n b hb)
  have hrep_ex : ∀ α ∈ Allocs, ∃ σ : Equiv.Perm (Fin n), allocOf n b hb σ = α := by
    intro α hα
    rcases Finset.mem_image.mp hα with ⟨σ, _, hσ⟩
    exact ⟨σ, hσ⟩
  let rep : { α // α ∈ Allocs } → Equiv.Perm (Fin n) := fun α => Classical.choose (hrep_ex α.1 α.2)
  have hrep : ∀ α : { α // α ∈ Allocs }, allocOf n b hb (rep α) = α.1 :=
    fun α => Classical.choose_spec (hrep_ex α.1 α.2)
  let localA : (Fin n → Finset (Fin b)) → { α // α ∈ Allocs } → Fin q → Fin b → Finset (Fin b) :=
    fun typeOf α t j' => typeOf (rep α (blockIdx hb t j'))
  let R : (Fin n → Finset (Fin b)) → Nat := fun typeOf =>
    ∑ α : { α // α ∈ Allocs }, ∏ t : Fin q, costOf b (localA typeOf α t)
  let W : (Fin n → Finset (Fin b)) → Nat := fun typeOf => ∏ j : Fin n, w (typeOf j)
  have hsumW : ∑ typeOf : Fin n → Finset (Fin b), W typeOf = M ^ n := by
    dsimp [W, M]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (T : Finset (Fin b)) => w T)]
    simp
  have hterm_avg : ∀ α : { α // α ∈ Allocs },
      ∑ typeOf : Fin n → Finset (Fin b), W typeOf * ∏ t : Fin q, costOf b (localA typeOf α t) =
      (totalOf b w) ^ q * M ^ rem := by
    intro α
    let eT : (Fin n → Finset (Fin b)) ≃
        ((Fin q → Fin b → Finset (Fin b)) × (Fin rem → Finset (Fin b))) :=
      { toFun := fun typeOf =>
          (fun t r => typeOf (rep α (blockIdx hb t r)),
           fun l => typeOf (rep α (remIdx l)))
        invFun := fun pair j =>
          match splitEquiv n b hb ((rep α).symm j) with
          | Sum.inl (t, r) => pair.1 t r
          | Sum.inr l => pair.2 l
        left_inv := fun typeOf => by
          funext j
          dsimp only
          cases h : splitEquiv n b hb ((rep α).symm j) with
          | inl tr =>
              rcases tr with ⟨t, r⟩
              have h2 : rep α (blockIdx hb t r) = j := by
                have hs : (splitEquiv n b hb).symm (Sum.inl (t, r)) = (rep α).symm j := by
                  rw [← h, Equiv.symm_apply_apply]
                have hs' : blockIdx hb t r = (rep α).symm j := hs
                rw [hs', Equiv.apply_symm_apply]
              dsimp only
              rw [h2]
          | inr l =>
              have h2 : rep α (remIdx l) = j := by
                have hs : (splitEquiv n b hb).symm (Sum.inr l) = (rep α).symm j := by
                  rw [← h, Equiv.symm_apply_apply]
                have hs' : remIdx l = (rep α).symm j := hs
                rw [hs', Equiv.apply_symm_apply]
              dsimp only
              rw [h2]
        right_inv := fun ⟨A, B⟩ => by
          apply Prod.ext
          · funext t r
            have h1 : splitEquiv n b hb (blockIdx hb t r) = Sum.inl (t, r) :=
              (splitEquiv n b hb).right_inv (Sum.inl (t, r))
            simp [h1]
          · funext l
            have h1 : splitEquiv n b hb (remIdx l) = Sum.inr l :=
              (splitEquiv n b hb).right_inv (Sum.inr l)
            simp [h1] }
    have hW_split : ∀ typeOf : Fin n → Finset (Fin b),
        W typeOf =
        (∏ t : Fin q, ∏ r : Fin b, w ((eT typeOf).1 t r)) *
        (∏ l : Fin rem, w ((eT typeOf).2 l)) := by
      intro typeOf
      dsimp [W]
      rw [← Equiv.prod_comp (rep α)]
      rw [← Equiv.prod_comp (splitEquiv n b hb).symm]
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
      rfl
    have hre :
        ∑ typeOf : Fin n → Finset (Fin b), W typeOf * ∏ t : Fin q, costOf b (localA typeOf α t) =
        ∑ pair : (Fin q → Fin b → Finset (Fin b)) × (Fin rem → Finset (Fin b)),
          (∏ t : Fin q, costOf b (pair.1 t) * ∏ r : Fin b, w (pair.1 t r)) *
          (∏ l : Fin rem, w (pair.2 l)) := by
      rw [← Equiv.sum_comp eT.symm]
      refine Finset.sum_congr rfl ?_
      intro pair _
      have heq := hW_split (eT.symm pair)
      simp only [Equiv.apply_symm_apply] at heq
      rw [heq]
      have hloc : ∀ t, localA (eT.symm pair) α t = pair.1 t := by
        intro t
        funext r
        have h1 : splitEquiv n b hb (blockIdx hb t r) = Sum.inl (t, r) :=
          (splitEquiv n b hb).right_inv (Sum.inl (t, r))
        simp [localA, eT, h1]
      simp_rw [hloc]
      rw [mul_assoc, mul_comm (∏ l : Fin rem, w (pair.2 l)), ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro t _
      ring
    rw [hre, Fintype.sum_prod_type]
    have hfact_sum :
        (∑ A : Fin q → Fin b → Finset (Fin b), ∑ B : Fin rem → Finset (Fin b),
          (∏ t : Fin q, costOf b (A t) * ∏ r : Fin b, w (A t r)) *
          (∏ l : Fin rem, w (B l))) =
        (∑ A : Fin q → Fin b → Finset (Fin b),
          ∏ t : Fin q, costOf b (A t) * ∏ r : Fin b, w (A t r)) *
        (∑ B : Fin rem → Finset (Fin b), ∏ l : Fin rem, w (B l)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro A _
      rw [Finset.mul_sum]
    rw [hfact_sum]
    have hpart1 :
        (∑ A : Fin q → Fin b → Finset (Fin b),
          ∏ t : Fin q, costOf b (A t) * ∏ r : Fin b, w (A t r)) = (totalOf b w) ^ q := by
      rw [← Fintype.prod_sum (fun (_ : Fin q) (At : Fin b → Finset (Fin b)) =>
        costOf b At * ∏ r : Fin b, w (At r))]
      simp [totalOf]
    have hpart2 : (∑ B : Fin rem → Finset (Fin b), ∏ l : Fin rem, w (B l)) = M ^ rem := by
      rw [← Fintype.prod_sum (fun (_ : Fin rem) (T : Finset (Fin b)) => w T)]
      simp [M]
    rw [hpart1, hpart2]
  have hsum_WR :
      (b.factorial) ^ q * ∑ typeOf : Fin n → Finset (Fin b), W typeOf * R typeOf =
      n.factorial * (totalOf b w) ^ q * M ^ rem := by
    have h1 :
        ∑ typeOf : Fin n → Finset (Fin b), W typeOf * R typeOf =
        Allocs.card * ((totalOf b w) ^ q * M ^ rem) := by
      dsimp [R]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun α _ => hterm_avg α)]
      simp [Fintype.card_coe]
    rw [h1]
    have hcard := allocs_card_mul n b hb
    calc (b.factorial) ^ q * (Allocs.card * ((totalOf b w) ^ q * M ^ rem))
        = (Allocs.card * (b.factorial) ^ q) * ((totalOf b w) ^ q * M ^ rem) := by ring
      _ = n.factorial * ((totalOf b w) ^ q * M ^ rem) := by rw [hcard]
      _ = n.factorial * (totalOf b w) ^ q * M ^ rem := by ring
  have hsum_le : ∑ typeOf : Fin n → Finset (Fin b), W typeOf * R typeOf ≤
      ∑ typeOf : Fin n → Finset (Fin b), W typeOf * 2 ^ d := by
    have hmul_le :
        (b.factorial) ^ q * ∑ typeOf : Fin n → Finset (Fin b), W typeOf * R typeOf ≤
        (b.factorial) ^ q * (M ^ n * 2 ^ d) := by
      rw [hsum_WR]
      have hdiv : q * b + rem = n := by
        dsimp [q, rem]
        have := Nat.div_add_mod n b
        have := Nat.mul_comm b (n / b)
        omega
      have hpow : (b.factorial * M ^ b) ^ q * M ^ rem = (b.factorial) ^ q * M ^ n := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, mul_comm b q, hdiv]
      calc n.factorial * (totalOf b w) ^ q * M ^ rem
          ≤ (2 ^ d * (b.factorial * M ^ b) ^ q) * M ^ rem := Nat.mul_le_mul_right _ hbud
        _ = 2 ^ d * ((b.factorial * M ^ b) ^ q * M ^ rem) := by ring
        _ = 2 ^ d * ((b.factorial) ^ q * M ^ n) := by rw [hpow]
        _ = (b.factorial) ^ q * (M ^ n * 2 ^ d) := by ring
    have hbf_pos : 0 < (b.factorial) ^ q := pow_pos (Nat.factorial_pos b) q
    have hle := Nat.le_of_mul_le_mul_left hmul_le hbf_pos
    rw [← Finset.sum_mul, hsumW]
    exact hle
  have hex_good : ∃ typeOf : Fin n → Finset (Fin b), 0 < W typeOf ∧ R typeOf ≤ 2 ^ d := by
    by_contra hall
    push Not at hall
    have hgt_one : ∃ typeOf : Fin n → Finset (Fin b), 0 < W typeOf := by
      by_contra hnone
      push Not at hnone
      have hzero : ∑ typeOf : Fin n → Finset (Fin b), W typeOf = 0 :=
        Finset.sum_eq_zero (fun t _ => Nat.le_zero.mp (hnone t))
      rw [hsumW] at hzero
      have hpos : 0 < M ^ n := pow_pos hM n
      omega
    rcases hgt_one with ⟨t0, ht0⟩
    have hstrict :
        ∑ typeOf : Fin n → Finset (Fin b), W typeOf * 2 ^ d <
        ∑ typeOf : Fin n → Finset (Fin b), W typeOf * R typeOf := by
      refine Finset.sum_lt_sum ?_ ⟨t0, Finset.mem_univ t0, ?_⟩
      · intro t _
        by_cases hWt : 0 < W t
        · exact Nat.mul_le_mul_left _ (le_of_lt (hall t hWt))
        · have h0 : W t = 0 := by omega
          simp [h0]
      · exact Nat.mul_lt_mul_of_pos_left (hall t0 ht0) ht0
    omega
  rcases hex_good with ⟨typeOf, hWpos, hRle⟩
  have hwpos : ∀ j : Fin n, 0 < w (typeOf j) := by
    intro j
    by_contra h0
    have hz : w (typeOf j) = 0 := by omega
    have hW0 : W typeOf = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hz
    omega
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun e : Fin n × Fin n =>
      (⟨e.1.val % b, Nat.mod_lt _ hb⟩ : Fin b) ∈ typeOf e.2)
  let F_loc : ∀ (α : { α // α ∈ Allocs }) (t : Fin q),
      Fin (costOf b (localA typeOf α t)) → Finset (Finset (Fin b × Fin b)) :=
    fun α t => Classical.choose (costOf_attained b (localA typeOf α t)).2
  have hF_loc : ∀ (α : { α // α ∈ Allocs }) (t : Fin q),
      isValidPart (boardP b (localA typeOf α t)) (F_loc α t) :=
    fun α t => Classical.choose_spec (costOf_attained b (localA typeOf α t)).2
  let PieceIdx := Σ α : { α // α ∈ Allocs }, ∀ t : Fin q, Fin (costOf b (localA typeOf α t))
  have hcard_idx : Fintype.card PieceIdx = R typeOf := by
    simp [PieceIdx, R, Fintype.card_sigma, Fintype.card_pi]
  let eIdx : Fin (R typeOf) ≃ PieceIdx := (Fintype.equivFinOfCardEq hcard_idx).symm
  let liftGraph : ∀ (α : { α // α ∈ Allocs }),
      (Fin q → Finset (Fin b × Fin b)) → Finset (Fin n × Fin n) :=
    fun α Xs =>
      Finset.univ.filter (fun e : Fin n × Fin n =>
        match splitEquiv n b hb e.1 with
        | Sum.inl (t, r) =>
            match splitEquiv n b hb ((rep α).symm e.2) with
            | Sum.inl (t', j') => t = t' ∧ (r, j') ∈ Xs t
            | Sum.inr _ => False
        | Sum.inr l => e.2 = rep α (remIdx l))
  have hlift_perm : ∀ (α : { α // α ∈ Allocs }) (τ : Fin q → Equiv.Perm (Fin b)),
      ∃ σ : Equiv.Perm (Fin n),
        allocOf n b hb σ = α.1 ∧
        graphOf σ = liftGraph α (fun t => graphOf (τ t)) := by
    intro α τ
    let localPerm : Equiv.Perm ((Fin q × Fin b) ⊕ Fin rem) :=
      { toFun := fun x =>
          match x with
          | Sum.inl (t, r) => Sum.inl (t, τ t r)
          | Sum.inr l => Sum.inr l
        invFun := fun x =>
          match x with
          | Sum.inl (t, r) => Sum.inl (t, (τ t).symm r)
          | Sum.inr l => Sum.inr l
        left_inv := fun x => by rcases x with ⟨t, r⟩ | l <;> simp
        right_inv := fun x => by rcases x with ⟨t, r⟩ | l <;> simp }
    let σ : Equiv.Perm (Fin n) :=
      rep α * ((splitEquiv n b hb).trans (localPerm.trans (splitEquiv n b hb).symm))
    have hσ_block : ∀ t r, σ (blockIdx hb t r) = rep α (blockIdx hb t (τ t r)) := by
      intro t r
      have h1 : splitEquiv n b hb (blockIdx hb t r) = Sum.inl (t, r) :=
        (splitEquiv n b hb).right_inv (Sum.inl (t, r))
      dsimp [σ]
      rw [h1]
      rfl
    have hσ_rem : ∀ (l : Fin (n % b)), σ (remIdx l) = rep α (remIdx l) := by
      intro l
      have h1 : splitEquiv n b hb (remIdx l) = Sum.inr l :=
        (splitEquiv n b hb).right_inv (Sum.inr l)
      dsimp [σ]
      rw [h1]
      rfl
    refine ⟨σ, ?_, ?_⟩
    · rw [← hrep α]
      apply Prod.ext
      · funext t
        ext y
        simp only [allocOf, Finset.mem_image, Finset.mem_univ, true_and, hσ_block]
        constructor
        · rintro ⟨r, rfl⟩; exact ⟨τ t r, rfl⟩
        · rintro ⟨r, rfl⟩; exact ⟨(τ t).symm r, by simp⟩
      · funext l
        exact hσ_rem l
    · ext ⟨i, j⟩
      rw [mem_graphOf]
      simp only [liftGraph, Finset.mem_filter, Finset.mem_univ, true_and]
      have hi : i = (splitEquiv n b hb).symm (splitEquiv n b hb i) :=
        ((splitEquiv n b hb).symm_apply_apply i).symm
      have hj : j = rep α ((splitEquiv n b hb).symm (splitEquiv n b hb ((rep α).symm j))) := by
        simp
      cases h1 : splitEquiv n b hb i with
      | inl tr =>
          rcases tr with ⟨t, r⟩
          have hi' : i = blockIdx hb t r := by
            rw [hi, h1]
            rfl
          rw [hi', hσ_block]
          cases h2 : splitEquiv n b hb ((rep α).symm j) with
          | inl tj =>
              rcases tj with ⟨t', j'⟩
              have hj' : j = rep α (blockIdx hb t' j') := by
                rw [hj, h2]
                rfl
              dsimp only
              rw [hj', mem_graphOf]
              constructor
              · intro heq
                have h3 := congrArg (splitEquiv n b hb) ((rep α).injective heq)
                have hr1 : splitEquiv n b hb (blockIdx hb t (τ t r)) = Sum.inl (t, τ t r) :=
                  (splitEquiv n b hb).right_inv (Sum.inl (t, τ t r))
                have hr2 : splitEquiv n b hb (blockIdx hb t' j') = Sum.inl (t', j') :=
                  (splitEquiv n b hb).right_inv (Sum.inl (t', j'))
                rw [hr1, hr2] at h3
                exact Prod.mk.inj (Sum.inl.inj h3)
              · rintro ⟨rfl, rfl⟩
                rfl
          | inr l =>
              have hj' : j = rep α (remIdx l) := by
                rw [hj, h2]
                rfl
              dsimp only
              rw [hj']
              simp only [iff_false]
              intro heq
              have h3 := congrArg (splitEquiv n b hb) ((rep α).injective heq)
              have hr1 : splitEquiv n b hb (blockIdx hb t (τ t r)) = Sum.inl (t, τ t r) :=
                (splitEquiv n b hb).right_inv (Sum.inl (t, τ t r))
              have hr2 : splitEquiv n b hb (remIdx l) = Sum.inr l :=
                (splitEquiv n b hb).right_inv (Sum.inr l)
              rw [hr1, hr2] at h3
              cases h3
      | inr l =>
          have hi' : i = remIdx l := by
            rw [hi, h1]
            rfl
          dsimp only
          rw [hi', hσ_rem]
          exact eq_comm
  have hlift_join : ∀ (α : { α // α ∈ Allocs }) (Xs Ys : Fin q → Finset (Fin b × Fin b)),
      joinP P (liftGraph α Xs) (liftGraph α Ys) =
      liftGraph α (fun t => joinP (boardP b (localA typeOf α t)) (Xs t) (Ys t)) := by
    intro α Xs Ys
    ext ⟨i, j⟩
    have hi : i = (splitEquiv n b hb).symm (splitEquiv n b hb i) :=
      ((splitEquiv n b hb).symm_apply_apply i).symm
    have hj : j = rep α ((splitEquiv n b hb).symm (splitEquiv n b hb ((rep α).symm j))) := by
      simp
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, liftGraph,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : splitEquiv n b hb i with
    | inl tr =>
        rcases tr with ⟨t, r⟩
        have hi' : i = blockIdx hb t r := by rw [hi, h1]; rfl
        have hmod : (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b) = r := by
          apply Fin.ext
          rw [hi']
          dsimp [blockIdx]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        cases h2 : splitEquiv n b hb ((rep α).symm j) with
        | inl tj =>
            rcases tj with ⟨t', j'⟩
            have hj' : j = rep α (blockIdx hb t' j') := by rw [hj, h2]; rfl
            by_cases htt : t = t'
            · subst htt
              have hPiff : (i, j) ∈ P ↔ (r, j') ∈ boardP b (localA typeOf α t) := by
                simp only [P, boardP, localA, Finset.mem_filter, Finset.mem_univ, true_and,
                  hmod, hj']
              by_cases hP : (i, j) ∈ P
              · have hPb := hPiff.mp hP
                simp [hP, hPb, joinP]
              · have hPb : (r, j') ∉ boardP b (localA typeOf α t) := fun h => hP (hPiff.mpr h)
                simp [hP, hPb, joinP]
            · simp [htt]
        | inr l =>
            simp
    | inr l =>
        by_cases hP : (i, j) ∈ P <;> simp [hP]
  have hlift_meet : ∀ (α : { α // α ∈ Allocs }) (Xs Ys : Fin q → Finset (Fin b × Fin b)),
      meetP P (liftGraph α Xs) (liftGraph α Ys) =
      liftGraph α (fun t => meetP (boardP b (localA typeOf α t)) (Xs t) (Ys t)) := by
    intro α Xs Ys
    ext ⟨i, j⟩
    have hi : i = (splitEquiv n b hb).symm (splitEquiv n b hb i) :=
      ((splitEquiv n b hb).symm_apply_apply i).symm
    have hj : j = rep α ((splitEquiv n b hb).symm (splitEquiv n b hb ((rep α).symm j))) := by
      simp
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, liftGraph,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : splitEquiv n b hb i with
    | inl tr =>
        rcases tr with ⟨t, r⟩
        have hi' : i = blockIdx hb t r := by rw [hi, h1]; rfl
        have hmod : (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b) = r := by
          apply Fin.ext
          rw [hi']
          dsimp [blockIdx]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        cases h2 : splitEquiv n b hb ((rep α).symm j) with
        | inl tj =>
            rcases tj with ⟨t', j'⟩
            have hj' : j = rep α (blockIdx hb t' j') := by rw [hj, h2]; rfl
            by_cases htt : t = t'
            · subst htt
              have hPiff : (i, j) ∈ P ↔ (r, j') ∈ boardP b (localA typeOf α t) := by
                simp only [P, boardP, localA, Finset.mem_filter, Finset.mem_univ, true_and,
                  hmod, hj']
              by_cases hP : (i, j) ∈ P
              · have hPb := hPiff.mp hP
                simp [hP, hPb, meetP]
              · have hPb : (r, j') ∉ boardP b (localA typeOf α t) := fun h => hP (hPiff.mpr h)
                simp [hP, hPb, meetP]
            · simp [htt]
        | inr l =>
            simp
    | inr l =>
        by_cases hP : (i, j) ∈ P <;> simp [hP]
  let pieceOfIdx : PieceIdx → Finset (Finset (Fin n × Fin n)) := fun idx =>
    (Fintype.piFinset (fun t : Fin q => F_loc idx.1 t (idx.2 t))).image (liftGraph idx.1)
  let F : Fin (R typeOf) → Finset (Finset (Fin n × Fin n)) := fun m => pieceOfIdx (eIdx m)
  have hlift_inj_same : ∀ (α : { α // α ∈ Allocs }) (Xs Ys : Fin q → Finset (Fin b × Fin b)),
      liftGraph α Xs = liftGraph α Ys → Xs = Ys := by
    intro α Xs Ys heq
    funext t
    ext ⟨r, j'⟩
    have h1 := congrArg (fun G => (blockIdx hb t r, rep α (blockIdx hb t j')) ∈ G) heq
    have hs1 : splitEquiv n b hb (blockIdx hb t r) = Sum.inl (t, r) :=
      (splitEquiv n b hb).right_inv (Sum.inl (t, r))
    have hs2 : splitEquiv n b hb (blockIdx hb t j') = Sum.inl (t, j') :=
      (splitEquiv n b hb).right_inv (Sum.inl (t, j'))
    simpa [liftGraph, hs1, hs2] using h1
  have hvalid : isValidPart P F := by
    constructor
    · intro X hX
      rcases hX with ⟨σ, hσ⟩
      have hXeq : X = graphOf σ := eq_graphOf_of_legal hσ
      subst hXeq
      let α : { α // α ∈ Allocs } :=
        ⟨allocOf n b hb σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩⟩
      have hblock_img : ∀ t r, ∃ r' : Fin b, σ (blockIdx hb t r) = rep α (blockIdx hb t r') := by
        intro t r
        have h1 := congrFun (congrArg Prod.fst (hrep α)) t
        have hmem : σ (blockIdx hb t r) ∈ (allocOf n b hb (rep α)).1 t := by
          rw [h1]
          exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
        exact ⟨r', hr'.symm⟩
      let f : Fin q → Fin b → Fin b := fun t r => Classical.choose (hblock_img t r)
      have hf : ∀ t r, σ (blockIdx hb t r) = rep α (blockIdx hb t (f t r)) :=
        fun t r => Classical.choose_spec (hblock_img t r)
      have hfinj : ∀ t, Function.Injective (f t) := by
        intro t r1 r2 heq
        have h1 : σ (blockIdx hb t r1) = σ (blockIdx hb t r2) := by rw [hf t r1, hf t r2, heq]
        have h2 := congrArg (splitEquiv n b hb) (σ.injective h1)
        have hr1 : splitEquiv n b hb (blockIdx hb t r1) = Sum.inl (t, r1) :=
          (splitEquiv n b hb).right_inv (Sum.inl (t, r1))
        have hr2 : splitEquiv n b hb (blockIdx hb t r2) = Sum.inl (t, r2) :=
          (splitEquiv n b hb).right_inv (Sum.inl (t, r2))
        rw [hr1, hr2] at h2
        cases h2
        rfl
      let τ : Fin q → Equiv.Perm (Fin b) :=
        fun t => Equiv.ofBijective (f t) (Finite.injective_iff_bijective.mp (hfinj t))
      have hgraph_eq : graphOf σ = liftGraph α (fun t => graphOf (τ t)) := by
        rcases hlift_perm α τ with ⟨σ', _, hσ'g⟩
        have hσeq : σ = σ' := by
          apply Equiv.ext
          intro i
          have hmem : (i, σ i) ∈ liftGraph α (fun t => graphOf (τ t)) := by
            simp only [liftGraph, Finset.mem_filter, Finset.mem_univ, true_and]
            have hi : i = (splitEquiv n b hb).symm (splitEquiv n b hb i) :=
              ((splitEquiv n b hb).symm_apply_apply i).symm
            cases h1 : splitEquiv n b hb i with
            | inl tr =>
                rcases tr with ⟨t, r⟩
                have hi' : i = blockIdx hb t r := by rw [hi, h1]; rfl
                rw [hi', hf t r]
                have hs : splitEquiv n b hb (blockIdx hb t (f t r)) = Sum.inl (t, f t r) :=
                  (splitEquiv n b hb).right_inv (Sum.inl (t, f t r))
                simp [hs, mem_graphOf, τ]
            | inr l =>
                have hi' : i = remIdx l := by rw [hi, h1]; rfl
                rw [hi']
                exact (congrFun (congrArg Prod.snd (hrep α)) l).symm
          rw [← hσ'g, mem_graphOf] at hmem
          exact hmem.symm
        rw [hσeq, hσ'g]
      have huniq_t : ∀ t : Fin q, ∃! k, graphOf (τ t) ∈ F_loc α t k :=
        fun t => (hF_loc α t).1 (graphOf (τ t)) (graphOf_legal (τ t))
      let kvec : ∀ t : Fin q, Fin (costOf b (localA typeOf α t)) :=
        fun t => Classical.choose (huniq_t t)
      have hkvec : ∀ t : Fin q, graphOf (τ t) ∈ F_loc α t (kvec t) :=
        fun t => (Classical.choose_spec (huniq_t t)).1
      let idx0 : PieceIdx := ⟨α, kvec⟩
      refine ⟨eIdx.symm idx0, ?_, ?_⟩
      · have hmem0 : graphOf σ ∈ pieceOfIdx idx0 :=
          Finset.mem_image.mpr ⟨fun t => graphOf (τ t), Fintype.mem_piFinset.mpr hkvec, hgraph_eq.symm⟩
        simpa [F] using hmem0
      · intro m hm
        simp only [F, pieceOfIdx, Finset.mem_image, Fintype.mem_piFinset] at hm
        rcases hm with ⟨Xs, hXs, hlift_eq⟩
        rcases hm_idx : eIdx m with ⟨α', kvec'⟩
        rw [hm_idx] at hXs hlift_eq
        have hXs_leg : ∀ t, ∃ τt : Equiv.Perm (Fin b), Xs t = graphOf τt := by
          intro t
          rcases ((hF_loc α' t).2 (kvec' t)).2.1 (Xs t) (hXs t) with ⟨τt, hτt⟩
          exact ⟨τt, eq_graphOf_of_legal hτt⟩
        let τ' : Fin q → Equiv.Perm (Fin b) := fun t => Classical.choose (hXs_leg t)
        have hτ' : ∀ t, Xs t = graphOf (τ' t) := fun t => Classical.choose_spec (hXs_leg t)
        rcases hlift_perm α' τ' with ⟨σ', hσ'alloc, hσ'g⟩
        have hσeq : σ' = σ := by
          apply graphOf_inj
          rw [hσ'g]
          have hfun : (fun t => graphOf (τ' t)) = Xs := funext (fun t => (hτ' t).symm)
          rw [hfun, hlift_eq]
        have hαeq : α' = α := Subtype.ext (hσ'alloc.symm.trans (hσeq ▸ rfl))
        subst hαeq
        have hXseq : Xs = fun t => graphOf (τ t) := hlift_inj_same α _ _ (hlift_eq.trans hgraph_eq)
        have hkvec_eq : kvec' = kvec := by
          funext t
          have hmem' : graphOf (τ t) ∈ F_loc α t (kvec' t) := by
            have := hXs t
            rwa [congrFun hXseq t] at this
          exact (Classical.choose_spec (huniq_t t)).2 (kvec' t) hmem'
        subst hkvec_eq
        apply eIdx.injective
        simp [idx0, hm_idx]
    · intro m
      dsimp [F, pieceOfIdx]
      rcases eIdx m with ⟨α, kvec⟩
      dsimp
      refine ⟨?_, ?_, ?_⟩
      · have hex : ∀ t : Fin q, (F_loc α t (kvec t)).Nonempty :=
          fun t => ((hF_loc α t).2 (kvec t)).1
        let Xs : Fin q → Finset (Fin b × Fin b) := fun t => Classical.choose (hex t)
        have hXs : ∀ t, Xs t ∈ F_loc α t (kvec t) := fun t => Classical.choose_spec (hex t)
        exact ⟨liftGraph α Xs, Finset.mem_image.mpr ⟨Xs, Fintype.mem_piFinset.mpr hXs, rfl⟩⟩
      · intro X hX
        rcases Finset.mem_image.mp hX with ⟨Xs, hXs, rfl⟩
        rw [Fintype.mem_piFinset] at hXs
        have hleg : ∀ t, ∃ τt : Equiv.Perm (Fin b), Xs t = graphOf τt := by
          intro t
          rcases ((hF_loc α t).2 (kvec t)).2.1 (Xs t) (hXs t) with ⟨τt, hτt⟩
          exact ⟨τt, eq_graphOf_of_legal hτt⟩
        let τ : Fin q → Equiv.Perm (Fin b) := fun t => Classical.choose (hleg t)
        have hτ : (fun t => graphOf (τ t)) = Xs := funext (fun t => (Classical.choose_spec (hleg t)).symm)
        rcases hlift_perm α τ with ⟨σ, _, hσg⟩
        rw [← hτ, ← hσg]
        exact graphOf_legal σ
      · intro X hX Y hY
        rcases Finset.mem_image.mp hX with ⟨Xs, hXs, rfl⟩
        rcases Finset.mem_image.mp hY with ⟨Ys, hYs, rfl⟩
        rw [Fintype.mem_piFinset] at hXs hYs
        rw [hlift_join, hlift_meet]
        constructor
        · refine Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr (fun t => ?_), rfl⟩
          exact (((hF_loc α t).2 (kvec t)).2.2 (Xs t) (hXs t) (Ys t) (hYs t)).1
        · refine Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr (fun t => ?_), rfl⟩
          exact (((hF_loc α t).2 (kvec t)).2.2 (Xs t) (hXs t) (Ys t) (hYs t)).2
  have hR1 : 1 ≤ R typeOf := by
    rcases hvalid.1 (graphOf (1 : Equiv.Perm (Fin n))) (graphOf_legal 1) with ⟨m, _, _⟩
    have hlt := m.isLt
    omega
  exact ⟨typeOf, R typeOf, F, hwpos, hR1, hRle, hvalid⟩

private inductive Vert (n d r : Nat) : Type
  | cut : Fin d → Vert n d r
  | cutS : Fin d → Vert n d r
  | cutT : Fin d → Vert n d r
  | actS : Fin r → Vert n d r
  | oppT : Fin r → Vert n d r
  | actT : Fin r → Vert n d r
  | oppS : Fin r → Vert n d r
  | port : Fin n × Fin n → Vert n d r
  | portBar : Fin n × Fin n → Vert n d r
  | locPos : Fin r → Fin n × Fin n → Vert n d r
  | locNeg : Fin r → Fin n × Fin n → Vert n d r
  deriving DecidableEq

private def vertEquivSum (n d r : Nat) :
    Vert n d r ≃
      ((((((((((Fin d ⊕ Fin d) ⊕ Fin d) ⊕ Fin r) ⊕ Fin r) ⊕ Fin r) ⊕ Fin r) ⊕
        (Fin n × Fin n)) ⊕ (Fin n × Fin n)) ⊕ (Fin r × (Fin n × Fin n))) ⊕
        (Fin r × (Fin n × Fin n))) where
  toFun
    | .cut j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))))))
    | .cutS j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))))
    | .cutT j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))))
    | .actS m => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))))
    | .oppT m => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))))
    | .actT m => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))
    | .oppS m => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))
    | .port e => Sum.inl (Sum.inl (Sum.inl (Sum.inr e)))
    | .portBar e => Sum.inl (Sum.inl (Sum.inr e))
    | .locPos m e => Sum.inl (Sum.inr (m, e))
    | .locNeg m e => Sum.inr (m, e)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))))))) => .cut j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))))) => .cutS j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))) => .cutT j
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))))) => .actS m
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))) => .oppT m
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))) => .actT m
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))) => .oppS m
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr e))) => .port e
    | Sum.inl (Sum.inl (Sum.inr e)) => .portBar e
    | Sum.inl (Sum.inr (m, e)) => .locPos m e
    | Sum.inr (m, e) => .locNeg m e
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with (((((((((j | j) | j) | m) | m) | m) | m) | e) | e) | ⟨m, e⟩) | ⟨m, e⟩ <;> rfl

private instance vertFintype (n d r : Nat) : Fintype (Vert n d r) :=
  Fintype.ofEquiv _ (vertEquivSum n d r).symm

private def vInD {n d r : Nat} : Vert n d r → Bool
  | .cut _ => true
  | _ => false

private noncomputable def vInS {n d r : Nat} (P : Finset (Fin n × Fin n)) : Vert n d r → Bool
  | .cut _ => false
  | .cutS _ => true
  | .cutT _ => false
  | .actS _ => true
  | .oppT _ => false
  | .actT _ => false
  | .oppS _ => true
  | .port e => decide (e ∈ P)
  | .portBar e => !decide (e ∈ P)
  | .locPos _ _ => true
  | .locNeg _ _ => false

private def vWeight (n d r : Nat) : Vert n d r → Nat :=
  let c := n * n
  let B2 := c + 1
  let A2 := 2 * B2
  let K24 := (2 * B2 + c) + (r - 1) * (2 * A2 + 2 * c)
  let W3 := K24 + 1
  let W1 := c * W3 + K24 + 1
  fun v =>
    match v with
    | .cut _ => 2 * W1
    | .cutS _ => W1
    | .cutT _ => W1
    | .actS _ => A2
    | .oppT _ => B2
    | .actT _ => A2
    | .oppS _ => B2
    | .port _ => W3
    | .portBar _ => W3
    | .locPos _ _ => 1
    | .locNeg _ _ => 1

private lemma vWeight_pos (n d r : Nat) (v : Vert n d r) : 0 < vWeight n d r v := by
  cases v <;> dsimp [vWeight] <;> omega

private def isPosPort {n d r : Nat} (P : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    Vert n d r → Prop
  | .port e' => e' = e ∧ e ∈ P
  | .portBar e' => e' = e ∧ e ∉ P
  | _ => False

private def isNegPort {n d r : Nat} (P : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    Vert n d r → Prop
  | .port e' => e' = e ∧ e ∉ P
  | .portBar e' => e' = e ∧ e ∈ P
  | _ => False

private def vAdj {n d r : Nat} (P : Finset (Fin n × Fin n))
    (u : Fin r → Fin d → Bool)
    (forcedIn forcedOut : Fin r → Fin n × Fin n → Prop)
    (imp : Fin r → Fin n × Fin n → Fin n × Fin n → Prop) :
    Vert n d r → Vert n d r → Prop
  | .cut j, .cutS j' => j = j'
  | .cut j, .cutT j' => j = j'
  | .actS m, .cut j => u m j = true
  | .actS m, .cutT j => u m j = false
  | .actT m, .cut j => u m j = true
  | .actT m, .cutS j => u m j = false
  | .actS m, .oppT m' => m = m'
  | .actT m, .oppS m' => m = m'
  | .port e, .portBar e' => e = e'
  | .locPos m e, .locNeg m' e' => m = m' ∧ e = e'
  | .locPos m _, .oppT m' => m = m'
  | .locNeg m _, .oppS m' => m = m'
  | .locPos _ e, .port e' => e' = e ∧ e ∉ P
  | .locPos _ e, .portBar e' => e' = e ∧ e ∈ P
  | .locNeg _ e, .port e' => e' = e ∧ e ∈ P
  | .locNeg _ e, .portBar e' => e' = e ∧ e ∉ P
  | .locNeg m e1, .locPos m' e2 => m = m' ∧ imp m e1 e2
  | .actT m, .port e => forcedIn m e ∧ e ∈ P
  | .actT m, .portBar e => forcedIn m e ∧ e ∉ P
  | .actS m, .port e => forcedOut m e ∧ e ∉ P
  | .actS m, .portBar e => forcedOut m e ∧ e ∈ P
  | _, _ => False

private lemma vAdj_ne {n d r : Nat} (P : Finset (Fin n × Fin n))
    (u : Fin r → Fin d → Bool)
    (forcedIn forcedOut : Fin r → Fin n × Fin n → Prop)
    (imp : Fin r → Fin n × Fin n → Fin n × Fin n → Prop)
    (x y : Vert n d r) (h : vAdj P u forcedIn forcedOut imp x y) : x ≠ y := by
  intro heq
  subst heq
  cases x <;> simp [vAdj] at h

private lemma vAdj_bipartite {n d r : Nat} (P : Finset (Fin n × Fin n))
    (u : Fin r → Fin d → Bool)
    (forcedIn forcedOut : Fin r → Fin n × Fin n → Prop)
    (imp : Fin r → Fin n × Fin n → Fin n × Fin n → Prop)
    (x y : Vert n d r) (h : vAdj P u forcedIn forcedOut imp x y)
    (hx : vInD x = false) (hy : vInD y = false) :
    vInS P x ≠ vInS P y := by
  cases x <;> cases y <;> simp [vAdj, vInD, vInS] at h hx hy ⊢
  · exact h.2
  · exact h.2
  · exact h.2
  · exact h.2
  · subst h; rename_i a; by_cases hP : a ∈ P <;> simp [hP]
  · rcases h with ⟨rfl, hP⟩; exact hP
  · rcases h with ⟨rfl, hP⟩; exact hP
  · rcases h with ⟨rfl, hP⟩; exact hP
  · rcases h with ⟨rfl, hP⟩; exact hP

private lemma vSum_split {n d r : Nat} (C : Finset (Vert n d r)) :
    let c := n * n
    let B2 := c + 1
    let A2 := 2 * B2
    let K24 := (2 * B2 + c) + (r - 1) * (2 * A2 + 2 * c)
    let W3 := K24 + 1
    let W1 := c * W3 + K24 + 1
    C.sum (vWeight n d r) =
      (∑ j : Fin d,
        ((if Vert.cut j ∈ C then 2 * W1 else 0) +
         (if Vert.cutS j ∈ C then W1 else 0) +
         (if Vert.cutT j ∈ C then W1 else 0))) +
      (∑ e : Fin n × Fin n,
        ((if Vert.port e ∈ C then W3 else 0) +
         (if Vert.portBar e ∈ C then W3 else 0))) +
      (∑ m : Fin r,
        ((if Vert.actS m ∈ C then A2 else 0) +
         (if Vert.oppT m ∈ C then B2 else 0) +
         (if Vert.actT m ∈ C then A2 else 0) +
         (if Vert.oppS m ∈ C then B2 else 0) +
         (∑ e : Fin n × Fin n,
           ((if Vert.locPos m e ∈ C then 1 else 0) +
            (if Vert.locNeg m e ∈ C then 1 else 0))))) := by
  intro c B2 A2 K24 W3 W1
  have h1 : C.sum (vWeight n d r) = ∑ v : Vert n d r, if v ∈ C then vWeight n d r v else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext v
    simp
  rw [h1, ← Equiv.sum_comp (vertEquivSum n d r).symm]
  simp only [Fintype.sum_sum_type]
  have hcut :
      (∑ j : Fin d, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))))))))) else 0) =
      ∑ j : Fin d, if Vert.cut j ∈ C then 2 * W1 else 0 := rfl
  have hcutS :
      (∑ j : Fin d, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))))))) else 0) =
      ∑ j : Fin d, if Vert.cutS j ∈ C then W1 else 0 := rfl
  have hcutT :
      (∑ j : Fin d, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))))))))) else 0) =
      ∑ j : Fin d, if Vert.cutT j ∈ C then W1 else 0 := rfl
  have hactS :
      (∑ m : Fin r, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))))))) else 0) =
      ∑ m : Fin r, if Vert.actS m ∈ C then A2 else 0 := rfl
  have hoppT :
      (∑ m : Fin r, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))))) else 0) =
      ∑ m : Fin r, if Vert.oppT m ∈ C then B2 else 0 := rfl
  have hactT :
      (∑ m : Fin r, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))))) else 0) =
      ∑ m : Fin r, if Vert.actT m ∈ C then A2 else 0 := rfl
  have hoppS :
      (∑ m : Fin r, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m))))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr m)))))) else 0) =
      ∑ m : Fin r, if Vert.oppS m ∈ C then B2 else 0 := rfl
  have hport :
      (∑ e : Fin n × Fin n, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr e)))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inl (Sum.inr e))))) else 0) =
      ∑ e : Fin n × Fin n, if Vert.port e ∈ C then W3 else 0 := rfl
  have hportB :
      (∑ e : Fin n × Fin n, if (vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inr e))) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inl (Sum.inr e)))) else 0) =
      ∑ e : Fin n × Fin n, if Vert.portBar e ∈ C then W3 else 0 := rfl
  have hlocP :
      (∑ p : Fin r × (Fin n × Fin n), if (vertEquivSum n d r).symm (Sum.inl (Sum.inr p)) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inl (Sum.inr p))) else 0) =
      ∑ m : Fin r, ∑ e : Fin n × Fin n, if Vert.locPos m e ∈ C then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  have hlocN :
      (∑ p : Fin r × (Fin n × Fin n), if (vertEquivSum n d r).symm (Sum.inr p) ∈ C then
          vWeight n d r ((vertEquivSum n d r).symm (Sum.inr p)) else 0) =
      ∑ m : Fin r, ∑ e : Fin n × Fin n, if Vert.locNeg m e ∈ C then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hcut, hcutS, hcutT, hactS, hoppT, hactT, hoppS, hport, hportB, hlocP, hlocN]
  simp only [Finset.sum_add_distrib]
  omega

private noncomputable def buildVertCover {n d r : Nat}
    (P : Finset (Fin n × Fin n)) (u : Fin r → Fin d → Bool)
    (m0 : Fin r) (X : Finset (Fin n × Fin n)) : Finset (Vert n d r) :=
  Finset.univ.filter (fun v =>
    match v with
    | .cut j => u m0 j = true
    | .cutS j => u m0 j = false
    | .cutT j => u m0 j = false
    | .actS m => m ≠ m0
    | .oppT m => m = m0
    | .actT m => m ≠ m0
    | .oppS m => m = m0
    | .port e => e ∈ X
    | .portBar e => e ∉ X
    | .locPos m e => m ≠ m0 ∨ e ∈ tilde P X
    | .locNeg m e => m ≠ m0 ∨ e ∉ tilde P X)

private lemma mem_buildVertCover {n d r : Nat}
    (P : Finset (Fin n × Fin n)) (u : Fin r → Fin d → Bool)
    (m0 : Fin r) (X : Finset (Fin n × Fin n)) :
    (∀ j, Vert.cut j ∈ buildVertCover P u m0 X ↔ u m0 j = true) ∧
    (∀ j, Vert.cutS j ∈ buildVertCover P u m0 X ↔ u m0 j = false) ∧
    (∀ j, Vert.cutT j ∈ buildVertCover P u m0 X ↔ u m0 j = false) ∧
    (∀ m, Vert.actS m ∈ buildVertCover P u m0 X ↔ m ≠ m0) ∧
    (∀ m, Vert.oppT m ∈ buildVertCover P u m0 X ↔ m = m0) ∧
    (∀ m, Vert.actT m ∈ buildVertCover P u m0 X ↔ m ≠ m0) ∧
    (∀ m, Vert.oppS m ∈ buildVertCover P u m0 X ↔ m = m0) ∧
    (∀ e, Vert.port e ∈ buildVertCover P u m0 X ↔ e ∈ X) ∧
    (∀ e, Vert.portBar e ∈ buildVertCover P u m0 X ↔ e ∉ X) ∧
    (∀ m e, Vert.locPos m e ∈ buildVertCover P u m0 X ↔ m ≠ m0 ∨ e ∈ tilde P X) ∧
    (∀ m e, Vert.locNeg m e ∈ buildVertCover P u m0 X ↔ m ≠ m0 ∨ e ∉ tilde P X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;>
    first | simp [buildVertCover] | (intro y; simp [buildVertCover])

private lemma realize_partition (n d r : Nat) (hr1 : 1 ≤ r) (hrd : r ≤ 2 ^ d)
    (P : Finset (Fin n × Fin n))
    (F : Fin r → Finset (Finset (Fin n × Fin n)))
    (hF : isValidPart P F) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (v : Fin N → Nat)
      (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N)),
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let opt := fun (C : Finset (Fin N)) =>
        cov C ∧ ∀ C' : Finset (Fin N), cov C' → C.sum v ≤ C'.sum v
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
        ∀ i j, p (i, j) ∈ C ↔ σ i = j
      D.card = d ∧ (∀ x, 0 < v x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ e, p e ∉ D) ∧
      (∀ i j, p (i, j) ∈ S ↔ (i, j) ∈ P) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) := by
  let u : Fin r → Fin d → Bool := fun m j => m.val.testBit j.val
  have hu_inj : Function.Injective u := by
    intro m1 m2 heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < d
    · exact congrFun heq ⟨j, hj⟩
    · have hle : 2 ^ d ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 : m1.val < 2 ^ j := lt_of_lt_of_le (lt_of_lt_of_le m1.isLt hrd) hle
      have h2 : m2.val < 2 ^ j := lt_of_lt_of_le (lt_of_lt_of_le m2.isLt hrd) hle
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  let L : Fin r → Finset (Finset (Fin n × Fin n)) := fun m => (F m).image (tilde P)
  have hL_char : ∀ (m : Fin r) (X : Finset (Fin n × Fin n)),
      X ∈ F m ↔
        (∀ e, (∀ W ∈ L m, e ∈ W) → e ∈ tilde P X) ∧
        (∀ e, (∀ W ∈ L m, e ∉ W) → e ∉ tilde P X) ∧
        (∀ e1 e2, (∀ W ∈ L m, e1 ∈ W → e2 ∈ W) → e1 ∈ tilde P X → e2 ∈ tilde P X) := by
    intro m X
    have hL_ne : (L m).Nonempty := (hF.2 m).1.image (tilde P)
    have hL_U : ∀ A ∈ L m, ∀ B ∈ L m, A ∪ B ∈ L m := by
      intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨X1, hX1, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨X2, hX2, rfl⟩
      rw [← tilde_joinP]
      exact Finset.mem_image.mpr ⟨_, ((hF.2 m).2.2 X1 hX1 X2 hX2).1, rfl⟩
    have hL_I : ∀ A ∈ L m, ∀ B ∈ L m, A ∩ B ∈ L m := by
      intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨X1, hX1, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨X2, hX2, rfl⟩
      rw [← tilde_meetP]
      exact Finset.mem_image.mpr ⟨_, ((hF.2 m).2.2 X1 hX1 X2 hX2).2, rfl⟩
    have hiff : X ∈ F m ↔ tilde P X ∈ L m := by
      constructor
      · intro hX
        exact Finset.mem_image.mpr ⟨X, hX, rfl⟩
      · intro hTX
        rcases Finset.mem_image.mp hTX with ⟨Y, hY, heq⟩
        have hXY : Y = X := by
          have := congrArg (tilde P) heq
          rwa [tilde_tilde, tilde_tilde] at this
        exact hXY ▸ hY
    rw [hiff]
    exact sublattice_char (L m) hL_ne hL_U hL_I (tilde P X)
  let forcedIn : Fin r → Fin n × Fin n → Prop := fun m e => ∀ W ∈ L m, e ∈ W
  let forcedOut : Fin r → Fin n × Fin n → Prop := fun m e => ∀ W ∈ L m, e ∉ W
  let imp : Fin r → Fin n × Fin n → Fin n × Fin n → Prop :=
    fun m e1 e2 => ∀ W ∈ L m, e1 ∈ W → e2 ∈ W
  let adj := vAdj P u forcedIn forcedOut imp
  let c := n * n
  let B2 := c + 1
  let A2 := 2 * B2
  let K24 := (2 * B2 + c) + (r - 1) * (2 * A2 + 2 * c)
  let W3 := K24 + 1
  let W1 := c * W3 + K24 + 1
  let K := 2 * d * W1 + c * W3 + K24
  have hcell_card : (Finset.univ : Finset (Fin n × Fin n)).card = c := by
    simp [c]
  have hbuild_valid : ∀ (m0 : Fin r) (X : Finset (Fin n × Fin n)), X ∈ F m0 →
      (∀ x y : Vert n d r, adj x y → x ∈ buildVertCover P u m0 X ∨ y ∈ buildVertCover P u m0 X) ∧
      (buildVertCover P u m0 X).sum (vWeight n d r) = K := by
    intro m0 X hXm0
    have hchar := (hL_char m0 X).mp hXm0
    have hm := mem_buildVertCover P u m0 X
    constructor
    · intro x y hadj
      rcases x with j | j | j | m | m | m | m | e | e | ⟨m, e⟩ | ⟨m, e⟩ <;>
        rcases y with j' | j' | j' | m' | m' | m' | m' | e' | e' | ⟨m', e'⟩ | ⟨m', e'⟩ <;>
        simp only [adj, vAdj] at hadj
      · subst hadj; rw [hm.1, hm.2.1]; cases u m0 j <;> simp
      · subst hadj; rw [hm.1, hm.2.2.1]; cases u m0 j <;> simp
      · rw [hm.2.2.2.1, hm.1]
        by_cases h : m = m0
        · right; subst h; exact hadj
        · left; exact h
      · rw [hm.2.2.2.1, hm.2.2.1]
        by_cases h : m = m0
        · right; subst h; exact hadj
        · left; exact h
      · subst hadj; rw [hm.2.2.2.1, hm.2.2.2.2.1]; exact Classical.em (m = m0) |>.symm
      · rw [hm.2.2.2.1, hm.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · right; subst h
          have hnt : e' ∉ tilde P X := hchar.2.1 e' hadj.1
          rw [mem_tilde] at hnt
          simp [hadj.2] at hnt
          exact hnt
        · left; exact h
      · rw [hm.2.2.2.1, hm.2.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · right; subst h
          have hnt : e' ∉ tilde P X := hchar.2.1 e' hadj.1
          rw [mem_tilde] at hnt
          simp [hadj.2] at hnt
          exact hnt
        · left; exact h
      · rw [hm.2.2.2.2.2.1, hm.1]
        by_cases h : m = m0
        · right; subst h; exact hadj
        · left; exact h
      · rw [hm.2.2.2.2.2.1, hm.2.1]
        by_cases h : m = m0
        · right; subst h; exact hadj
        · left; exact h
      · subst hadj; rw [hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1]; exact Classical.em (m = m0) |>.symm
      · rw [hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · right; subst h
          have ht : e' ∈ tilde P X := hchar.1 e' hadj.1
          rw [mem_tilde] at ht
          simpa [hadj.2] using ht
        · left; exact h
      · rw [hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · right; subst h
          have ht : e' ∈ tilde P X := hchar.1 e' hadj.1
          rw [mem_tilde] at ht
          simpa [hadj.2] using ht
        · left; exact h
      · subst hadj; rw [hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1]; exact Classical.em (e ∈ X)
      · subst hadj; rw [hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.1]
        by_cases h : m = m0
        · right; exact h
        · left; exact Or.inl h
      · rcases hadj with ⟨rfl, hP⟩
        rw [hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1]
        by_cases h : e' ∈ X
        · right; exact h
        · left; right; rw [mem_tilde]; simp [hP, h]
      · rcases hadj with ⟨rfl, hP⟩
        rw [hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1]
        by_cases h : e' ∈ X
        · left; right; rw [mem_tilde]; simp [hP, h]
        · right; exact h
      · rcases hadj with ⟨rfl, rfl⟩
        rw [hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2]
        by_cases h : e ∈ tilde P X
        · left; right; exact h
        · right; right; exact h
      · subst hadj; rw [hm.2.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · right; exact h
        · left; exact Or.inl h
      · rcases hadj with ⟨rfl, hP⟩
        rw [hm.2.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.1]
        by_cases h : e' ∈ X
        · right; exact h
        · left; right; rw [mem_tilde]; simp [hP, h]
      · rcases hadj with ⟨rfl, hP⟩
        rw [hm.2.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.1]
        by_cases h : e' ∈ X
        · left; right; rw [mem_tilde]; simp [hP, h]
        · right; exact h
      · rcases hadj with ⟨rfl, himp⟩
        rw [hm.2.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · subst h
          by_cases he1 : e ∈ tilde P X
          · right; right; exact hchar.2.2 e e' himp he1
          · left; right; exact he1
        · left; left; exact h
    · rw [vSum_split]
      have h1 :
          (∑ j : Fin d,
            ((if Vert.cut j ∈ buildVertCover P u m0 X then 2 * W1 else 0) +
             (if Vert.cutS j ∈ buildVertCover P u m0 X then W1 else 0) +
             (if Vert.cutT j ∈ buildVertCover P u m0 X then W1 else 0))) = 2 * d * W1 := by
        have ht : ∀ j : Fin d,
            ((if Vert.cut j ∈ buildVertCover P u m0 X then 2 * W1 else 0) +
             (if Vert.cutS j ∈ buildVertCover P u m0 X then W1 else 0) +
             (if Vert.cutT j ∈ buildVertCover P u m0 X then W1 else 0)) = 2 * W1 := by
          intro j
          simp only [hm.1 j, hm.2.1 j, hm.2.2.1 j]
          cases u m0 j <;> simp <;> omega
        rw [Finset.sum_congr rfl (fun j _ => ht j)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      have h2 :
          (∑ e : Fin n × Fin n,
            ((if Vert.port e ∈ buildVertCover P u m0 X then W3 else 0) +
             (if Vert.portBar e ∈ buildVertCover P u m0 X then W3 else 0))) = c * W3 := by
        have ht : ∀ e : Fin n × Fin n,
            ((if Vert.port e ∈ buildVertCover P u m0 X then W3 else 0) +
             (if Vert.portBar e ∈ buildVertCover P u m0 X then W3 else 0)) = W3 := by
          intro e
          simp only [hm.2.2.2.2.2.2.2.1 e, hm.2.2.2.2.2.2.2.2.1 e]
          by_cases he : e ∈ X <;> simp [he]
        rw [Finset.sum_congr rfl (fun e _ => ht e)]
        simp [hcell_card]
      have h3 :
          (∑ m : Fin r,
            ((if Vert.actS m ∈ buildVertCover P u m0 X then A2 else 0) +
             (if Vert.oppT m ∈ buildVertCover P u m0 X then B2 else 0) +
             (if Vert.actT m ∈ buildVertCover P u m0 X then A2 else 0) +
             (if Vert.oppS m ∈ buildVertCover P u m0 X then B2 else 0) +
             (∑ e : Fin n × Fin n,
               ((if Vert.locPos m e ∈ buildVertCover P u m0 X then 1 else 0) +
                (if Vert.locNeg m e ∈ buildVertCover P u m0 X then 1 else 0))))) = K24 := by
        have ht : ∀ m : Fin r,
            ((if Vert.actS m ∈ buildVertCover P u m0 X then A2 else 0) +
             (if Vert.oppT m ∈ buildVertCover P u m0 X then B2 else 0) +
             (if Vert.actT m ∈ buildVertCover P u m0 X then A2 else 0) +
             (if Vert.oppS m ∈ buildVertCover P u m0 X then B2 else 0) +
             (∑ e : Fin n × Fin n,
               ((if Vert.locPos m e ∈ buildVertCover P u m0 X then 1 else 0) +
                (if Vert.locNeg m e ∈ buildVertCover P u m0 X then 1 else 0)))) =
            if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c := by
          intro m
          by_cases h : m = m0
          · subst h
            have hloc : ∀ e : Fin n × Fin n,
                ((if Vert.locPos m e ∈ buildVertCover P u m X then 1 else 0) +
                 (if Vert.locNeg m e ∈ buildVertCover P u m X then 1 else 0)) = 1 := by
              intro e
              simp only [hm.2.2.2.2.2.2.2.2.2.1 m e, hm.2.2.2.2.2.2.2.2.2.2 m e]
              by_cases he : e ∈ tilde P X <;> simp [he]
            simp only [hm.2.2.2.1 m, hm.2.2.2.2.1 m, hm.2.2.2.2.2.1 m, hm.2.2.2.2.2.2.1 m,
              Finset.sum_congr rfl (fun e _ => hloc e), Finset.sum_const, hcell_card, smul_eq_mul,
              mul_one]
            simp
            omega
          · have hne : m ≠ m0 := h
            have hloc : ∀ e : Fin n × Fin n,
                ((if Vert.locPos m e ∈ buildVertCover P u m0 X then 1 else 0) +
                 (if Vert.locNeg m e ∈ buildVertCover P u m0 X then 1 else 0)) = 2 := by
              intro e
              simp only [hm.2.2.2.2.2.2.2.2.2.1 m e, hm.2.2.2.2.2.2.2.2.2.2 m e]
              simp [hne]
            simp only [hm.2.2.2.1 m, hm.2.2.2.2.1 m, hm.2.2.2.2.2.1 m, hm.2.2.2.2.2.2.1 m,
              Finset.sum_congr rfl (fun e _ => hloc e), Finset.sum_const, hcell_card, smul_eq_mul]
            simp [h, hne]
            omega
        rw [Finset.sum_congr rfl (fun m _ => ht m)]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
        have hcard1 : (Finset.univ.filter (fun m : Fin r => m = m0)).card = 1 := by
          have : Finset.univ.filter (fun m : Fin r => m = m0) = {m0} := by ext m; simp
          rw [this]; simp
        have hcard2 : (Finset.univ.filter (fun m : Fin r => ¬ m = m0)).card = r - 1 := by
          have : Finset.univ.filter (fun m : Fin r => ¬ m = m0) = Finset.univ.erase m0 := by
            ext m; simp
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ m0)]; simp
        rw [hcard1, hcard2]
        dsimp [K24]
        omega
      rw [h1, h2, h3]
  have hchar_opt : ∀ C : Finset (Vert n d r),
      (∀ x y : Vert n d r, adj x y → x ∈ C ∨ y ∈ C) →
      K ≤ C.sum (vWeight n d r) ∧
      (C.sum (vWeight n d r) = K →
        ∃ m0 : Fin r, ∃ X ∈ F m0, C = buildVertCover P u m0 X) := by
    intro C hC
    let cutTerm : Fin d → Nat := fun j =>
      (if Vert.cut j ∈ C then 2 * W1 else 0) +
      (if Vert.cutS j ∈ C then W1 else 0) +
      (if Vert.cutT j ∈ C then W1 else 0)
    let portTerm : Fin n × Fin n → Nat := fun e =>
      (if Vert.port e ∈ C then W3 else 0) +
      (if Vert.portBar e ∈ C then W3 else 0)
    let pieceTerm : Fin r → Nat := fun m =>
      (if Vert.actS m ∈ C then A2 else 0) +
      (if Vert.oppT m ∈ C then B2 else 0) +
      (if Vert.actT m ∈ C then A2 else 0) +
      (if Vert.oppS m ∈ C then B2 else 0) +
      (∑ e : Fin n × Fin n,
        ((if Vert.locPos m e ∈ C then 1 else 0) +
         (if Vert.locNeg m e ∈ C then 1 else 0)))
    have hsplit : C.sum (vWeight n d r) =
        (∑ j : Fin d, cutTerm j) + (∑ e : Fin n × Fin n, portTerm e) + (∑ m : Fin r, pieceTerm m) :=
      vSum_split C
    have hcut_ge : ∀ j : Fin d, 2 * W1 ≤ cutTerm j := by
      intro j
      have h1 := hC (.cut j) (.cutS j) (by simp [adj, vAdj])
      have h2 := hC (.cut j) (.cutT j) (by simp [adj, vAdj])
      dsimp [cutTerm]
      by_cases hc : Vert.cut j ∈ C
      · simp only [hc, ↓reduceIte]; omega
      · have hS := h1.resolve_left hc
        have hT := h2.resolve_left hc
        simp only [hc, hS, hT, ↓reduceIte]; omega
    have hport_ge : ∀ e : Fin n × Fin n, W3 ≤ portTerm e := by
      intro e
      have h1 := hC (.port e) (.portBar e) (by simp [adj, vAdj])
      dsimp [portTerm]
      by_cases hp : Vert.port e ∈ C
      · simp only [hp, ↓reduceIte]; omega
      · have hB := h1.resolve_left hp
        simp only [hp, hB, ↓reduceIte]; omega
    have hsum_cut_ge : 2 * d * W1 ≤ ∑ j : Fin d, cutTerm j := by
      calc 2 * d * W1 = ∑ _j : Fin d, (2 * W1) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        _ ≤ ∑ j : Fin d, cutTerm j := Finset.sum_le_sum (fun j _ => hcut_ge j)
    have hsum_port_ge : c * W3 ≤ ∑ e : Fin n × Fin n, portTerm e := by
      calc c * W3 = ∑ _e : Fin n × Fin n, W3 := by simp [hcell_card]
        _ ≤ ∑ e : Fin n × Fin n, portTerm e := Finset.sum_le_sum (fun e _ => hport_ge e)
    have hloc_ge : ∀ m : Fin r, c ≤ ∑ e : Fin n × Fin n,
        ((if Vert.locPos m e ∈ C then 1 else 0) + (if Vert.locNeg m e ∈ C then 1 else 0)) := by
      intro m
      calc c = ∑ _e : Fin n × Fin n, 1 := by simp [hcell_card]
        _ ≤ _ := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            have h1 := hC (.locPos m e) (.locNeg m e) (by simp [adj, vAdj])
            by_cases hp : Vert.locPos m e ∈ C
            · simp only [hp, ↓reduceIte]; omega
            · have hn := h1.resolve_left hp
              simp only [hp, hn, ↓reduceIte]; omega
    have hpiece_any : ∀ m : Fin r, 2 * B2 + c ≤ pieceTerm m := by
      intro m
      have h1 := hC (.actS m) (.oppT m) (by simp [adj, vAdj])
      have h2 := hC (.actT m) (.oppS m) (by simp [adj, vAdj])
      have hl := hloc_ge m
      dsimp [pieceTerm]
      have hA : B2 ≤ A2 := by dsimp [A2, B2]; omega
      by_cases hS : Vert.actS m ∈ C <;> by_cases hT : Vert.actT m ∈ C
      · simp only [hS, hT, ↓reduceIte]; omega
      · have hoS := h2.resolve_left hT
        simp only [hS, hT, hoS, ↓reduceIte]; omega
      · have hoT := h1.resolve_left hS
        simp only [hS, hT, hoT, ↓reduceIte]; omega
      · have hoT := h1.resolve_left hS
        have hoS := h2.resolve_left hT
        simp only [hS, hT, hoT, hoS, ↓reduceIte]; omega
    have hpiece_inact : ∀ m : Fin r, Vert.actS m ∈ C → Vert.actT m ∈ C →
        2 * A2 + 2 * c ≤ pieceTerm m := by
      intro m hS hT
      have hl := hloc_ge m
      dsimp [pieceTerm]
      simp only [hS, hT, ↓reduceIte]
      by_cases hoT : Vert.oppT m ∈ C
      · by_cases hoS : Vert.oppS m ∈ C
        · simp only [hoT, hoS, ↓reduceIte]
          dsimp [A2, B2] at hl ⊢; omega
        · simp only [hoT, hoS, ↓reduceIte]
          dsimp [A2, B2] at hl ⊢; omega
      · by_cases hoS : Vert.oppS m ∈ C
        · simp only [hoT, hoS, ↓reduceIte]
          dsimp [A2, B2] at hl ⊢; omega
        · have hallP : ∀ e : Fin n × Fin n, Vert.locPos m e ∈ C := fun e =>
            (hC (.locPos m e) (.oppT m) (by simp [adj, vAdj])).resolve_right hoT
          have hallN : ∀ e : Fin n × Fin n, Vert.locNeg m e ∈ C := fun e =>
            (hC (.locNeg m e) (.oppS m) (by simp [adj, vAdj])).resolve_right hoS
          have hsum2 : ∑ e : Fin n × Fin n,
              ((if Vert.locPos m e ∈ C then 1 else 0) + (if Vert.locNeg m e ∈ C then 1 else 0)) =
              2 * c := by
            have ht : ∀ e : Fin n × Fin n,
                ((if Vert.locPos m e ∈ C then 1 else 0) + (if Vert.locNeg m e ∈ C then 1 else 0)) = 2 := by
              intro e; simp [hallP e, hallN e]
            rw [Finset.sum_congr rfl (fun e _ => ht e), Finset.sum_const, hcell_card, smul_eq_mul]
            ring
          simp only [hoT, hoS, ↓reduceIte, hsum2]
          omega
    have hcut_clean_implies :
        (∀ j : Fin d, (Vert.cutS j ∈ C ↔ Vert.cut j ∉ C) ∧ (Vert.cutT j ∈ C ↔ Vert.cut j ∉ C)) →
        K24 ≤ ∑ m : Fin r, pieceTerm m := by
      intro htwin
      by_cases hex : ∃ m0 : Fin r, ∀ j : Fin d, Vert.cut j ∈ C ↔ u m0 j = true
      · rcases hex with ⟨m0, hm0⟩
        have hne_act : ∀ m : Fin r, m ≠ m0 → Vert.actS m ∈ C ∧ Vert.actT m ∈ C := by
          intro m hne
          have hdiff : ∃ j : Fin d, u m j ≠ u m0 j := by
            by_contra hall
            push Not at hall
            exact hne (hu_inj (funext hall))
          rcases hdiff with ⟨j, hj⟩
          cases hu : u m j
          · have hu0 : u m0 j = true := by
              cases h0 : u m0 j with
              | false => exact absurd (hu.trans h0.symm) hj
              | true => rfl
            have hcj : Vert.cut j ∈ C := (hm0 j).mpr hu0
            have hnS : Vert.cutS j ∉ C := by rw [(htwin j).1]; exact not_not.mpr hcj
            have hnT : Vert.cutT j ∉ C := by rw [(htwin j).2]; exact not_not.mpr hcj
            exact ⟨(hC (.actS m) (.cutT j) (by simp [adj, vAdj, hu])).resolve_right hnT,
              (hC (.actT m) (.cutS j) (by simp [adj, vAdj, hu])).resolve_right hnS⟩
          · have hu0 : u m0 j = false := by
              cases h0 : u m0 j with
              | false => rfl
              | true => exact absurd (hu.trans h0.symm) hj
            have hnc : Vert.cut j ∉ C := by rw [hm0 j]; simp [hu0]
            exact ⟨(hC (.actS m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hnc,
              (hC (.actT m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hnc⟩
        have hlow : ∀ m : Fin r, (if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c) ≤ pieceTerm m := by
          intro m
          by_cases h : m = m0
          · simp only [h, ↓reduceIte]; exact hpiece_any m0
          · simp only [h, ↓reduceIte]; exact hpiece_inact m (hne_act m h).1 (hne_act m h).2
        have hsum_low : ∑ m : Fin r, (if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c) = K24 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
          have hcard1 : (Finset.univ.filter (fun m : Fin r => m = m0)).card = 1 := by
            have : Finset.univ.filter (fun m : Fin r => m = m0) = {m0} := by ext m; simp
            rw [this]; simp
          have hcard2 : (Finset.univ.filter (fun m : Fin r => ¬ m = m0)).card = r - 1 := by
            have : Finset.univ.filter (fun m : Fin r => ¬ m = m0) = Finset.univ.erase m0 := by
              ext m; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ m0)]; simp
          rw [hcard1, hcard2]
          dsimp [K24]; omega
        calc K24 = ∑ m : Fin r, (if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c) := hsum_low.symm
          _ ≤ ∑ m : Fin r, pieceTerm m := Finset.sum_le_sum (fun m _ => hlow m)
      · have hall_act : ∀ m : Fin r, Vert.actS m ∈ C ∧ Vert.actT m ∈ C := by
          intro m
          have hdiff : ∃ j : Fin d, ¬ (Vert.cut j ∈ C ↔ u m j = true) := by
            by_contra hall
            push Not at hall
            exact hex ⟨m, hall⟩
          rcases hdiff with ⟨j, hj⟩
          cases hu : u m j
          · simp only [hu, Bool.false_eq_true, iff_false, not_not] at hj
            have hnS : Vert.cutS j ∉ C := by rw [(htwin j).1]; exact not_not.mpr hj
            have hnT : Vert.cutT j ∉ C := by rw [(htwin j).2]; exact not_not.mpr hj
            exact ⟨(hC (.actS m) (.cutT j) (by simp [adj, vAdj, hu])).resolve_right hnT,
              (hC (.actT m) (.cutS j) (by simp [adj, vAdj, hu])).resolve_right hnS⟩
          · simp only [hu, iff_true] at hj
            exact ⟨(hC (.actS m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hj,
              (hC (.actT m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hj⟩
        have hsum_all : r * (2 * A2 + 2 * c) ≤ ∑ m : Fin r, pieceTerm m := by
          calc r * (2 * A2 + 2 * c) = ∑ _m : Fin r, (2 * A2 + 2 * c) := by simp
            _ ≤ ∑ m : Fin r, pieceTerm m :=
                Finset.sum_le_sum (fun m _ => hpiece_inact m (hall_act m).1 (hall_act m).2)
        have hKlt : K24 < r * (2 * A2 + 2 * c) := by
          have hr_eq : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr_eq, Nat.add_mul, one_mul]
          dsimp [K24, A2, B2]
          omega
        omega
    have hK_le : K ≤ C.sum (vWeight n d r) := by
      rw [hsplit]
      by_cases hcut_eq : ∑ j : Fin d, cutTerm j = 2 * d * W1
      · have hj_eq : ∀ j : Fin d, cutTerm j = 2 * W1 := by
          have hsum_eq : ∑ _j : Fin d, (2 * W1) = ∑ j : Fin d, cutTerm j := by
            rw [hcut_eq]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
          have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hcut_ge j)).mp hsum_eq
          intro j
          exact (hall j (Finset.mem_univ j)).symm
        have htwin : ∀ j : Fin d,
            (Vert.cutS j ∈ C ↔ Vert.cut j ∉ C) ∧ (Vert.cutT j ∈ C ↔ Vert.cut j ∉ C) := by
          intro j
          have h1 := hC (.cut j) (.cutS j) (by simp [adj, vAdj])
          have h2 := hC (.cut j) (.cutT j) (by simp [adj, vAdj])
          have heq := hj_eq j
          dsimp [cutTerm] at heq
          have hW1pos : 0 < W1 := by dsimp [W1]; omega
          by_cases hc : Vert.cut j ∈ C <;> by_cases hS : Vert.cutS j ∈ C <;>
            by_cases hT : Vert.cutT j ∈ C
          · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
          · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
          · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
          · simp [hc, hS, hT]
          · simp [hc, hS, hT]
          · exact absurd (h2.resolve_left hc) hT
          · exact absurd (h1.resolve_left hc) hS
          · exact absurd (h1.resolve_left hc) hS
        have h24 := hcut_clean_implies htwin
        dsimp [K]
        omega
      · have hgt : ∃ j0 : Fin d, 2 * W1 < cutTerm j0 := by
          by_contra hall
          push Not at hall
          apply hcut_eq
          have hle : ∑ j : Fin d, cutTerm j ≤ 2 * d * W1 := by
            calc ∑ j : Fin d, cutTerm j ≤ ∑ _j : Fin d, (2 * W1) :=
                  Finset.sum_le_sum (fun j _ => hall j)
              _ = 2 * d * W1 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
          omega
        rcases hgt with ⟨j0, hj0⟩
        have hj0_step : 3 * W1 ≤ cutTerm j0 := by
          dsimp [cutTerm] at hj0 ⊢
          by_cases hc : Vert.cut j0 ∈ C <;> by_cases hS : Vert.cutS j0 ∈ C <;>
            by_cases hT : Vert.cutT j0 ∈ C <;> simp [hc, hS, hT] at hj0 ⊢ <;> omega
        have hsum_big : 2 * d * W1 + W1 ≤ ∑ j : Fin d, cutTerm j := by
          have hrest := Finset.sum_le_sum (s := Finset.univ.erase j0) (fun j _ => hcut_ge j)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
          have hconst : ∑ _j ∈ Finset.univ.erase j0, (2 * W1) = (d - 1) * (2 * W1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
          rw [hconst] at hrest
          have hd1 : 1 ≤ d := by have := j0.isLt; omega
          have hmul : (d - 1) * (2 * W1) + 2 * W1 = 2 * d * W1 := by
            have : d = (d - 1) + 1 := by omega
            conv_rhs => rw [this]
            ring
          omega
        dsimp [K, W1] at hsum_big ⊢
        omega
    refine ⟨hK_le, ?_⟩
    intro hCeq
    rw [hsplit] at hCeq
    have hcut_eq : ∑ j : Fin d, cutTerm j = 2 * d * W1 := by
      by_contra hne
      have hgt : ∃ j0 : Fin d, 2 * W1 < cutTerm j0 := by
        by_contra hall
        push Not at hall
        apply hne
        have hle : ∑ j : Fin d, cutTerm j ≤ 2 * d * W1 := by
          calc ∑ j : Fin d, cutTerm j ≤ ∑ _j : Fin d, (2 * W1) :=
                Finset.sum_le_sum (fun j _ => hall j)
            _ = 2 * d * W1 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
        omega
      rcases hgt with ⟨j0, hj0⟩
      have hj0_step : 3 * W1 ≤ cutTerm j0 := by
        dsimp [cutTerm] at hj0 ⊢
        by_cases hc : Vert.cut j0 ∈ C <;> by_cases hS : Vert.cutS j0 ∈ C <;>
          by_cases hT : Vert.cutT j0 ∈ C <;> simp [hc, hS, hT] at hj0 ⊢ <;> omega
      have hsum_big : 2 * d * W1 + W1 ≤ ∑ j : Fin d, cutTerm j := by
        have hrest := Finset.sum_le_sum (s := Finset.univ.erase j0) (fun j _ => hcut_ge j)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
        have hconst : ∑ _j ∈ Finset.univ.erase j0, (2 * W1) = (d - 1) * (2 * W1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
        rw [hconst] at hrest
        have hd1 : 1 ≤ d := by have := j0.isLt; omega
        have hmul : (d - 1) * (2 * W1) + 2 * W1 = 2 * d * W1 := by
          have : d = (d - 1) + 1 := by omega
          conv_rhs => rw [this]
          ring
        omega
      dsimp [K, W1] at hCeq hsum_big
      omega
    have hj_eq : ∀ j : Fin d, cutTerm j = 2 * W1 := by
      have hsum_eq : ∑ _j : Fin d, (2 * W1) = ∑ j : Fin d, cutTerm j := by
        rw [hcut_eq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hall := (Finset.sum_eq_sum_iff_of_le (fun j _ => hcut_ge j)).mp hsum_eq
      intro j
      exact (hall j (Finset.mem_univ j)).symm
    have htwin_cut : ∀ j : Fin d,
        (Vert.cutS j ∈ C ↔ Vert.cut j ∉ C) ∧ (Vert.cutT j ∈ C ↔ Vert.cut j ∉ C) := by
      intro j
      have h1 := hC (.cut j) (.cutS j) (by simp [adj, vAdj])
      have h2 := hC (.cut j) (.cutT j) (by simp [adj, vAdj])
      have heq := hj_eq j
      dsimp [cutTerm] at heq
      have hW1pos : 0 < W1 := by dsimp [W1]; omega
      by_cases hc : Vert.cut j ∈ C <;> by_cases hS : Vert.cutS j ∈ C <;>
        by_cases hT : Vert.cutT j ∈ C
      · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
      · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
      · simp only [hc, hS, hT, ↓reduceIte] at heq; omega
      · simp [hc, hS, hT]
      · simp [hc, hS, hT]
      · exact absurd (h2.resolve_left hc) hT
      · exact absurd (h1.resolve_left hc) hS
      · exact absurd (h1.resolve_left hc) hS
    have h24_ge : K24 ≤ ∑ m : Fin r, pieceTerm m := hcut_clean_implies htwin_cut
    have hport_eq : ∑ e : Fin n × Fin n, portTerm e = c * W3 := by
      dsimp [K] at hCeq; omega
    have h24_eq : ∑ m : Fin r, pieceTerm m = K24 := by
      dsimp [K] at hCeq; omega
    have he_eq : ∀ e : Fin n × Fin n, portTerm e = W3 := by
      have hsum_eq : ∑ _e : Fin n × Fin n, W3 = ∑ e : Fin n × Fin n, portTerm e := by
        rw [hport_eq]; simp [hcell_card]
      have hall := (Finset.sum_eq_sum_iff_of_le (fun e _ => hport_ge e)).mp hsum_eq
      intro e
      exact (hall e (Finset.mem_univ e)).symm
    have htwin_port : ∀ e : Fin n × Fin n, Vert.portBar e ∈ C ↔ Vert.port e ∉ C := by
      intro e
      have h1 := hC (.port e) (.portBar e) (by simp [adj, vAdj])
      have heq := he_eq e
      dsimp [portTerm] at heq
      have hW3pos : 0 < W3 := by dsimp [W3]; omega
      by_cases hp : Vert.port e ∈ C <;> by_cases hB : Vert.portBar e ∈ C
      · simp only [hp, hB, ↓reduceIte] at heq; omega
      · simp [hp, hB]
      · simp [hp, hB]
      · exact absurd (h1.resolve_left hp) hB
    have hex_m0 : ∃ m0 : Fin r, ∀ j : Fin d, Vert.cut j ∈ C ↔ u m0 j = true := by
      by_contra hno
      have hall_act : ∀ m : Fin r, Vert.actS m ∈ C ∧ Vert.actT m ∈ C := by
        intro m
        have hdiff : ∃ j : Fin d, ¬ (Vert.cut j ∈ C ↔ u m j = true) := by
          by_contra hall
          push Not at hall
          exact hno ⟨m, hall⟩
        rcases hdiff with ⟨j, hj⟩
        cases hu : u m j
        · simp only [hu, Bool.false_eq_true, iff_false, not_not] at hj
          have hnS : Vert.cutS j ∉ C := by rw [(htwin_cut j).1]; exact not_not.mpr hj
          have hnT : Vert.cutT j ∉ C := by rw [(htwin_cut j).2]; exact not_not.mpr hj
          exact ⟨(hC (.actS m) (.cutT j) (by simp [adj, vAdj, hu])).resolve_right hnT,
            (hC (.actT m) (.cutS j) (by simp [adj, vAdj, hu])).resolve_right hnS⟩
        · simp only [hu, iff_true] at hj
          exact ⟨(hC (.actS m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hj,
            (hC (.actT m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hj⟩
      have hsum_all : r * (2 * A2 + 2 * c) ≤ ∑ m : Fin r, pieceTerm m := by
        calc r * (2 * A2 + 2 * c) = ∑ _m : Fin r, (2 * A2 + 2 * c) := by simp
          _ ≤ ∑ m : Fin r, pieceTerm m :=
              Finset.sum_le_sum (fun m _ => hpiece_inact m (hall_act m).1 (hall_act m).2)
      have hKlt : K24 < r * (2 * A2 + 2 * c) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        conv_rhs => rw [hr_eq, Nat.add_mul, one_mul]
        dsimp [K24, A2, B2]; omega
      omega
    rcases hex_m0 with ⟨m0, hm0⟩
    have hne_act : ∀ m : Fin r, m ≠ m0 → Vert.actS m ∈ C ∧ Vert.actT m ∈ C := by
      intro m hne
      have hdiff : ∃ j : Fin d, u m j ≠ u m0 j := by
        by_contra hall; push Not at hall; exact hne (hu_inj (funext hall))
      rcases hdiff with ⟨j, hj⟩
      cases hu : u m j
      · have hu0 : u m0 j = true := by
          cases h0 : u m0 j with
          | false => exact absurd (hu.trans h0.symm) hj
          | true => rfl
        have hcj : Vert.cut j ∈ C := (hm0 j).mpr hu0
        have hnS : Vert.cutS j ∉ C := by rw [(htwin_cut j).1]; exact not_not.mpr hcj
        have hnT : Vert.cutT j ∉ C := by rw [(htwin_cut j).2]; exact not_not.mpr hcj
        exact ⟨(hC (.actS m) (.cutT j) (by simp [adj, vAdj, hu])).resolve_right hnT,
          (hC (.actT m) (.cutS j) (by simp [adj, vAdj, hu])).resolve_right hnS⟩
      · have hu0 : u m0 j = false := by
          cases h0 : u m0 j with
          | false => rfl
          | true => exact absurd (hu.trans h0.symm) hj
        have hnc : Vert.cut j ∉ C := by rw [hm0 j]; simp [hu0]
        exact ⟨(hC (.actS m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hnc,
          (hC (.actT m) (.cut j) (by simp [adj, vAdj, hu])).resolve_right hnc⟩
    have hlow : ∀ m : Fin r, (if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c) ≤ pieceTerm m := by
      intro m
      by_cases h : m = m0
      · simp only [h, ↓reduceIte]; exact hpiece_any m0
      · simp only [h, ↓reduceIte]; exact hpiece_inact m (hne_act m h).1 (hne_act m h).2
    have hsum_low : ∑ m : Fin r, (if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c) = K24 := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hcard1 : (Finset.univ.filter (fun m : Fin r => m = m0)).card = 1 := by
        have : Finset.univ.filter (fun m : Fin r => m = m0) = {m0} := by ext m; simp
        rw [this]; simp
      have hcard2 : (Finset.univ.filter (fun m : Fin r => ¬ m = m0)).card = r - 1 := by
        have : Finset.univ.filter (fun m : Fin r => ¬ m = m0) = Finset.univ.erase m0 := by
          ext m; simp
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ m0)]; simp
      rw [hcard1, hcard2]
      dsimp [K24]; omega
    have hpiece_eq : ∀ m : Fin r, pieceTerm m = if m = m0 then 2 * B2 + c else 2 * A2 + 2 * c := by
      have hall := (Finset.sum_eq_sum_iff_of_le (fun m _ => hlow m)).mp (hsum_low.trans h24_eq.symm)
      intro m
      exact (hall m (Finset.mem_univ m)).symm
    have hm0_state :
        Vert.actS m0 ∉ C ∧ Vert.oppT m0 ∈ C ∧ Vert.actT m0 ∉ C ∧ Vert.oppS m0 ∈ C ∧
        (∀ e : Fin n × Fin n, Vert.locNeg m0 e ∈ C ↔ Vert.locPos m0 e ∉ C) := by
      have heq := hpiece_eq m0
      simp only [↓reduceIte] at heq
      have h1 := hC (.actS m0) (.oppT m0) (by simp [adj, vAdj])
      have h2 := hC (.actT m0) (.oppS m0) (by simp [adj, vAdj])
      have hl := hloc_ge m0
      dsimp [pieceTerm] at heq
      have hactS_out : Vert.actS m0 ∉ C := by
        intro hS
        by_cases hT : Vert.actT m0 ∈ C
        · simp only [hS, hT, ↓reduceIte] at heq; dsimp [A2, B2] at heq; omega
        · have hoS := h2.resolve_left hT
          simp only [hS, hT, hoS, ↓reduceIte] at heq; dsimp [A2, B2] at heq; omega
      have hactT_out : Vert.actT m0 ∉ C := by
        intro hT
        have hoT := h1.resolve_left hactS_out
        simp only [hactS_out, hT, hoT, ↓reduceIte] at heq; dsimp [A2, B2] at heq; omega
      have hoppT_in : Vert.oppT m0 ∈ C := h1.resolve_left hactS_out
      have hoppS_in : Vert.oppS m0 ∈ C := h2.resolve_left hactT_out
      simp only [hactS_out, hactT_out, hoppT_in, hoppS_in, ↓reduceIte] at heq
      have hloc_sum : ∑ e : Fin n × Fin n,
          ((if Vert.locPos m0 e ∈ C then 1 else 0) + (if Vert.locNeg m0 e ∈ C then 1 else 0)) = c := by
        omega
      have hloc_each : ∀ e : Fin n × Fin n,
          ((if Vert.locPos m0 e ∈ C then 1 else 0) + (if Vert.locNeg m0 e ∈ C then 1 else 0)) = 1 := by
        have hge : ∀ e ∈ (Finset.univ : Finset (Fin n × Fin n)),
            1 ≤ (if Vert.locPos m0 e ∈ C then 1 else 0) + (if Vert.locNeg m0 e ∈ C then 1 else 0) := by
          intro e _
          have h := hC (.locPos m0 e) (.locNeg m0 e) (by simp [adj, vAdj])
          by_cases hp : Vert.locPos m0 e ∈ C
          · simp only [hp, ↓reduceIte]; omega
          · have hn := h.resolve_left hp
            simp only [hp, hn, ↓reduceIte]; omega
        have hsum_eq : ∑ _e : Fin n × Fin n, 1 = ∑ e : Fin n × Fin n,
            ((if Vert.locPos m0 e ∈ C then 1 else 0) + (if Vert.locNeg m0 e ∈ C then 1 else 0)) := by
          rw [hloc_sum]; simp [hcell_card]
        have hall := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq
        intro e
        exact (hall e (Finset.mem_univ e)).symm
      refine ⟨hactS_out, hoppT_in, hactT_out, hoppS_in, ?_⟩
      intro e
      have h := hloc_each e
      by_cases hp : Vert.locPos m0 e ∈ C <;> by_cases hn : Vert.locNeg m0 e ∈ C
      · simp only [hp, hn, ↓reduceIte] at h; omega
      · simp [hp, hn]
      · simp [hp, hn]
      · simp only [hp, hn, ↓reduceIte] at h; omega
    have hne_state : ∀ m : Fin r, m ≠ m0 →
        Vert.actS m ∈ C ∧ Vert.oppT m ∉ C ∧ Vert.actT m ∈ C ∧ Vert.oppS m ∉ C ∧
        (∀ e : Fin n × Fin n, Vert.locPos m e ∈ C ∧ Vert.locNeg m e ∈ C) := by
      intro m hne
      have heq := hpiece_eq m
      simp only [hne, ↓reduceIte] at heq
      have hS := (hne_act m hne).1
      have hT := (hne_act m hne).2
      have hl := hloc_ge m
      dsimp [pieceTerm] at heq
      simp only [hS, hT, ↓reduceIte] at heq
      have hoT : Vert.oppT m ∉ C := by
        intro h; simp only [h, ↓reduceIte] at heq; dsimp [A2, B2] at heq; omega
      have hoS : Vert.oppS m ∉ C := by
        intro h; simp only [h, ↓reduceIte] at heq; dsimp [A2, B2] at heq; omega
      refine ⟨hS, hoT, hT, hoS, ?_⟩
      intro e
      exact ⟨(hC (.locPos m e) (.oppT m) (by simp [adj, vAdj])).resolve_right hoT,
        (hC (.locNeg m e) (.oppS m) (by simp [adj, vAdj])).resolve_right hoS⟩
    let X : Finset (Fin n × Fin n) := Finset.univ.filter (fun e => Vert.port e ∈ C)
    have hmemX : ∀ e, Vert.port e ∈ C ↔ e ∈ X := fun e => by simp [X]
    have hloc_m0 : ∀ e : Fin n × Fin n,
        (Vert.locPos m0 e ∈ C ↔ e ∈ tilde P X) ∧ (Vert.locNeg m0 e ∈ C ↔ e ∉ tilde P X) := by
      intro e
      have hnt := hm0_state.2.2.2.2 e
      have hpb := htwin_port e
      by_cases hP : e ∈ P
      · have h1 := hC (.locPos m0 e) (.portBar e) (by simp [adj, vAdj, hP])
        have h2 := hC (.locNeg m0 e) (.port e) (by simp [adj, vAdj, hP])
        rw [mem_tilde]
        simp only [hP, ↓reduceIte, ← hmemX e]
        by_cases hp : Vert.port e ∈ C
        · have hnb : Vert.portBar e ∉ C := by rw [hpb]; exact not_not.mpr hp
          have hlp : Vert.locPos m0 e ∈ C := h1.resolve_right hnb
          have hln : Vert.locNeg m0 e ∉ C := by rw [hnt]; exact not_not.mpr hlp
          simp [hp, hlp, hln]
        · have hln : Vert.locNeg m0 e ∈ C := h2.resolve_right hp
          have hlp : Vert.locPos m0 e ∉ C := hnt.mp hln
          simp [hp, hlp, hln]
      · have h1 := hC (.locPos m0 e) (.port e) (by simp [adj, vAdj, hP])
        have h2 := hC (.locNeg m0 e) (.portBar e) (by simp [adj, vAdj, hP])
        rw [mem_tilde]
        simp only [hP, ↓reduceIte, ← hmemX e]
        by_cases hp : Vert.port e ∈ C
        · have hnb : Vert.portBar e ∉ C := by rw [hpb]; exact not_not.mpr hp
          have hln : Vert.locNeg m0 e ∈ C := h2.resolve_right hnb
          have hlp : Vert.locPos m0 e ∉ C := hnt.mp hln
          simp [hp, hlp, hln]
        · have hlp : Vert.locPos m0 e ∈ C := h1.resolve_right hp
          have hln : Vert.locNeg m0 e ∉ C := by rw [hnt]; exact not_not.mpr hlp
          simp [hp, hlp, hln]
    have hXm0 : X ∈ F m0 := by
      rw [hL_char m0 X]
      refine ⟨?_, ?_, ?_⟩
      · intro e hIn
        rw [mem_tilde]
        by_cases hP : e ∈ P
        · simp only [hP, ↓reduceIte, ← hmemX e]
          exact (hC (.actT m0) (.port e) ⟨hIn, hP⟩).resolve_left hm0_state.2.2.1
        · simp only [hP, ↓reduceIte, ← hmemX e]
          have hB := (hC (.actT m0) (.portBar e) ⟨hIn, hP⟩).resolve_left hm0_state.2.2.1
          exact (htwin_port e).mp hB
      · intro e hOut
        rw [mem_tilde]
        by_cases hP : e ∈ P
        · simp only [hP, ↓reduceIte, ← hmemX e]
          have hB := (hC (.actS m0) (.portBar e) ⟨hOut, hP⟩).resolve_left hm0_state.1
          exact (htwin_port e).mp hB
        · simp only [hP, ↓reduceIte, ← hmemX e, not_not]
          exact (hC (.actS m0) (.port e) ⟨hOut, hP⟩).resolve_left hm0_state.1
      · intro e1 e2 himp he1
        have h1 := hC (.locNeg m0 e1) (.locPos m0 e2) ⟨rfl, himp⟩
        have hln1 : Vert.locNeg m0 e1 ∉ C := by rw [(hloc_m0 e1).2]; exact not_not.mpr he1
        exact (hloc_m0 e2).1.mp (h1.resolve_left hln1)
    refine ⟨m0, X, hXm0, ?_⟩
    have hmem := mem_buildVertCover P u m0 X
    ext v
    cases v with
    | cut j => rw [hmem.1, hm0 j]
    | cutS j =>
        rw [hmem.2.1, (htwin_cut j).1, hm0 j]
        cases u m0 j <;> simp
    | cutT j =>
        rw [hmem.2.2.1, (htwin_cut j).2, hm0 j]
        cases u m0 j <;> simp
    | actS m =>
        rw [hmem.2.2.2.1]
        by_cases h : m = m0
        · subst h; simp [hm0_state.1]
        · simp [h, (hne_state m h).1]
    | oppT m =>
        rw [hmem.2.2.2.2.1]
        by_cases h : m = m0
        · subst h; simp [hm0_state.2.1]
        · simp [h, (hne_state m h).2.1]
    | actT m =>
        rw [hmem.2.2.2.2.2.1]
        by_cases h : m = m0
        · subst h; simp [hm0_state.2.2.1]
        · simp [h, (hne_state m h).2.2.1]
    | oppS m =>
        rw [hmem.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · subst h; simp [hm0_state.2.2.2.1]
        · simp [h, (hne_state m h).2.2.2.1]
    | port e => rw [hmem.2.2.2.2.2.2.2.1, hmemX e]
    | portBar e => rw [hmem.2.2.2.2.2.2.2.2.1, htwin_port e, hmemX e]
    | locPos m e =>
        rw [hmem.2.2.2.2.2.2.2.2.2.1]
        by_cases h : m = m0
        · subst h; simp [(hloc_m0 e).1]
        · simp [h, ((hne_state m h).2.2.2.2 e).1]
    | locNeg m e =>
        rw [hmem.2.2.2.2.2.2.2.2.2.2]
        by_cases h : m = m0
        · subst h; simp [(hloc_m0 e).2]
        · simp [h, ((hne_state m h).2.2.2.2 e).2]
  obtain ⟨N, ⟨eV⟩⟩ : ∃ N : Nat, Nonempty (Vert n d r ≃ Fin N) :=
    ⟨Fintype.card (Vert n d r), ⟨Fintype.equivFin (Vert n d r)⟩⟩
  let G : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun pair : Fin N × Fin N =>
      pair.1 < pair.2 ∧
        (adj (eV.symm pair.1) (eV.symm pair.2) ∨ adj (eV.symm pair.2) (eV.symm pair.1)))
  let v : Fin N → Nat := fun x => vWeight n d r (eV.symm x)
  let p : Fin n × Fin n ↪ Fin N :=
    ⟨fun e => eV (.port e), fun e1 e2 heq => by
      have := eV.injective heq
      cases this
      rfl⟩
  let D : Finset (Fin N) := Finset.univ.filter (fun x => vInD (eV.symm x) = true)
  let S : Finset (Fin N) := Finset.univ.filter (fun x => vInS P (eV.symm x) = true)
  have hD_card : D.card = d := by
    have heq : D = Finset.univ.image (fun j : Fin d => eV (.cut j)) := by
      ext x
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        cases hv : eV.symm x with
        | cut j =>
            refine ⟨j, ?_⟩
            simpa using (congrArg eV hv).symm
        | cutS _ | cutT _ | actS _ | oppT _ | actT _ | oppS _ | port _ | portBar _ | locPos _ _ | locNeg _ _ =>
            simp [hv, vInD] at hx
      · rintro ⟨j, rfl⟩
        simp only [Equiv.symm_apply_apply]
        rfl
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro j1 j2 h
      have := eV.injective h
      cases this
      rfl
  have hv_pos : ∀ x : Fin N, 0 < v x := fun x => vWeight_pos n d r (eV.symm x)
  have hG_ord : ∀ e ∈ G, e.1 < e.2 := fun e he => (Finset.mem_filter.mp he).2.1
  have hG_bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S) := by
    intro e he h1 h2
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [D, S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h1 h2 ⊢
    have hne : vInS P (eV.symm e.1) ≠ vInS P (eV.symm e.2) := by
      rcases he.2 with hadj | hadj
      · exact vAdj_bipartite P u forcedIn forcedOut imp _ _ hadj h1 h2
      · exact (vAdj_bipartite P u forcedIn forcedOut imp _ _ hadj h2 h1).symm
    cases hb1 : vInS P (eV.symm e.1) <;> cases hb2 : vInS P (eV.symm e.2)
    · exfalso; exact hne (hb1.trans hb2.symm)
    · simp
    · simp
    · exfalso; exact hne (hb1.trans hb2.symm)
  have hp_apply : ∀ e : Fin n × Fin n, p e = eV (Vert.port e) := fun _ => rfl
  have hp_notD : ∀ e : Fin n × Fin n, p e ∉ D := by
    intro e
    rw [hp_apply]
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    simp [vInD]
  have hp_inS : ∀ i j : Fin n, p (i, j) ∈ S ↔ (i, j) ∈ P := by
    intro i j
    rw [hp_apply]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    simp [vInS]
  have htrans_cov : ∀ C : Finset (Vert n d r),
      (∀ e ∈ G, e.1 ∈ C.map eV.toEmbedding ∨ e.2 ∈ C.map eV.toEmbedding) ↔
      (∀ x y : Vert n d r, adj x y → x ∈ C ∨ y ∈ C) := by
    intro C
    constructor
    · intro h x y hadj
      have hne : x ≠ y := vAdj_ne P u forcedIn forcedOut imp x y hadj
      have hne' : eV x ≠ eV y := fun heq => hne (eV.injective heq)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hmem : (eV x, eV y) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hlt, Or.inl hadj⟩
        rcases h (eV x, eV y) hmem with h1 | h2
        · left
          rcases Finset.mem_map.mp h1 with ⟨z, hz, heqz⟩
          exact eV.injective heqz ▸ hz
        · right
          rcases Finset.mem_map.mp h2 with ⟨z, hz, heqz⟩
          exact eV.injective heqz ▸ hz
      · have hmem : (eV y, eV x) ∈ G := by
          simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact ⟨hgt, Or.inr hadj⟩
        rcases h (eV y, eV x) hmem with h1 | h2
        · right
          rcases Finset.mem_map.mp h1 with ⟨z, hz, heqz⟩
          exact eV.injective heqz ▸ hz
        · left
          rcases Finset.mem_map.mp h2 with ⟨z, hz, heqz⟩
          exact eV.injective heqz ▸ hz
    · intro h e he
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hcov : eV.symm e.1 ∈ C ∨ eV.symm e.2 ∈ C := by
        rcases he.2 with hadj | hadj
        · exact h _ _ hadj
        · exact (h _ _ hadj).symm
      rcases hcov with h1 | h2
      · left
        refine Finset.mem_map.mpr ⟨eV.symm e.1, h1, ?_⟩
        simp
      · right
        refine Finset.mem_map.mpr ⟨eV.symm e.2, h2, ?_⟩
        simp
  have htrans_sum : ∀ C : Finset (Vert n d r), (C.map eV.toEmbedding).sum v = C.sum (vWeight n d r) := by
    intro C
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl ?_
    intro x _
    simp [v]
  have hex_K : ∃ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ C.sum v = K := by
    rcases hF.1 (graphOf (1 : Equiv.Perm (Fin n))) (graphOf_legal 1) with ⟨m0, hm0, _⟩
    have hv0 := hbuild_valid m0 (graphOf 1) hm0
    exact ⟨(buildVertCover P u m0 (graphOf 1)).map eV.toEmbedding,
      (htrans_cov _).mpr hv0.1, by rw [htrans_sum, hv0.2]⟩
  refine ⟨N, G, v, p, D, S, hD_card, hv_pos, hG_ord, hG_bip, hp_notD, hp_inS, ?_, ?_⟩
  · intro C ⟨hCcov, hCmin⟩
    let Cv : Finset (Vert n d r) := C.map eV.symm.toEmbedding
    have hCeq : C = Cv.map eV.toEmbedding := by ext x; simp [Cv]
    have hCvcov : ∀ x y : Vert n d r, adj x y → x ∈ Cv ∨ y ∈ Cv :=
      (htrans_cov Cv).mp (hCeq ▸ hCcov)
    have hK_le := (hchar_opt Cv hCvcov).1
    rcases hex_K with ⟨C0, hC0cov, hC0sum⟩
    have hle0 : C.sum v ≤ K := by rw [← hC0sum]; exact hCmin C0 hC0cov
    have hCv_sum : Cv.sum (vWeight n d r) = K := by
      have : C.sum v = Cv.sum (vWeight n d r) := by rw [hCeq, htrans_sum]
      omega
    rcases (hchar_opt Cv hCvcov).2 hCv_sum with ⟨m0, X, hXm0, hCveq⟩
    rcases (hF.2 m0).2.1 X hXm0 with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    intro i j
    have hmem_port : p (i, j) ∈ C ↔ Vert.port (i, j) ∈ Cv := by
      rw [hp_apply]
      simp [Cv]
    rw [hmem_port, hCveq, (mem_buildVertCover P u m0 X).2.2.2.2.2.2.2.1 (i, j), hσ i j]
  · intro σ
    rcases hF.1 (graphOf σ) (graphOf_legal σ) with ⟨m0, hm0, huniq_m⟩
    let Cstar := (buildVertCover P u m0 (graphOf σ)).map eV.toEmbedding
    have hv_star := hbuild_valid m0 (graphOf σ) hm0
    refine ⟨Cstar, ?_, ?_⟩
    · refine ⟨⟨(htrans_cov _).mpr hv_star.1, ?_⟩, ?_⟩
      · intro C' hC'cov
        let Cv' : Finset (Vert n d r) := C'.map eV.symm.toEmbedding
        have hC'eq : C' = Cv'.map eV.toEmbedding := by ext x; simp [Cv']
        have hCv'cov := (htrans_cov Cv').mp (hC'eq ▸ hC'cov)
        have hge := (hchar_opt Cv' hCv'cov).1
        have hsum_star : Cstar.sum v = K := by
          dsimp only [Cstar]
          rw [htrans_sum, hv_star.2]
        rw [hsum_star, hC'eq, htrans_sum]
        exact hge
      · intro i j
        have hmem_port : p (i, j) ∈ Cstar ↔ Vert.port (i, j) ∈ buildVertCover P u m0 (graphOf σ) := by
          rw [hp_apply]
          simp [Cstar]
        rw [hmem_port, (mem_buildVertCover P u m0 (graphOf σ)).2.2.2.2.2.2.2.1 (i, j), mem_graphOf]
    · intro C ⟨⟨hCcov, hCmin⟩, hCreads⟩
      let Cv : Finset (Vert n d r) := C.map eV.symm.toEmbedding
      have hCeq : C = Cv.map eV.toEmbedding := by ext x; simp [Cv]
      have hCvcov := (htrans_cov Cv).mp (hCeq ▸ hCcov)
      have hK_le := (hchar_opt Cv hCvcov).1
      rcases hex_K with ⟨C0, hC0cov, hC0sum⟩
      have hle0 : C.sum v ≤ K := by rw [← hC0sum]; exact hCmin C0 hC0cov
      have hCv_sum : Cv.sum (vWeight n d r) = K := by
        have : C.sum v = Cv.sum (vWeight n d r) := by rw [hCeq, htrans_sum]
        omega
      rcases (hchar_opt Cv hCvcov).2 hCv_sum with ⟨m1, X, hXm1, hCveq⟩
      have hXeq : X = graphOf σ := by
        apply eq_graphOf_of_legal
        intro i j
        have hmem_port : p (i, j) ∈ C ↔ Vert.port (i, j) ∈ Cv := by
          rw [hp_apply]
          simp [Cv]
        rw [← (mem_buildVertCover P u m1 X).2.2.2.2.2.2.2.1 (i, j), ← hCveq, ← hmem_port, hCreads i j]
      subst hXeq
      have hm_eq : m1 = m0 := huniq_m m1 hXm1
      subst hm_eq
      rw [hCeq, hCveq]

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let cost := fun (b : Nat) (A : Fin b → Finset (Fin b)) =>
      let Cell := Fin b × Fin b
      let P := Finset.univ.filter (fun e : Cell => e.1 ∈ A e.2)
      let legal := fun (X : Finset Cell) =>
        ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i,j) ∈ X ↔ σ i = j
      sInf {k : Nat | ∃ F : Fin k → Finset (Finset Cell),
        (∀ X, legal X → ∃! i, X ∈ F i) ∧
        ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
          ∀ X ∈ F i, ∀ Y ∈ F i,
            (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
            (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i}
    let total := fun (b : Nat) (w : Finset (Fin b) → Nat) =>
      Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
        cost b A * Finset.univ.prod (fun j => w (A j)))
    ∀ (b : Nat) (hb : 0 < b) (w : Finset (Fin b) → Nat),
      let M := Finset.univ.sum w
      0 < M → ∀ n d : Nat,
        n.factorial * (total b w)^(n/b) ≤ 2^d * (b.factorial * M^b)^(n/b) →
        ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (v : Fin N → Nat)
          (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N))
          (typeOf : Fin n → Finset (Fin b)),
          let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
          let opt := fun (C : Finset (Fin N)) =>
            cov C ∧ ∀ C' : Finset (Fin N), cov C' → C.sum v ≤ C'.sum v
          let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
            ∀ i j, p (i,j) ∈ C ↔ σ i = j
          D.card = d ∧ (∀ x, 0 < v x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
          (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
          (∀ e, p e ∉ D) ∧ (∀ j, 0 < w (typeOf j)) ∧
          (∀ i j, p (i,j) ∈ S ↔ (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b) ∈ typeOf j) ∧
          (∀ C, opt C → ∃ σ, reads C σ) ∧
          (∀ σ, ∃! C, opt C ∧ reads C σ) := by
  intro cost total b hb w M hM n d hbud
  have hcost_eq : ∀ A : Fin b → Finset (Fin b), cost b A = costOf b A := by
    intro A
    dsimp only [cost, costOf, isValidPart, isPiece, boardP, legalOf]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    refine exists_congr (fun F => and_congr Iff.rfl (forall_congr' (fun i =>
      and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' (fun X => imp_congr Iff.rfl
        (forall_congr' (fun Y => imp_congr Iff.rfl ?_))))))))
    refine and_congr ?_ ?_
    · refine iff_of_eq (congrArg (· ∈ F i) ?_)
      ext e
      simp [joinP, boardP]
    · refine iff_of_eq (congrArg (· ∈ F i) ?_)
      ext e
      simp [meetP, boardP]
  have htot_eq : total b w = totalOf b w := by
    dsimp only [total, totalOf]
    refine Finset.sum_congr (by ext A; simp) (fun A _ => by rw [hcost_eq A])
  have hbud' : n.factorial * (totalOf b w) ^ (n / b) ≤
      2 ^ d * (b.factorial * (Finset.univ.sum w) ^ b) ^ (n / b) := by
    rw [← htot_eq]
    exact hbud
  rcases exists_good_board b hb w hM n d hbud' with ⟨typeOf, r, F, hwpos, hr1, hrd, hvalid⟩
  let P : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun e : Fin n × Fin n =>
      (⟨e.1.val % b, Nat.mod_lt _ hb⟩ : Fin b) ∈ typeOf e.2)
  rcases realize_partition n d r hr1 hrd P F hvalid with
    ⟨N, G, v, p, D, S, hD, hv, hGord, hGbip, hpD, hpS, hopt, huniq⟩
  refine ⟨N, G, v, p, D, S, typeOf, hD, hv, hGord, hGbip, hpD, hwpos, ?_, hopt, huniq⟩
  intro i j
  rw [hpS i j]
  simp [P]

end PEqualNP.Outside.L_pcx_506_aux

theorem PEqualNP.Outside.L_pcx_506 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cost := fun (b : Nat) (A : Fin b → Finset (Fin b)) =>
  let Cell := Fin b × Fin b
  let P := Finset.univ.filter (fun e : Cell => e.1 ∈ A e.2)
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i,j) ∈ X ↔ σ i = j
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset Cell),
    (∀ X, legal X → ∃! i, X ∈ F i) ∧
    ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i}
let total := fun (b : Nat) (w : Finset (Fin b) → Nat) =>
  Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
    cost b A * Finset.univ.prod (fun j => w (A j)))
∀ (b : Nat) (hb : 0 < b) (w : Finset (Fin b) → Nat),
  let M := Finset.univ.sum w
  0 < M → ∀ n d : Nat,
    n.factorial * (total b w)^(n/b) ≤ 2^d * (b.factorial * M^b)^(n/b) →
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (v : Fin N → Nat)
      (p : Fin n × Fin n ↪ Fin N) (D S : Finset (Fin N))
      (typeOf : Fin n → Finset (Fin b)),
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let opt := fun (C : Finset (Fin N)) =>
        cov C ∧ ∀ C' : Finset (Fin N), cov C' → C.sum v ≤ C'.sum v
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
        ∀ i j, p (i,j) ∈ C ↔ σ i = j
      D.card = d ∧ (∀ x, 0 < v x) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ e, p e ∉ D) ∧ (∀ j, 0 < w (typeOf j)) ∧
      (∀ i j, p (i,j) ∈ S ↔ (⟨i.val % b, Nat.mod_lt _ hb⟩ : Fin b) ∈ typeOf j) ∧
      (∀ C, opt C → ∃ σ, reads C σ) ∧
      (∀ σ, ∃! C, opt C ∧ reads C σ) := by
  exact PEqualNP.Outside.L_pcx_506_aux.main
