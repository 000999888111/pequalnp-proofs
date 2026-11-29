import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_507_aux

noncomputable section
open Classical

def cross1 {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

def cross2 {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

lemma cross1_self {α : Type*} [DecidableEq α] (P X : Finset α) : cross1 P X X = X := by
  ext e
  unfold cross1
  by_cases h : e ∈ P <;> simp

lemma cross2_self {α : Type*} [DecidableEq α] (P X : Finset α) : cross2 P X X = X := by
  ext e
  unfold cross2
  by_cases h : e ∈ P <;> simp

def legalPerm (b : Nat) (X : Finset (Fin b × Fin b)) : Prop :=
  ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i, j) ∈ X ↔ σ i = j

def legalInj (b m : Nat) (X : Finset (Fin b × Fin m)) : Prop :=
  ∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j

def pMat (b : Nat) (A : Fin b → Finset (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => e.1 ∈ A e.2)

def validPerm (b : Nat) (A : Fin b → Finset (Fin b)) (k : Nat)
    (F : Fin k → Finset (Finset (Fin b × Fin b))) : Prop :=
  let P := pMat b A
  (∀ X, legalPerm b X → ∃! i, X ∈ F i) ∧
  ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legalPerm b X) ∧
    ∀ X ∈ F i, ∀ Y ∈ F i, cross1 P X Y ∈ F i ∧ cross2 P X Y ∈ F i

def costSet (b : Nat) (A : Fin b → Finset (Fin b)) : Set Nat :=
  {k : Nat | ∃ F : Fin k → Finset (Finset (Fin b × Fin b)), validPerm b A k F}

def costAux (b : Nat) (A : Fin b → Finset (Fin b)) : Nat :=
  sInf (costSet b A)

def totalAux (b : Nat) (w : Finset (Fin b) → Nat) : Nat :=
  Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
    costAux b A * Finset.univ.prod (fun j => w (A j)))

def validStep (b m : Nat) (P : Finset (Fin b × Fin m)) (k : Nat)
    (F : Fin k → Finset (Finset (Fin b × Fin m))) : Prop :=
  (∀ X, legalInj b m X → ∃! i, X ∈ F i) ∧
  ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legalInj b m X) ∧
    ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
      cross1 P X Y ∈ F i ∧ cross2 P X Y ∈ F i

def stepAux (B : Nat) (prev : Nat → Nat → Prop) (m r : Nat) : Prop :=
  (m = 0 ∧ r = 1) ∨
  ∃ b : Nat, 1 ≤ b ∧ b ≤ B ∧ b ≤ m ∧
    ∃ (P : Finset (Fin b × Fin m)) (k : Nat)
      (F : Fin k → Finset (Finset (Fin b × Fin m))) (leaves : Fin k → Nat),
      validStep b m P k F ∧ (∀ i, prev (m - b) (leaves i)) ∧ r = Finset.univ.sum leaves

def treeAux (B : Nat) : Nat → Nat → Nat → Prop
  | 0, m, r => m = 0 ∧ r = 1
  | H + 1, m, r => stepAux B (treeAux B H) m r

def graphPerm {b : Nat} (σ : Equiv.Perm (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun p : Fin b × Fin b => σ p.1 = p.2)

lemma mem_graphPerm {b : Nat} (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    (i, j) ∈ graphPerm σ ↔ σ i = j := by
  simp [graphPerm]

lemma legalPerm_graphPerm {b : Nat} (σ : Equiv.Perm (Fin b)) : legalPerm b (graphPerm σ) :=
  ⟨σ, fun i j => mem_graphPerm σ i j⟩

lemma graphPerm_injective {b : Nat} : Function.Injective (@graphPerm b) := by
  intro σ₁ σ₂ h
  apply Equiv.ext
  intro i
  have h1 : (i, σ₁ i) ∈ graphPerm σ₁ := (mem_graphPerm σ₁ i (σ₁ i)).mpr rfl
  rw [h, mem_graphPerm] at h1
  exact h1.symm

lemma legalPerm_eq_graphPerm {b : Nat} {X : Finset (Fin b × Fin b)} (hX : legalPerm b X) :
    ∃ σ : Equiv.Perm (Fin b), X = graphPerm σ := by
  rcases hX with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  ext ⟨i, j⟩
  rw [hσ, mem_graphPerm]

lemma factorial_mem_costSet (b : Nat) (A : Fin b → Finset (Fin b)) :
    b.factorial ∈ costSet b A := by
  let e : Equiv.Perm (Fin b) ≃ Fin b.factorial :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_perm, Fintype.card_fin])
  refine ⟨fun i => {graphPerm (e.symm i)}, ?_, ?_⟩
  · intro X hX
    rcases legalPerm_eq_graphPerm hX with ⟨σ, rfl⟩
    refine ⟨e σ, ?_, ?_⟩
    · simp
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      have hσ : σ = e.symm i := graphPerm_injective hi
      rw [hσ, e.apply_symm_apply]
  · intro i
    refine ⟨⟨graphPerm (e.symm i), Finset.mem_singleton_self _⟩, ?_, ?_⟩
    · intro X hX
      rw [Finset.mem_singleton] at hX
      rw [hX]
      exact legalPerm_graphPerm _
    · intro X hX Y hY
      rw [Finset.mem_singleton] at hX hY
      subst hX
      subst hY
      simp [cross1_self, cross2_self]

lemma costAux_mem (b : Nat) (A : Fin b → Finset (Fin b)) : costAux b A ∈ costSet b A :=
  Nat.sInf_mem ⟨b.factorial, factorial_mem_costSet b A⟩

lemma costAux_le_factorial (b : Nat) (A : Fin b → Finset (Fin b)) : costAux b A ≤ b.factorial :=
  Nat.sInf_le (factorial_mem_costSet b A)

lemma one_le_costAux (b : Nat) (A : Fin b → Finset (Fin b)) : 1 ≤ costAux b A := by
  rcases costAux_mem b A with ⟨F, hpart, _⟩
  rcases hpart (graphPerm (Equiv.refl (Fin b))) (legalPerm_graphPerm _) with ⟨i, _, _⟩
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)

def colOf {b m : Nat} (P : Finset (Fin b × Fin m)) (j : Fin m) : Finset (Fin b) :=
  Finset.univ.filter (fun i => (i, j) ∈ P)

def matOfCol {b m : Nat} (col : Fin m → Finset (Fin b)) : Finset (Fin b × Fin m) :=
  Finset.univ.filter (fun e => e.1 ∈ col e.2)

lemma colOf_matOfCol {b m : Nat} (col : Fin m → Finset (Fin b)) :
    colOf (matOfCol col) = col := by
  funext j
  ext i
  simp [colOf, matOfCol]

def mapEmb {b m : Nat} (g : Fin b ↪ Fin m) : Fin b × Fin b ↪ Fin b × Fin m :=
  ⟨fun p => (p.1, g p.2), fun _ _ h =>
    Prod.ext (Prod.mk.inj h).1 (g.injective (Prod.mk.inj h).2)⟩

def liftG {b m : Nat} (g : Fin b ↪ Fin m) (X : Finset (Fin b × Fin b)) :
    Finset (Fin b × Fin m) :=
  X.map (mapEmb g)

lemma liftG_injective {b m : Nat} (g : Fin b ↪ Fin m) : Function.Injective (liftG g) :=
  Finset.map_injective (mapEmb g)

lemma mem_liftG {b m : Nat} (g : Fin b ↪ Fin m) (X : Finset (Fin b × Fin b))
    (i : Fin b) (y : Fin m) :
    (i, y) ∈ liftG g X ↔ ∃ j : Fin b, (i, j) ∈ X ∧ g j = y := by
  simp only [liftG, Finset.mem_map, mapEmb]
  constructor
  · rintro ⟨⟨i', j⟩, hmem, hEq⟩
    cases hEq
    exact ⟨j, hmem, rfl⟩
  · rintro ⟨j, hmem, rfl⟩
    exact ⟨⟨i, j⟩, hmem, rfl⟩

lemma liftG_cross1 {b m : Nat} (g : Fin b ↪ Fin m) (P : Finset (Fin b × Fin m))
    (X Y : Finset (Fin b × Fin b)) :
    liftG g (cross1 (pMat b (fun j => colOf P (g j))) X Y) = cross1 P (liftG g X) (liftG g Y) := by
  ext ⟨i, y⟩
  simp only [cross1, mem_liftG, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, pMat, colOf,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, (⟨⟨hX, hY⟩, hP⟩ | ⟨hXY, hP⟩), rfl⟩
    · exact Or.inl ⟨⟨⟨j, hX, rfl⟩, ⟨j, hY, rfl⟩⟩, hP⟩
    · rcases hXY with hX | hY
      · exact Or.inr ⟨Or.inl ⟨j, hX, rfl⟩, hP⟩
      · exact Or.inr ⟨Or.inr ⟨j, hY, rfl⟩, hP⟩
  · rintro (⟨⟨⟨j₁, hX, h1⟩, ⟨j₂, hY, h2⟩⟩, hP⟩ | ⟨⟨j, hX, rfl⟩ | ⟨j, hY, rfl⟩, hP⟩)
    · have hj : j₂ = j₁ := g.injective (h2.trans h1.symm)
      rw [hj] at hY
      rw [← h1] at hP
      exact ⟨j₁, Or.inl ⟨⟨hX, hY⟩, hP⟩, h1⟩
    · exact ⟨j, Or.inr ⟨Or.inl hX, hP⟩, rfl⟩
    · exact ⟨j, Or.inr ⟨Or.inr hY, hP⟩, rfl⟩

lemma liftG_cross2 {b m : Nat} (g : Fin b ↪ Fin m) (P : Finset (Fin b × Fin m))
    (X Y : Finset (Fin b × Fin b)) :
    liftG g (cross2 (pMat b (fun j => colOf P (g j))) X Y) = cross2 P (liftG g X) (liftG g Y) := by
  ext ⟨i, y⟩
  simp only [cross2, mem_liftG, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, pMat, colOf,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, (⟨hXY, hP⟩ | ⟨⟨hX, hY⟩, hP⟩), rfl⟩
    · rcases hXY with hX | hY
      · exact Or.inl ⟨Or.inl ⟨j, hX, rfl⟩, hP⟩
      · exact Or.inl ⟨Or.inr ⟨j, hY, rfl⟩, hP⟩
    · exact Or.inr ⟨⟨⟨j, hX, rfl⟩, ⟨j, hY, rfl⟩⟩, hP⟩
  · rintro (⟨⟨j, hX, rfl⟩ | ⟨j, hY, rfl⟩, hP⟩ | ⟨⟨⟨j₁, hX, h1⟩, ⟨j₂, hY, h2⟩⟩, hP⟩)
    · exact ⟨j, Or.inl ⟨Or.inl hX, hP⟩, rfl⟩
    · exact ⟨j, Or.inl ⟨Or.inr hY, hP⟩, rfl⟩
    · have hj : j₂ = j₁ := g.injective (h2.trans h1.symm)
      rw [hj] at hY
      rw [← h1] at hP
      exact ⟨j₁, Or.inr ⟨⟨hX, hY⟩, hP⟩, h1⟩

lemma legalInj_liftG {b m : Nat} (g : Fin b ↪ Fin m) {X : Finset (Fin b × Fin b)}
    (hX : legalPerm b X) : legalInj b m (liftG g X) := by
  rcases hX with ⟨σ, hσ⟩
  refine ⟨σ.toEmbedding.trans g, fun i y => ?_⟩
  rw [mem_liftG]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨j, hmem, rfl⟩
    rw [hσ] at hmem
    rw [hmem]
  · intro h
    exact ⟨σ i, (hσ i (σ i)).mpr rfl, h⟩

lemma image_snd_liftG {b m : Nat} (g : Fin b ↪ Fin m) {X : Finset (Fin b × Fin b)}
    (hX : legalPerm b X) : (liftG g X).image Prod.snd = Finset.univ.image g := by
  rcases hX with ⟨σ, hσ⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, y', hmem, rfl⟩
    rw [mem_liftG] at hmem
    rcases hmem with ⟨j, _, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨σ.symm j, g j, ?_, rfl⟩
    rw [mem_liftG]
    exact ⟨j, (hσ (σ.symm j) j).mpr (σ.apply_symm_apply j), rfl⟩

lemma exists_perm_of_image_eq {b m : Nat} (g f : Fin b ↪ Fin m)
    (himg : Finset.univ.image f = Finset.univ.image g) :
    ∃ σ : Equiv.Perm (Fin b), ∀ i, g (σ i) = f i := by
  have hex : ∀ i : Fin b, ∃ j : Fin b, g j = f i := by
    intro i
    have hmem : f i ∈ Finset.univ.image g := by
      rw [← himg]
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let hfn : Fin b → Fin b := fun i => Classical.choose (hex i)
  have hspec : ∀ i, g (hfn i) = f i := fun i => Classical.choose_spec (hex i)
  have hinj : Function.Injective hfn := by
    intro i₁ i₂ h
    apply f.injective
    rw [← hspec i₁, ← hspec i₂, h]
  have hbij : Function.Bijective hfn := Finite.injective_iff_bijective.mp hinj
  exact ⟨Equiv.ofBijective hfn hbij, hspec⟩

lemma image_snd_of_legalInj {b m : Nat} {Y : Finset (Fin b × Fin m)} {f : Fin b ↪ Fin m}
    (hf : ∀ i j, (i, j) ∈ Y ↔ f i = j) :
    Y.image Prod.snd = Finset.univ.image f := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨i, y', hmem, rfl⟩
    exact ⟨i, (hf i y').mp hmem⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, f i, (hf i (f i)).mpr rfl, rfl⟩

lemma card_image_snd_of_legalInj {b m : Nat} {Y : Finset (Fin b × Fin m)}
    (hY : legalInj b m Y) : (Y.image Prod.snd).card = b := by
  rcases hY with ⟨f, hf⟩
  rw [image_snd_of_legalInj hf, Finset.card_image_of_injective _ f.injective, Finset.card_univ,
    Fintype.card_fin]

lemma exists_liftG_of_legalInj {b m : Nat} (g : Fin b ↪ Fin m) {Y : Finset (Fin b × Fin m)}
    (hY : legalInj b m Y) (himg : Y.image Prod.snd = Finset.univ.image g) :
    ∃ X, legalPerm b X ∧ liftG g X = Y := by
  rcases hY with ⟨f, hf⟩
  have himg' : Finset.univ.image f = Finset.univ.image g := by
    rw [← image_snd_of_legalInj hf, himg]
  rcases exists_perm_of_image_eq g f himg' with ⟨σ, hσ⟩
  refine ⟨graphPerm σ, legalPerm_graphPerm σ, ?_⟩
  ext ⟨i, y⟩
  rw [mem_liftG, hf]
  constructor
  · rintro ⟨j, hmem, rfl⟩
    rw [mem_graphPerm] at hmem
    rw [← hmem, hσ]
  · intro h
    exact ⟨σ i, (mem_graphPerm σ i (σ i)).mpr rfl, (hσ i).trans h⟩

lemma costAux_le_fiber_card {b m k : Nat} {P : Finset (Fin b × Fin m)}
    {F : Fin k → Finset (Finset (Fin b × Fin m))}
    (hstep : validStep b m P k F) (g : Fin b ↪ Fin m) :
    costAux b (fun j => colOf P (g j)) ≤
      (Finset.univ.filter (fun i : Fin k =>
        ∃ Y ∈ F i, Y.image Prod.snd = Finset.univ.image g)).card := by
  set S := Finset.univ.image g
  set idx := Finset.univ.filter (fun i : Fin k => ∃ Y ∈ F i, Y.image Prod.snd = S)
  let e : Fin idx.card ≃ {i : Fin k // i ∈ idx} :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let G : Fin idx.card → Finset (Finset (Fin b × Fin b)) :=
    fun r => Finset.univ.filter (fun X => liftG g X ∈ F (e r).1)
  apply Nat.sInf_le
  refine ⟨G, ?_, ?_⟩
  · intro X hX
    have hLX : legalInj b m (liftG g X) := legalInj_liftG g hX
    rcases hstep.1 (liftG g X) hLX with ⟨i, hi, huniq⟩
    have hi_idx : i ∈ idx := by
      simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨liftG g X, hi, image_snd_liftG g hX⟩
    refine ⟨e.symm ⟨i, hi_idx⟩, ?_, ?_⟩
    · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (e (e.symm ⟨i, hi_idx⟩)).1 = i := congrArg Subtype.val (e.apply_symm_apply _)
      rw [heq]
      exact hi
    · intro r hr
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have h1 : (e r).1 = i := huniq (e r).1 hr
      apply e.injective
      rw [e.apply_symm_apply]
      exact Subtype.ext h1
  · intro r
    have hidx : (e r).1 ∈ idx := (e r).2
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rcases hidx with ⟨Y₀, hY₀_mem, hY₀_img⟩
    have hY₀_leg : legalInj b m Y₀ := (hstep.2 (e r).1).2.1 Y₀ hY₀_mem
    rcases exists_liftG_of_legalInj g hY₀_leg hY₀_img with ⟨X₀, _, hX₀_eq⟩
    refine ⟨⟨X₀, ?_⟩, ?_, ?_⟩
    · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, hX₀_eq]
      exact hY₀_mem
    · intro X hX
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hX
      have hleg : legalInj b m (liftG g X) := (hstep.2 (e r).1).2.1 _ hX
      have himg : (liftG g X).image Prod.snd = S := by
        have hsame := ((hstep.2 (e r).1).2.2 _ hX Y₀ hY₀_mem).1
        rw [hsame, hY₀_img]
      rcases exists_liftG_of_legalInj g hleg himg with ⟨X', hX'_leg, hX'_eq⟩
      have : X' = X := liftG_injective g hX'_eq
      rw [← this]
      exact hX'_leg
    · intro X hX Y hY
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
      have hcl := ((hstep.2 (e r).1).2.2 _ hX _ hY).2
      rw [liftG_cross1, liftG_cross2]
      exact hcl

lemma card_emb_with_image {b m : Nat} (S : Finset (Fin m)) (hS : S.card = b) :
    (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).card = b.factorial := by
  let eS : Fin b ≃ {y : Fin m // y ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [hS])).symm
  let g0 : Fin b ↪ Fin m := eS.toEmbedding.trans (Function.Embedding.subtype _)
  have hg0_img : Finset.univ.image g0 = S := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, g0, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨i, rfl⟩
      exact (eS i).2
    · intro hy
      exact ⟨eS.symm ⟨y, hy⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨y, hy⟩)⟩
  let T := {g : Fin b ↪ Fin m // Finset.univ.image g = S}
  let psi : Equiv.Perm (Fin b) → T := fun σ =>
    ⟨σ.toEmbedding.trans g0, by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      rw [← hg0_img, Finset.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨σ i, Finset.mem_univ _, rfl⟩
      · rintro ⟨j, _, rfl⟩
        exact ⟨σ.symm j, by rw [σ.apply_symm_apply]⟩⟩
  have hpsi_inj : Function.Injective psi := by
    intro σ₁ σ₂ h
    apply Equiv.ext
    intro i
    have h1 : g0 (σ₁ i) = g0 (σ₂ i) := by
      have := congrArg (fun x : T => x.1 i) h
      simpa [psi] using this
    exact g0.injective h1
  have hpsi_surj : Function.Surjective psi := by
    intro g
    rcases exists_perm_of_image_eq g0 g.1 (g.2.trans hg0_img.symm) with ⟨σ, hσ⟩
    refine ⟨σ, Subtype.ext ?_⟩
    apply Function.Embedding.ext
    intro i
    exact hσ i
  have hcard : Fintype.card T = Fintype.card (Equiv.Perm (Fin b)) :=
    (Fintype.card_congr (Equiv.ofBijective psi ⟨hpsi_inj, hpsi_surj⟩)).symm
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  rw [← Fintype.card_subtype]
  exact hcard

lemma card_emb_with_image_le {b m : Nat} (S : Finset (Fin m)) (hS : S.card = b) :
    (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).card ≤ b.factorial :=
  le_of_eq (card_emb_with_image S hS)

lemma card_fin_emb (b m : Nat) : Fintype.card (Fin b ↪ Fin m) = m.descFactorial b := by
  let U := Finset.powersetCard b (Finset.univ : Finset (Fin m))
  have hmaps : ∀ g : Fin b ↪ Fin m, g ∈ Finset.univ → Finset.univ.image g ∈ U := by
    intro g _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  have h := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ] at h
  rw [h]
  have hsum : U.sum (fun S => (Finset.univ.filter (fun g : Fin b ↪ Fin m =>
      Finset.univ.image g = S)).card) = U.sum (fun _ => b.factorial) := by
    apply Finset.sum_congr rfl
    intro S hS
    exact card_emb_with_image S (Finset.mem_powersetCard.mp hS).2
  rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]

lemma sum_inj_cost_le {b m k : Nat} {P : Finset (Fin b × Fin m)}
    {F : Fin k → Finset (Finset (Fin b × Fin m))}
    (hstep : validStep b m P k F) :
    Finset.univ.sum (fun g : Fin b ↪ Fin m => costAux b (fun j => colOf P (g j))) ≤
      b.factorial * k := by
  let U := Finset.powersetCard b (Finset.univ : Finset (Fin m))
  let idx : Finset (Fin m) → Finset (Fin k) :=
    fun S => Finset.univ.filter (fun i : Fin k => ∃ Y ∈ F i, Y.image Prod.snd = S)
  have hmaps : ∀ g : Fin b ↪ Fin m, g ∈ Finset.univ → Finset.univ.image g ∈ U := by
    intro g _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1 : ∀ S ∈ U,
      (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).sum
        (fun g => costAux b (fun j => colOf P (g j))) ≤
      b.factorial * (idx S).card := by
    intro S hS
    have hScard : S.card = b := (Finset.mem_powersetCard.mp hS).2
    have hle : ∀ g ∈ Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S),
        costAux b (fun j => colOf P (g j)) ≤ (idx S).card := by
      intro g hg
      have himg : Finset.univ.image g = S := (Finset.mem_filter.mp hg).2
      have hc := costAux_le_fiber_card hstep g
      simpa only [idx, himg] using hc
    calc (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).sum
          (fun g => costAux b (fun j => colOf P (g j)))
        ≤ (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).sum
            (fun _ => (idx S).card) := Finset.sum_le_sum hle
      _ = (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).card *
            (idx S).card := by simp
      _ ≤ b.factorial * (idx S).card :=
          Nat.mul_le_mul_right _ (card_emb_with_image_le S hScard)
  have hsum1 : U.sum (fun S =>
      (Finset.univ.filter (fun g : Fin b ↪ Fin m => Finset.univ.image g = S)).sum
        (fun g => costAux b (fun j => colOf P (g j)))) ≤
      b.factorial * U.sum (fun S => (idx S).card) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum h1
  have hdisj : Set.PairwiseDisjoint (U : Set (Finset (Fin m))) idx := by
    intro S₁ _ S₂ _ hne
    change Disjoint (idx S₁) (idx S₂)
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases hi₁ with ⟨Y₁, hY₁, hI₁⟩
    rcases hi₂ with ⟨Y₂, hY₂, hI₂⟩
    have hsame := ((hstep.2 i).2.2 Y₁ hY₁ Y₂ hY₂).1
    exact hne (hI₁.symm.trans (hsame.trans hI₂))
  have hsum_idx : U.sum (fun S => (idx S).card) ≤ k := by
    rw [← Finset.card_biUnion hdisj]
    have hsub : U.biUnion idx ⊆ (Finset.univ : Finset (Fin k)) := Finset.subset_univ _
    calc (U.biUnion idx).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card hsub
      _ = k := by simp
  exact le_trans hsum1 (Nat.mul_le_mul_left _ hsum_idx)

lemma hist_sum_eq {b m : Nat} (col : Fin m → Finset (Fin b)) :
    Finset.univ.sum (fun S : Finset (Fin b) =>
      (Finset.univ.filter (fun j : Fin m => col j = S)).card) = m := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Finset (Fin b))))
    (f := col) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

lemma sum_all_cost_eq_total {b m : Nat} (col : Fin m → Finset (Fin b)) :
    Finset.univ.sum (fun g : Fin b → Fin m => costAux b (fun u => col (g u))) =
      totalAux b (fun S => (Finset.univ.filter (fun j : Fin m => col j = S)).card) := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin b → Fin m)))
    (t := (Finset.univ : Finset (Fin b → Finset (Fin b))))
    (g := fun g u => col (g u)) (fun _ _ => Finset.mem_univ _)]
  unfold totalAux
  apply Finset.sum_congr rfl
  intro A _
  have hconst : (Finset.univ.filter (fun g : Fin b → Fin m => (fun u => col (g u)) = A)).sum
      (fun g => costAux b (fun u => col (g u))) =
      (Finset.univ.filter (fun g : Fin b → Fin m => (fun u => col (g u)) = A)).card *
        costAux b A := by
    calc (Finset.univ.filter (fun g : Fin b → Fin m => (fun u => col (g u)) = A)).sum
          (fun g => costAux b (fun u => col (g u)))
        = (Finset.univ.filter (fun g : Fin b → Fin m => (fun u => col (g u)) = A)).sum
            (fun _ => costAux b A) := by
          apply Finset.sum_congr rfl
          intro g hg
          have hEq : (fun u => col (g u)) = A := (Finset.mem_filter.mp hg).2
          rw [hEq]
      _ = _ := by simp
  rw [hconst, mul_comm]
  congr 1
  let e : {g : Fin b → Fin m // (fun u => col (g u)) = A} ≃
      (∀ u : Fin b, {j : Fin m // col j = A u}) :=
    { toFun := fun g u => ⟨g.1 u, congrFun g.2 u⟩
      invFun := fun f => ⟨fun u => (f u).1, funext fun u => (f u).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Fintype.card {g : Fin b → Fin m // (fun u => col (g u)) = A} =
      Finset.univ.prod (fun u : Fin b => (Finset.univ.filter (fun j : Fin m => col j = A u)).card) := by
    rw [Fintype.card_congr e, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro u _
    rw [Fintype.card_subtype]
  rw [← Fintype.card_subtype]
  exact hcard

lemma descFactorial_le_pow (m : Nat) : ∀ b, m.descFactorial b ≤ m ^ b
  | 0 => by simp
  | b + 1 => by
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m b) (descFactorial_le_pow m b)

lemma pow_le_descFactorial_add (m : Nat) :
    ∀ b, 1 ≤ b → b ≤ m → m ^ b ≤ m.descFactorial b + b * (b - 1) * m ^ (b - 1)
  | 0, hb, _ => by omega
  | 1, _, _ => by simp
  | b + 2, _, hbm => by
    have ih := pow_le_descFactorial_add m (b + 1) (by omega) (by omega)
    have hdle : m.descFactorial (b + 1) ≤ m ^ (b + 1) := descFactorial_le_pow m (b + 1)
    rw [Nat.descFactorial_succ]
    have hpow : m ^ (b + 2) = m * m ^ (b + 1) := by rw [pow_succ']
    have hsub_add : (m - (b + 1)) * m.descFactorial (b + 1) + (b + 1) * m.descFactorial (b + 1) =
        m * m.descFactorial (b + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h1 : m * m ^ (b + 1) ≤
        m * (m.descFactorial (b + 1) + (b + 1) * b * m ^ b) :=
      Nat.mul_le_mul_left m (by simpa using ih)
    have h2 : m * (m.descFactorial (b + 1) + (b + 1) * b * m ^ b) =
        m * m.descFactorial (b + 1) + (b + 1) * b * m ^ (b + 1) := by
      rw [Nat.mul_add, pow_succ']
      ring
    have h3 : (b + 1) * m.descFactorial (b + 1) ≤ (b + 1) * m ^ (b + 1) :=
      Nat.mul_le_mul_left (b + 1) hdle
    have h4 : (b + 1) * m ^ (b + 1) + (b + 1) * b * m ^ (b + 1) ≤
        (b + 2) * (b + 1) * m ^ (b + 1) := by
      have : (b + 1) + (b + 1) * b ≤ (b + 2) * (b + 1) := by nlinarith
      calc (b + 1) * m ^ (b + 1) + (b + 1) * b * m ^ (b + 1)
          = ((b + 1) + (b + 1) * b) * m ^ (b + 1) := by ring
        _ ≤ ((b + 2) * (b + 1)) * m ^ (b + 1) := Nat.mul_le_mul_right _ this
    have hsub1 : b + 2 - 1 = b + 1 := by omega
    rw [hsub1]
    omega

lemma card_fin_embedding (m b : Nat) : Fintype.card (Fin b ↪ Fin m) = m.descFactorial b :=
  card_fin_emb b m

lemma totalAux_le_of_validStep {b m k : Nat} {P : Finset (Fin b × Fin m)}
    {F : Fin k → Finset (Finset (Fin b × Fin m))}
    (hb1 : 1 ≤ b) (hbm : b ≤ m) (hstep : validStep b m P k F) :
    totalAux b (fun S => (Finset.univ.filter (fun j : Fin m => colOf P j = S)).card) ≤
      b.factorial * k + b * (b - 1) * m ^ (b - 1) * b.factorial := by
  rw [← sum_all_cost_eq_total (colOf P)]
  let S_inj := Finset.univ.filter (fun g : Fin b → Fin m => Function.Injective g)
  let S_non := Finset.univ.filter (fun g : Fin b → Fin m => ¬ Function.Injective g)
  have hunion : S_inj ∪ S_non = Finset.univ := by
    ext g
    simp only [S_inj, S_non, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Classical.em _)
  have hdisj : Disjoint S_inj S_non := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    simp only [S_inj, S_non, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2 h1
  rw [← hunion, Finset.sum_union hdisj]
  let defEmb : Fin b ↪ Fin m :=
    ⟨fun i => ⟨i.1, Nat.lt_of_lt_of_le i.isLt hbm⟩,
     fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hinj_sum : S_inj.sum (fun g => costAux b (fun u => colOf P (g u))) =
      Finset.univ.sum (fun f : Fin b ↪ Fin m => costAux b (fun u => colOf P (f u))) := by
    refine Finset.sum_nbij' (fun g => if h : Function.Injective g then ⟨g, h⟩ else defEmb)
      (fun f => (f : Fin b → Fin m)) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f _
      simp only [S_inj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact f.injective
    · intro g hg
      have h : Function.Injective g := (Finset.mem_filter.mp hg).2
      simp [h]
    · intro f _
      simp [f.injective]
    · intro g hg
      have h : Function.Injective g := (Finset.mem_filter.mp hg).2
      simp [h]
  have h1 : S_inj.sum (fun g => costAux b (fun u => colOf P (g u))) ≤ b.factorial * k := by
    rw [hinj_sum]
    exact sum_inj_cost_le hstep
  have hcard_inj : S_inj.card = m.descFactorial b := by
    let e : {g : Fin b → Fin m // Function.Injective g} ≃ (Fin b ↪ Fin m) :=
      { toFun := fun g => ⟨g.1, g.2⟩
        invFun := fun f => ⟨f, f.injective⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard : Fintype.card {g : Fin b → Fin m // Function.Injective g} = m.descFactorial b := by
      rw [Fintype.card_congr e, card_fin_embedding]
    rw [← Fintype.card_subtype]
    exact hcard
  have hcard_tot : S_inj.card + S_non.card = m ^ b := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hcard_non : S_non.card ≤ b * (b - 1) * m ^ (b - 1) := by
    have hbound := pow_le_descFactorial_add m b hb1 hbm
    omega
  have h2 : S_non.sum (fun g => costAux b (fun u => colOf P (g u))) ≤
      b * (b - 1) * m ^ (b - 1) * b.factorial := by
    calc S_non.sum (fun g => costAux b (fun u => colOf P (g u)))
        ≤ S_non.sum (fun _ => b.factorial) :=
          Finset.sum_le_sum (fun g _ => costAux_le_factorial b _)
      _ = S_non.card * b.factorial := by simp
      _ ≤ b * (b - 1) * m ^ (b - 1) * b.factorial := Nat.mul_le_mul_right _ hcard_non
  exact Nat.add_le_add h1 h2

lemma descFactorial_le_fact_mul_k {b m k : Nat} {P : Finset (Fin b × Fin m)}
    {F : Fin k → Finset (Finset (Fin b × Fin m))}
    (hstep : validStep b m P k F) :
    m.descFactorial b ≤ b.factorial * k := by
  have h1 : m.descFactorial b = Finset.univ.sum (fun _ : Fin b ↪ Fin m => (1 : Nat)) := by
    rw [Finset.sum_const, Finset.card_univ, card_fin_embedding, smul_eq_mul, mul_one]
  calc m.descFactorial b
      = Finset.univ.sum (fun _ : Fin b ↪ Fin m => (1 : Nat)) := h1
    _ ≤ Finset.univ.sum (fun g : Fin b ↪ Fin m => costAux b (fun j => colOf P (g j))) :=
        Finset.sum_le_sum (fun g _ => one_le_costAux b _)
    _ ≤ b.factorial * k := sum_inj_cost_le hstep

lemma bernoulli_real : ∀ (n : Nat) (x : ℝ), 0 ≤ x → 1 + (n : ℝ) * x ≤ (1 + x) ^ n
  | 0, _, _ => by simp
  | n + 1, x, hx => by
    have ih := bernoulli_real n x hx
    have h1 : 0 ≤ 1 + x := by linarith
    have h2 : (1 + (n : ℝ) * x) * (1 + x) ≤ (1 + x) ^ n * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : (0 : ℝ) ≤ (n : ℝ) * x * x := by positivity
    rw [pow_succ, Nat.cast_succ]
    linarith

lemma descFactorial_mul_factorial (m b : Nat) (hbm : b ≤ m) :
    m.descFactorial b * (m - b).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm b.factorial (m.choose b)]
  exact Nat.choose_mul_factorial_mul_factorial hbm

lemma forward_step {B b m k : Nat} {a : ℝ} {P : Finset (Fin b × Fin m)}
    {F : Fin k → Finset (Finset (Fin b × Fin m))}
    (hb1 : 1 ≤ b) (hbB : b ≤ B) (hbm : b ≤ m) (ha : 0 < a)
    (hstep : validStep b m P k F)
    (hhyp : (b.factorial : ℝ) * (m : ℝ) ^ b * a ^ b ≤
      (totalAux b (fun S => (Finset.univ.filter (fun j : Fin m => colOf P j = S)).card) : ℝ)) :
    (m.descFactorial b : ℝ) * a ^ b * ((m - b + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) ≤
      (k : ℝ) * ((m + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) := by
  set D := m.descFactorial b
  set C := B ^ 2 * B.factorial
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hmb1_pos : (0 : ℝ) < ((m - b + 1 : Nat) : ℝ) := by positivity
  have hD_pos_nat : 0 < D := by
    have hmul := descFactorial_mul_factorial m b hbm
    have hfac : 0 < m.factorial := Nat.factorial_pos m
    have : 0 < D * (m - b).factorial := by rw [hmul]; exact hfac
    exact Nat.pos_of_mul_pos_right this
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_le_pow : (D : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast descFactorial_le_pow m b
  have hD_le_fk : (D : ℝ) ≤ (b.factorial : ℝ) * (k : ℝ) := by
    exact_mod_cast descFactorial_le_fact_mul_k hstep
  have htot_le :
      (totalAux b (fun S => (Finset.univ.filter (fun j : Fin m => colOf P j = S)).card) : ℝ) ≤
      (b.factorial : ℝ) * (k : ℝ) +
      (b : ℝ) * ((b - 1 : Nat) : ℝ) * (m : ℝ) ^ (b - 1) * (b.factorial : ℝ) := by
    exact_mod_cast totalAux_le_of_validStep hb1 hbm hstep
  have hcomb : (b.factorial : ℝ) * (m : ℝ) ^ b * a ^ b ≤
      (b.factorial : ℝ) * ((k : ℝ) + (b : ℝ) * ((b - 1 : Nat) : ℝ) * (m : ℝ) ^ (b - 1)) := by
    linarith
  have hbf_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hcancel_bf : (m : ℝ) ^ b * a ^ b ≤
      (k : ℝ) + (b : ℝ) * ((b - 1 : Nat) : ℝ) * (m : ℝ) ^ (b - 1) := by
    have : (b.factorial : ℝ) * ((m : ℝ) ^ b * a ^ b) ≤
        (b.factorial : ℝ) * ((k : ℝ) + (b : ℝ) * ((b - 1 : Nat) : ℝ) * (m : ℝ) ^ (b - 1)) := by
      linarith
    exact le_of_mul_le_mul_left this hbf_pos
  have hmpow_pos : (0 : ℝ) < (m : ℝ) ^ b := pow_pos hm_pos b
  have hmpow_eq : (m : ℝ) ^ b = (m : ℝ) ^ (b - 1) * (m : ℝ) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hab_div : a ^ b ≤ (k : ℝ) / (m : ℝ) ^ b + (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hcancel_bf (le_of_lt hmpow_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hmpow_pos), add_div] at hdiv
    have hsimp : (b : ℝ) * ((b - 1 : Nat) : ℝ) * (m : ℝ) ^ (b - 1) / (m : ℝ) ^ b =
        (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ) := by
      rw [hmpow_eq]
      have hne : (m : ℝ) ^ (b - 1) ≠ 0 := ne_of_gt (pow_pos hm_pos (b - 1))
      field_simp [hne, ne_of_gt hm_pos]
    rw [hsimp] at hdiv
    exact hdiv
  have hk_div : (k : ℝ) / (m : ℝ) ^ b ≤ (k : ℝ) / (D : ℝ) := by
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    exact div_le_div_of_nonneg_left hk_nn hD_pos hD_le_pow
  have hD_ab : (D : ℝ) * a ^ b ≤
      (k : ℝ) * (1 + (b.factorial : ℝ) * (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) := by
    have h1 : a ^ b ≤ (k : ℝ) / (D : ℝ) + (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ) := by linarith
    have h2 : (D : ℝ) * a ^ b ≤
        (D : ℝ) * ((k : ℝ) / (D : ℝ) + (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hD_pos)
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hD_pos)] at h2
    have h3 : (D : ℝ) * ((b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) ≤
        ((b.factorial : ℝ) * (k : ℝ)) * ((b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hD_le_fk (by positivity)
    have h4 : (k : ℝ) + ((b.factorial : ℝ) * (k : ℝ)) * ((b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) =
        (k : ℝ) * (1 + (b.factorial : ℝ) * (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)) := by ring
    linarith
  have hC_ge : b.factorial * (b - 1) ≤ C := by
    have hbfB : b.factorial ≤ B.factorial := Nat.factorial_le hbB
    have hB1 : b - 1 ≤ B ^ 2 := by
      have : b - 1 ≤ B := by omega
      have : B ≤ B ^ 2 := by nlinarith
      omega
    calc b.factorial * (b - 1) = (b - 1) * b.factorial := by ring
      _ ≤ B ^ 2 * B.factorial := Nat.mul_le_mul hB1 hbfB
  have hC_ge_R : (b.factorial : ℝ) * ((b - 1 : Nat) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC_ge
  have hmb1_le_m : ((m - b + 1 : Nat) : ℝ) ≤ (m : ℝ) := by
    have : m - b + 1 ≤ m := by omega
    exact_mod_cast this
  have hfrac_le : (b : ℝ) / (m : ℝ) ≤ (b : ℝ) / ((m - b + 1 : Nat) : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hmb1_pos hmb1_le_m
  have hterm_le :
      (b.factorial : ℝ) * (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ) ≤
      (C : ℝ) * ((b : ℝ) / ((m - b + 1 : Nat) : ℝ)) := by
    calc (b.factorial : ℝ) * (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ)
        = ((b.factorial : ℝ) * ((b - 1 : Nat) : ℝ)) * ((b : ℝ) / (m : ℝ)) := by ring
      _ ≤ (C : ℝ) * ((b : ℝ) / ((m - b + 1 : Nat) : ℝ)) :=
          mul_le_mul hC_ge_R hfrac_le (by positivity) (by positivity)
  have hbern : 1 + (C : ℝ) * ((b : ℝ) / ((m - b + 1 : Nat) : ℝ)) ≤
      (1 + (b : ℝ) / ((m - b + 1 : Nat) : ℝ)) ^ C :=
    bernoulli_real C _ (by positivity)
  have hadd_eq : 1 + (b : ℝ) / ((m - b + 1 : Nat) : ℝ) =
      ((m + 1 : Nat) : ℝ) / ((m - b + 1 : Nat) : ℝ) := by
    have hnat : (m - b + 1) + b = m + 1 := by omega
    have hcast : ((m - b + 1 : Nat) : ℝ) + (b : ℝ) = ((m + 1 : Nat) : ℝ) := by exact_mod_cast hnat
    field_simp [ne_of_gt hmb1_pos]
    linarith
  have hpow_le : 1 + (b.factorial : ℝ) * (b : ℝ) * ((b - 1 : Nat) : ℝ) / (m : ℝ) ≤
      (((m + 1 : Nat) : ℝ) / ((m - b + 1 : Nat) : ℝ)) ^ C := by
    rw [← hadd_eq]
    linarith
  have hD_ab2 : (D : ℝ) * a ^ b ≤
      (k : ℝ) * (((m + 1 : Nat) : ℝ) / ((m - b + 1 : Nat) : ℝ)) ^ C :=
    le_trans hD_ab (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hmul_pos : (0 : ℝ) < ((m - b + 1 : Nat) : ℝ) ^ C := pow_pos hmb1_pos C
  have hfinal := mul_le_mul_of_nonneg_right hD_ab2 (le_of_lt hmul_pos)
  rw [div_pow, mul_assoc (k : ℝ), div_mul_cancel₀ _ (ne_of_gt hmul_pos)] at hfinal
  exact hfinal

lemma forward_direction {B : Nat} {a : ℝ} (ha : 0 < a)
    (hhyp : ∀ b : Nat, 0 < b → b ≤ B → ∀ w : Finset (Fin b) → Nat,
      0 < Finset.univ.sum w →
      (b.factorial : ℝ) * ((Finset.univ.sum w : Nat) : ℝ) ^ b * a ^ b ≤ (totalAux b w : ℝ)) :
    ∀ H m r : Nat, treeAux B H m r →
      (m.factorial : ℝ) * a ^ m ≤ ((m + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) * (r : ℝ) := by
  intro H
  induction H with
  | zero =>
    intro m r ht
    rcases ht with ⟨rfl, rfl⟩
    simp
  | succ H ih =>
    intro m r ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨b, hb1, hbB, hbm, P, k, F, leaves, hstep, hprev, hr⟩
    · simp
    · set C := B ^ 2 * B.factorial
      have hih_sum : (k : ℝ) * ((m - b).factorial : ℝ) * a ^ (m - b) ≤
          ((m - b + 1 : Nat) : ℝ) ^ C * (r : ℝ) := by
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            ((m - b).factorial : ℝ) * a ^ (m - b) ≤
            ((m - b + 1 : Nat) : ℝ) ^ C * (leaves i : ℝ) :=
          fun i _ => ih (m - b) (leaves i) (hprev i)
        have h2 := Finset.sum_le_sum h1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum] at h2
        have hr_cast : (r : ℝ) = Finset.univ.sum (fun i : Fin k => (leaves i : ℝ)) := by
          rw [hr, Nat.cast_sum]
        rw [← hr_cast] at h2
        linarith
      let w : Finset (Fin b) → Nat := fun S => (Finset.univ.filter (fun j : Fin m => colOf P j = S)).card
      have hw_sum : Finset.univ.sum w = m := hist_sum_eq (colOf P)
      have hhyp_b : (b.factorial : ℝ) * (m : ℝ) ^ b * a ^ b ≤ (totalAux b w : ℝ) := by
        have hMpos : 0 < Finset.univ.sum w := by rw [hw_sum]; omega
        have h := hhyp b (by omega) hbB w hMpos
        rw [hw_sum] at h
        exact h
      have hfstep := forward_step hb1 hbB hbm ha hstep hhyp_b
      have hfac_pos : (0 : ℝ) < ((m - b).factorial : ℝ) * a ^ (m - b) :=
        mul_pos (by exact_mod_cast Nat.factorial_pos (m - b)) (pow_pos ha (m - b))
      have hmul1 :
          ((m.descFactorial b : ℝ) * a ^ b * ((m - b + 1 : Nat) : ℝ) ^ C) *
            (((m - b).factorial : ℝ) * a ^ (m - b)) ≤
          ((k : ℝ) * ((m + 1 : Nat) : ℝ) ^ C) *
            (((m - b).factorial : ℝ) * a ^ (m - b)) :=
        mul_le_mul_of_nonneg_right hfstep (le_of_lt hfac_pos)
      have hmul2 :
          ((k : ℝ) * ((m - b).factorial : ℝ) * a ^ (m - b)) * ((m + 1 : Nat) : ℝ) ^ C ≤
          (((m - b + 1 : Nat) : ℝ) ^ C * (r : ℝ)) * ((m + 1 : Nat) : ℝ) ^ C :=
        mul_le_mul_of_nonneg_right hih_sum (by positivity)
      have hfac_eq : (m.descFactorial b : ℝ) * ((m - b).factorial : ℝ) = (m.factorial : ℝ) := by
        exact_mod_cast descFactorial_mul_factorial m b hbm
      have hpow_eq : a ^ b * a ^ (m - b) = a ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hbm]
      have hlhs :
          ((m.descFactorial b : ℝ) * a ^ b * ((m - b + 1 : Nat) : ℝ) ^ C) *
            (((m - b).factorial : ℝ) * a ^ (m - b)) =
          ((m - b + 1 : Nat) : ℝ) ^ C * ((m.factorial : ℝ) * a ^ m) := by
        calc ((m.descFactorial b : ℝ) * a ^ b * ((m - b + 1 : Nat) : ℝ) ^ C) *
              (((m - b).factorial : ℝ) * a ^ (m - b))
            = ((m - b + 1 : Nat) : ℝ) ^ C *
              (((m.descFactorial b : ℝ) * ((m - b).factorial : ℝ)) * (a ^ b * a ^ (m - b))) := by ring
          _ = ((m - b + 1 : Nat) : ℝ) ^ C * ((m.factorial : ℝ) * a ^ m) := by
              rw [hfac_eq, hpow_eq]
      have hchain :
          ((m - b + 1 : Nat) : ℝ) ^ C * ((m.factorial : ℝ) * a ^ m) ≤
          ((m - b + 1 : Nat) : ℝ) ^ C * (((m + 1 : Nat) : ℝ) ^ C * (r : ℝ)) := by
        linarith
      have hmb1_pow_pos : (0 : ℝ) < ((m - b + 1 : Nat) : ℝ) ^ C := by positivity
      exact le_of_mul_le_mul_left hchain hmb1_pow_pos

def canonEmb {b m : Nat} (S : {S : Finset (Fin m) // S.card = b}) : Fin b ↪ Fin m :=
  ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact S.2)).symm).toEmbedding.trans
    (Function.Embedding.subtype _)

lemma image_canonEmb {b m : Nat} (S : {S : Finset (Fin m) // S.card = b}) :
    Finset.univ.image (canonEmb S) = S.1 := by
  ext y
  simp only [canonEmb, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  let e : {x : Fin m // x ∈ S.1} ≃ Fin b :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact S.2)
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).2
  · intro hy
    exact ⟨e ⟨y, hy⟩, congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)⟩

lemma exists_validStep_of_col {b m : Nat} (col : Fin m → Finset (Fin b)) :
    ∃ (k : Nat) (F : Fin k → Finset (Finset (Fin b × Fin m))),
      validStep b m (matOfCol col) k F ∧
      k = Finset.univ.sum (fun S : {S : Finset (Fin m) // S.card = b} =>
        costAux b (fun u => col (canonEmb S u))) := by
  let P := matOfCol col
  let SubT := {S : Finset (Fin m) // S.card = b}
  let c : SubT → Nat := fun S => costAux b (fun u => col (canonEmb S u))
  have hpart : ∀ S : SubT, ∃ G : Fin (c S) → Finset (Finset (Fin b × Fin b)),
      validPerm b (fun u => col (canonEmb S u)) (c S) G :=
    fun S => costAux_mem b (fun u => col (canonEmb S u))
  let G : ∀ S : SubT, Fin (c S) → Finset (Finset (Fin b × Fin b)) :=
    fun S => Classical.choose (hpart S)
  have hG : ∀ S : SubT, validPerm b (fun u => col (canonEmb S u)) (c S) (G S) :=
    fun S => Classical.choose_spec (hpart S)
  let I := Σ S : SubT, Fin (c S)
  set k := Finset.univ.sum c
  have hcardI : Fintype.card I = k := by
    simp only [I, k, Fintype.card_sigma, Fintype.card_fin]
  let eI : Fin k ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let F : Fin k → Finset (Finset (Fin b × Fin m)) :=
    fun idx => (G (eI idx).1 (eI idx).2).image (liftG (canonEmb (eI idx).1))
  refine ⟨k, F, ⟨?_, ?_⟩, rfl⟩
  · intro Y hY
    let S : SubT := ⟨Y.image Prod.snd, card_image_snd_of_legalInj hY⟩
    have himg : Y.image Prod.snd = Finset.univ.image (canonEmb S) := (image_canonEmb S).symm
    rcases exists_liftG_of_legalInj (canonEmb S) hY himg with ⟨X, hX_leg, hX_eq⟩
    rcases (hG S).1 X hX_leg with ⟨r, hr, hr_uniq⟩
    refine ⟨eI.symm ⟨S, r⟩, ?_, ?_⟩
    · have heq : eI (eI.symm ⟨S, r⟩) = ⟨S, r⟩ := eI.apply_symm_apply ⟨S, r⟩
      dsimp only [F]
      rw [heq, ← hX_eq]
      exact Finset.mem_image_of_mem _ hr
    · intro idx hidx
      simp only [F, Finset.mem_image] at hidx
      rcases hidx with ⟨X', hX'_mem, hX'_eq⟩
      have hX'_leg : legalPerm b X' := ((hG (eI idx).1).2 (eI idx).2).2.1 X' hX'_mem
      have hS_eq : (eI idx).1 = S := by
        apply Subtype.ext
        calc ((eI idx).1).1
            = Finset.univ.image (canonEmb (eI idx).1) := (image_canonEmb _).symm
          _ = (liftG (canonEmb (eI idx).1) X').image Prod.snd :=
              (image_snd_liftG _ hX'_leg).symm
          _ = Y.image Prod.snd := by rw [hX'_eq]
      have hpair : eI idx = ⟨S, r⟩ := by
        cases hpair_idx : eI idx with
        | mk S' r' =>
          have hS' : S' = S := by
            rw [hpair_idx] at hS_eq
            exact hS_eq
          subst hS'
          congr 1
          rw [hpair_idx] at hX'_mem hX'_eq
          have hXX' : X' = X := liftG_injective (canonEmb S) (hX'_eq.trans hX_eq.symm)
          subst hXX'
          exact hr_uniq r' hX'_mem
      apply eI.injective
      rw [eI.apply_symm_apply, hpair]
  · intro idx
    set S := (eI idx).1
    set r := (eI idx).2
    have hGr := (hG S).2 r
    refine ⟨?_, ?_, ?_⟩
    · rcases hGr.1 with ⟨X₀, hX₀⟩
      exact ⟨liftG (canonEmb S) X₀, Finset.mem_image_of_mem _ hX₀⟩
    · intro Y hY
      rcases Finset.mem_image.mp hY with ⟨X, hX, rfl⟩
      exact legalInj_liftG (canonEmb S) (hGr.2.1 X hX)
    · intro Y₁ hY₁ Y₂ hY₂
      rcases Finset.mem_image.mp hY₁ with ⟨X₁, hX₁, rfl⟩
      rcases Finset.mem_image.mp hY₂ with ⟨X₂, hX₂, rfl⟩
      have hleg1 := hGr.2.1 X₁ hX₁
      have hleg2 := hGr.2.1 X₂ hX₂
      refine ⟨?_, ?_, ?_⟩
      · rw [image_snd_liftG _ hleg1, image_snd_liftG _ hleg2]
      · have hcl := (hGr.2.2 X₁ hX₁ X₂ hX₂).1
        have hcol : (fun j => colOf P (canonEmb S j)) = (fun j => col (canonEmb S j)) := by
          funext j
          exact congrFun (colOf_matOfCol col) (canonEmb S j)
        rw [← liftG_cross1 (canonEmb S) P X₁ X₂, hcol]
        exact Finset.mem_image_of_mem _ hcl
      · have hcl := (hGr.2.2 X₁ hX₁ X₂ hX₂).2
        have hcol : (fun j => colOf P (canonEmb S j)) = (fun j => col (canonEmb S j)) := by
          funext j
          exact congrFun (colOf_matOfCol col) (canonEmb S j)
        rw [← liftG_cross2 (canonEmb S) P X₁ X₂, hcol]
        exact Finset.mem_image_of_mem _ hcl

lemma weighted_sum_single_subset {b m : Nat} (hbm : b ≤ m) (g : Fin b ↪ Fin m)
    (w : Finset (Fin b) → Nat) :
    Finset.univ.sum (fun col : Fin m → Finset (Fin b) =>
      (Finset.univ.prod (fun j : Fin m => w (col j))) *
        costAux b (fun u => col (g u))) =
      totalAux b w * (Finset.univ.sum w) ^ (m - b) := by
  set S := Finset.univ.image g
  let Comp := {j : Fin m // j ∉ S}
  have hinv_ex : ∀ j : Fin m, j ∈ S → ∃ u : Fin b, g u = j := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  let invG : ∀ j : Fin m, j ∈ S → Fin b := fun j hj => Classical.choose (hinv_ex j hj)
  have hinvG_spec : ∀ j (hj : j ∈ S), g (invG j hj) = j :=
    fun j hj => Classical.choose_spec (hinv_ex j hj)
  have hinvG_apply : ∀ (u : Fin b) (h : g u ∈ S), invG (g u) h = u := by
    intro u h
    exact g.injective (hinvG_spec (g u) h)
  let splitE : (Fin m → Finset (Fin b)) ≃
      (Fin b → Finset (Fin b)) × (Comp → Finset (Fin b)) :=
    { toFun := fun col => (fun u => col (g u), fun j => col j.1)
      invFun := fun p j => if h : j ∈ S then p.1 (invG j h) else p.2 ⟨j, h⟩
      left_inv := by
        intro col
        funext j
        by_cases h : j ∈ S
        · simp [h, hinvG_spec j h]
        · simp [h]
      right_inv := by
        rintro ⟨A, B⟩
        refine Prod.ext ?_ ?_
        · funext u
          have hu : g u ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ u)
          simp [hu, hinvG_apply u hu]
        · funext j
          simp [j.2] }
  have hprod_split : ∀ col : Fin m → Finset (Fin b),
      Finset.univ.prod (fun j : Fin m => w (col j)) =
      Finset.univ.prod (fun u : Fin b => w (col (g u))) *
      Finset.univ.prod (fun j : Comp => w (col j.1)) := by
    intro col
    let Sc := Finset.univ.filter (fun j : Fin m => j ∉ S)
    have hunion : S ∪ Sc = Finset.univ := by
      ext j
      simp only [Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 h1
    rw [← hunion, Finset.prod_union hdisj]
    congr 1
    · rw [Finset.prod_image (fun u₁ _ u₂ _ h => g.injective h)]
    · rw [← Finset.prod_coe_sort Sc]
      refine Fintype.prod_equiv
        { toFun := fun j => ⟨j.1, (Finset.mem_filter.mp j.2).2⟩
          invFun := fun j => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  have hcard_comp : Fintype.card Comp = m - b := by
    let Sc := Finset.univ.filter (fun j : Fin m => j ∉ S)
    have hunion : S ∪ Sc = Finset.univ := by
      ext j
      simp only [Sc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (Classical.em _)
    have hdisj : Disjoint S Sc := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      exact (Finset.mem_filter.mp h2).2 h1
    have hScard : S.card = b := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
    have htot : S.card + Sc.card = m := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hComp : Fintype.card Comp = Sc.card := Fintype.card_subtype _
    omega
  rw [Fintype.sum_equiv splitE _
    (fun p => (Finset.univ.prod (fun u : Fin b => w (p.1 u)) *
      Finset.univ.prod (fun j : Comp => w (p.2 j))) * costAux b p.1)
    (fun col => by
      dsimp only [splitE, Equiv.coe_fn_mk]
      rw [hprod_split col])]
  rw [Fintype.sum_prod_type]
  have hfact :
      Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
        Finset.univ.sum (fun B : Comp → Finset (Fin b) =>
          (Finset.univ.prod (fun u : Fin b => w (A u)) *
            Finset.univ.prod (fun j : Comp => w (B j))) * costAux b A)) =
      (Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
        costAux b A * Finset.univ.prod (fun u : Fin b => w (A u)))) *
      (Finset.univ.sum (fun B : Comp → Finset (Fin b) =>
        Finset.univ.prod (fun j : Comp => w (B j)))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro A _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro B _
    ring
  rw [hfact]
  unfold totalAux
  congr 1
  have hps := (Fintype.prod_sum (fun (_ : Comp) (X : Finset (Fin b)) => w X)).symm
  rw [hps, Finset.prod_const, Finset.card_univ, hcard_comp]

lemma exists_good_col {b m : Nat} (hbm : b ≤ m) (w : Finset (Fin b) → Nat)
    (hM : 0 < Finset.univ.sum w) :
    ∃ col : Fin m → Finset (Fin b),
      (Finset.univ.sum w) ^ b *
        Finset.univ.sum (fun S : {S : Finset (Fin m) // S.card = b} =>
          costAux b (fun u => col (canonEmb S u))) ≤
      m.choose b * totalAux b w := by
  set M := Finset.univ.sum w
  let W : (Fin m → Finset (Fin b)) → Nat := fun col => Finset.univ.prod (fun j => w (col j))
  let kOf : (Fin m → Finset (Fin b)) → Nat := fun col =>
    Finset.univ.sum (fun S : {S : Finset (Fin m) // S.card = b} =>
      costAux b (fun u => col (canonEmb S u)))
  have hsumW : Finset.univ.sum W = M ^ m := by
    have hps := (Fintype.prod_sum (fun (_ : Fin m) (X : Finset (Fin b)) => w X)).symm
    rw [hps, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardSub : Fintype.card {S : Finset (Fin m) // S.card = b} = m.choose b := by
    have h1 : Fintype.card {S : Finset (Fin m) // S.card = b} =
        (Finset.powersetCard b (Finset.univ : Finset (Fin m))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext S
      simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsumWk : Finset.univ.sum (fun col => W col * kOf col) =
      m.choose b * totalAux b w * M ^ (m - b) := by
    calc Finset.univ.sum (fun col => W col * kOf col)
        = Finset.univ.sum (fun col =>
            Finset.univ.sum (fun S : {S : Finset (Fin m) // S.card = b} =>
              W col * costAux b (fun u => col (canonEmb S u)))) := by
          apply Finset.sum_congr rfl
          intro col _
          exact Finset.mul_sum _ _ _
      _ = Finset.univ.sum (fun S : {S : Finset (Fin m) // S.card = b} =>
            Finset.univ.sum (fun col => W col * costAux b (fun u => col (canonEmb S u)))) :=
          Finset.sum_comm
      _ = Finset.univ.sum (fun _ : {S : Finset (Fin m) // S.card = b} =>
            totalAux b w * M ^ (m - b)) := by
          apply Finset.sum_congr rfl
          intro S _
          exact weighted_sum_single_subset hbm (canonEmb S) w
      _ = m.choose b * (totalAux b w * M ^ (m - b)) := by
          rw [Finset.sum_const, Finset.card_univ, hcardSub, smul_eq_mul]
      _ = m.choose b * totalAux b w * M ^ (m - b) := by ring
  by_contra hcontra
  push Not at hcontra
  have hle : ∀ col : Fin m → Finset (Fin b),
      W col * (m.choose b * totalAux b w + 1) ≤ W col * (M ^ b * kOf col) :=
    fun col => Nat.mul_le_mul_left (W col) (Nat.succ_le_of_lt (hcontra col))
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun col _ => hle col)
  have hlhs : Finset.univ.sum (fun col => W col * (m.choose b * totalAux b w + 1)) =
      M ^ m * (m.choose b * totalAux b w) + M ^ m := by
    rw [← Finset.sum_mul, hsumW]
    ring
  have hrhs : Finset.univ.sum (fun col => W col * (M ^ b * kOf col)) =
      M ^ m * (m.choose b * totalAux b w) := by
    have h1 : Finset.univ.sum (fun col => W col * (M ^ b * kOf col)) =
        M ^ b * Finset.univ.sum (fun col => W col * kOf col) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro col _
      ring
    rw [h1, hsumWk]
    have hpow : M ^ b * M ^ (m - b) = M ^ m := by
      rw [← pow_add, Nat.add_sub_cancel' hbm]
    calc M ^ b * (m.choose b * totalAux b w * M ^ (m - b))
        = (M ^ b * M ^ (m - b)) * (m.choose b * totalAux b w) := by ring
      _ = M ^ m * (m.choose b * totalAux b w) := by rw [hpow]
  rw [hlhs, hrhs] at hsum_le
  have hMm_pos : 0 < M ^ m := pow_pos hM m
  omega

lemma build_tree {B b : Nat} (hb1 : 1 ≤ b) (hbB : b ≤ B) (w : Finset (Fin b) → Nat)
    (hM : 0 < Finset.univ.sum w) :
    let mu : ℝ := (totalAux b w : ℝ) / ((b.factorial : ℝ) * ((Finset.univ.sum w : Nat) : ℝ) ^ b)
    ∀ t : Nat, ∃ r : Nat, treeAux B t (b * t) r ∧
      (r : ℝ) ≤ ((b * t).factorial : ℝ) * mu ^ t := by
  intro mu t
  have hmu_nn : 0 ≤ mu := by positivity
  induction t with
  | zero =>
    refine ⟨1, ⟨rfl, rfl⟩, ?_⟩
    simp
  | succ t ih =>
    rcases ih with ⟨rt, htree_t, hrt_le⟩
    set m := b * (t + 1)
    have hbm : b ≤ m := by
      change b ≤ b * (t + 1)
      nlinarith
    have hsub : m - b = b * t := by
      change b * (t + 1) - b = b * t
      have : b * (t + 1) = b * t + b := by ring
      omega
    rcases exists_good_col hbm w hM with ⟨col, hcol⟩
    rcases exists_validStep_of_col col with ⟨k, F, hvalid, hk_eq⟩
    refine ⟨k * rt, ?_, ?_⟩
    · right
      refine ⟨b, hb1, hbB, hbm, matOfCol col, k, F, fun _ => rt, hvalid, ?_, ?_⟩
      · intro _
        rw [hsub]
        exact htree_t
      · simp
    · rw [← hk_eq] at hcol
      have hMb_pos : (0 : ℝ) < ((Finset.univ.sum w : Nat) : ℝ) ^ b := by
        have : (0 : ℝ) < ((Finset.univ.sum w : Nat) : ℝ) := by exact_mod_cast hM
        exact pow_pos this b
      have hbf_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
      have hcolR : ((Finset.univ.sum w : Nat) : ℝ) ^ b * (k : ℝ) ≤
          (m.choose b : ℝ) * (totalAux b w : ℝ) := by exact_mod_cast hcol
      have hk_le : (k : ℝ) ≤
          (m.choose b : ℝ) * (totalAux b w : ℝ) / ((Finset.univ.sum w : Nat) : ℝ) ^ b :=
        (le_div_iff₀' hMb_pos).mpr hcolR
      have hfac_id : (m.choose b : ℝ) * (b.factorial : ℝ) * ((b * t).factorial : ℝ) =
          (m.factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hbm
        rw [hsub] at hnat
        exact_mod_cast hnat
      have hk_fac : (k : ℝ) * ((b * t).factorial : ℝ) ≤ (m.factorial : ℝ) * mu := by
        have h1 : (k : ℝ) * ((b * t).factorial : ℝ) ≤
            ((m.choose b : ℝ) * (totalAux b w : ℝ) / ((Finset.univ.sum w : Nat) : ℝ) ^ b) *
              ((b * t).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hk_le (by positivity)
        have h2 : ((m.choose b : ℝ) * (totalAux b w : ℝ) / ((Finset.univ.sum w : Nat) : ℝ) ^ b) *
              ((b * t).factorial : ℝ) = (m.factorial : ℝ) * mu := by
          dsimp only [mu]
          rw [← hfac_id]
          field_simp [ne_of_gt hMb_pos, ne_of_gt hbf_pos]
        linarith
      calc ((k * rt : Nat) : ℝ)
          = (k : ℝ) * (rt : ℝ) := by push_cast; ring
        _ ≤ (k : ℝ) * (((b * t).factorial : ℝ) * mu ^ t) :=
            mul_le_mul_of_nonneg_left hrt_le (by positivity)
        _ = ((k : ℝ) * ((b * t).factorial : ℝ)) * mu ^ t := by ring
        _ ≤ ((m.factorial : ℝ) * mu) * mu ^ t :=
            mul_le_mul_of_nonneg_right hk_fac (pow_nonneg hmu_nn t)
        _ = (m.factorial : ℝ) * mu ^ (t + 1) := by rw [pow_succ']; ring

lemma totalAux_pos {b : Nat} (w : Finset (Fin b) → Nat) (hM : 0 < Finset.univ.sum w) :
    0 < totalAux b w := by
  have hne : Finset.univ.sum w ≠ 0 := Nat.pos_iff_ne_zero.mp hM
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨S₀, _, hS₀⟩
  have hS₀_pos : 0 < w S₀ := Nat.pos_of_ne_zero hS₀
  let A₀ : Fin b → Finset (Fin b) := fun _ => S₀
  have hterm_pos : 0 < costAux b A₀ * Finset.univ.prod (fun j => w (A₀ j)) := by
    apply Nat.mul_pos (one_le_costAux b A₀)
    apply Finset.prod_pos
    intro _ _
    exact hS₀_pos
  have hle : costAux b A₀ * Finset.univ.prod (fun j => w (A₀ j)) ≤ totalAux b w :=
    Finset.single_le_sum (f := fun A : Fin b → Finset (Fin b) =>
      costAux b A * Finset.univ.prod (fun j => w (A j))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ A₀)
  exact Nat.lt_of_lt_of_le hterm_pos hle

lemma backward_direction {B : Nat} {a : ℝ} (ha : 0 < a)
    (htree : ∀ n H r : Nat, treeAux B H n r →
      (n.factorial : ℝ) * a ^ n ≤ ((n + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) * (r : ℝ)) :
    ∀ b : Nat, 0 < b → b ≤ B → ∀ w : Finset (Fin b) → Nat,
      0 < Finset.univ.sum w →
      (b.factorial : ℝ) * ((Finset.univ.sum w : Nat) : ℝ) ^ b * a ^ b ≤ (totalAux b w : ℝ) := by
  intro b hb hbB w hM
  by_contra hlt
  push Not at hlt
  set M := Finset.univ.sum w
  set C := B ^ 2 * B.factorial
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hbf_pos : (0 : ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos b
  have hden_pos : (0 : ℝ) < (b.factorial : ℝ) * (M : ℝ) ^ b :=
    mul_pos hbf_pos (pow_pos hM_pos b)
  set mu : ℝ := (totalAux b w : ℝ) / ((b.factorial : ℝ) * (M : ℝ) ^ b)
  have hmu_pos : 0 < mu := div_pos (by exact_mod_cast totalAux_pos w hM) hden_pos
  have hmu_lt : mu < a ^ b := (div_lt_iff₀' hden_pos).mpr hlt
  set delta : ℝ := a ^ b / mu - 1
  have hdelta_pos : 0 < delta := by
    have : 1 < a ^ b / mu := (one_lt_div hmu_pos).mpr hmu_lt
    linarith
  have h1delta : 1 + delta = a ^ b / mu := by ring
  set K : Nat := b * (C + 1) + 1
  rcases exists_nat_gt ((K : ℝ) ^ C / delta ^ (C + 1)) with ⟨s₀, hs₀⟩
  set s : Nat := s₀ + 1
  have hs_pos : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le s₀)
  have hs_gt : (K : ℝ) ^ C / delta ^ (C + 1) < (s : ℝ) := by
    have : (s₀ : ℝ) < (s : ℝ) := by exact_mod_cast Nat.lt_succ_self s₀
    linarith
  set t : Nat := (C + 1) * s
  rcases build_tree (by omega) hbB w hM t with ⟨r, htree_t, hr_le⟩
  have hbound := htree (b * t) t r htree_t
  have hfac_pos : (0 : ℝ) < ((b * t).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (b * t)
  have hmu_pow_pos : (0 : ℝ) < mu ^ t := pow_pos hmu_pos t
  have h1 : ((b * t).factorial : ℝ) * a ^ (b * t) ≤
      ((b * t + 1 : Nat) : ℝ) ^ C * (((b * t).factorial : ℝ) * mu ^ t) :=
    le_trans hbound (mul_le_mul_of_nonneg_left hr_le (by positivity))
  have h2 : a ^ (b * t) ≤ ((b * t + 1 : Nat) : ℝ) ^ C * mu ^ t := by
    have : ((b * t).factorial : ℝ) * a ^ (b * t) ≤
        ((b * t).factorial : ℝ) * (((b * t + 1 : Nat) : ℝ) ^ C * mu ^ t) := by linarith
    exact le_of_mul_le_mul_left this hfac_pos
  have hupper : (1 + delta) ^ t ≤ ((b * t + 1 : Nat) : ℝ) ^ C := by
    rw [h1delta, div_pow, ← pow_mul]
    exact (div_le_iff₀ hmu_pow_pos).mpr h2
  have hbern1 : 1 + (s : ℝ) * delta ≤ (1 + delta) ^ s :=
    bernoulli_real s delta (le_of_lt hdelta_pos)
  have hsd_pos : 0 < (s : ℝ) * delta := mul_pos (by exact_mod_cast hs_pos) hdelta_pos
  have hbern2 : ((s : ℝ) * delta) ^ (C + 1) < (1 + delta) ^ t := by
    have hlt1 : (s : ℝ) * delta < (1 + delta) ^ s := by linarith
    have hlt2 : ((s : ℝ) * delta) ^ (C + 1) < ((1 + delta) ^ s) ^ (C + 1) :=
      pow_lt_pow_left₀ hlt1 (le_of_lt hsd_pos) (Nat.succ_ne_zero C)
    have hpow : ((1 + delta) ^ s) ^ (C + 1) = (1 + delta) ^ t := by
      rw [← pow_mul, mul_comm s (C + 1)]
    rw [← hpow]
    exact hlt2
  have hs_mul : (K : ℝ) ^ C < (s : ℝ) * delta ^ (C + 1) :=
    (div_lt_iff₀ (pow_pos hdelta_pos (C + 1))).mp hs_gt
  have hsC_pos : (0 : ℝ) < (s : ℝ) ^ C := pow_pos (by exact_mod_cast hs_pos) C
  have hstrict : ((K : ℝ) * (s : ℝ)) ^ C < ((s : ℝ) * delta) ^ (C + 1) := by
    have hmul := mul_lt_mul_of_pos_left hs_mul hsC_pos
    have hl : (s : ℝ) ^ C * (K : ℝ) ^ C = ((K : ℝ) * (s : ℝ)) ^ C := by
      rw [mul_pow, mul_comm]
    have hr : (s : ℝ) ^ C * ((s : ℝ) * delta ^ (C + 1)) = ((s : ℝ) * delta) ^ (C + 1) := by
      rw [mul_pow, pow_succ]
      ring
    linarith
  have hbt_le : ((b * t + 1 : Nat) : ℝ) ≤ (K : ℝ) * (s : ℝ) := by
    have hnat : b * t + 1 ≤ K * s := by
      change b * ((C + 1) * s) + 1 ≤ (b * (C + 1) + 1) * s
      have : (b * (C + 1) + 1) * s = b * ((C + 1) * s) + s := by ring
      omega
    exact_mod_cast hnat
  have hbt_pow : ((b * t + 1 : Nat) : ℝ) ^ C ≤ ((K : ℝ) * (s : ℝ)) ^ C :=
    pow_le_pow_left₀ (by positivity) hbt_le C
  linarith

theorem main_aux (B : Nat) (a : ℝ) (hB : 0 < B) (ha : 0 < a) (ha1 : a ≤ 1) :
    (∀ b : Nat, 0 < b → b ≤ B → ∀ w : Finset (Fin b) → Nat,
      0 < Finset.univ.sum w →
      (b.factorial : ℝ) * ((Finset.univ.sum w : Nat) : ℝ) ^ b * a ^ b ≤ (totalAux b w : ℝ)) ↔
    ∀ n H r : Nat, treeAux B H n r →
      (n.factorial : ℝ) * a ^ n ≤ ((n + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) * (r : ℝ) :=
  ⟨fun h n H r ht => forward_direction ha h H n r ht,
   fun h => backward_direction ha (fun n H r ht => h n H r ht)⟩

end

end PEqualNP.Outside.L_pcx_507_aux

theorem PEqualNP.Outside.L_pcx_507 :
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
∀ (B : Nat) (a : ℝ), 0 < B → 0 < a → a ≤ 1 →
  let step := fun (prev : Nat → Nat → Prop) (m r : Nat) =>
    (m=0 ∧ r=1) ∨
    ∃ b : Nat, 1 ≤ b ∧ b ≤ B ∧ b ≤ m ∧
      let Cell := Fin b × Fin m
      let legal := fun (X : Finset Cell) =>
        ∃ f : Fin b ↪ Fin m, ∀ i j, (i,j) ∈ X ↔ f i = j
      ∃ (P : Finset Cell) (k : Nat) (F : Fin k → Finset (Finset Cell))
        (leaves : Fin k → Nat),
        (∀ X, legal X → ∃! i, X ∈ F i) ∧
        (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
          ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
            (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
            (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i) ∧
        (∀ i, prev (m-b) (leaves i)) ∧ r = Finset.univ.sum leaves
  let tree := fun H : Nat =>
    Nat.rec (motive := fun _ => Nat → Nat → Prop)
      (fun m r => m=0 ∧ r=1) (fun _ prev => step prev) H
  (∀ b : Nat, 0 < b → b ≤ B → ∀ w : Finset (Fin b) → Nat,
    let M := Finset.univ.sum w
    0 < M → (b.factorial : ℝ) * (M : ℝ)^b * a^b ≤ (total b w : ℝ)) ↔
  ∀ n H r : Nat, tree H n r →
    (n.factorial : ℝ) * a^n ≤ ((n+1 : Nat) : ℝ)^(B^2 * B.factorial) * r := by
  intro cost total B a hB ha ha1 step tree
  have hcost : ∀ b A, cost b A = PEqualNP.Outside.L_pcx_507_aux.costAux b A := by
    intro b A
    dsimp only [cost]
    unfold PEqualNP.Outside.L_pcx_507_aux.costAux PEqualNP.Outside.L_pcx_507_aux.costSet
      PEqualNP.Outside.L_pcx_507_aux.validPerm PEqualNP.Outside.L_pcx_507_aux.legalPerm
      PEqualNP.Outside.L_pcx_507_aux.pMat PEqualNP.Outside.L_pcx_507_aux.cross1
      PEqualNP.Outside.L_pcx_507_aux.cross2
    congr 1
    ext k
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨F, h1, h2⟩
      refine ⟨F, h1, fun i => ?_⟩
      rcases h2 i with ⟨hne, hleg, hcl⟩
      refine ⟨hne, hleg, fun X hX Y hY => ?_⟩
      rcases hcl X hX Y hY with ⟨hc1, hc2⟩
      exact ⟨by convert hc1 using 1; ext e; simp, by convert hc2 using 1; ext e; simp⟩
    · rintro ⟨F, h1, h2⟩
      refine ⟨F, h1, fun i => ?_⟩
      rcases h2 i with ⟨hne, hleg, hcl⟩
      refine ⟨hne, hleg, fun X hX Y hY => ?_⟩
      rcases hcl X hX Y hY with ⟨hc1, hc2⟩
      exact ⟨by convert hc1 using 1; ext e; simp, by convert hc2 using 1; ext e; simp⟩
  have htotal : ∀ b w, total b w = PEqualNP.Outside.L_pcx_507_aux.totalAux b w := by
    intro b w
    dsimp only [total]
    unfold PEqualNP.Outside.L_pcx_507_aux.totalAux
    refine Finset.sum_congr (by ext A; simp) (fun A _ => ?_)
    rw [hcost b A]
  have hstep : ∀ prev1 prev2, (∀ m r, prev1 m r ↔ prev2 m r) →
      ∀ m r, step prev1 m r ↔ PEqualNP.Outside.L_pcx_507_aux.stepAux B prev2 m r := by
    intro prev1 prev2 hprev m r
    dsimp only [step]
    unfold PEqualNP.Outside.L_pcx_507_aux.stepAux PEqualNP.Outside.L_pcx_507_aux.validStep
      PEqualNP.Outside.L_pcx_507_aux.legalInj PEqualNP.Outside.L_pcx_507_aux.cross1
      PEqualNP.Outside.L_pcx_507_aux.cross2
    constructor
    · rintro (h0 | ⟨b, hb1, hbB, hbm, P, k, F, leaves, h1, h2, h3, h4⟩)
      · exact Or.inl h0
      · refine Or.inr ⟨b, hb1, hbB, hbm, P, k, F, leaves, ⟨h1, fun i => ?_⟩,
          fun i => (hprev _ _).mp (h3 i), h4⟩
        rcases h2 i with ⟨hne, hleg, hcl⟩
        refine ⟨hne, hleg, fun X hX Y hY => ?_⟩
        rcases hcl X hX Y hY with ⟨himg, hc1, hc2⟩
        refine ⟨?_, ?_, ?_⟩
        · convert himg using 1 <;> (ext e; simp)
        · convert hc1 using 1; ext e; simp
        · convert hc2 using 1; ext e; simp
    · rintro (h0 | ⟨b, hb1, hbB, hbm, P, k, F, leaves, ⟨h1, h2⟩, h3, h4⟩)
      · exact Or.inl h0
      · refine Or.inr ⟨b, hb1, hbB, hbm, P, k, F, leaves, h1, fun i => ?_,
          fun i => (hprev _ _).mpr (h3 i), h4⟩
        rcases h2 i with ⟨hne, hleg, hcl⟩
        refine ⟨hne, hleg, fun X hX Y hY => ?_⟩
        rcases hcl X hX Y hY with ⟨himg, hc1, hc2⟩
        refine ⟨?_, ?_, ?_⟩
        · convert himg using 1 <;> (ext e; simp)
        · convert hc1 using 1; ext e; simp
        · convert hc2 using 1; ext e; simp
  have htree : ∀ H m r, tree H m r ↔ PEqualNP.Outside.L_pcx_507_aux.treeAux B H m r := by
    intro H
    induction H with
    | zero =>
      intro m r
      rfl
    | succ H ih =>
      intro m r
      exact hstep _ _ ih m r
  have hmain := PEqualNP.Outside.L_pcx_507_aux.main_aux B a hB ha ha1
  constructor
  · intro h n H r ht
    have h' : ∀ b : Nat, 0 < b → b ≤ B → ∀ w : Finset (Fin b) → Nat,
        0 < Finset.univ.sum w →
        (b.factorial : ℝ) * ((Finset.univ.sum w : Nat) : ℝ) ^ b * a ^ b ≤
        (PEqualNP.Outside.L_pcx_507_aux.totalAux b w : ℝ) := by
      intro b hb hbB w hM
      rw [← htotal b w]
      exact h b hb hbB w hM
    exact hmain.mp h' n H r ((htree H n r).mp ht)
  · intro h b hb hbB w M hM
    have h' : ∀ n H r : Nat, PEqualNP.Outside.L_pcx_507_aux.treeAux B H n r →
        (n.factorial : ℝ) * a ^ n ≤ ((n + 1 : Nat) : ℝ) ^ (B ^ 2 * B.factorial) * (r : ℝ) := by
      intro n H r ht
      exact h n H r ((htree H n r).mpr ht)
    rw [htotal b w]
    exact hmain.mpr h' b hb hbB w hM
