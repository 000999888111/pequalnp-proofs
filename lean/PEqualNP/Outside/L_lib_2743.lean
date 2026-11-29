import PEqualNP.Defs

open scoped BigOperators Matrix

namespace PEqualNP.Outside.L_lib_2743_aux

noncomputable def Degree {α : Type} (E : Finset (α × α)) (i : α) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (E.filter (fun z => z.1 = i ∨ z.2 = i)).card

noncomputable def Target {α : Type} (E : Finset (α × α)) (X : Finset α) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  2 ^ (E.filter (fun z => z.1 ∈ X ∧ z.2 ∈ X)).card

def Cover {α : Type} (E : Finset (α × α)) (C : Finset α) : Prop :=
  ∀ z ∈ E, z.1 ∈ C ∨ z.2 ∈ C

def Good {α : Type} (G : Finset (α × α)) (w : α → Nat) (on off C : Finset α) : Prop :=
  Cover G C ∧ (∀ V, Cover G V → C.sum w ≤ V.sum w) ∧ on ⊆ C ∧ Disjoint C off

noncomputable def Count {α β : Type} [Fintype α] (G : Finset (α × α)) (w : α → Nat)
    (p : β → α) (on off : Finset α) (X : Finset β) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Finset α)).filter (fun C =>
    Cover G C ∧ (∀ V, Cover G V → C.sum w ≤ V.sum w) ∧ on ⊆ C ∧ Disjoint C off ∧
      ∀ j, j ∈ X ↔ p j ∈ C)).card

def Bags {α : Type} (edges : Finset (α × α)) (size : Nat) : Prop :=
  ∃ (t : Nat) (par : Fin t → Fin t) (B : Fin t → Finset α),
    0 < t ∧ (∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) ∧ (∀ i, (B i).card ≤ size) ∧
    (∀ x, ∃ h, x ∈ B h ∧ ∀ i, x ∈ B i → h ≤ i ∧ (i ≠ h → x ∈ B (par i))) ∧
    ∀ z ∈ edges, ∃ i, z.1 ∈ B i ∧ z.2 ∈ B i

section Cut

variable {α β ρ : Type} [DecidableEq α] [DecidableEq β] [Fintype β]

def Patch (A C D : Finset α) : Finset α := (C ∩ A) ∪ (D \ A)

theorem memPatch {A C D : Finset α} {x : α} :
    x ∈ Patch A C D ↔ if x ∈ A then x ∈ C else x ∈ D := by
  by_cases hx : x ∈ A <;> simp [Patch, hx]

theorem patchLeft (A C D : Finset α) : Patch A C D ∩ A = C ∩ A := by
  ext x
  by_cases hx : x ∈ A <;> simp [memPatch, hx]

theorem patchRight (A C D : Finset α) : Patch A C D \ A = D \ A := by
  ext x
  by_cases hx : x ∈ A <;> simp [memPatch, hx]

theorem patchAgree {A S C D : Finset α} (eq : C ∩ S = D ∩ S) :
    Patch A C D ∩ S = C ∩ S := by
  ext x
  by_cases hx : x ∈ S
  · have h := Finset.ext_iff.mp eq x
    simp only [Finset.mem_inter, hx, and_true] at h ⊢
    rw [memPatch]
    split
    · rfl
    · exact h.symm
  · simp [hx]

theorem patchCover {G : Finset (α × α)} {A S C D : Finset α}
    (sep : ∀ z ∈ G, (z.1 ∈ A ↔ z.2 ∈ A) ∨ z.1 ∈ S ∨ z.2 ∈ S)
    (eq : C ∩ S = D ∩ S) (hc : Cover G C) (hd : Cover G D) :
    Cover G (Patch A C D) := by
  intro z hz
  have agree (x : α) (hx : x ∈ S) : x ∈ C ↔ x ∈ D := by
    simpa [hx] using Finset.ext_iff.mp eq x
  have h := sep z hz
  have h₁ := hc z hz
  have h₂ := hd z hz
  by_cases a : z.1 ∈ A <;> by_cases b : z.2 ∈ A
  all_goals simp only [memPatch, a, b, ite_true, ite_false] at h ⊢
  · exact h₁
  · rcases h with (_ | ha | hb)
    · contradiction
    · exact h₂.imp (agree _ ha).mpr id
    · exact h₁.imp id (agree _ hb).mp
  · rcases h with (_ | ha | hb)
    · contradiction
    · exact h₁.imp (agree _ ha).mp id
    · exact h₂.imp id (agree _ hb).mpr
  · exact h₂

theorem patchSum (A C D : Finset α) (w : α → Nat) :
    (Patch A C D).sum w = (C ∩ A).sum w + (D \ A).sum w := by
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun x hx hy =>
    (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2

theorem patchSelf (A C : Finset α) : Patch A C C = C := by
  ext x
  by_cases hx : x ∈ A <;> simp [memPatch, hx]

theorem patchGood {G : Finset (α × α)} {w : α → Nat} {A S on off C D : Finset α}
    (sep : ∀ z ∈ G, (z.1 ∈ A ↔ z.2 ∈ A) ∨ z.1 ∈ S ∨ z.2 ∈ S)
    (eq : C ∩ S = D ∩ S) (hc : Good G w on off C) (hd : Good G w on off D) :
    Good G w on off (Patch A C D) := by
  have hcd := patchCover sep eq hc.1 hd.1
  have hdc := patchCover sep eq.symm hd.1 hc.1
  have hsum : (Patch A C D).sum w + (Patch A D C).sum w = C.sum w + D.sum w := by
    have hC := patchSum A C C w
    have hD := patchSum A D D w
    rw [patchSelf] at hC hD
    rw [patchSum, patchSum]
    omega
  have hweight : (Patch A C D).sum w ≤ C.sum w := by
    have := hd.2.1 _ hdc
    omega
  refine ⟨hcd, fun V hv => hweight.trans (hc.2.1 V hv), ?_, ?_⟩
  · intro x hx
    simp [memPatch, hc.2.2.1 hx, hd.2.2.1 hx]
  · apply Finset.disjoint_left.mpr
    intro x hx ho
    by_cases ha : x ∈ A
    · exact Finset.disjoint_left.mp hc.2.2.2 (by simpa [memPatch, ha] using hx) ho
    · exact Finset.disjoint_left.mp hd.2.2.2 (by simpa [memPatch, ha] using hx) ho

def Sign (S C : Finset α) : ↥S.powerset :=
  ⟨C ∩ S, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

noncomputable def readBits (p : β → α) (C : Finset α) : Finset β :=
  Finset.univ.filter (fun i => p i ∈ C)

theorem bitsSplit (p : β → α) (A C : Finset α) (X Y : Finset β)
    (hx : ∀ i ∈ X, p i ∈ A) (hy : ∀ i ∈ Y, p i ∉ A) :
    (∀ j, j ∈ X ∪ Y ↔ p j ∈ C) ↔
      readBits p (C ∩ A) = X ∧ readBits p (C \ A) = Y := by
  have hx' (i : β) : p i ∉ A → i ∉ X := fun hn hi => hn (hx _ hi)
  have hy' (i : β) : p i ∈ A → i ∉ Y := fun hn hi => hy _ hi hn
  simp only [Finset.ext_iff, readBits, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro h
    constructor <;> intro i <;> by_cases ha : p i ∈ A
    all_goals simp [ha, hx' i, hy' i, ← h i]
  · rintro ⟨hl, hr⟩ i
    by_cases ha : p i ∈ A
    · simpa [ha, hy' i ha] using (hl i).symm
    · simpa [ha, hx' i ha] using (hr i).symm

theorem fiberProduct {P : Finset (Finset α)} {A : Finset α} {L R : Finset (Finset α)}
    (closed : ∀ C ∈ P, ∀ D ∈ P, Patch A C D ∈ P)
    (hL : L ⊆ P.image (fun C => C ∩ A))
    (hR : R ⊆ P.image (fun C => C \ A)) :
    (P.filter (fun C => C ∩ A ∈ L ∧ C \ A ∈ R)).card = L.card * R.card := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_bij' (fun C _ => (C ∩ A, C \ A))
    (fun z _ => z.1 ∪ z.2) ?_ ?_ ?_ ?_
  · intro C hC
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hC).2
  · intro z hz
    obtain ⟨C, hC, eC⟩ := Finset.mem_image.mp (hL (Finset.mem_product.mp hz).1)
    obtain ⟨D, hD, eD⟩ := Finset.mem_image.mp (hR (Finset.mem_product.mp hz).2)
    rw [← eC, ← eD]
    change Patch A C D ∈ _
    refine Finset.mem_filter.mpr ⟨closed C hC D hD, ?_⟩
    rw [patchLeft, patchRight, eC, eD]
    exact Finset.mem_product.mp hz
  · intro C _
    exact patchSelf A C
  · intro z hz
    obtain ⟨C, _, eC⟩ := Finset.mem_image.mp (hL (Finset.mem_product.mp hz).1)
    obtain ⟨D, _, eD⟩ := Finset.mem_image.mp (hR (Finset.mem_product.mp hz).2)
    apply Prod.ext
    · rw [← eC, ← eD]; exact patchLeft A C D
    · rw [← eC, ← eD]; exact patchRight A C D

theorem factorCount [Fintype α] (G : Finset (α × α)) (w : α → Nat) (p : β → α)
    (on off A S : Finset α)
    (sep : ∀ z ∈ G, (z.1 ∈ A ↔ z.2 ∈ A) ∨ z.1 ∈ S ∨ z.2 ∈ S)
    (X Y : ρ → Finset β)
    (hx : ∀ a i, i ∈ X a → p i ∈ A) (hy : ∀ b i, i ∈ Y b → p i ∉ A) :
    ∃ (l : ρ → ↥S.powerset → Nat) (r : ↥S.powerset → ρ → Nat),
      ∀ x y, Count G w p on off (X x ∪ Y y) = ∑ σ, l x σ * r σ y := by
  classical
  let P (σ : ↥S.powerset) : Finset (Finset α) :=
    Finset.univ.filter (fun C => Good G w on off C ∧ Sign S C = σ)
  let L (x : ρ) (σ : ↥S.powerset) := ((P σ).image (fun C => C ∩ A)).filter
    (fun C => readBits p C = X x)
  let R (σ : ↥S.powerset) (y : ρ) := ((P σ).image (fun C => C \ A)).filter
    (fun C => readBits p C = Y y)
  refine ⟨fun x σ => (L x σ).card, fun σ y => (R σ y).card, fun x y => ?_⟩
  let Q : Finset (Finset α) := Finset.univ.filter
    (fun C => Good G w on off C ∧ (∀ j, j ∈ X x ∪ Y y ↔ p j ∈ C))
  have q : Count G w p on off (X x ∪ Y y) = Q.card := by
    unfold Count
    congr 1
    ext C
    simp [Q, Good, and_assoc]
  rw [q, Finset.card_eq_sum_card_fiberwise (f := Sign S) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro σ _
  have sh : Q.filter (fun C => Sign S C = σ) =
      (P σ).filter (fun C => C ∩ A ∈ L x σ ∧ C \ A ∈ R σ y) := by
    ext C
    simp only [Q, P, L, R, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [bitsSplit p A C (X x) (Y y) (hx x) (hy y)]
    constructor
    · rintro ⟨⟨hc, hl, hr⟩, hσ⟩
      have hCP : C ∈ P σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hσ⟩
      exact ⟨⟨hc, hσ⟩, ⟨Finset.mem_image_of_mem _ hCP, hl⟩,
        ⟨Finset.mem_image_of_mem _ hCP, hr⟩⟩
    · rintro ⟨⟨hc, hσ⟩, ⟨_, hl⟩, ⟨_, hr⟩⟩
      exact ⟨⟨hc, hl, hr⟩, hσ⟩
  rw [sh]
  refine fiberProduct (fun C hC D hD => ?_) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := (Finset.mem_filter.mp hC).2
  have hd := (Finset.mem_filter.mp hD).2
  have eq : C ∩ S = D ∩ S := congrArg Subtype.val (hc.2.trans hd.2.symm)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, patchGood sep eq hc.1 hd.1,
    (Subtype.ext (patchAgree (A := A) eq)).trans hc.2⟩

end Cut

section Algebra

variable {K ι σ : Type} [CommRing K] [Fintype ι] [DecidableEq ι]

def bitEntry (a b : Bool) : K := if a && b then 2 else 1

def bitDual (a b : Bool) : K := if a = b then (if a then 1 else 2) else -1

theorem dualNorm (a b : Bool) :
    (∑ c : Bool, (bitEntry a c : K) * bitDual c b) = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [bitEntry, bitDual] <;> ring

def Kernel : Matrix (ι → Bool) (ι → Bool) K := fun a b => ∏ i, bitEntry (a i) (b i)

def Dual : Matrix (ι → Bool) (ι → Bool) K := fun a b => ∏ i, bitDual (a i) (b i)

theorem kernelDual :
    (Kernel : Matrix (ι → Bool) (ι → Bool) K) * (Dual : Matrix (ι → Bool) (ι → Bool) K) = 1 := by
  classical
  ext a b
  simp only [Matrix.mul_apply, Kernel, Dual, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i c => (bitEntry (a i) c : K) * bitDual c (b i))]
  simp_rw [dualNorm]
  by_cases h : a = b
  · simp [h, Matrix.one_apply]
  · have hn : ∃ i, a i ≠ b i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := hn
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem factorBound {M : Nat} (hM : 2 ≤ M) [Fintype σ]
    (L : Matrix (ι → Bool) σ (ZMod M)) (R : Matrix σ (ι → Bool) (ZMod M))
    (eq : L * R = Kernel) :
    2 ^ Fintype.card ι ≤ Fintype.card σ := by
  classical
  have : NeZero M := ⟨by omega⟩
  let f (z : (ι → Bool) → ZMod M) : σ → ZMod M := R *ᵥ (Dual *ᵥ z)
  have hinv (z : (ι → Bool) → ZMod M) : L *ᵥ f z = z := by
    change L *ᵥ (R *ᵥ (Dual *ᵥ z)) = z
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq, kernelDual, Matrix.one_mulVec]
  have inj : Function.Injective f := by
    intro z z' e
    rw [← hinv z, ← hinv z', e]
  have h := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_fun, Fintype.card_bool, ZMod.card] at h
  exact (Nat.pow_le_pow_iff_right (by omega)).mp h

end Algebra

section Matching

variable {β : Type}

def Touch (e : β × β) (x : β) : Prop := e.1 = x ∨ e.2 = x

noncomputable def Inc (E : Finset (β × β)) (x : β) : Finset (β × β) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  E.filter (fun z => z.1 = x ∨ z.2 = x)

theorem incMem {E : Finset (β × β)} {x : β} {e : β × β} :
    e ∈ Inc E x ↔ e ∈ E ∧ Touch e x := by simp [Inc, Touch]

variable [DecidableEq β]

noncomputable def Nbr (E : Finset (β × β)) (x : β) : Finset β :=
  (Inc E x).image (fun z => if z.1 = x then z.2 else z.1)

theorem nbrFirst {E : Finset (β × β)} {a b : β} (he : (a,b) ∈ E) : b ∈ Nbr E a := by
  exact Finset.mem_image.mpr ⟨(a,b), incMem.mpr ⟨he, Or.inl rfl⟩, by simp⟩

theorem nbrSecond {E : Finset (β × β)} {a b : β} (he : (a,b) ∈ E) : a ∈ Nbr E b := by
  refine Finset.mem_image.mpr ⟨(a,b), incMem.mpr ⟨he, Or.inr rfl⟩, ?_⟩
  by_cases h : a = b <;> simp [h]

def Apart (E : Finset (β × β)) (e f : β × β) : Prop :=
  ∀ a b, Touch e a → Touch f b → a ≠ b ∧ (a,b) ∉ E ∧ (b,a) ∉ E

omit [DecidableEq β] in
theorem apartSymm {E : Finset (β × β)} {e f : β × β} (h : Apart E e f) :
    Apart E f e := by
  intro a b ha hb
  obtain ⟨hn,h₁,h₂⟩ := h b a hb ha
  exact ⟨Ne.symm hn, h₂, h₁⟩

theorem greedyMatch (E F : Finset (β × β)) (D : Nat) (sub : F ⊆ E)
    (deg : ∀ a, Degree E a ≤ D) :
    ∃ H ⊆ F, (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Apart E e f) ∧ F.card ≤ (2*D^2)*H.card := by
  classical
  induction hm : F.card using Nat.strong_induction_on generalizing F with
  | ind m ih =>
    by_cases empty : F = ∅
    · subst F
      exact ⟨∅, by simp, by simp, by rw [← hm]; simp⟩
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have heE := sub he
    let N := Nbr E e.1 ∪ Nbr E e.2
    let P := F.filter (fun f => f.1 ∈ N ∨ f.2 ∈ N)
    have inN {a : β} (ha : Touch e a) : a ∈ N := by
      rcases ha with h | h
      · exact Finset.mem_union.mpr (Or.inr (h ▸ nbrSecond (show (e.1,e.2) ∈ E from heE)))
      · exact Finset.mem_union.mpr (Or.inl (h ▸ nbrFirst (show (e.1,e.2) ∈ E from heE)))
    have ep : e ∈ P := Finset.mem_filter.mpr ⟨he, Or.inl (inN (Or.inl rfl))⟩
    have cardNbr (a : β) : (Nbr E a).card ≤ D :=
      (Finset.card_image_le : (Nbr E a).card ≤ (Inc E a).card).trans (deg a)
    have cardN : N.card ≤ 2*D := (Finset.card_union_le ..).trans (by have a := cardNbr e.1; have b := cardNbr e.2; omega)
    have countP : P.card ≤ 2*D^2 := by
      calc
        P.card ≤ (N.biUnion (Inc E)).card := by
          apply Finset.card_le_card
          intro f hf
          obtain ⟨hfF, hfN⟩ := Finset.mem_filter.mp hf
          exact Finset.mem_biUnion.mpr (hfN.elim
            (fun h => ⟨f.1, h, incMem.mpr ⟨sub hfF, Or.inl rfl⟩⟩)
            (fun h => ⟨f.2, h, incMem.mpr ⟨sub hfF, Or.inr rfl⟩⟩))
        _ ≤ ∑ a ∈ N, (Inc E a).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ N, D := Finset.sum_le_sum (fun a _ => deg a)
        _ = N.card * D := by simp
        _ ≤ (2*D)*D := Nat.mul_le_mul_right _ cardN
        _ = 2*D^2 := by ring
    let Q := F \ P
    have subQ : Q ⊆ F := Finset.sdiff_subset
    have hlt : Q.card < m := by
      apply lt_of_lt_of_eq _ hm
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨subQ,
        fun eq => (Finset.mem_sdiff.mp (show e ∈ Q from eq ▸ he)).2 ep⟩
    obtain ⟨H, subH, apH, bdH⟩ := ih Q.card hlt Q (subQ.trans sub) rfl
    have neH : e ∉ H := fun h => (Finset.mem_sdiff.mp (subH h)).2 ep
    have apNew (f : β × β) (hf : f ∈ H) : Apart E e f := by
      intro a b ha hb
      have hQ := Finset.mem_sdiff.mp (subH hf)
      have bn : b ∉ N := fun h => hQ.2 (Finset.mem_filter.mpr ⟨hQ.1,
        hb.elim (fun h' => Or.inl (h'.symm ▸ h)) (fun h' => Or.inr (h'.symm ▸ h))⟩)
      exact ⟨fun h => bn (h ▸ inN ha), fun h => bn (Finset.mem_union.mpr
        (ha.elim (fun q => Or.inl (q.symm ▸ nbrFirst h))
          (fun q => Or.inr (q.symm ▸ nbrFirst h)))),
        fun h => bn (Finset.mem_union.mpr (ha.elim
          (fun q => Or.inl (q.symm ▸ nbrSecond h)) (fun q => Or.inr (q.symm ▸ nbrSecond h))))⟩
    refine ⟨insert e H, Finset.insert_subset_iff.mpr ⟨he, subH.trans subQ⟩, ?_, ?_⟩
    · intro a ha b hb ab
      rcases Finset.mem_insert.mp ha with ae | ha
      · subst a
        rcases Finset.mem_insert.mp hb with be | hb
        · exact (ab be.symm).elim
        · exact apNew _ hb
      · rcases Finset.mem_insert.mp hb with be | hb
        · subst b
          exact apartSymm (apNew _ ha)
        · exact apH _ ha _ hb ab
    · rw [Finset.card_insert_of_notMem neH, Nat.mul_add, Nat.mul_one]
      rw [← hm]
      have hp := Finset.card_le_card_sdiff_add_card (s := F) (t := P)
      exact hp.trans (Nat.add_le_add bdH countP)

noncomputable def Pick {ι : Type} [Fintype ι] (l : ι → β) (x : ι → Bool) : Finset β :=
  (Finset.univ.filter (fun i => x i = true)).image l

theorem pickMem {ι : Type} [Fintype ι] {l : ι → β} {x : ι → Bool} {v : β} :
    v ∈ Pick l x ↔ ∃ i, x i = true ∧ l i = v := by simp [Pick]

theorem edgeKernel [LinearOrder β] {E H : Finset (β × β)} (sub : H ⊆ E)
    (ord : ∀ e ∈ E, e.1 < e.2)
    (apart : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → Apart E e f)
    (L R : ↥H → β) (ends : ∀ i, ((L i,R i) = i.val ∨ (R i,L i) = i.val))
    (x y : ↥H → Bool) :
    Target E (Pick L x ∪ Pick R y) = ∏ i : ↥H, if x i && y i then (2 : Nat) else 1 := by
  classical
  let S : Finset ↥H := Finset.univ.filter (fun i => x i && y i)
  let read (b : Bool) (i : ↥H) := if b then L i else R i
  have touch (b : Bool) (i : ↥H) : Touch i.val (read b i) := by
    rcases ends i with h | h <;> cases b <;> rw [← h] <;> simp [Touch, read]
  have readMem (v : β) (hv : v ∈ Pick L x ∪ Pick R y) :
      ∃ (i : ↥H) (b : Bool), (if b then x i else y i) = true ∧ read b i = v := by
    rcases Finset.mem_union.mp hv with h | h
    · obtain ⟨i, hi, he⟩ := pickMem.mp h
      exact ⟨i, true, by simpa using hi, he⟩
    · obtain ⟨i, hi, he⟩ := pickMem.mp h
      exact ⟨i, false, by simpa using hi, he⟩
  have qual (δ : DecidablePred (fun z : β × β =>
      z.1 ∈ Pick L x ∪ Pick R y ∧ z.2 ∈ Pick L x ∪ Pick R y)) :
      @Finset.filter _ _ δ E = S.image Subtype.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨he, hu, hv⟩ := Finset.mem_filter.mp hz
      obtain ⟨i, b, hi, hi'⟩ := readMem _ hu
      obtain ⟨j, c, hj, hj'⟩ := readMem _ hv
      have eij : i = j := by
        by_contra hn
        have h := (apart _ i.property _ j.property (fun e => hn (Subtype.ext e))) _ _ (touch b i) (touch c j)
        apply h.2.1
        simpa [hi', hj'] using he
      subst j
      have ne : b ≠ c := fun eq => (ne_of_lt (ord z he)) (hi'.symm.trans (eq ▸ hj'))
      have io := ord i.val (sub i.property)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · cases b <;> cases c
        · exact (ne rfl).elim
        · simp only [Bool.false_eq_true, ite_false] at hi
          simpa [hi] using hj
        · simp only [Bool.false_eq_true, ite_false] at hj
          simpa [hj] using hi
        · exact (ne rfl).elim
      · have ho := ord z he
        have h1 := touch b i
        have h2 := touch c i
        rw [hi'] at h1
        rw [hj'] at h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (ne_of_lt ho (h1.symm.trans h2)).elim
        · exact Prod.ext h1 h2
        · exact (lt_asymm io (by simpa only [← h1, ← h2] using ho)).elim
        · exact (ne_of_lt ho (h1.symm.trans h2)).elim
    · intro hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hu, hv⟩ : x i = true ∧ y i = true := by simpa [S] using hi
      have l := Finset.mem_union.mpr (Or.inl (pickMem.mpr ⟨i, hu, rfl⟩) :
        L i ∈ Pick L x ∨ L i ∈ Pick R y)
      have r := Finset.mem_union.mpr (Or.inr (pickMem.mpr ⟨i, hv, rfl⟩) :
        R i ∈ Pick L x ∨ R i ∈ Pick R y)
      have e := sub i.property
      refine Finset.mem_filter.mpr ⟨e, ?_⟩
      rcases ends i with h | h
      · rw [← h]; exact ⟨l,r⟩
      · rw [← h]; exact ⟨r,l⟩
  unfold Target
  rw [qual, Finset.card_image_of_injective _ Subtype.val_injective, ← Finset.prod_filter]
  simp [S]

end Matching

section Width

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Fintype α] [Fintype β] [Fintype γ]

noncomputable def Cross (F : Finset (β × β)) (c : β → Bool) : Finset (β × β) :=
  F.filter (fun z => c z.1 ≠ c z.2)

theorem crossingBound (E F : Finset (β × β)) [LinearOrder β] (D M : Nat) (hM : 2 ≤ M)
    (sub : F ⊆ E) (ord : ∀ e ∈ E, e.1 < e.2) (deg : ∀ a, Degree E a ≤ D)
    (G : Finset (α × α)) (w : α → Nat) (p : β → α) (on off A S : Finset α)
    (sep : ∀ z ∈ G, (z.1 ∈ A ↔ z.2 ∈ A) ∨ z.1 ∈ S ∨ z.2 ∈ S)
    (sides : ∀ z ∈ F, ¬ (p z.1 ∈ A ↔ p z.2 ∈ A))
    (repr : ∀ X, Count G w p on off X % M = Target E X % M) :
    F.card ≤ (2*D^2)*S.card := by
  classical
  obtain ⟨H, subH, sepH, cardH⟩ := greedyMatch E F D sub deg
  let L (i : ↥H) := if p i.val.1 ∈ A then i.val.1 else i.val.2
  let R (i : ↥H) := if p i.val.1 ∈ A then i.val.2 else i.val.1
  have ends (i : ↥H) : (L i, R i) = i.val ∨ (R i, L i) = i.val := by
    by_cases h : p i.val.1 ∈ A <;> simp [L, R, h]
  have left (i : ↥H) : p (L i) ∈ A := by
    by_cases h : p i.val.1 ∈ A
    · simp [L, h]
    · have h' := sides _ (subH i.property)
      simp [h] at h'
      simpa [L, h] using h'
  have right (i : ↥H) : p (R i) ∉ A := by
    by_cases h : p i.val.1 ∈ A
    · have h' := sides _ (subH i.property)
      simpa [R, h] using h'
    · simp [R, h]
  obtain ⟨l,r,fac⟩ := factorCount G w p on off A S sep (Pick L) (Pick R)
    (fun x z hz => by obtain ⟨i, _, rfl⟩ := pickMem.mp hz; exact left i)
    (fun x z hz => by obtain ⟨i, _, rfl⟩ := pickMem.mp hz; exact right i)
  let ll : Matrix (↥H → Bool) (↥S.powerset) (ZMod M) := fun x j => (l x j : ZMod M)
  let rr : Matrix (↥S.powerset) (↥H → Bool) (ZMod M) := fun j y => (r j y : ZMod M)
  have eq : ll * rr = Kernel := by
    ext x y
    rw [Matrix.mul_apply]
    have cm := (ZMod.natCast_eq_natCast_iff' _ _ M).mpr (repr (Pick L x ∪ Pick R y))
    rw [fac, edgeKernel (subH.trans sub) ord sepH L R ends] at cm
    push_cast at cm
    simpa [ll, rr, Kernel, bitEntry] using cm
  have h := factorBound hM ll rr eq
  simp only [Fintype.card_coe, Finset.card_powerset] at h
  exact cardH.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h))

noncomputable def flip (q : γ) : (γ → Bool) ≃ (γ → Bool) := by
  let f (c : γ → Bool) : γ → Bool := fun x => if x = q then !(c x) else c x
  have h (c : γ → Bool) : f (f c) = c := by
    funext x
    by_cases hx : x = q <;> simp [f, hx]
  exact ⟨f, f, h, h⟩

omit [DecidableEq β] [Fintype β] in
theorem doubleSplit (F : Finset (β × β)) (f : β → γ) (cut : ∀ z ∈ F, f z.1 ≠ f z.2)
    (b : Nat) (hb : ∀ c : γ → Bool, (Cross F (c ∘ f)).card ≤ b) : F.card ≤ 2*b := by
  classical
  let n := Fintype.card (γ → Bool)
  let j (z : β × β) (c : γ → Bool) : Nat := if c (f z.1) ≠ c (f z.2) then 1 else 0
  have jFlip (z : β × β) (hz : z ∈ F) (c : γ → Bool) :
      j z c + j z (flip (f z.1) c) = 1 := by
    have hn := (cut z hz).symm
    change (if c (f z.1) ≠ c (f z.2) then 1 else 0) +
      (if (if f z.1 = f z.1 then !(c (f z.1)) else c (f z.1)) ≠
        (if f z.2 = f z.1 then !(c (f z.2)) else c (f z.2)) then 1 else 0) = 1
    cases c (f z.1) <;> cases c (f z.2) <;> simp [hn]
  have jSum (z : β × β) (hz : z ∈ F) : 2 * ∑ c, j z c = n := by
    have hf := (flip (f z.1)).sum_comp (j z)
    calc
      2 * ∑ c, j z c = (∑ c, j z c) + ∑ c, j z (flip (f z.1) c) := by rw [hf, two_mul]
      _ = n := by rw [← Finset.sum_add_distrib]; simp [n, jFlip z hz]
  have hc (c : γ → Bool) : (Cross F (c ∘ f)).card = ∑ z ∈ F, j z c := by
    simp [Cross, j, Finset.card_filter]
  have hs : F.card * n = 2 * ∑ c : γ → Bool, (Cross F (c ∘ f)).card := by
    simp only [hc, Finset.sum_comm (s := Finset.univ) (t := F)]
    rw [Finset.mul_sum]
    simpa [Finset.sum_const, n] using
      (Finset.sum_congr (s₁ := F) rfl (fun z hz => (jSum z hz).symm))
  have hs' : (∑ c : γ → Bool, (Cross F (c ∘ f)).card) ≤ n*b := by
    calc
      _ ≤ ∑ _ : γ → Bool, b := Finset.sum_le_sum (fun c _ => hb c)
      _ = n*b := by simp [n]
  have hf : F.card * n ≤ (2*b)*n := by
    rw [hs, mul_assoc, mul_comm b n]
    exact Nat.mul_le_mul_left 2 hs'
  exact Nat.le_of_mul_le_mul_right hf (Fintype.card_pos_iff.mpr ⟨fun _ => false⟩)

end Width

section Routes

open Function

variable {t : Nat} {par : Fin t → Fin t}

def ParentSpec (p : Fin t → Fin t) : Prop :=
  ∀ i, (i.val = 0 ∧ p i = i) ∨ p i < i

def Anc (p : Fin t → Fin t) (a b : Fin t) : Prop := ∃ m : Nat, p^[m] b = a

theorem ancRefl (a : Fin t) : Anc par a a := ⟨0, rfl⟩

theorem ancPar (a : Fin t) : Anc par (par a) a := ⟨1, by simp⟩

theorem ancTrans {a b c : Fin t} (ab : Anc par a b) (bc : Anc par b c) : Anc par a c := by
  obtain ⟨m, hm⟩ := ab
  obtain ⟨n, hn⟩ := bc
  exact ⟨m + n, by rw [iterate_add_apply, hn, hm]⟩

theorem parentLe (ps : ParentSpec par) (a : Fin t) : par a ≤ a :=
  (ps a).elim (fun h => h.2.le) le_of_lt

theorem ancLe (ps : ParentSpec par) {a b : Fin t} (h : Anc par a b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := h
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply']; exact (parentLe ps _).trans ih

theorem ancStep {a b : Fin t} (h : Anc par a b) (ne : a ≠ b) : Anc par a (par b) := by
  obtain ⟨m, e⟩ := h
  cases m with
  | zero => exact (ne e.symm).elim
  | succ m => exact ⟨m, by rwa [iterate_succ_apply] at e⟩

theorem ancComp {a b c : Fin t} (ha : Anc par a c) (hb : Anc par b c) :
    Anc par a b ∨ Anc par b a := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  rcases le_total m n with hl | hl
  · have eq : n - m + m = n := by omega
    exact Or.inr ⟨n - m, by rw [← hm, ← iterate_add_apply, eq, hn]⟩
  · have eq : m - n + n = m := by omega
    exact Or.inl ⟨m - n, by rw [← hn, ← iterate_add_apply, eq, hm]⟩

theorem ancOrdered (ps : ParentSpec par) {a b c : Fin t}
    (ha : Anc par a c) (hb : Anc par b c) (hle : a ≤ b) : Anc par a b := by
  rcases ancComp ha hb with h | h
  · exact h
  · rw [le_antisymm hle (ancLe ps h)]
    exact ancRefl _

theorem ancRoot (ht : 0 < t) (ps : ParentSpec par) (b : Fin t) :
    Anc par ⟨0, ht⟩ b := by
  refine (measure (fun i : Fin t => i.val)).wf.induction b ?_
  intro i ih
  rcases ps i with ⟨h, _⟩ | h
  · have eq : i = ⟨0, ht⟩ := Fin.ext h
    rw [eq]
    exact ancRefl _
  · exact ancTrans (ih (par i) h) (ancPar _)

theorem ancHasChild {q b : Fin t} (a : Anc par q b) (ne : q ≠ b) :
    ∃ c, c ≠ q ∧ par c = q ∧ Anc par c b := by
  obtain ⟨m, hm⟩ := a
  induction m generalizing b with
  | zero => exact (ne hm.symm).elim
  | succ m ih =>
    by_cases h : par b = q
    · exact ⟨b, ne.symm, h, ancRefl _⟩
    · obtain ⟨c, hc, hp, ha⟩ := ih (fun eq => h eq.symm) (by rwa [iterate_succ_apply] at hm)
      exact ⟨c, hc, hp, ancTrans ha (ancPar _)⟩

noncomputable def chooseOr (q : Fin t) (P : Fin t → Prop) : Fin t := by
  classical
  exact if h : ∃ c, P c then Classical.choose h else q

noncomputable def Branch (p : Fin t → Fin t) (q b : Fin t) : Fin t :=
  chooseOr q (fun c => c ≠ q ∧ p c = q ∧ Anc p c b)

theorem branchValid {q b : Fin t} (hb : Branch par q b ≠ q) :
    par (Branch par q b) = q ∧ Anc par (Branch par q b) b := by
  classical
  unfold Branch chooseOr at hb ⊢
  split at hb
  next h =>
    rw [dite_eq_left h]
    exact (Classical.choose_spec h).2
  next _ => exact (hb rfl).elim

theorem branchNe {q b : Fin t} (a : Anc par q b) (ne : q ≠ b) :
    Branch par q b ≠ q := by
  classical
  have h := ancHasChild a ne
  rw [Branch, chooseOr, dite_eq_left h]
  exact (Classical.choose_spec h).1

theorem branchAlong {q a b : Fin t} (ab : Anc par a b)
    (away : ¬ (Anc par a q ∧ Anc par q b)) : Branch par q a = Branch par q b := by
  have same : (fun c => c ≠ q ∧ par c = q ∧ Anc par c a) =
      (fun c => c ≠ q ∧ par c = q ∧ Anc par c b) := by
    funext c
    apply propext
    constructor
    · rintro ⟨hne, hp, hca⟩
      exact ⟨hne, hp, ancTrans hca ab⟩
    · rintro ⟨hne, hp, hcb⟩
      refine ⟨hne, hp, ?_⟩
      rcases ancComp hcb ab with h | h
      · exact h
      · by_cases eq : a = c
        · rw [eq]; exact ancRefl _
        · have haq := ancStep h eq
          rw [hp] at haq
          have hqc := ancPar (par := par) c
          rw [hp] at hqc
          exact (away ⟨haq, ancTrans hqc hcb⟩).elim
  exact congrArg (chooseOr q) same

noncomputable def Common (p : Fin t → Fin t) (a b : Fin t) : Finset (Fin t) := by
  classical
  exact Finset.univ.filter (fun i => Anc p i a ∧ Anc p i b)

theorem commonMem {a b i : Fin t} : i ∈ Common par a b ↔ Anc par i a ∧ Anc par i b := by
  simp [Common]

theorem commonNonempty (ht : 0 < t) (ps : ParentSpec par) (a b : Fin t) :
    (Common par a b).Nonempty :=
  ⟨⟨0, ht⟩, commonMem.mpr ⟨ancRoot ht ps a, ancRoot ht ps b⟩⟩

noncomputable def Lca (ht : 0 < t) (ps : ParentSpec par) (a b : Fin t) : Fin t :=
  (Common par a b).max' (commonNonempty ht ps a b)

theorem lcaBoth (ht : 0 < t) (ps : ParentSpec par) (a b : Fin t) :
    Anc par (Lca ht ps a b) a ∧ Anc par (Lca ht ps a b) b :=
  commonMem.mp (Finset.max'_mem _ _)

theorem lcaGreatest (ht : 0 < t) (ps : ParentSpec par) {a b c : Fin t}
    (ha : Anc par c a) (hb : Anc par c b) : Anc par c (Lca ht ps a b) := by
  apply ancOrdered ps ha (lcaBoth ht ps a b).1
  exact Finset.le_max' _ _ (commonMem.mpr ⟨ha, hb⟩)

def OnPath (ht : 0 < t) (ps : ParentSpec par) (a b q : Fin t) : Prop :=
  Anc par (Lca ht ps a b) q ∧ (Anc par q a ∨ Anc par q b)

theorem pathEnds (ht : 0 < t) (ps : ParentSpec par) (a b : Fin t) :
    OnPath ht ps a b a ∧ OnPath ht ps a b b :=
  ⟨⟨(lcaBoth ht ps a b).1, Or.inl (ancRefl _)⟩,
    ⟨(lcaBoth ht ps a b).2, Or.inr (ancRefl _)⟩⟩

theorem pathLca (ht : 0 < t) (ps : ParentSpec par) (a b : Fin t) :
    OnPath ht ps a b (Lca ht ps a b) :=
  ⟨ancRefl _, Or.inl (lcaBoth ht ps a b).1⟩

theorem pathStep (ht : 0 < t) (ps : ParentSpec par) {a b q : Fin t}
    (hp : OnPath ht ps a b q) (ne : Lca ht ps a b ≠ q) : OnPath ht ps a b (par q) :=
  ⟨ancStep hp.1 ne, hp.2.imp (ancTrans (ancPar _)) (ancTrans (ancPar _))⟩

theorem pathSplit (ht : 0 < t) (ps : ParentSpec par) {a b q : Fin t}
    (hp : OnPath ht ps a b q) (ha : q ≠ a) (hb : q ≠ b) :
    Branch par q a ≠ Branch par q b := by
  intro eq
  have na : Branch par q a ≠ q := hp.2.elim
    (fun h => branchNe h ha) (fun h hbad => branchNe h hb (eq.symm.trans hbad))
  have nb : Branch par q b ≠ q := fun hbad => na (eq.trans hbad)
  obtain ⟨pa, aa⟩ := branchValid na
  obtain ⟨_, ab⟩ := branchValid nb
  rw [← eq] at ab
  have le₁ := ancLe ps (lcaGreatest ht ps aa ab)
  have le₂ := ancLe ps hp.1
  have le₃ := parentLe ps (Branch par q a)
  rw [pa] at le₃
  exact na (le_antisymm (le₁.trans le₂) le₃)

theorem containingAncestor (ps : ParentSpec par) {α : Type} (B : Fin t → Finset α)
    {x : α} {h i : Fin t}
    (hx : ∀ j, x ∈ B j → h ≤ j ∧ (j ≠ h → x ∈ B (par j))) (hi : x ∈ B i) :
    Anc par h i := by
  revert hi
  refine (measure (fun i : Fin t => i.val)).wf.induction (C := fun i => x ∈ B i → Anc par h i) i ?_
  intro j ih hj
  by_cases eq : j = h
  · rw [eq]; exact ancRefl _
  · rcases ps j with ⟨hj0, _⟩ | hlt
    · exact (eq (Fin.ext (by have z := (hx j hj).1; change h.val ≤ j.val at z; omega))).elim
    · exact ancTrans (ih (par j) hlt ((hx j hj).2 eq)) (ancPar _)

theorem containingAlong (ps : ParentSpec par) {α : Type} (B : Fin t → Finset α)
    {x : α} {h i q : Fin t}
    (hx : ∀ j, x ∈ B j → h ≤ j ∧ (j ≠ h → x ∈ B (par j))) (hi : x ∈ B i)
    (hq : Anc par h q) (qi : Anc par q i) : x ∈ B q := by
  obtain ⟨m, hm⟩ := qi
  induction m generalizing i with
  | zero => exact hm ▸ hi
  | succ m ih =>
    by_cases eq : i = h
    · have hqi : q ≤ i := ancLe ps ⟨m + 1, hm⟩
      have h' := le_antisymm hqi (eq ▸ ancLe ps hq)
      exact h'.symm ▸ hi
    · apply ih ((hx i hi).2 eq)
      rwa [iterate_succ_apply] at hm

theorem branchOfBag (ps : ParentSpec par) {α : Type} (B : Fin t → Finset α)
    {x : α} {h i q : Fin t}
    (hx : ∀ j, x ∈ B j → h ≤ j ∧ (j ≠ h → x ∈ B (par j))) (hi : x ∈ B i)
    (hn : x ∉ B q) : Branch par q h = Branch par q i :=
  branchAlong (containingAncestor ps B hx hi)
    (fun he => hn (containingAlong ps B hx hi he.1 he.2))

noncomputable def Routed {α : Type} [Fintype α] (E : Finset (α × α)) (ht : 0 < t)
    (ps : ParentSpec par) (home : α → Fin t) (i : Fin t) : Finset α := by
  classical
  exact Finset.univ.filter (fun x => home x = i ∨
    ∃ e ∈ E, e.1 = x ∧ OnPath ht ps (home e.1) (home e.2) i)

theorem routeMem {α : Type} [Fintype α] {E : Finset (α × α)} {ht : 0 < t}
    {ps : ParentSpec par} {home : α → Fin t} {i : Fin t} {x : α} :
    x ∈ Routed E ht ps home i ↔
      home x = i ∨ ∃ e ∈ E, e.1 = x ∧ OnPath ht ps (home e.1) (home e.2) i := by
  simp [Routed]

theorem routeConnected {α : Type} [Fintype α] (E : Finset (α × α)) (ht : 0 < t)
    (ps : ParentSpec par) (home : α → Fin t) (x : α) :
    ∃ h, x ∈ Routed E ht ps home h ∧ ∀ i, x ∈ Routed E ht ps home i →
      h ≤ i ∧ (i ≠ h → x ∈ Routed E ht ps home (par i)) := by
  classical
  let Q : Finset (Fin t) := Finset.univ.filter (fun i => x ∈ Routed E ht ps home i)
  have mq (i : Fin t) : i ∈ Q ↔ x ∈ Routed E ht ps home i := by simp [Q]
  have ne : Q.Nonempty := ⟨home x, (mq _).mpr (routeMem.mpr (Or.inl rfl))⟩
  let h := Q.min' ne
  have hm : x ∈ Routed E ht ps home h := (mq _).mp (Finset.min'_mem _ _)
  have min (i : Fin t) (hi : x ∈ Routed E ht ps home i) : h ≤ i :=
    Finset.min'_le _ _ ((mq _).mpr hi)
  have top : h = home x ∨ ∃ e ∈ E, e.1 = x ∧ Lca ht ps (home e.1) (home e.2) = h := by
    rcases routeMem.mp hm with e | ⟨e, he, ex, hp⟩
    · exact Or.inl e.symm
    · refine Or.inr ⟨e, he, ex, le_antisymm (ancLe ps hp.1) (min _ ?_)⟩
      exact routeMem.mpr (Or.inr ⟨e, he, ex, pathLca ht ps _ _⟩)
  refine ⟨h, hm, fun i hi => ⟨min i hi, fun ine => ?_⟩⟩
  have stepIfAnc (hia : Anc par i (home x)) : x ∈ Routed E ht ps home (par i) := by
    rcases top with eq | ⟨e, he, ex, hh⟩
    · exact (ine (le_antisymm (eq ▸ ancLe ps hia) (min i hi))).elim
    · have hxe : Anc par h (home x) := by
        rw [← ex, ← hh]
        exact (lcaBoth ht ps _ _).1
      have hhi := ancOrdered ps hxe hia (min i hi)
      refine routeMem.mpr (Or.inr ⟨e, he, ex, ?_, Or.inl ?_⟩)
      · rw [hh]
        exact ancStep hhi ine.symm
      · rw [ex]
        exact ancTrans (ancPar _) hia
  rcases routeMem.mp hi with eq | ⟨e, he, ex, hp⟩
  · exact stepIfAnc (eq ▸ ancRefl _)
  · by_cases ei : Lca ht ps (home e.1) (home e.2) = i
    · apply stepIfAnc
      rw [← ex, ← ei]
      exact (lcaBoth ht ps _ _).1
    · exact routeMem.mpr (Or.inr ⟨e, he, ex, pathStep ht ps hp ei⟩)

end Routes

set_option maxHeartbeats 600000 in
theorem pullbackBags {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
    (E : Finset (β × β)) (D M s : Nat) (hM : 2 ≤ M)
    (ord : ∀ z ∈ E, z.1 < z.2) (deg : ∀ a, Degree E a ≤ D)
    (G : Finset (α × α)) (w : α → Nat) (p : β → α) (on off : Finset α)
    (inj : Function.Injective p)
    (repr : ∀ X, Count G w p on off X % M = Target E X % M)
    (bags : Bags G s) : Bags E ((4*D^2+D+1)*s) := by
  classical
  obtain ⟨t, par, B, ht, ps, bsize, bh, be⟩ := bags
  choose home hm ho using bh
  let homeX (x : β) := home (p x)
  refine ⟨t, par, Routed E ht ps homeX, ht, ps, ?_, routeConnected E ht ps homeX, ?_⟩
  · intro i
    let S := B i
    let ports := Finset.univ.filter (fun x : β => p x ∈ S)
    let heads := Finset.univ.filter (fun x : β => homeX x = i)
    have hp (x : β) : x ∈ ports ↔ p x ∈ S := by simp [ports]
    have hh (x : β) : x ∈ heads ↔ homeX x = i := by simp [heads]
    have hhome (x : β) (eq : homeX x = i) : p x ∈ S := by
      change p x ∈ B i
      rw [← eq]
      exact hm (p x)
    have cardPorts : ports.card ≤ S.card := Finset.card_le_card_of_injOn p
      (fun x hx => (hp x).mp hx) (fun _ _ _ _ he => inj he)
    have cardHeads : heads.card ≤ S.card := (Finset.card_le_card (s := heads) (t := ports)
      (fun x hx => (hp x).mpr (hhome x ((hh x).mp hx)))).trans cardPorts
    let F0 := E.filter (fun z => p z.1 ∈ S ∨ p z.2 ∈ S)
    have card0 : F0.card ≤ D*S.card := by
      calc
        F0.card ≤ (ports.biUnion (Inc E)).card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨he, h⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_biUnion.mpr (h.elim
            (fun h => ⟨z.1, (hp _).mpr h, incMem.mpr ⟨he, Or.inl rfl⟩⟩)
            (fun h => ⟨z.2, (hp _).mpr h, incMem.mpr ⟨he, Or.inr rfl⟩⟩))
        _ ≤ ∑ a ∈ ports, (Inc E a).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ ports, D := Finset.sum_le_sum (fun a _ => deg a)
        _ = D*ports.card := by simp [mul_comm]
        _ ≤ D*S.card := Nat.mul_le_mul_left _ cardPorts
    let tag (x : α) := Branch par i (home x)
    let F := E.filter (fun z => tag (p z.1) ≠ tag (p z.2))
    have cardF : F.card ≤ 2*((2*D^2)*S.card) := by
      apply doubleSplit F (tag ∘ p) (fun z hz => (Finset.mem_filter.mp hz).2)
      intro c
      let A := Finset.univ.filter (fun x => c (tag x) = true)
      have aMem (x : α) : x ∈ A ↔ c (tag x) = true := by simp [A]
      have sep (z : α × α) (hz : z ∈ G) :
          (z.1 ∈ A ↔ z.2 ∈ A) ∨ z.1 ∈ S ∨ z.2 ∈ S := by
        by_cases h₁ : z.1 ∈ S
        · exact Or.inr (Or.inl h₁)
        by_cases h₂ : z.2 ∈ S
        · exact Or.inr (Or.inr h₂)
        obtain ⟨j, a, b⟩ := be z hz
        have u := branchOfBag ps B (ho z.1) a h₁
        have v := branchOfBag ps B (ho z.2) b h₂
        exact Or.inl (by rw [aMem, aMem, show tag z.1 = tag z.2 from u.trans v.symm])
      apply crossingBound E _ D M hM _ ord deg G w p on off A S sep _ repr
      · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      · intro z hz
        have e : c (tag (p z.1)) ≠ c (tag (p z.2)) := (Finset.mem_filter.mp hz).2
        rw [aMem, aMem]
        intro he
        apply e
        cases h₁ : c (tag (p z.1)) <;> cases h₂ : c (tag (p z.2)) <;> simp_all
    have subR : Routed E ht ps homeX i ⊆ heads ∪ (F0 ∪ F).image Prod.fst := by
      intro x hx
      apply Finset.mem_union.mpr
      rcases routeMem.mp hx with hx | ⟨z, hz, rfl, hpath⟩
      · exact Or.inl ((hh _).mpr hx)
      · apply Or.inr
        refine Finset.mem_image.mpr ⟨z, Finset.mem_union.mpr ?_, rfl⟩
        by_cases h : p z.1 ∈ S ∨ p z.2 ∈ S
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, h⟩)
        · have no₁ : i ≠ homeX z.1 := fun e => h (Or.inl (hhome _ e.symm))
          have no₂ : i ≠ homeX z.2 := fun e => h (Or.inr (hhome _ e.symm))
          exact Or.inr (Finset.mem_filter.mpr ⟨hz, pathSplit ht ps hpath no₁ no₂⟩)
    have hcard := (Finset.card_le_card subR).trans (Finset.card_union_le ..)
    have hImg : ((F0 ∪ F).image Prod.fst).card ≤ F0.card + F.card :=
      Finset.card_image_le.trans (Finset.card_union_le ..)
    calc
      _ ≤ S.card + D*S.card + 2*((2*D^2)*S.card) := by omega
      _ = (4*D^2+D+1)*S.card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (bsize i)
  · intro e he
    exact ⟨homeX e.2, routeMem.mpr (Or.inr ⟨e, he, rfl, (pathEnds ht ps _ _).2⟩),
      routeMem.mpr (Or.inl rfl)⟩

section Gadget

variable {β : Type} [Fintype β] [DecidableEq β]
  (E : Finset (β × β))

abbrev Base := β ⊕ ↥E
abbrev Rail := Bool × Base E

def Port (x : β) : Rail E := (true, .inl x)

def PairEdge (o : Base E) : Rail E × Rail E := ((true, o), (false, o))

def LinkEdge (e : ↥E) (x : β) : Rail E × Rail E := (Port E x, (false, .inr e))

noncomputable def Gadget : Finset (Rail E × Rail E) :=
  Finset.univ.image (PairEdge E) ∪
    (Finset.univ.image (fun z : ↥E => LinkEdge E z z.val.1) ∪
     Finset.univ.image (fun z : ↥E => LinkEdge E z z.val.2))

theorem gadgetMem {z : Rail E × Rail E} : z ∈ Gadget E ↔
    (∃ o, PairEdge E o = z) ∨ ∃ e : ↥E,
      LinkEdge E e e.val.1 = z ∨ LinkEdge E e e.val.2 = z := by
  simp only [Gadget, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  rw [← exists_or]

theorem gadgetCard (hne : ∀ z ∈ E, z.1 ≠ z.2) : (Gadget E).card = Fintype.card β + 3*E.card := by
  classical
  let P := Finset.univ.image (PairEdge E)
  let A := Finset.univ.image (fun z : ↥E => LinkEdge E z z.val.1)
  let B := Finset.univ.image (fun z : ↥E => LinkEdge E z z.val.2)
  have pairInj : Function.Injective (PairEdge E) := fun _ _ h => congrArg (fun z => z.1.2) h
  have linkInj (side : ↥E → β) : Function.Injective (fun z => LinkEdge E z (side z)) := by
    intro a b h
    exact Sum.inr.inj (congrArg (fun z => z.2.2) h)
  have pdis (side : ↥E → β) : Disjoint P (Finset.univ.image (fun z => LinkEdge E z (side z))) := by
    apply Finset.disjoint_left.mpr
    intro z hp hl
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hl
    have h₁ : Sum.inl (side e) = o := congrArg (fun z => z.1.2) he
    have h₂ : Sum.inr e = o := congrArg (fun z => z.2.2) he
    have hn : (Sum.inl (side e) : Base E) ≠ Sum.inr e := by simp
    exact hn (h₁.trans h₂.symm)
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hb
    have he : f = e := Sum.inr.inj (congrArg (fun z => z.2.2) hf)
    subst f
    have eq : e.val.2 = e.val.1 := Sum.inl.inj (congrArg (fun z => z.1.2) hf)
    exact hne _ e.property eq.symm
  have hp := Finset.card_image_of_injective (Finset.univ : Finset (Base E)) pairInj
  have ha := Finset.card_image_of_injective (Finset.univ : Finset ↥E) (linkInj fun z => z.val.1)
  have hb := Finset.card_image_of_injective (Finset.univ : Finset ↥E) (linkInj fun z => z.val.2)
  change (P ∪ (A ∪ B)).card = _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨pdis _, pdis _⟩),
    Finset.card_union_of_disjoint ab]
  change P.card = _ at hp
  change A.card = _ at ha
  change B.card = _ at hb
  rw [hp, ha, hb]
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_coe]
  omega

theorem gadgetDegree (D : Nat) (deg : ∀ x, Degree E x ≤ D) (v : Rail E) :
    Degree (Gadget E) v ≤ max 3 (D+1) := by
  classical
  let I := (Gadget E).filter (fun z => z.1 = v ∨ z.2 = v)
  have eq : Degree (Gadget E) v = I.card := by
    unfold Degree
    apply congrArg Finset.card
    ext z
    simp [I]
  rw [eq]
  have inc z : z ∈ I ↔ z ∈ Gadget E ∧ (z.1 = v ∨ z.2 = v) := Finset.mem_filter
  obtain ⟨b, o⟩ := v
  cases b <;> cases o
  next x =>
    have h : I ⊆ {PairEdge E (.inl x)} := by
      intro z hz
      obtain ⟨h, tt⟩ := (inc z).mp hz
      rcases (gadgetMem E).mp h with ⟨a,rfl⟩ | ⟨e, rfl|rfl⟩
      · have ha : a = .inl x := by simpa [PairEdge] using tt
        subst a
        simp
      · simp [LinkEdge, Port] at tt
      · simp [LinkEdge, Port] at tt
    exact (Finset.card_le_card h).trans (by simp)
  next f =>
    have h : I ⊆ {PairEdge E (.inr f), LinkEdge E f f.val.1, LinkEdge E f f.val.2} := by
      intro z hz
      obtain ⟨h, tt⟩ := (inc z).mp hz
      rcases (gadgetMem E).mp h with ⟨a,rfl⟩ | ⟨e, rfl|rfl⟩
      · simp [PairEdge] at tt
        simp [tt]
      · have he : e = f := by simpa [LinkEdge, Port] using tt
        subst e
        simp
      · have he : e = f := by simpa [LinkEdge, Port] using tt
        subst e
        simp
    refine (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans ?_)
    have hb := Finset.card_insert_le (LinkEdge E f f.val.1) ({LinkEdge E f f.val.2} : Finset _)
    simp only [Finset.card_singleton] at hb
    omega
  next x =>
    let M := E.filter (fun z => z.1 = x ∨ z.2 = x)
    let links := M.attach.image (fun z => LinkEdge E ⟨z.val, (Finset.mem_filter.mp z.property).1⟩ x)
    have h : I ⊆ insert (PairEdge E (.inl x)) links := by
      intro z hz
      obtain ⟨h, tt⟩ := (inc z).mp hz
      rcases (gadgetMem E).mp h with ⟨a,rfl⟩ | ⟨e,he⟩
      · simp [PairEdge] at tt
        simp [tt]
      · apply Finset.mem_insert_of_mem
        rcases he with rfl | rfl
        · have eq : e.val.1 = x := by simpa [LinkEdge, Port] using tt
          exact Finset.mem_image.mpr ⟨⟨e.val, Finset.mem_filter.mpr ⟨e.property, Or.inl eq⟩⟩,
            Finset.mem_attach _ _, congrArg (LinkEdge E e) eq.symm⟩
        · have eq : e.val.2 = x := by simpa [LinkEdge, Port] using tt
          exact Finset.mem_image.mpr ⟨⟨e.val, Finset.mem_filter.mpr ⟨e.property, Or.inr eq⟩⟩,
            Finset.mem_attach _ _, congrArg (LinkEdge E e) eq.symm⟩
    have hl : links.card ≤ M.attach.card := Finset.card_image_le
    have eq : M.card = Degree E x := by
      unfold Degree
      apply congrArg Finset.card
      ext z
      simp [M]
    have hm : M.card ≤ D := eq.trans_le (deg x)
    rw [Finset.card_attach] at hl
    exact (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans
      ((Nat.succ_le_succ (hl.trans hm)).trans (le_max_right ..)))
  next f =>
    have h : I ⊆ {PairEdge E (.inr f)} := by
      intro z hz
      obtain ⟨h, tt⟩ := (inc z).mp hz
      rcases (gadgetMem E).mp h with ⟨a,rfl⟩ | ⟨e, rfl|rfl⟩
      · have ha : a = .inr f := by simpa [PairEdge] using tt
        subst a
        simp
      · simp [LinkEdge, Port] at tt
      · simp [LinkEdge, Port] at tt
    exact (Finset.card_le_card h).trans (by simp)

def ChooseBit (X : Finset β) (F : Finset (β × β)) (o : Base E) : Bool :=
  o.elim (fun x => decide (x ∈ X)) (fun z => decide (z.val ∈ F))

noncomputable def Build (X : Finset β) (F : Finset (β × β)) : Finset (Rail E) :=
  Finset.univ.image (fun o => (ChooseBit E X F o, o))

theorem buildMem (X : Finset β) (F : Finset (β × β)) (b : Bool) (o : Base E) :
    (b, o) ∈ Build E X F ↔ b = ChooseBit E X F o := by
  classical
  simp [Build, Prod.mk.injEq, eq_comm]

theorem buildCard (X : Finset β) (F : Finset (β × β)) :
    (Build E X F).card = Fintype.card (Base E) := by
  unfold Build
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact congrArg Prod.snd h

theorem buildCover (X : Finset β) (F : Finset (β × β))
    (hF : ∀ z ∈ F, z.1 ∈ X ∧ z.2 ∈ X) : Cover (Gadget E) (Build E X F) := by
  classical
  intro z hz
  rcases (gadgetMem E).mp hz with ⟨o,rfl⟩ | ⟨e, rfl | rfl⟩
  · simp only [PairEdge, buildMem]
    cases (ChooseBit E X F o) <;> simp
  · by_cases h : e.val ∈ F
    · exact Or.inl (by simp [LinkEdge, Port, buildMem, ChooseBit, (hF _ h).1])
    · exact Or.inr (by simp [LinkEdge, buildMem, ChooseBit, h])
  · by_cases h : e.val ∈ F
    · exact Or.inl (by simp [LinkEdge, Port, buildMem, ChooseBit, (hF _ h).2])
    · exact Or.inr (by simp [LinkEdge, buildMem, ChooseBit, h])

theorem coverProjects (C : Finset (Rail E)) (hc : Cover (Gadget E) C) :
    C.image Prod.snd = (Finset.univ : Finset (Base E)) := by
  apply Finset.eq_univ_of_forall
  intro o
  rcases hc (PairEdge E o) ((gadgetMem E).mpr (Or.inl ⟨o,rfl⟩)) with h | h
  · exact Finset.mem_image.mpr ⟨(true,o),h,rfl⟩
  · exact Finset.mem_image.mpr ⟨(false,o),h,rfl⟩

theorem coverLower (C : Finset (Rail E)) (hc : Cover (Gadget E) C) :
    Fintype.card (Base E) ≤ C.card := by
  have h := Finset.card_image_le (s := C) (f := Prod.snd)
  rw [coverProjects E C hc, Finset.card_univ] at h
  exact h

theorem minGadget (C : Finset (Rail E)) (hc : Cover (Gadget E) C) :
    (∀ V, Cover (Gadget E) V → C.sum (fun _ => 1) ≤ V.sum (fun _ => 1)) ↔
      C.card = Fintype.card (Base E) := by
  constructor
  · intro h
    apply le_antisymm _ (coverLower E C hc)
    have hV := h (Build E ∅ ∅) (buildCover E ∅ ∅ (by simp))
    simpa [buildCard] using hV
  · intro h V hv
    simpa [h] using coverLower E V hv

theorem noDouble (C : Finset (Rail E)) (hc : Cover (Gadget E) C)
    (hm : C.card = Fintype.card (Base E)) (o : Base E) (ht : (true,o) ∈ C) :
    (false,o) ∉ C := by
  intro hf
  have eq : (C.image Prod.snd).card = C.card := by
    rw [coverProjects E C hc, Finset.card_univ, hm]
  have inj := Finset.card_image_iff.mp eq
  have he : (true,o) = (false,o) := inj ht hf rfl
  exact Bool.noConfusion (congrArg Prod.fst he)

noncomputable def Extract (C : Finset (Rail E)) : Finset (β × β) :=
  (Finset.univ.filter (fun e : ↥E => (true, .inr e) ∈ C)).image Subtype.val

theorem extractMem (C : Finset (Rail E)) (e : ↥E) : e.val ∈ Extract E C ↔ (true,.inr e) ∈ C := by
  constructor
  · intro h
    obtain ⟨e', he', eq⟩ := Finset.mem_image.mp h
    have ee : e' = e := Subtype.ext eq
    subst e'
    exact (Finset.mem_filter.mp he').2
  · intro h
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem bitEq (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · have hq : ¬ Q := fun hq => hp (h.mpr hq)
    simp [hp, hq]

theorem gadgetCount (X : Finset β) :
    Count (Gadget E) (fun _ => 1) (Port E) ∅ ∅ X = Target E X := by
  classical
  let E' := E.filter (fun z => z.1 ∈ X ∧ z.2 ∈ X)
  let OK : Finset (Finset (Rail E)) := Finset.univ.filter (fun C =>
    Cover (Gadget E) C ∧ (∀ V, Cover (Gadget E) V → C.card ≤ V.card) ∧
      ∀ j, j ∈ X ↔ Port E j ∈ C)
  have hC : Count (Gadget E) (fun _ => 1) (Port E) ∅ ∅ X = OK.card := by
    unfold Count
    apply congrArg Finset.card
    ext C
    simp [OK]
  have hT : Target E X = E'.powerset.card := by
    rw [Finset.card_powerset]
    unfold Target
    apply congrArg (fun S : Finset (β × β) => 2^S.card)
    ext e
    simp [E']
  rw [hC,hT]
  refine Finset.card_bij' (fun C _ => Extract E C) (fun F _ => Build E X F) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hc, hm, hX⟩ := (Finset.mem_filter.mp hC).2
    have hd := (minGadget E C hc).mp (by simpa using hm)
    apply Finset.mem_powerset.mpr
    intro z hz
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
    have ne := noDouble E C hc hd (.inr e) ((extractMem E C e).mp hz)
    have hit (x : β) (he : LinkEdge E e x ∈ Gadget E) : x ∈ X :=
      (hX x).mpr ((hc _ he).resolve_right ne)
    exact Finset.mem_filter.mpr ⟨e.property,
      hit _ ((gadgetMem E).mpr (Or.inr ⟨e, Or.inl rfl⟩)),
      hit _ ((gadgetMem E).mpr (Or.inr ⟨e, Or.inr rfl⟩))⟩
  · intro F hF
    have hc := buildCover E X F (fun z hz => (Finset.mem_filter.mp (Finset.mem_powerset.mp hF hz)).2)
    have hm := (minGadget E _ hc).mpr (buildCard E X F)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, by simpa using hm, ?_⟩
    intro x
    simp [Port, buildMem, ChooseBit]
  · intro C hC
    obtain ⟨hc, hm, hX⟩ := (Finset.mem_filter.mp hC).2
    have hd := (minGadget E C hc).mp (by simpa using hm)
    ext ⟨b,o⟩
    have eq : ChooseBit E X (Extract E C) o = decide ((true,o) ∈ C) := by
      cases o with
      | inl x => exact bitEq _ _ (hX x)
      | inr e => exact bitEq _ _ (extractMem E C e)
    rw [buildMem, eq]
    cases b
    · by_cases ht : (true,o) ∈ C
      · simp [ht, noDouble E C hc hd o ht]
      · have hf : (false,o) ∈ C :=
          (hc (PairEdge E o) ((gadgetMem E).mpr (Or.inl ⟨o,rfl⟩))).resolve_left ht
        simp [ht, hf]
    · simp
  · intro F hF
    ext z
    constructor
    · intro hz
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hz
      simpa [buildMem, ChooseBit] using (extractMem E (Build E X F) e).mp hz
    · intro hz
      have he := (Finset.mem_filter.mp (Finset.mem_powerset.mp hF hz)).1
      exact (extractMem E (Build E X F) ⟨z,he⟩).mpr (by simp [buildMem, ChooseBit, hz])

noncomputable def CoreBag (B : Finset β) : Finset (Rail E) :=
  Finset.univ.product (B.map ⟨Sum.inl, Sum.inl_injective⟩)

theorem coreMem (B : Finset β) (b : Bool) (x : β) :
    (b, Sum.inl x) ∈ CoreBag E B ↔ x ∈ B := by simp [CoreBag]

theorem coreNo (B : Finset β) (b : Bool) (e : ↥E) :
    (b, Sum.inr e) ∉ CoreBag E B := by simp [CoreBag]

noncomputable def Leaf (e : ↥E) : Finset (Rail E) :=
  {Port E e.val.1, Port E e.val.2, (true,.inr e), (false,.inr e)}

theorem leafCard (e : ↥E) : (Leaf E e).card ≤ 4 := by
  have h₁ := Finset.card_insert_le (Port E e.val.1)
    ({Port E e.val.2, (true, .inr e), (false, .inr e)} : Finset (Rail E))
  have h₂ := Finset.card_insert_le (Port E e.val.2)
    ({(true, .inr e), (false, .inr e)} : Finset (Rail E))
  have h₃ := Finset.card_insert_le ((true, .inr e) : Rail E) ({(false, .inr e)} : Finset (Rail E))
  simp only [Finset.card_singleton] at h₃
  unfold Leaf
  omega

set_option maxHeartbeats 600000 in
theorem gadgetBags {s : Nat} (hb : Bags E s) : Bags (Gadget E) (max 4 (2*s)) := by
  classical
  obtain ⟨t,par,B,ht,hp,hs,hmeet,he⟩ := hb
  have he' (e : ↥E) : ∃ i, e.val.1 ∈ B i ∧ e.val.2 ∈ B i := he _ e.property
  choose home hhome using he'
  let idx : ↥E ≃ Fin E.card := (Fintype.equivFin ↥E).trans (finCongr (Fintype.card_coe E))
  let old (j : Fin t) : Fin (t + E.card) := ⟨j.val, by have := j.isLt; omega⟩
  let new (e : ↥E) : Fin (t + E.card) := ⟨t + (idx e).val, by have := (idx e).isLt; omega⟩
  let rest (i : Fin (t+E.card)) (hi : ¬ i.val < t) : ↥E :=
    idx.symm ⟨i.val-t, by have := i.isLt; omega⟩
  let P (i : Fin (t+E.card)) : Fin (t+E.card) :=
    if h : i.val < t then old (par ⟨i.val,h⟩) else old (home (rest i h))
  let C (i : Fin (t+E.card)) : Finset (Rail E) :=
    if h : i.val < t then CoreBag E (B ⟨i.val,h⟩) else Leaf E (rest i h)
  have fresh (e : ↥E) : ¬ (new e).val < t := by change ¬ t + (idx e).val < t; omega
  have restNew (e : ↥E) : rest (new e) (fresh e) = e := by
    change idx.symm ⟨t + (idx e).val - t, _⟩ = e
    have ei : (⟨t + (idx e).val - t, by have := (idx e).isLt; omega⟩ : Fin E.card) = idx e :=
      Fin.ext (by change t + (idx e).val - t = (idx e).val; omega)
    rw [ei, idx.symm_apply_apply]
  have pOld (j : Fin t) : P (old j) = old (par j) := by
    unfold P
    rw [dite_eq_left j.isLt]
  have pNew (e : ↥E) : P (new e) = old (home e) := by
    unfold P
    rw [dite_eq_right (fresh e), restNew]
  have cOld (j : Fin t) : C (old j) = CoreBag E (B j) := by
    unfold C
    rw [dite_eq_left j.isLt]
  have cNew (e : ↥E) : C (new e) = Leaf E e := by
    unfold C
    rw [dite_eq_right (fresh e), restNew]
  have splitIndex (i : Fin (t+E.card)) : (∃ j, old j = i) ∨ ∃ e, new e = i := by
    by_cases h : i.val < t
    · exact Or.inl ⟨⟨i.val,h⟩, Fin.ext rfl⟩
    · refine Or.inr ⟨rest i h, Fin.ext ?_⟩
      change t + (idx (idx.symm ⟨i.val-t, _⟩)).val = i.val
      rw [idx.apply_symm_apply]
      change t + (i.val-t) = i.val
      omega
  have newLast (j : Fin t) (e : ↥E) : old j < new e := by
    change j.val < t + (idx e).val
    have := j.isLt
    omega
  have edgeLeaf (b : Bool) (a e : ↥E) : (b, Sum.inr a) ∈ Leaf E e ↔ a = e := by
    cases b <;> simp [Leaf, Port]
  have vertLeaf (b : Bool) (x : β) (e : ↥E) (h : (b, Sum.inl x) ∈ Leaf E e) :
      x = e.val.1 ∨ x = e.val.2 := by
    simp [Leaf, Port, Prod.mk.injEq] at h
    exact h.imp And.right And.right
  refine ⟨t+E.card, P, C, by omega, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases splitIndex j with ⟨i,rfl⟩ | ⟨e,rfl⟩
    · rw [pOld]
      exact (hp i).imp (fun h => ⟨h.1, congrArg old h.2⟩) (fun h => h)
    · rw [pNew]
      exact Or.inr (newLast _ _)
  · intro j
    rcases splitIndex j with ⟨i,rfl⟩ | ⟨e,rfl⟩
    · rw [cOld]
      have h : (CoreBag E (B i)).card = 2*(B i).card := by simp [CoreBag]
      rw [h]
      exact (Nat.mul_le_mul_left _ (hs i)).trans (le_max_right ..)
    · rw [cNew]
      exact (leafCard E e).trans (le_max_left ..)
  · rintro ⟨b, x | e⟩
    · obtain ⟨h,hx,hxs⟩ := hmeet x
      refine ⟨old h, by rw [cOld]; exact (coreMem E _ _ _).mpr hx, ?_⟩
      intro i hi
      rcases splitIndex i with ⟨j,rfl⟩ | ⟨f,rfl⟩
      · rw [cOld] at hi
        have hh := hxs j ((coreMem E _ _ _).mp hi)
        refine ⟨hh.1, fun hne => ?_⟩
        rw [pOld,cOld]
        exact (coreMem E _ _ _).mpr (hh.2 (fun eq => hne (congrArg old eq)))
      · rw [cNew] at hi
        have vertex : x ∈ B (home f) := (vertLeaf b x f hi).elim
          (fun h => h.symm ▸ (hhome f).1) (fun h => h.symm ▸ (hhome f).2)
        refine ⟨(newLast _ _).le, fun _ => ?_⟩
        rw [pNew,cOld]
        exact (coreMem E _ _ _).mpr vertex
    · refine ⟨new e, by rw [cNew]; exact (edgeLeaf b e e).mpr rfl, ?_⟩
      intro i hi
      rcases splitIndex i with ⟨j,rfl⟩ | ⟨f,rfl⟩
      · rw [cOld] at hi
        exact (coreNo E _ _ _ hi).elim
      · rw [cNew] at hi
        have eq := (edgeLeaf b e f).mp hi
        subst f
        exact ⟨le_rfl, fun hn => (hn rfl).elim⟩
  · intro z hz
    rcases (gadgetMem E).mp hz with ⟨o,rfl⟩ | ⟨e,rfl|rfl⟩
    · cases o with
      | inl x =>
        obtain ⟨h,hx,_⟩ := hmeet x
        exact ⟨old h, by simp [cOld,PairEdge,coreMem,hx]⟩
      | inr e =>
        exact ⟨new e, by simp [cNew,PairEdge,Leaf]⟩
    · exact ⟨new e, by simp [cNew,LinkEdge,Leaf]⟩
    · exact ⟨new e, by simp [cNew,LinkEdge,Leaf]⟩

end Gadget

section Rename

variable {α β δ : Type}

def Rename (f : α ≃ δ) (G : Finset (α × α)) : Finset (δ × δ) :=
  G.map (f.prodCongr f).toEmbedding

theorem renameCover (f : α ≃ δ) (G : Finset (α × α)) (C : Finset α) :
    Cover (Rename f G) (f.finsetCongr C) ↔ Cover G C := by
  constructor
  · intro hm z hz
    have he : f.prodCongr f z ∈ Rename f G := Finset.mem_map.mpr ⟨z,hz,rfl⟩
    simpa [Equiv.prodCongr_apply, Finset.mem_map_equiv] using hm _ he
  · intro h z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hz
    simpa [Equiv.prodCongr_apply, Finset.mem_map_equiv] using h e he

theorem renameDegree (f : α ≃ δ) (G : Finset (α × α)) (x : α) :
    Degree (Rename f G) (f x) = Degree G x := by
  unfold Degree
  symm
  apply Finset.card_bijective (f.prodCongr f) (f.prodCongr f).bijective
  rintro ⟨a,b⟩
  simp [Rename, Finset.mem_map_equiv, Equiv.prodCongr_apply]

theorem renameBags (f : α ≃ δ) (G : Finset (α × α)) (s : Nat) (hb : Bags G s) :
    Bags (Rename f G) s := by
  obtain ⟨t, p, B, ht, hp, hs, ho, he⟩ := hb
  refine ⟨t,p,fun j => f.finsetCongr (B j),ht,hp,fun j => by simpa using hs j,?_,?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    simpa [Finset.mem_map_equiv] using ho x
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    simpa [Equiv.prodCongr_apply, Finset.mem_map_equiv] using he a ha

theorem renameCount [Fintype α] [Fintype δ] (f : α ≃ δ) (G : Finset (α × α))
    (p : β → α) (X : Finset β) :
    Count (Rename f G) (fun _ => 1) (f ∘ p) ∅ ∅ X = Count G (fun _ => 1) p ∅ ∅ X := by
  classical
  unfold Count
  symm
  apply Finset.card_bijective f.finsetCongr f.finsetCongr.bijective
  intro C
  have opt : (∀ V, Cover (Rename f G) V → (f.finsetCongr C).card ≤ V.card) ↔
      ∀ V, Cover G V → C.card ≤ V.card := by
    constructor
    · intro h V hv
      simpa using h _ ((renameCover f G V).mpr hv)
    · intro h V hv
      obtain ⟨V, rfl⟩ := f.finsetCongr.surjective V
      simpa using h _ ((renameCover f G V).mp hv)
  have hcover : Cover (Rename f G) (C.map f.toEmbedding) ↔ Cover G C := renameCover f G C
  have hopt : (∀ V, Cover (Rename f G) V → C.card ≤ V.card) ↔
      ∀ V, Cover G V → C.card ≤ V.card := by simpa using opt
  simp [hcover, hopt]

end Rename

theorem forwardFin {n : Nat} (E : Finset (Fin n × Fin n)) (D s : Nat)
    (ord : ∀ z ∈ E, z.1 < z.2) (deg : ∀ i, Degree E i ≤ D) (b : Bags E s) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (p : Fin n → Fin N)
      (left : Finset (Fin N)), Function.Injective p ∧
      (∀ z ∈ G, z.1 ∈ left ∧ z.2 ∉ left) ∧
      N = 2*(n+E.card) ∧ G.card = n+3*E.card ∧
      (∀ i, Degree G i ≤ max 3 (D+1)) ∧ Bags G (max 4 (2*s)) ∧
      ∀ X, Count G (fun _ => 1) p ∅ ∅ X = Target E X := by
  classical
  let e := Fintype.equivFin (Rail E)
  let left : Finset (Rail E) := Finset.univ.filter (fun v => v.1 = true)
  refine ⟨_, Rename e (Gadget E), e ∘ Port E, e.finsetCongr left,
    e.injective.comp (fun a b eq => Sum.inl.inj (congrArg Prod.snd eq)),
    ?_, ?_, ?_, ?_, renameBags e _ _ (gadgetBags E b), fun X => ?_⟩
  · intro z hz
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
    have side : q.1.1 = true ∧ q.2.1 = false := by
      rcases (gadgetMem E).mp hq with ⟨o,rfl⟩ | ⟨f,rfl|rfl⟩ <;> exact ⟨rfl,rfl⟩
    simp [Equiv.prodCongr_apply, left, side.1, side.2]
  · simp [Rail, Base]
  · simpa [Rename] using gadgetCard E (fun z hz => ne_of_lt (ord z hz))
  · intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (renameDegree e (Gadget E) x).trans_le (gadgetDegree E D deg x)
  · exact (renameCount e (Gadget E) (Port E) X).trans (gadgetCount E X)

end PEqualNP.Outside.L_lib_2743_aux

open PEqualNP.Outside.L_lib_2743_aux in
theorem PEqualNP.Outside.L_lib_2743 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let degree := fun {v : Nat} (E : Finset (Fin v × Fin v)) (i : Fin v) =>
    (E.filter (fun z => z.1 = i ∨ z.2 = i)).card
  let target := fun {n : Nat} (E : Finset (Fin n × Fin n)) (X : Finset (Fin n)) =>
    2 ^ (E.filter (fun z => z.1 ∈ X ∧ z.2 ∈ X)).card
  let count := fun {N n : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin N) (on off : Finset (Fin N)) (X : Finset (Fin n)) =>
    let cover := fun (C : Finset (Fin N)) => ∀ z ∈ G, z.1 ∈ C ∨ z.2 ∈ C
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun C =>
      cover C ∧ (∀ V, cover V → C.sum w ≤ V.sum w) ∧ on ⊆ C ∧ Disjoint C off ∧
      ∀ j, j ∈ X ↔ p j ∈ C)).card
  let bags := fun {v : Nat} (edges : Finset (Fin v × Fin v)) (size : Nat) =>
    ∃ (t : Nat) (par : Fin t → Fin t) (B : Fin t → Finset (Fin v)),
      0 < t ∧ (∀ i, (i.val = 0 ∧ par i = i) ∨ par i < i) ∧ (∀ i, (B i).card ≤ size) ∧
      (∀ x, ∃ h, x ∈ B h ∧ ∀ i, x ∈ B i → h ≤ i ∧ (i ≠ h → x ∈ B (par i))) ∧
      ∀ z ∈ edges, ∃ i, z.1 ∈ B i ∧ z.2 ∈ B i
  ∀ (n D M : Nat) (E : Finset (Fin n × Fin n)), 2 ≤ M →
    (∀ z ∈ E, z.1 < z.2) → (∀ i, degree E i ≤ D) →
    ∀ s : Nat,
      (bags E s →
        ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (p : Fin n → Fin N)
            (left : Finset (Fin N)), Function.Injective p ∧
          (∀ z ∈ G, z.1 ∈ left ∧ z.2 ∉ left) ∧
          N = 2*(n+E.card) ∧ G.card = n+3*E.card ∧
          (∀ i, degree G i ≤ max 3 (D+1)) ∧ bags G (max 4 (2*s)) ∧
          ∀ X, count G (fun _ => 1) p ∅ ∅ X = target E X) ∧
      (∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin N) (on off : Finset (Fin N)), Function.Injective p →
      (∀ X, count G w p on off X % M = target E X % M) →
        bags G s → bags E ((4*D^2+D+1)*s)) := by
  dsimp only
  intro n D M E hM ord deg s
  constructor
  · intro hb
    exact forwardFin E D s ord deg hb
  · intro N G w p on off inj repr hb
    exact pullbackBags E D M s hM ord deg G w p on off inj repr hb
