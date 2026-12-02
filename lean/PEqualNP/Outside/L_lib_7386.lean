import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

namespace PEqualNP.Outside.L_lib_7386

private def sameOrbit {k : ℕ} (c d : Fin k → Fin 3) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ t, c t = σ (d t)

private def colorOrbits (k : ℕ) : Setoid (Fin k → Fin 3) where
  r := sameOrbit
  iseqv := {
    refl := fun c => ⟨Equiv.refl _, fun _ => rfl⟩
    symm := by
      rintro c d ⟨σ, h⟩
      exact ⟨σ.symm, fun t => by rw [h t, σ.symm_apply_apply]⟩
    trans := by
      rintro c d e ⟨σ, h⟩ ⟨τ, h'⟩
      exact ⟨τ.trans σ, fun t => by rw [h t, h' t]; rfl⟩ }

private def orbitOf {k : ℕ} : (Fin k → Fin 3) → Quotient (colorOrbits k) :=
  Quotient.mk _

private lemma orbit_eq {k : ℕ} {c d : Fin k → Fin 3} :
    orbitOf c = orbitOf d ↔ sameOrbit c d :=
  ⟨Quotient.exact (s := colorOrbits k), Quotient.sound (s := colorOrbits k)⟩

private lemma frame {k : ℕ} (c₀ c : Fin k → Fin 3) :
    (∃ cR : Fin 3 → Fin 3,
      (∀ x y : Fin 3, x ≠ y → cR x ≠ cR y) ∧
      (∀ (t : Fin k) (x : Fin 3), x ≠ c₀ t → c t ≠ cR x)) ↔ sameOrbit c c₀ := by
  classical
  constructor
  · rintro ⟨cR, hproper, hcut⟩
    have hi : Function.Injective cR := fun x y h => by
      by_contra hn
      exact hproper x y hn h
    have hs : Function.Surjective cR := Finite.surjective_of_injective hi
    refine ⟨Equiv.ofBijective cR ⟨hi, hs⟩, fun t => ?_⟩
    obtain ⟨x, hx⟩ := hs (c t)
    have he : x = c₀ t := by
      by_contra hn
      exact hcut t x hn hx.symm
    change c t = cR (c₀ t)
    simpa only [he] using hx.symm
  · rintro ⟨σ, h⟩
    refine ⟨σ, fun x y hn => fun he => hn (σ.injective he), fun t x hn => ?_⟩
    rw [h t]
    exact fun he => hn (σ.injective he).symm

private def boundary {k n : ℕ} (adj : Fin n → Fin n → Prop) (b : Fin k → Fin n)
    (c : Fin k → Fin 3) : Prop :=
  ∃ col : Fin n → Fin 3, (∀ u v, adj u v → col u ≠ col v) ∧ ∀ t, col (b t) = c t

private lemma frame_boundary {k n : ℕ} (adj : Fin n → Fin n → Prop)
    (b : Fin k → Fin n) (c₀ : Fin k → Fin 3) :
    (∃ (cL : Fin n → Fin 3) (cR : Fin 3 → Fin 3),
      (∀ u v, adj u v → cL u ≠ cL v) ∧
      (∀ x y, x ≠ y → cR x ≠ cR y) ∧
      (∀ t x, x ≠ c₀ t → cL (b t) ≠ cR x)) ↔ boundary adj b c₀ := by
  constructor
  · rintro ⟨cL, cR, hL, hR, hcut⟩
    obtain ⟨σ, hσ⟩ := (frame c₀ (fun t => cL (b t))).mp ⟨cR, hR, hcut⟩
    refine ⟨fun u => σ.symm (cL u), ?_, ?_⟩
    · exact fun u v huv he => hL u v huv (σ.symm.injective he)
    · intro t
      change σ.symm (cL (b t)) = c₀ t
      have ht : cL (b t) = σ (c₀ t) := hσ t
      rw [ht, σ.symm_apply_apply]
  · rintro ⟨cL, hL, hb⟩
    exact ⟨cL, id, hL, fun _ _ h => h, fun t x h => by
      change cL (b t) ≠ x
      rw [hb t]
      exact Ne.symm h⟩

private noncomputable def allOrbits (k : ℕ) : Finset (Quotient (colorOrbits k)) := by
  classical
  exact Finset.univ.image orbitOf

private lemma allOrbits_mem {k : ℕ} (q : Quotient (colorOrbits k)) :
    q ∈ allOrbits k := by
  classical
  unfold allOrbits
  exact Finset.mem_image.mpr ⟨q.out, Finset.mem_univ _, Quotient.out_eq q⟩

private noncomputable def normalized {n : ℕ} (q : Quotient (colorOrbits (n + 1))) :
    Fin (n + 1) → Fin 3 := fun t => Equiv.swap (q.out 0) 0 (q.out t)

private lemma normalized_zero {n : ℕ} (q : Quotient (colorOrbits (n + 1))) :
    normalized q 0 = 0 :=
  Equiv.swap_apply_left _ _

private lemma normalized_class {n : ℕ} (q : Quotient (colorOrbits (n + 1))) :
    orbitOf (normalized q) = q :=
  (orbit_eq.mpr ⟨Equiv.swap (q.out 0) 0, fun _ => rfl⟩).trans (Quotient.out_eq q)

private def flipColor : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma flipColor_fixed (x : Fin 3) : flipColor x = x ↔ x = 0 := by
  fin_cases x <;> decide

private lemma eq_of_heads_tails {n : ℕ} {f g : Fin (n + 1) → Fin 3}
    (h₀ : f 0 = g 0) (hs : ∀ i : Fin n, f i.succ = g i.succ) : f = g :=
  funext (Fin.cases h₀ hs)

private lemma orbit_bound (n : ℕ) : 2 * (allOrbits (n + 1)).card ≤ 3 ^ n + 1 := by
  classical
  let zeroClass := orbitOf (fun _ : Fin (n + 1) => (0 : Fin 3))
  let tail (q : Quotient (colorOrbits (n + 1))) (i : Fin n) := normalized q i.succ
  let flipped (q : Quotient (colorOrbits (n + 1))) (i : Fin n) := flipColor (tail q i)
  have tail_injective : Function.Injective tail := by
    intro q r h
    have he : normalized q = normalized r := eq_of_heads_tails
      ((normalized_zero q).trans (normalized_zero r).symm) (fun i => congrFun h i)
    rw [← normalized_class q, ← normalized_class r, he]
  have flipped_injective : Function.Injective flipped := by
    intro q r h
    exact tail_injective (funext fun i => flipColor.injective (congrFun h i))
  let A := (allOrbits (n + 1)).image tail
  let B := ((allOrbits (n + 1)).erase zeroClass).image flipped
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hx
    obtain ⟨r, hr, hrx⟩ := Finset.mem_image.mp hy
    have he : normalized q = fun t => flipColor (normalized r t) := by
      apply eq_of_heads_tails
      · rw [normalized_zero q, normalized_zero r]
        exact ((flipColor_fixed 0).mpr rfl).symm
      · exact fun i => congrFun (hq.trans hrx.symm) i
    have horb : sameOrbit (normalized q) (normalized r) := ⟨flipColor, congrFun he⟩
    have hqr : q = r := by
      rw [← normalized_class q, ← normalized_class r]
      exact orbit_eq.mpr horb
    subst q
    have hz : normalized r = fun _ => 0 := by
      funext t
      exact (flipColor_fixed _).mp (congrFun he t).symm
    have hrz : r = zeroClass := (normalized_class r).symm.trans (congrArg orbitOf hz)
    exact (Finset.mem_erase.mp hr).1 hrz
  have h := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd] at h
  change ((allOrbits (n + 1)).image tail).card +
    (((allOrbits (n + 1)).erase zeroClass).image flipped).card ≤
    Fintype.card (Fin n → Fin 3) at h
  rw [Finset.card_image_of_injective _ tail_injective,
    Finset.card_image_of_injective _ flipped_injective,
    Finset.card_erase_of_mem (allOrbits_mem zeroClass)] at h
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  omega

private lemma representative_bound {k : ℕ} (T : Finset (Fin k → Fin 3))
    (hT : ∀ c₁ ∈ T, ∀ c₂ ∈ T, sameOrbit c₁ c₂ → c₁ = c₂) :
    T.card ≤ (allOrbits k).card := by
  classical
  exact Finset.card_le_card_of_injOn orbitOf (fun c _ => allOrbits_mem (orbitOf c))
    (fun c hc d hd he => hT c hc d hd (orbit_eq.mp he))

private lemma family_bound {k : ℕ} (F : Finset (Finset (Fin k → Fin 3)))
    (hF : ∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3),
      c ∈ S → (fun t => σ (c t)) ∈ S) :
    F.card ≤ 2 ^ (allOrbits k).card := by
  classical
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun S => S.image orbitOf)
  · intro S _
    exact Finset.mem_powerset.mpr (fun q _ => allOrbits_mem q)
  · intro S hS U hU he
    have included (X Y : Finset (Fin k → Fin 3)) (hY : Y ∈ F)
        (hXY : X.image orbitOf = Y.image orbitOf) : X ⊆ Y := by
      intro c hc
      have hcY : orbitOf c ∈ Y.image orbitOf := by
        rw [← hXY]
        exact Finset.mem_image_of_mem _ hc
      obtain ⟨d, hd, hdc⟩ := Finset.mem_image.mp hcY
      obtain ⟨σ, hσ⟩ := orbit_eq.mp hdc.symm
      have hcd : c = fun t => σ (d t) := funext hσ
      rw [hcd]
      exact hF Y hY σ d hd
    exact Finset.Subset.antisymm (included S U hU he) (included U S hS he.symm)

end PEqualNP.Outside.L_lib_7386


theorem PEqualNP.Outside.L_lib_7386 : ∀ (k : ℕ),
  let glue3Col : ∀ (n : ℕ), (Fin n → Fin n → Prop) → (Fin k → Fin n) →
      ∀ (m : ℕ), (Fin m → Fin m → Prop) → (Fin k → Fin m → Prop) → Prop :=
    fun n adjL b m adjR cut =>
      ∃ (cL : Fin n → Fin 3) (cR : Fin m → Fin 3),
        (∀ u v : Fin n, adjL u v → cL u ≠ cL v) ∧
        (∀ x y : Fin m, adjR x y → cR x ≠ cR y) ∧
        (∀ (t : Fin k) (x : Fin m), cut t x → cL (b t) ≠ cR x)
  (∀ (c₀ c : Fin k → Fin 3),
    (∃ cR : Fin 3 → Fin 3,
      (∀ x y : Fin 3, x ≠ y → cR x ≠ cR y) ∧
      (∀ (t : Fin k) (x : Fin 3), x ≠ c₀ t → c t ≠ cR x)) ↔
    (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c t = σ (c₀ t))) ∧
  (∀ (n₁ n₂ : ℕ) (adj₁ : Fin n₁ → Fin n₁ → Prop) (adj₂ : Fin n₂ → Fin n₂ → Prop)
      (b₁ : Fin k → Fin n₁) (b₂ : Fin k → Fin n₂),
    let P₁ : (Fin k → Fin 3) → Prop := fun c =>
      ∃ col : Fin n₁ → Fin 3, (∀ u v : Fin n₁, adj₁ u v → col u ≠ col v) ∧ (∀ t : Fin k, col (b₁ t) = c t)
    let P₂ : (Fin k → Fin 3) → Prop := fun c =>
      ∃ col : Fin n₂ → Fin 3, (∀ u v : Fin n₂, adj₂ u v → col u ≠ col v) ∧ (∀ t : Fin k, col (b₂ t) = c t)
    (¬ ∀ c : Fin k → Fin 3, P₁ c ↔ P₂ c) →
    ∃ (adjR : Fin 3 → Fin 3 → Prop) (cut : Fin k → Fin 3 → Prop),
      (∀ x y : Fin 3, adjR x y → adjR y x) ∧
      (∀ x : Fin 3, ¬ adjR x x) ∧
      ¬ (glue3Col n₁ adj₁ b₁ 3 adjR cut ↔ glue3Col n₂ adj₂ b₂ 3 adjR cut)) ∧
  (Fintype.card (Fin k → Fin 3) = 3 ^ k) ∧
  (∀ S : Finset (Fin k → Fin 3), Finset.card S ≤ 3 ^ k) ∧
  (1 ≤ k →
    (∀ T : Finset (Fin k → Fin 3),
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, (∃ σ : Equiv.Perm (Fin 3), ∀ t : Fin k, c₁ t = σ (c₂ t)) → c₁ = c₂) →
      2 * Finset.card T ≤ 3 ^ (k - 1) + 1) ∧
    (∀ F : Finset (Finset (Fin k → Fin 3)),
      (∀ S ∈ F, ∀ (σ : Equiv.Perm (Fin 3)) (c : Fin k → Fin 3), c ∈ S → (fun t => σ (c t)) ∈ S) →
      Finset.card F ≤ 2 ^ ((3 ^ (k - 1) + 1) / 2))) := by
  classical
  intro k
  dsimp only
  refine ⟨PEqualNP.Outside.L_lib_7386.frame, ?_, ?_, ?_, ?_⟩
  · intro n₁ n₂ adj₁ adj₂ b₁ b₂ h
    rw [not_forall] at h
    obtain ⟨c₀, hc₀⟩ := h
    refine ⟨Ne, fun t x => x ≠ c₀ t, fun _ _ hxy => hxy.symm,
      fun _ hxx => hxx rfl, ?_⟩
    exact fun he => hc₀ ((PEqualNP.Outside.L_lib_7386.frame_boundary adj₁ b₁ c₀).symm.trans
      (he.trans (PEqualNP.Outside.L_lib_7386.frame_boundary adj₂ b₂ c₀)))
  · simp
  · intro S
    simpa using Finset.card_le_univ S
  · intro hk
    cases k with
    | zero => omega
    | succ n =>
      have h := PEqualNP.Outside.L_lib_7386.orbit_bound n
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      constructor
      · intro T hT
        have ht := PEqualNP.Outside.L_lib_7386.representative_bound T hT
        omega
      · intro F hF
        apply (PEqualNP.Outside.L_lib_7386.family_bound F hF).trans
        apply Nat.pow_le_pow_right (by decide)
        omega
