import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3253

open Finset

variable {d h : ℕ}

noncomputable def ind (P : Prop) : ZMod 2 :=
  letI := Classical.propDecidable P
  if P then 1 else 0

lemma ind_pos {P : Prop} (p : P) : ind P = 1 := by unfold ind; rw [if_pos p]
lemma ind_neg {P : Prop} (p : ¬ P) : ind P = 0 := by unfold ind; rw [if_neg p]

lemma ind_iff (P Q : Prop) : ind P = ind Q ↔ (P ↔ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [ind_pos, ind_neg, p, q]

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [ind_pos, ind_neg, p, q]

lemma z2 (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma ind_one (x : ZMod 2) : ind (x = 1) = x := by
  rcases z2 x with r | r
  · rw [ind_neg (by rw [r]; decide), r]
  · rw [ind_pos r, r]

noncomputable def a (S X : Finset (Fin d)) : ZMod 2 := ind (S ⊆ X)

lemma pow_two_cast (n : ℕ) : ((2^n : ℕ) : ZMod 2) = ind (n = 0) := by
  cases n with
  | zero => rw [ind_pos rfl]; simp
  | succ n =>
    rw [ind_neg (Nat.succ_ne_zero n), Nat.cast_pow, pow_succ]
    have : ((2:ℕ) : ZMod 2) = 0 := by decide
    rw [this, mul_zero]

lemma mob (S T : Finset (Fin d)) : ∑ X ∈ S.powerset, a T X = ind (T = S) := by
  by_cases hTS : T ⊆ S
  · have h1 : ∑ X ∈ S.powerset, a T X = ((S.powerset.filter (fun X => T ⊆ X)).card : ZMod 2) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl (fun X _ => ?_)
      unfold a
      by_cases c : T ⊆ X
      · rw [ind_pos c, if_pos c, Nat.cast_one]
      · rw [ind_neg c, if_neg c, Nat.cast_zero]
    have h2 : S.powerset.filter (fun X => T ⊆ X) = Icc T S := by
      ext X
      rw [mem_filter, mem_powerset, mem_Icc]
      exact and_comm
    have h3 : (Icc T S).card = 2^(S \ T).card := by
      rw [card_Icc_finset hTS, card_sdiff_of_subset hTS]
    rw [h1, h2, h3, pow_two_cast, ind_iff, card_eq_zero, sdiff_eq_empty_iff_subset]
    exact ⟨fun e => Subset.antisymm hTS e, fun e => e ▸ Subset.refl _⟩
  · rw [ind_neg (fun e => hTS (le_of_eq e))]
    refine sum_eq_zero (fun X hX => ?_)
    exact ind_neg (fun c => hTS (c.trans (mem_powerset.1 hX)))

variable (F : Finset (Finset (Fin d)))

lemma indep (α : F → ZMod 2) (hα : ∀ X, ∑ S : F, α S * a S.1 X = 0) : ∀ S, α S = 0 := by
  intro T
  have : ∑ S : F, α S * (∑ X ∈ T.1.powerset, a S.1 X) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_eq_zero (fun X _ => hα X)
  simp_rw [mob] at this
  rw [sum_eq_single T] at this
  · rwa [ind_pos rfl, mul_one] at this
  · intro S _ hS
    rw [ind_neg (fun e => hS (Subtype.ext e)), mul_zero]
  · intro c; exact absurd (mem_univ _) c

variable (masks : Fin h → Finset (Fin d)) (kept : Finset (Fin h))

noncomputable def c (S : Finset (Fin d)) (j : Fin h) : ZMod 2 := ind (S ⊆ masks j)

noncomputable def Dec {ι : Type} [Fintype ι] (l r : ι → Finset (Fin d) → ZMod 2)
    (w : ι → Fin h → ZMod 2) : Prop :=
  ∀ X Y, ∀ j ∈ kept, ∑ i, l i X * r i Y * w i j = ∑ S : F, c masks S.1 j * a S.1 X * a S.1 Y

lemma dec_comm {ι : Type} [Fintype ι] (l r : ι → Finset (Fin d) → ZMod 2)
    (w : ι → Fin h → ZMod 2) (hd : Dec F masks kept l r w) : Dec F masks kept r l w := by
  intro X Y j hj
  have := hd Y X j hj
  calc ∑ i, r i X * l i Y * w i j = ∑ i, l i Y * r i X * w i j :=
        sum_congr rfl (fun i _ => by ring)
    _ = _ := this
    _ = _ := sum_congr rfl (fun i _ => by ring)

lemma proj (hF : ∀ S, S ∈ F ↔ S.Nonempty) {ι : Type} [Fintype ι]
    (l r : ι → Finset (Fin d) → ZMod 2) (w : ι → Fin h → ZMod 2)
    (hd : Dec F masks kept l r w) (S : F) (Y : Finset (Fin d)) (j : Fin h) (hj : j ∈ kept) :
    ∑ i, (∑ X ∈ S.1.powerset, l i X) * (r i Y * w i j) = c masks S.1 j * a S.1 Y := by
  have e1 : ∑ i, (∑ X ∈ S.1.powerset, l i X) * (r i Y * w i j)
      = ∑ X ∈ S.1.powerset, ∑ i, l i X * r i Y * w i j := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_mul]
    exact sum_congr rfl (fun X _ => by ring)
  rw [e1, sum_congr rfl (fun X _ => hd X Y j hj), sum_comm]
  rw [sum_eq_single S]
  · rw [← sum_mul, ← mul_sum, mob, ind_pos rfl, mul_one]
  · intro T _ hT
    rw [← sum_mul, ← mul_sum, mob, ind_neg (fun e => hT (Subtype.ext e)), mul_zero, zero_mul]
  · intro q; exact absurd (mem_univ _) q

def Nz : Prop := ∀ S ∈ F, ∃ j ∈ kept, S ⊆ masks j

def Ds : Prop := ∀ S ∈ F, ∀ T ∈ F, (∀ j ∈ kept, (S ⊆ masks j ↔ T ⊆ masks j)) → S = T

noncomputable def u (S : F) : Finset (Fin d) × kept → ZMod 2 :=
  fun p => c masks S.1 p.2.1 * a S.1 p.1

lemma u_zero (hz : Nz F masks kept) (α : F → ZMod 2) (hα : ∑ S, α S • u F masks kept S = 0) :
    ∀ S, α S = 0 := by
  intro S
  obtain ⟨j, hj, hs⟩ := hz S.1 S.2
  have := indep F (fun T => α T * c masks T.1 j) (fun Y => by
    have := congrFun hα (Y, ⟨j, hj⟩)
    simpa [u, Finset.sum_apply, mul_assoc] using this) S
  simpa [c, ind_pos hs] using this

lemma u_li (hz : Nz F masks kept) : LinearIndependent (ZMod 2) (u F masks kept) :=
  Fintype.linearIndependent_iff.2 (u_zero F masks kept hz)

lemma u_comb (hF : ∀ S, S ∈ F ↔ S.Nonempty) {ι : Type} [Fintype ι]
    (l r : ι → Finset (Fin d) → ZMod 2) (w : ι → Fin h → ZMod 2)
    (hd : Dec F masks kept l r w) (S : F) :
    u F masks kept S = ∑ i, (∑ X ∈ S.1.powerset, l i X) •
      (fun p : Finset (Fin d) × kept => r i p.1 * w i p.2.1) := by
  funext p
  rw [Finset.sum_apply]
  exact (proj F masks kept hF l r w hd S p.1 p.2.1 p.2.2).symm

lemma lower (hF : ∀ S, S ∈ F ↔ S.Nonempty) (hz : Nz F masks kept) (m : ℕ)
    (l r : Fin m → Finset (Fin d) → ZMod 2) (w : Fin m → Fin h → ZMod 2)
    (hd : Dec F masks kept l r w) : F.card ≤ m := by
  let g : Fin m → (Finset (Fin d) × kept → ZMod 2) := fun i p => r i p.1 * w i p.2.1
  have hsub : Submodule.span (ZMod 2) (Set.range (u F masks kept))
      ≤ Submodule.span (ZMod 2) (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨S, rfl⟩
    rw [u_comb F masks kept hF l r w hd S]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩))
  have h1 := finrank_span_eq_card (u_li F masks kept hz)
  have h2 := Submodule.finrank_mono hsub
  have h3 := finrank_range_le_card (R := ZMod 2) g
  rw [Fintype.card_coe] at h1
  rw [Fintype.card_fin] at h3
  unfold Set.finrank at h3
  omega

lemma uniq (hF : ∀ S, S ∈ F ↔ S.Nonempty) (hz : Nz F masks kept) (hs : Ds F masks kept)
    (l r : Fin F.card → Finset (Fin d) → ZMod 2) (w : Fin F.card → Fin h → ZMod 2)
    (hd : Dec F masks kept l r w) :
    ∃ σ : Fin F.card → F, Function.Injective σ ∧ ∀ i, (∀ Y, r i Y = a (σ i).1 Y) ∧
      (∀ j ∈ kept, w i j = c masks (σ i).1 j) := by
  let g : Fin F.card → (Finset (Fin d) × kept → ZMod 2) := fun i p => r i p.1 * w i p.2.1
  let P : F → Fin F.card → ZMod 2 := fun S i => ∑ X ∈ S.1.powerset, l i X
  have hu : ∀ S, u F masks kept S = ∑ i, P S i • g i := u_comb F masks kept hF l r w hd
  have comb : ∀ β : F → ZMod 2, ∑ S, β S • u F masks kept S
      = ∑ i, (∑ S, β S * P S i) • g i := by
    intro β
    simp_rw [hu, smul_sum, smul_smul]
    rw [sum_comm]
    simp_rw [sum_smul]
  let M : (F → ZMod 2) → (Fin F.card → ZMod 2) := fun β i => ∑ S, β S * P S i
  have Minj : Function.Injective M := by
    intro β γ e
    have : ∀ S, (β - γ) S = 0 := by
      refine u_zero F masks kept hz _ ?_
      simp only [Pi.sub_apply, sub_smul, sum_sub_distrib]
      rw [comb β, comb γ, sub_eq_zero]
      exact sum_congr rfl (fun i _ => by rw [show (∑ S, β S * P S i) = ∑ S, γ S * P S i from congrFun e i])
    funext S
    exact sub_eq_zero.1 (this S)
  have Msur : Function.Surjective M :=
    ((Fintype.bijective_iff_injective_and_card M).2 ⟨Minj, by simp⟩).2
  choose β hβ using fun i : Fin F.card => Msur (Pi.single i 1)
  have hg : ∀ i, ∑ S, β i S • u F masks kept S = g i := by
    intro i
    rw [comb]
    have : ∀ k, (∑ S, β i S * P S k) = (Pi.single i 1 : Fin F.card → ZMod 2) k :=
      fun k => congrFun (hβ i) k
    simp_rw [this]
    rw [sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro q; exact absurd (mem_univ _) q
  have one : ∀ i, ∃ S : F, β i = Pi.single S 1 := by
    intro i
    have ne : ∃ S, β i S ≠ 0 := by
      by_contra q
      have q' : β i = 0 := by
        funext S
        by_contra z
        exact q ⟨S, z⟩
      have := congrFun (hβ i) i
      rw [q', Pi.single_eq_same] at this
      simp [M] at this
    have key : ∀ S, β i S ≠ 0 → ∀ j ∈ kept, c masks S.1 j = w i j := by
      intro S hS
      have hS1 : β i S = 1 := (z2 _).resolve_left hS
      have row : ∀ j ∈ kept, ∀ Y, ∑ T : F, (β i T * c masks T.1 j) * a T.1 Y = r i Y * w i j := by
        intro j hj Y
        have := congrFun (hg i) (Y, ⟨j, hj⟩)
        simpa [u, g, Finset.sum_apply, mul_assoc] using this
      have cw : ∀ j ∈ kept, c masks S.1 j = 1 → w i j = 1 := by
        intro j hj hc
        refine (z2 _).resolve_left (fun hw => ?_)
        have := indep F (fun T => β i T * c masks T.1 j) (fun Y => by
          rw [row j hj Y, hw, mul_zero]) S
        rw [hS1, hc] at this
        simp at this
      obtain ⟨j0, hj0, hs0⟩ := hz S.1 S.2
      have c0 : c masks S.1 j0 = 1 := ind_pos hs0
      have w0 := cw j0 hj0 c0
      intro j hj
      rcases z2 (w i j) with hw | hw
      · rcases z2 (c masks S.1 j) with hc | hc
        · rw [hw, hc]
        · rw [cw j hj hc] at hw
          exact absurd hw (by decide)
      · have := indep F (fun T => β i T * c masks T.1 j - β i T * c masks T.1 j0) (fun Y => by
          simp only [sub_mul, sum_sub_distrib]
          rw [row j hj Y, row j0 hj0 Y, hw, w0, sub_self]) S
        rw [hS1, one_mul, one_mul, sub_eq_zero] at this
        rw [this, c0, hw]
    obtain ⟨S, hS⟩ := ne
    refine ⟨S, funext (fun T => ?_)⟩
    by_cases hT : T = S
    · rw [hT, Pi.single_eq_same]
      exact (z2 _).resolve_left hS
    · rw [Pi.single_eq_of_ne hT]
      by_contra hT0
      apply hT
      apply Subtype.ext
      refine hs T.1 T.2 S.1 S.2 (fun j hj => ?_)
      have := (key T hT0 j hj).trans (key S hS j hj).symm
      exact (ind_iff _ _).1 this
  choose σ hσ using one
  have gu : ∀ i, g i = u F masks kept (σ i) := by
    intro i
    rw [← hg i, hσ i, sum_eq_single (σ i)]
    · rw [Pi.single_eq_same, one_smul]
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, zero_smul]
    · intro q; exact absurd (mem_univ _) q
  refine ⟨σ, ?_, fun i => ?_⟩
  · intro i k e
    have : β i = β k := by rw [hσ i, hσ k, e]
    have q : (Pi.single i 1 : Fin F.card → ZMod 2) = Pi.single k 1 := by
      rw [← hβ i, ← hβ k, this]
    by_contra ne
    have := congrFun q i
    rw [Pi.single_eq_same, Pi.single_eq_of_ne ne] at this
    exact absurd this (by decide)
  · obtain ⟨j0, hj0, hs0⟩ := hz (σ i).1 (σ i).2
    have c0 : c masks (σ i).1 j0 = 1 := ind_pos hs0
    have e : ∀ j ∈ kept, ∀ Y, r i Y * w i j = c masks (σ i).1 j * a (σ i).1 Y :=
      fun j hj Y => congrFun (gu i) (Y, ⟨j, hj⟩)
    have w0 : w i j0 = 1 := by
      refine (z2 _).resolve_left (fun hw => ?_)
      have := e j0 hj0 (σ i).1
      rw [hw, c0, mul_zero, one_mul] at this
      unfold a at this
      rw [ind_pos (Subset.refl _)] at this
      exact absurd this (by decide)
    have rr : ∀ Y, r i Y = a (σ i).1 Y := by
      intro Y
      have := e j0 hj0 Y
      rwa [w0, c0, mul_one, one_mul] at this
    refine ⟨rr, fun j hj => ?_⟩
    have := e j hj (σ i).1
    rw [rr] at this
    unfold a at this
    rwa [ind_pos (Subset.refl _), one_mul, mul_one] at this

lemma canon {ι : Type} [Fintype ι] (e : ι ≃ F) :
    Dec F masks kept (fun i X => a (e i).1 X) (fun i Y => a (e i).1 Y)
      (fun i j => c masks (e i).1 j) := by
  intro X Y j _
  rw [← Equiv.sum_comp e (fun S : F => c masks S.1 j * a S.1 X * a S.1 Y)]
  exact sum_congr rfl (fun i _ => by ring)

lemma core (hF : ∀ S, S ∈ F ↔ S.Nonempty)
    (fits : (m : ℕ) → (Fin m → Finset (Fin d) → Prop) → (Fin m → Finset (Fin d) → Prop) →
      (Fin m → Finset (Fin h)) → Prop)
    (hfits : ∀ m L R w, fits m L R w ↔ Dec F masks kept (fun i X => ind (L i X))
      (fun i Y => ind (R i Y)) (fun i j => ind (j ∈ w i))) :
    ((∃ L R w, fits F.card L R w) ∧
    (∀ m L R w, fits m L R w → F.card ≤ m) ∧
    (∀ L R w, fits F.card L R w →
      ∃ label : Fin F.card ≃ {S : Finset (Fin d) // S ∈ F},
        ∀ i, (∀ X : Finset (Fin d), L i X ↔ (label i).val ⊆ X) ∧
             (∀ Y : Finset (Fin d), R i Y ↔ (label i).val ⊆ Y)))
    ↔ (Nz F masks kept ∧ Ds F masks kept) := by
  classical
  have build : ∀ (m : ℕ) (l r : Fin m → Finset (Fin d) → ZMod 2) (w : Fin m → Fin h → ZMod 2),
      Dec F masks kept l r w → fits m (fun i X => l i X = 1) (fun i Y => r i Y = 1)
        (fun i => univ.filter (fun j => w i j = 1)) := by
    intro m l r w hd
    rw [hfits]
    intro X Y j hj
    simp only [mem_filter, mem_univ, true_and, ind_one]
    exact hd X Y j hj
  let e : Fin F.card ≃ F := F.equivFin.symm
  constructor
  · rintro ⟨-, hlow, huni⟩
    have hz : Nz F masks kept := by
      intro S0 hS0
      by_contra q
      let G := (univ : Finset F).erase ⟨S0, hS0⟩
      let e' : Fin G.card ≃ G := G.equivFin.symm
      have dd : Dec F masks kept (fun i X => a (e' i).1.1 X) (fun i Y => a (e' i).1.1 Y)
          (fun i j => c masks (e' i).1.1 j) := by
        intro X Y j hj
        have z : c masks S0 j = 0 := ind_neg (fun s => q ⟨j, hj, s⟩)
        have s1 : ∑ i, a (e' i).1.1 X * a (e' i).1.1 Y * c masks (e' i).1.1 j
            = ∑ S ∈ G, a S.1 X * a S.1 Y * c masks S.1 j := by
          rw [← sum_coe_sort G]
          exact Equiv.sum_comp e' (fun S : G => a S.1.1 X * a S.1.1 Y * c masks S.1.1 j)
        rw [s1, sum_erase _ (by rw [z, mul_zero])]
        exact sum_congr rfl (fun i _ => by ring)
      have le := hlow _ _ _ _ (build _ _ _ _ dd)
      have : G.card = F.card - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe]
      have pos : 0 < F.card := card_pos.2 ⟨S0, hS0⟩
      omega
    refine ⟨hz, fun S1 h1 S2 h2 same => ?_⟩
    by_contra ne
    let s1 : F := ⟨S1, h1⟩
    let s2 : F := ⟨S2, h2⟩
    have ne' : s1 ≠ s2 := fun q => ne (congrArg Subtype.val q)
    let l : F → Finset (Fin d) → ZMod 2 := fun S X => a S.1 X + (if S = s1 then a S2 X else 0)
    let r : F → Finset (Fin d) → ZMod 2 := fun S Y => a S.1 Y + (if S = s2 then a S1 Y else 0)
    have dd : Dec F masks kept (fun i X => l (e i) X) (fun i Y => r (e i) Y)
        (fun i j => c masks (e i).1 j) := by
      intro X Y j hj
      have cc : c masks S1 j = c masks S2 j := (ind_iff _ _).2 (same j hj)
      rw [Equiv.sum_comp e (fun S : F => l S X * r S Y * c masks S.1 j)]
      have split : ∀ S : F, l S X * r S Y * c masks S.1 j
          = c masks S.1 j * a S.1 X * a S.1 Y
            + (if S = s1 then a S2 X * a S1 Y * c masks S1 j else 0)
            + (if S = s2 then a S2 X * a S1 Y * c masks S2 j else 0) := by
        intro S
        by_cases q1 : S = s1
        · have q2 : S ≠ s2 := q1 ▸ ne'
          simp only [l, r, if_pos q1, if_neg q2]
          subst q1
          simp only [s1]
          ring
        · by_cases q2 : S = s2
          · simp only [l, r, if_neg q1, if_pos q2]
            subst q2
            simp only [s2]
            ring
          · simp only [l, r, if_neg q1, if_neg q2]
            ring
      simp_rw [split]
      rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ s1, sum_ite_eq' univ s2,
        if_pos (mem_univ _), if_pos (mem_univ _), cc, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    obtain ⟨label, hl⟩ := huni _ _ _ (build _ _ _ _ dd)
    have q := (hl (e.symm s1)).1
    have eq : ∀ X, a (label (e.symm s1)).1 X = a S1 X + a S2 X := by
      intro X
      have := q X
      simp only [Equiv.apply_symm_apply, l, if_true] at this
      unfold a at this ⊢
      rw [← ind_one (ind (S1 ⊆ X) + ind (S2 ⊆ X)), ind_iff]
      exact this.symm
    set T := (label (e.symm s1)).1 with hT
    have m : ∀ Z : Finset (Fin d), ind (T = Z) = ind (S1 = Z) + ind (S2 = Z) := by
      intro Z
      rw [← mob, ← mob, ← mob, ← sum_add_distrib]
      exact sum_congr rfl (fun X _ => eq X)
    have m1 := m S1
    have m2 := m S2
    rw [ind_pos rfl, ind_neg (Ne.symm ne), add_zero] at m1
    rw [ind_neg ne, ind_pos rfl, zero_add] at m2
    have t1 : T = S1 := by
      by_contra z; rw [ind_neg z] at m1; exact absurd m1 (by decide)
    have t2 : T = S2 := by
      by_contra z; rw [ind_neg z] at m2; exact absurd m2 (by decide)
    exact ne (t1.symm.trans t2)
  · rintro ⟨hz, hs⟩
    refine ⟨⟨_, _, _, build _ _ _ _ (canon F masks kept e)⟩, ?_, ?_⟩
    · intro m L R w hf
      exact lower F masks kept hF hz m _ _ _ ((hfits _ _ _ _).1 hf)
    · intro L R w hf
      have dd := (hfits _ _ _ _).1 hf
      obtain ⟨σ, σi, hσ⟩ := uniq F masks kept hF hz hs _ _ _ dd
      obtain ⟨τ, _, hτ⟩ := uniq F masks kept hF hz hs _ _ _ (dec_comm F masks kept _ _ _ dd)
      have same : ∀ i, τ i = σ i := by
        intro i
        apply Subtype.ext
        refine hs _ (τ i).2 _ (σ i).2 (fun j hj => ?_)
        exact (ind_iff _ _).1 (((hτ i).2 j hj).symm.trans ((hσ i).2 j hj))
      have bij : Function.Bijective σ :=
        (Fintype.bijective_iff_injective_and_card σ).2 ⟨σi, by simp⟩
      refine ⟨Equiv.ofBijective σ bij, fun i => ⟨fun X => ?_, fun Y => ?_⟩⟩
      · have := (hτ i).1 X
        rw [same] at this
        exact (ind_iff _ _).1 this
      · exact (ind_iff _ _).1 ((hσ i).1 Y)

lemma fits_point (hF : ∀ S, S ∈ F ↔ S.Nonempty) (m : ℕ) (L R : Fin m → Finset (Fin d) → Prop)
    (w : Fin m → Finset (Fin h)) (X Y Z : Finset (Fin d)) (j : Fin h)
    (hZ : ∀ x, x ∈ Z ↔ x ∈ X ∧ x ∈ Y ∧ x ∈ masks j)
    [DecidablePred (fun i => L i X ∧ R i Y ∧ j ∈ w i)] :
    (Z.Nonempty ↔ (univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card % 2 = 1) ↔
      ∑ i, ind (L i X) * ind (R i Y) * ind (j ∈ w i)
        = ∑ S : F, c masks S.1 j * a S.1 X * a S.1 Y := by
  classical
  have cast : ∀ {β : Type} (s : Finset β) (p : β → Prop) [DecidablePred p],
      ((s.filter p).card : ZMod 2) = ∑ i ∈ s, ind (p i) := by
    intro β s p _
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl (fun i _ => ?_)
    by_cases q : p i
    · rw [ind_pos q, if_pos q, Nat.cast_one]
    · rw [ind_neg q, if_neg q, Nat.cast_zero]
  have l : ∑ i, ind (L i X) * ind (R i Y) * ind (j ∈ w i)
      = ((univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card : ZMod 2) := by
    rw [cast]
    exact sum_congr rfl (fun i _ => by rw [ind_and, ind_and, mul_assoc])
  have rhs : ∑ S : F, c masks S.1 j * a S.1 X * a S.1 Y = ind Z.Nonempty := by
    have t : ∀ S : Finset (Fin d), c masks S j * a S X * a S Y = ind (S ⊆ Z) := by
      intro S
      unfold c a
      rw [← ind_and, ← ind_and, ind_iff]
      constructor
      · rintro ⟨⟨q1, q2⟩, q3⟩ x hx
        exact (hZ x).2 ⟨q2 hx, q3 hx, q1 hx⟩
      · intro q
        exact ⟨⟨fun x hx => ((hZ x).1 (q hx)).2.2, fun x hx => ((hZ x).1 (q hx)).1⟩,
          fun x hx => ((hZ x).1 (q hx)).2.1⟩
    simp_rw [t]
    rw [sum_coe_sort F (fun S => ind (S ⊆ Z)), ← cast]
    have : F.filter (fun S => S ⊆ Z) = Z.powerset.erase ∅ := by
      ext S
      rw [mem_filter, mem_erase, mem_powerset, hF, nonempty_iff_ne_empty]
    rw [this, card_erase_of_mem (empty_mem_powerset _), card_powerset,
      Nat.cast_sub Nat.one_le_two_pow, pow_two_cast, card_eq_zero]
    by_cases q : Z = ∅
    · rw [ind_pos q, ind_neg (by rw [q]; exact not_nonempty_empty)]
      simp
    · rw [ind_neg q, ind_pos (nonempty_iff_ne_empty.2 q)]
      decide
  rw [l, rhs]
  generalize (univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card = n
  rw [← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with q | q
  · rw [q, Nat.cast_zero]
    by_cases z : Z.Nonempty
    · rw [ind_pos z]
      exact iff_of_false (fun t => absurd (t.1 z) (by decide)) (by decide)
    · rw [ind_neg z]
      exact iff_of_true (iff_of_false z (by decide)) rfl
  · rw [q, Nat.cast_one]
    by_cases z : Z.Nonempty
    · rw [ind_pos z]
      exact iff_of_true (iff_of_true z rfl) rfl
    · rw [ind_neg z]
      exact iff_of_false (fun t => z (t.2 rfl)) (by decide)

lemma rigid_iff (hF : ∀ S, S ∈ F ↔ S.Nonempty) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    let fits := fun (m : Nat) (L R : Fin m → Finset (Fin d) → Prop)
        (w : Fin m → Finset (Fin h)) =>
      ∀ (X Y : Finset (Fin d)) (j : Fin h), j ∈ kept →
        (((X ∩ Y) ∩ masks j).Nonempty ↔
          (Finset.univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card % 2 = 1)
    (∃ L R w, fits F.card L R w) ∧
    (∀ m L R w, fits m L R w → F.card ≤ m) ∧
    (∀ L R w, fits F.card L R w →
      ∃ label : Fin F.card ≃ {S : Finset (Fin d) // S ∈ F},
        ∀ i, (∀ X : Finset (Fin d), L i X ↔ (label i).val ⊆ X) ∧
             (∀ Y : Finset (Fin d), R i Y ↔ (label i).val ⊆ Y)))
    ↔ (Nz F masks kept ∧ Ds F masks kept) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  refine core F masks kept hF (fun (m : Nat) (L R : Fin m → Finset (Fin d) → Prop)
      (w : Fin m → Finset (Fin h)) =>
      ∀ (X Y : Finset (Fin d)) (j : Fin h), j ∈ kept →
        (((X ∩ Y) ∩ masks j).Nonempty ↔
          (Finset.univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card % 2 = 1))
    (fun m L R w => ?_)
  refine forall_congr' (fun X => forall_congr' (fun Y => forall_congr' (fun j =>
    imp_congr_right (fun _ => ?_))))
  exact fits_point F masks hF m L R w X Y _ j (fun x => by simp [and_assoc])

end PEqualNP.Outside.L_lib_3253

open PEqualNP.Outside.L_lib_3253 Finset in
theorem PEqualNP.Outside.L_lib_3253 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d h e : Nat, 2 ≤ d →
  let U := Finset (Fin d)
  let allCells : U := Finset.univ
  let faces := (allCells.powerset).filter (fun S => S.Nonempty)
  ∀ masks : Fin h → U,
  let rigid := fun (kept : Finset (Fin h)) =>
    let fits := fun (m : Nat) (L R : Fin m → U → Prop)
        (w : Fin m → Finset (Fin h)) =>
      ∀ (X Y : U) (j : Fin h), j ∈ kept →
        (((X ∩ Y) ∩ masks j).Nonempty ↔
          (Finset.univ.filter (fun i => L i X ∧ R i Y ∧ j ∈ w i)).card % 2 = 1)
    (∃ L R w, fits faces.card L R w) ∧
    (∀ m L R w, fits m L R w → faces.card ≤ m) ∧
    (∀ L R w, fits faces.card L R w →
      ∃ label : Fin faces.card ≃ {S : U // S ∈ faces},
        ∀ i, (∀ X : U, L i X ↔ (label i).val ⊆ X) ∧
             (∀ Y : U, R i Y ↔ (label i).val ⊆ Y))
  (∀ lost : Finset (Fin h), lost.card ≤ e → rigid (Finset.univ \ lost)) ↔
    (e < (Finset.univ.filter (fun j => masks j = allCells)).card ∧
     ∀ x : Fin d, e < (Finset.univ.filter (fun j => masks j = allCells.erase x)).card)) := by
  intro d h e hd U allCells faces masks rigid
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hF : ∀ S : Finset (Fin d), S ∈ faces ↔ S.Nonempty := by
    intro S
    simp [faces, allCells]
  have key : ∀ kept, rigid kept ↔ (Nz faces masks kept ∧ Ds faces masks kept) :=
    fun kept => rigid_iff faces masks kept hF
  have x0 : ∃ x : Fin d, True := ⟨⟨0, Nat.lt_of_lt_of_le Nat.two_pos hd⟩, trivial⟩
  have allne : allCells.Nonempty := by
    obtain ⟨x, -⟩ := x0
    exact ⟨x, by simp [allCells]⟩
  have allsub : ∀ S : Finset (Fin d), allCells ⊆ S → S = allCells :=
    fun S q => Subset.antisymm (fun x _ => by simp [allCells]) q
  have survive : ∀ (G lost : Finset (Fin h)), lost.card < G.card →
      ∃ j ∈ univ \ lost, j ∈ G := by
    intro G lost lt
    obtain ⟨j, hj, hn⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨j, mem_sdiff.2 ⟨mem_univ _, hn⟩, hj⟩
  constructor
  · intro H
    constructor
    · by_contra q
      have := ((key _).1 (H _ (Nat.le_of_not_lt q))).1 allCells ((hF _).2 allne)
      obtain ⟨j, hj, s⟩ := this
      rw [mem_sdiff] at hj
      exact hj.2 (mem_filter.2 ⟨mem_univ _, allsub _ s⟩)
    · intro x
      by_contra q
      have ds := ((key _).1 (H _ (Nat.le_of_not_lt q))).2
      have ne : (allCells.erase x).Nonempty := by
        have : 0 < (allCells.erase x).card := by
          rw [card_erase_of_mem (by simp [allCells])]
          have : allCells.card = d := by
            show (univ : Finset (Fin d)).card = d
            rw [card_univ, Fintype.card_fin]
          rw [this]
          exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hd)
        exact card_pos.1 this
      have := ds allCells ((hF _).2 allne) (allCells.erase x) ((hF _).2 ne) (by
        intro j hj
        rw [mem_sdiff] at hj
        constructor
        · intro s
          exact (erase_subset _ _).trans s
        · intro s
          by_cases hx : x ∈ masks j
          · intro y _
            by_cases hy : y = x
            · rw [hy]; exact hx
            · exact s (mem_erase.2 ⟨hy, by simp [allCells]⟩)
          · exfalso
            apply hj.2
            refine mem_filter.2 ⟨mem_univ _, Subset.antisymm (fun y hy => ?_) s⟩
            exact mem_erase.2 ⟨fun z => hx (z ▸ hy), by simp [allCells]⟩)
      have xm : x ∈ allCells := mem_univ x
      rw [this] at xm
      exact notMem_erase _ _ xm
  · rintro ⟨hfull, hco⟩ lost hl
    rw [key]
    obtain ⟨j0, hj0, g0⟩ := survive _ lost (Nat.lt_of_le_of_lt hl hfull)
    rw [mem_filter] at g0
    refine ⟨fun S _ => ⟨j0, hj0, ?_⟩, fun S _ T _ same => ?_⟩
    · rw [g0.2]
      intro y _
      simp [allCells]
    · have half : ∀ A B : Finset (Fin d),
          (∀ j ∈ univ \ lost, (A ⊆ masks j ↔ B ⊆ masks j)) → A ⊆ B := by
        intro A B s x hx
        by_contra hxB
        obtain ⟨j, hj, g⟩ := survive _ lost (Nat.lt_of_le_of_lt hl (hco x))
        rw [mem_filter] at g
        have bs : B ⊆ masks j := by
          rw [g.2]
          intro y hy
          exact mem_erase.2 ⟨fun z => hxB (z ▸ hy), by simp [allCells]⟩
        have := (s j hj).2 bs hx
        rw [g.2] at this
        exact notMem_erase _ _ this
      exact Subset.antisymm (half S T same) (half T S (fun j hj => (same j hj).symm))
