import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_3128_aux

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    s(a, b).map f = s(f a, f b) := rfl

private lemma sym2_mk_isDiag {α : Type*} (u v : α) :
    s(u, v).IsDiag ↔ u = v := Sym2.mk_isDiag_iff

private def rel {α : Type*} (E : Finset (Sym2 α)) (u v : α) : Prop :=
  Relation.ReflTransGen (fun a b => s(a, b) ∈ E) u v

private lemma rel_refl {α : Type*} (E : Finset (Sym2 α)) (u : α) : rel E u u :=
  Relation.ReflTransGen.refl

private lemma rel_trans {α : Type*} {E : Finset (Sym2 α)} {u v w : α}
    (h1 : rel E u v) (h2 : rel E v w) : rel E u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma rel_symm {α : Type*} {E : Finset (Sym2 α)} {u v : α}
    (h : rel E u v) : rel E v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    have hcb : s(c, b) ∈ E := by rwa [Sym2.eq_swap]
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single hcb) ih

private lemma rel_mono {α : Type*} {E1 E2 : Finset (Sym2 α)} (hsub : E1 ⊆ E2)
    {u v : α} (h : rel E1 u v) : rel E2 u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.tail ih (hsub hbc)

private lemma rel_empty {α : Type*} {u v : α} (h : rel (∅ : Finset (Sym2 α)) u v) : u = v := by
  induction h with
  | refl => rfl
  | tail _ hbc _ => exact False.elim (Finset.notMem_empty _ hbc)

open Classical in
private lemma rel_insert_iff {α : Type*} (E : Finset (Sym2 α)) (u v a b : α) :
    rel (insert s(u, v) E) a b ↔
      rel E a b ∨ (rel E a u ∧ rel E v b) ∨ (rel E a v ∧ rel E u b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl .refl
    | @tail c d _ hcd ih =>
      rcases Finset.mem_insert.mp hcd with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inr (Or.inl ⟨h1, .refl⟩)
          · exact Or.inl h1
        · rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, .refl⟩)
      · have hstep : rel E c d := Relation.ReflTransGen.single hmem
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (rel_trans h1 hstep)
        · exact Or.inr (Or.inl ⟨h1, rel_trans h2 hstep⟩)
        · exact Or.inr (Or.inr ⟨h1, rel_trans h2 hstep⟩)
  · intro h
    have hsub : E ⊆ insert s(u, v) E := Finset.subset_insert _ _
    have huv : rel (insert s(u, v) E) u v :=
      Relation.ReflTransGen.single (Finset.mem_insert_self _ _)
    have hvu : rel (insert s(u, v) E) v u := rel_symm huv
    rcases h with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact rel_mono hsub h1
    · exact rel_trans (rel_mono hsub h1) (rel_trans huv (rel_mono hsub h2))
    · exact rel_trans (rel_mono hsub h1) (rel_trans hvu (rel_mono hsub h2))

open Classical in
private noncomputable def comp {α : Type*} [Fintype α] (E : Finset (Sym2 α)) (u : α) : Finset α :=
  Finset.univ.filter (fun v => rel E u v)

open Classical in
private noncomputable def comps {α : Type*} [Fintype α] (E : Finset (Sym2 α)) : Finset (Finset α) :=
  Finset.univ.image (comp E)

open Classical in
private lemma mem_comp_iff {α : Type*} [Fintype α] {E : Finset (Sym2 α)} {u v : α} :
    v ∈ comp E u ↔ rel E u v := by
  simp [comp]

open Classical in
private lemma comp_eq_of_rel {α : Type*} [Fintype α] {E : Finset (Sym2 α)} {u v : α}
    (h : rel E u v) : comp E u = comp E v := by
  ext w; simp only [mem_comp_iff]
  exact ⟨fun huw => rel_trans (rel_symm h) huw, fun hvw => rel_trans h hvw⟩

open Classical in
private lemma card_le_comps_add_card {α : Type*} [Fintype α] (E : Finset (Sym2 α)) :
    Fintype.card α ≤ (comps E).card + E.card := by
  induction E using Finset.induction_on with
  | empty =>
    have hinj : Function.Injective (comp (∅ : Finset (Sym2 α))) := by
      intro u v huv
      have hu : u ∈ comp (∅ : Finset (Sym2 α)) v := by
        rw [← huv, mem_comp_iff]; exact .refl
      rw [mem_comp_iff] at hu
      exact (rel_empty hu).symm
    have hcard : (comps (∅ : Finset (Sym2 α))).card = Fintype.card α := by
      dsimp only [comps]
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    omega
  | @insert e E he ih =>
    induction e using Sym2.ind with
    | _ u v =>
      let E' := insert s(u, v) E
      have hcomp_in : ∀ w, w ∈ comp E u ∪ comp E v → comp E' w = comp E u ∪ comp E v := by
        intro w hw
        ext z
        simp only [mem_comp_iff, Finset.mem_union, E', rel_insert_iff]
        simp only [Finset.mem_union, mem_comp_iff] at hw
        constructor
        · intro hz
          rcases hz with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · rcases hw with hwu | hwv
            · exact Or.inl (rel_trans hwu h1)
            · exact Or.inr (rel_trans hwv h1)
          · exact Or.inr h2
          · exact Or.inl h2
        · intro hz
          rcases hw with hwu | hwv <;> rcases hz with hzu | hzv
          · exact Or.inl (rel_trans (rel_symm hwu) hzu)
          · exact Or.inr (Or.inl ⟨rel_symm hwu, hzv⟩)
          · exact Or.inr (Or.inr ⟨rel_symm hwv, hzu⟩)
          · exact Or.inl (rel_trans (rel_symm hwv) hzv)
      have hcomp_out : ∀ w, w ∉ comp E u ∪ comp E v → comp E' w = comp E w := by
        intro w hw
        simp only [Finset.mem_union, mem_comp_iff, not_or] at hw
        ext z
        simp only [mem_comp_iff, E', rel_insert_iff]
        constructor
        · intro hz
          rcases hz with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · exact False.elim (hw.1 (rel_symm h1))
          · exact False.elim (hw.2 (rel_symm h1))
        · exact Or.inl
      let ψ : Finset α → Finset α := fun C =>
        if C = comp E u ∨ C = comp E v then comp E u ∪ comp E v else C
      have hsub : ((comps E).erase (comp E v)).image ψ ⊆ comps E' := by
        intro X hX
        rcases Finset.mem_image.mp hX with ⟨C, hC, rfl⟩
        have hCmem : C ∈ comps E := Finset.mem_of_mem_erase hC
        rcases Finset.mem_image.mp hCmem with ⟨w, _, rfl⟩
        dsimp [ψ]
        by_cases hw : w ∈ comp E u ∪ comp E v
        · have hcase : comp E w = comp E u ∨ comp E w = comp E v := by
            rcases Finset.mem_union.mp hw with h1 | h1
            · rw [mem_comp_iff] at h1; exact Or.inl (comp_eq_of_rel (rel_symm h1))
            · rw [mem_comp_iff] at h1; exact Or.inr (comp_eq_of_rel (rel_symm h1))
          rw [if_pos hcase]
          rw [← hcomp_in u (Finset.mem_union_left _ (mem_comp_iff.mpr .refl))]
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
        · have hncase : ¬ (comp E w = comp E u ∨ comp E w = comp E v) := by
            rintro (h1 | h1)
            · apply hw; apply Finset.mem_union_left
              rw [← h1, mem_comp_iff]; exact .refl
            · apply hw; apply Finset.mem_union_right
              rw [← h1, mem_comp_iff]; exact .refl
          rw [if_neg hncase]
          rw [← hcomp_out w hw]
          exact Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩
      have hinj : Set.InjOn ψ ↑((comps E).erase (comp E v)) := by
        intro C1 hC1 C2 hC2 heq
        simp only [Finset.mem_coe, Finset.mem_erase] at hC1 hC2
        have h1ne : C1 ≠ comp E v := hC1.1
        have h2ne : C2 ≠ comp E v := hC2.1
        rcases Finset.mem_image.mp hC1.2 with ⟨w1, _, rfl⟩
        rcases Finset.mem_image.mp hC2.2 with ⟨w2, _, rfl⟩
        dsimp [ψ] at heq
        by_cases h1 : comp E w1 = comp E u
        · by_cases h2 : comp E w2 = comp E u
          · rw [h1, h2]
          · rw [if_pos (Or.inl h1), if_neg (by tauto)] at heq
            have hu : u ∈ comp E w2 := by
              rw [← heq]; exact Finset.mem_union_left _ (mem_comp_iff.mpr .refl)
            rw [mem_comp_iff] at hu
            exact False.elim (h2 (comp_eq_of_rel hu))
        · by_cases h2 : comp E w2 = comp E u
          · rw [if_neg (by tauto), if_pos (Or.inl h2)] at heq
            have hu : u ∈ comp E w1 := by
              rw [heq]; exact Finset.mem_union_left _ (mem_comp_iff.mpr .refl)
            rw [mem_comp_iff] at hu
            exact False.elim (h1 (comp_eq_of_rel hu))
          · rw [if_neg (by tauto), if_neg (by tauto)] at heq
            exact heq
      have hcard_le : ((comps E).erase (comp E v)).card ≤ (comps E').card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card hsub
      have hmemv : comp E v ∈ comps E := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
      have herase : ((comps E).erase (comp E v)).card + 1 = (comps E).card :=
        Finset.card_erase_add_one hmemv
      have hins_card : (insert s(u, v) E).card = E.card + 1 := Finset.card_insert_of_notMem he
      dsimp [E'] at hcard_le
      omega

open Classical in
private lemma comp_card_le_edges_add_one {α : Type*} [Fintype α]
    (E : Finset (Sym2 α)) (s0 : α) :
    (comp E s0).card ≤ E.card + 1 := by
  let C := comp E s0
  let β := {w : α // w ∈ C}
  let E_C : Finset (Sym2 β) := Finset.univ.filter (fun e => e.map Subtype.val ∈ E)
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : β → α)) :=
    Sym2.map.injective Subtype.val_injective
  have hE_le : E_C.card ≤ E.card := by
    have hsub : E_C.image (Sym2.map Subtype.val) ⊆ E := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact (Finset.mem_filter.mp he').2
    rw [← Finset.card_image_of_injective _ hmap_inj]
    exact Finset.card_le_card hsub
  have hrel_lift : ∀ (x y : β), rel E x.1 y.1 → rel E_C x y := by
    have hgen : ∀ (a b : α), rel E a b → ∀ (ha : a ∈ C) (hb : b ∈ C), rel E_C ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro ha hb; exact .refl
      | @tail c d hac hcd ih =>
        intro ha hd
        have hc : c ∈ C := by
          rw [mem_comp_iff] at ha ⊢
          exact rel_trans ha hac
        have hstep : s((⟨c, hc⟩ : β), (⟨d, hd⟩ : β)) ∈ E_C := by
          simp only [E_C, Finset.mem_filter, Finset.mem_univ, true_and, sym2_map_mk]
          exact hcd
        exact rel_trans (ih ha hc) (Relation.ReflTransGen.single hstep)
    intro x y hxy
    exact hgen x.1 y.1 hxy x.2 y.2
  have hs0_mem : s0 ∈ C := mem_comp_iff.mpr .refl
  have hcomps_eq : comps E_C = {Finset.univ} := by
    ext X
    simp only [comps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl⟩
      ext y
      simp only [mem_comp_iff, Finset.mem_univ, iff_true]
      apply hrel_lift
      have hx : rel E s0 x.1 := mem_comp_iff.mp x.2
      have hy : rel E s0 y.1 := mem_comp_iff.mp y.2
      exact rel_trans (rel_symm hx) hy
    · intro hX
      refine ⟨⟨s0, hs0_mem⟩, ?_⟩
      rw [hX]
      ext y
      simp only [mem_comp_iff, Finset.mem_univ, iff_true]
      exact hrel_lift ⟨s0, hs0_mem⟩ y (mem_comp_iff.mp y.2)
  have hmain := card_le_comps_add_card E_C
  rw [hcomps_eq, Finset.card_singleton, Fintype.card_coe] at hmain
  dsimp only [C] at hmain
  omega

open Classical in
private lemma card_clique_edges {α : Type*} [Fintype α] (K : Finset α) :
    (Finset.univ.filter (fun e : Sym2 α => ¬ e.IsDiag ∧ ∀ w ∈ e, w ∈ K)).card =
      Nat.choose K.card 2 := by
  let S := Finset.univ.filter (fun e : Sym2 α => ¬ e.IsDiag ∧ ∀ w ∈ e, w ∈ K)
  have h2 : 2 * S.card = K.card * (K.card - 1) := by
    have hfib : (K.offDiag).card = ∑ e ∈ S, (K.offDiag.filter (fun p => s(p.1, p.2) = e)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨u, v⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag, S, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hu, hv, hne⟩
          refine ⟨s(u, v), ⟨?_, ?_⟩, ⟨hu, hv, hne⟩, rfl⟩
          · simp [sym2_mk_isDiag, hne]
          · intro w hw; rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
        · rintro ⟨e, _, hmem, _⟩; exact hmem
      · intro e1 _ e2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    have heach : ∀ e ∈ S, (K.offDiag.filter (fun p => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨_, hnd, hK⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := by simpa [sym2_mk_isDiag] using hnd
        have hu : u ∈ K := hK u (Sym2.mem_mk_left u v)
        have hv : v ∈ K := hK v (Sym2.mem_mk_right u v)
        have hset : K.offDiag.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, h⟩; exact h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨hu, hv, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hv, hu, hne.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair]
        intro hpair
        exact hne (congrArg Prod.fst hpair)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
    rw [← hfib, Finset.offDiag_card]
    rcases Nat.eq_zero_or_pos K.card with h0 | hpos
    · simp [h0]
    · have : K.card * K.card - K.card = K.card * (K.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      exact this
  have hdiv : 2 * (K.card * (K.card - 1) / 2) = K.card * (K.card - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self K.card).two_dvd
  rw [Nat.choose_two_right]
  dsimp only [S] at h2
  omega

open Classical in
private lemma sum_ordered_pairs_const (q : Nat) :
    ((Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)).card =
      Nat.choose q 2 := by
  let P := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)
  let Q := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.2 < p.1)
  have hQcard : Q.card = P.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
  have hunion : P ∪ Q = (Finset.univ : Finset (Fin q)).offDiag := by
    ext ⟨a, b⟩
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have h2 : 2 * P.card = q * (q - 1) := by
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, hQcard, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hcard
    have : q * q - q = q * (q - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  have hdiv : 2 * (q * (q - 1) / 2) = q * (q - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
  rw [Nat.choose_two_right]
  dsimp only [P] at h2
  omega

open Classical in
private lemma sum_ordered_pairs_add (q : Nat) (g : Fin q → Nat) :
    (∑ p ∈ (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2), (g p.1 + g p.2)) =
      (q - 1) * ∑ c : Fin q, g c := by
  let P := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)
  have h1 : (∑ p ∈ P, g p.1) + (∑ p ∈ P, g p.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin q)).offDiag, g p.1 := by
    let Q := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.2 < p.1)
    have hswap : (∑ p ∈ P, g p.2) = ∑ p ∈ Q, g p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
      · intro _ _; rfl
    have hunion : P ∪ Q = (Finset.univ : Finset (Fin q)).offDiag := by
      ext ⟨a, b⟩
      simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_offDiag]
      exact ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
    have hdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    rw [hswap, ← Finset.sum_union hdisj, hunion]
  rw [Finset.sum_add_distrib, h1]
  have hoff : (Finset.univ : Finset (Fin q)).offDiag =
      Finset.univ.biUnion (fun a : Fin q => ((Finset.univ : Finset (Fin q)).erase a).image (fun b => (a, b))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · intro hne; exact ⟨a, b, ⟨hne.symm, trivial⟩, rfl, rfl⟩
    · rintro ⟨a', b', ⟨hne, _⟩, rfl, rfl⟩; exact hne.symm
  rw [hoff, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_image]
    · simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro b1 _ b2 _ h; exact congrArg Prod.snd h
  · intro a1 _ a2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

open Classical in
set_option maxHeartbeats 800000 in
private lemma main_thm (n q : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) :
    let r := (Finset.univ.image x).card
    let fresh := if r = n then 0 else q - r
    let cost := if r = n then Nat.choose r 2 else Nat.choose q 2 + (q - 1) * (n - r)
    ∀ s b : Nat,
      (∃ (t : Nat) (G : SimpleGraph (Fin n ⊕ Fin t)), t ≤ s ∧ G.edgeFinset.card ≤ b ∧
        ∀ y : Fin n → Fin q,
          (∃ f : (Fin n ⊕ Fin t) → Fin q,
            (∀ u v, G.Adj u v → f u ≠ f v) ∧ ∀ i, f (Sum.inl i) = y i) ↔
          (∀ i j, y i = y j ↔ x i = x j)) ↔
      fresh ≤ s ∧ cost ≤ b := by
  intro r fresh cost s b
  have hr_le_n : r ≤ n := by
    dsimp [r]
    calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hr_le_q : r ≤ q := by
    dsimp [r]
    calc (Finset.univ.image x).card ≤ (Finset.univ : Finset (Fin q)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = q := by simp
  constructor
  · rintro ⟨t, G, hts, hGb, hprop⟩
    have hx_valid : ∀ i j, x i = x j ↔ x i = x j := fun _ _ => Iff.rfl
    obtain ⟨f0, hf0_prop, hf0_ext⟩ := (hprop x).mpr hx_valid
    let pairEdges : Fin q → Fin q → Finset (Sym2 (Fin n ⊕ Fin t)) := fun a b =>
      G.edgeFinset.filter (fun e => e.map f0 = s(a, b))
    have hkempe : ∀ (a b : Fin q), a ≠ b → ∀ (s0 : Fin n ⊕ Fin t),
        f0 s0 = a ∨ f0 s0 = b →
        let C := comp (pairEdges a b) s0
        let f' : Fin n ⊕ Fin t → Fin q := fun u =>
          if u ∈ C then (if f0 u = a then b else a) else f0 u
        (∀ u v, G.Adj u v → f' u ≠ f' v) := by
      intro a b hab s0 hs0 C f' u v huv
      have hC_col : ∀ w ∈ C, f0 w = a ∨ f0 w = b := by
        intro w hw
        have hrel : rel (pairEdges a b) s0 w := mem_comp_iff.mp hw
        induction hrel with
        | refl => exact hs0
        | @tail c d _ hcd _ =>
          have hmap := (Finset.mem_filter.mp hcd).2
          simp only [sym2_map_mk, Sym2.eq_iff] at hmap
          rcases hmap with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr h2
          · exact Or.inl h2
      have hne0 : f0 u ≠ f0 v := hf0_prop u v huv
      have hedge : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
      by_cases hu : u ∈ C
      · by_cases hv : v ∈ C
        · dsimp [f']; rw [if_pos hu, if_pos hv]
          rcases hC_col u hu with hua | hub <;> rcases hC_col v hv with hva | hvb
          · exact False.elim (hne0 (hua.trans hva.symm))
          · simp [hua, hvb, hab.symm]
          · simp [hub, hva, hab, hab.symm]
          · exact False.elim (hne0 (hub.trans hvb.symm))
        · dsimp [f']; rw [if_pos hu, if_neg hv]
          have hv_not : f0 v ≠ a ∧ f0 v ≠ b := by
            constructor <;> intro hfv
            · rcases hC_col u hu with hua | hub
              · exact hne0 (hua.trans hfv.symm)
              · have hmem : s(u, v) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨hedge, by rw [hub, hfv, Sym2.eq_swap]⟩
                exact hv (mem_comp_iff.mpr (rel_trans (mem_comp_iff.mp hu) (Relation.ReflTransGen.single hmem)))
            · rcases hC_col u hu with hua | hub
              · have hmem : s(u, v) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨hedge, by rw [hua, hfv]⟩
                exact hv (mem_comp_iff.mpr (rel_trans (mem_comp_iff.mp hu) (Relation.ReflTransGen.single hmem)))
              · exact hne0 (hub.trans hfv.symm)
          split_ifs
          · exact hv_not.2.symm
          · exact hv_not.1.symm
      · by_cases hv : v ∈ C
        · dsimp [f']; rw [if_neg hu, if_pos hv]
          have hu_not : f0 u ≠ a ∧ f0 u ≠ b := by
            constructor <;> intro hfu
            · rcases hC_col v hv with hva | hvb
              · exact hne0 (hfu.trans hva.symm)
              · have hmem : s(v, u) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨SimpleGraph.mem_edgeFinset.mpr huv.symm, by rw [hvb, hfu, Sym2.eq_swap]⟩
                exact hu (mem_comp_iff.mpr (rel_trans (mem_comp_iff.mp hv) (Relation.ReflTransGen.single hmem)))
            · rcases hC_col v hv with hva | hvb
              · have hmem : s(v, u) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨SimpleGraph.mem_edgeFinset.mpr huv.symm, by rw [hva, hfu]⟩
                exact hu (mem_comp_iff.mpr (rel_trans (mem_comp_iff.mp hv) (Relation.ReflTransGen.single hmem)))
              · exact hne0 (hfu.trans hvb.symm)
          split_ifs
          · exact hu_not.2
          · exact hu_not.1
        · dsimp [f']; rw [if_neg hu, if_neg hv]; exact hne0
    let P := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.1 < p.2)
    have hdisj_pairs : ∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 →
        Disjoint (pairEdges p1.1 p1.2) (pairEdges p2.1 p2.2) := by
      intro p1 hp1 p2 hp2 hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      have heq : s(p1.1, p1.2) = s(p2.1, p2.2) := h1.symm.trans h2
      rw [Sym2.eq_iff] at heq
      have hlt1 : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
      have hlt2 : p2.1 < p2.2 := (Finset.mem_filter.mp hp2).2
      rcases heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · exact hne (Prod.ext h11 h22)
      · rw [h12, h21] at hlt1; exact lt_asymm hlt1 hlt2
    by_cases hrn : r = n
    · dsimp [fresh, cost]
      rw [if_pos hrn, if_pos hrn]
      refine ⟨Nat.zero_le s, ?_⟩
      let Im := Finset.univ.image x
      let PIm := P.filter (fun p => p.1 ∈ Im ∧ p.2 ∈ Im)
      have hsub : PIm.biUnion (fun p => pairEdges p.1 p.2) ⊆ G.edgeFinset := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨p, _, hep⟩
        exact (Finset.mem_filter.mp hep).1
      have hge1 : ∀ p ∈ PIm, 1 ≤ (pairEdges p.1 p.2).card := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, haIm, hbIm⟩
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hpP).2
        have hab : p.1 ≠ p.2 := ne_of_lt hlt
        rcases Finset.mem_image.mp haIm with ⟨ia, _, hia⟩
        rcases Finset.mem_image.mp hbIm with ⟨ib, _, hib⟩
        let C := comp (pairEdges p.1 p.2) (Sum.inl ia)
        have hC_ib : Sum.inl ib ∈ C := by
          by_contra hnot
          let f' : Fin n ⊕ Fin t → Fin q := fun u =>
            if u ∈ C then (if f0 u = p.1 then p.2 else p.1) else f0 u
          have hf'_prop : ∀ u v, G.Adj u v → f' u ≠ f' v :=
            hkempe p.1 p.2 hab (Sum.inl ia) (Or.inl (by rw [hf0_ext, hia]))
          have hy'_prop := (hprop (fun i => f' (Sum.inl i))).mp ⟨f', hf'_prop, fun _ => rfl⟩
          have hia_in : Sum.inl ia ∈ C := mem_comp_iff.mpr .refl
          have heq_y : f' (Sum.inl ia) = f' (Sum.inl ib) := by
            dsimp [f']
            rw [if_pos hia_in, if_neg hnot, hf0_ext, hf0_ext, hia, hib, if_pos rfl]
          have hxeq : x ia = x ib := (hy'_prop ia ib).mp heq_y
          exact hab (hia.symm.trans (hxeq.trans hib))
        have hne_ab : (Sum.inl ia : Fin n ⊕ Fin t) ≠ Sum.inl ib := by
          intro h; have := Sum.inl.inj h; subst this; exact hab (hia.symm.trans hib)
        have hcard2 : 2 ≤ C.card := by
          have hpair : ({Sum.inl ia, Sum.inl ib} : Finset (Fin n ⊕ Fin t)) ⊆ C := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact mem_comp_iff.mpr .refl
            · exact hC_ib
          calc 2 = ({Sum.inl ia, Sum.inl ib} : Finset (Fin n ⊕ Fin t)).card := (Finset.card_pair hne_ab).symm
            _ ≤ C.card := Finset.card_le_card hpair
        have hcomp := comp_card_le_edges_add_one (pairEdges p.1 p.2) (Sum.inl ia)
        dsimp only [C] at hcard2
        omega
      have hPIm_card : PIm.card = Nat.choose r 2 := by
        let QIm := (Finset.univ : Finset (Fin q × Fin q)).filter (fun p => p.2 < p.1 ∧ p.1 ∈ Im ∧ p.2 ∈ Im)
        have hQcard : QIm.card = PIm.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp
            simp only [PIm, P, QIm, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, hp.2.2, hp.2.1⟩
          · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [PIm, P, QIm, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.1, hp.2.2, hp.2.1⟩
        have hunion : PIm ∪ QIm = Im.offDiag := by
          ext ⟨a, b⟩
          simp only [PIm, P, QIm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_offDiag]
          constructor
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h2, h3, ne_of_lt h1⟩
            · exact ⟨h2, h3, ne_of_gt h1⟩
          · rintro ⟨ha, hb, hne⟩
            rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl ⟨h, ha, hb⟩
            · exact Or.inr ⟨h, ha, hb⟩
        have hdisj : Disjoint PIm QIm := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [PIm, P, QIm, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          exact lt_asymm hp1.1 hp2.1
        have h2 : 2 * PIm.card = r * (r - 1) := by
          have hcard := Finset.card_union_of_disjoint hdisj
          rw [hunion, hQcard, Finset.offDiag_card] at hcard
          have hsub_r : r * r - r = r * (r - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          have hIm_r : Im.card = r := rfl
          rw [hIm_r] at hcard
          omega
        have hdiv : 2 * (r * (r - 1) / 2) = r * (r - 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
        rw [Nat.choose_two_right]; omega
      have hsum_le : PIm.card ≤ G.edgeFinset.card := by
        calc PIm.card = ∑ _p ∈ PIm, 1 := by simp
          _ ≤ ∑ p ∈ PIm, (pairEdges p.1 p.2).card := Finset.sum_le_sum hge1
          _ = (PIm.biUnion (fun p => pairEdges p.1 p.2)).card := by
              symm; apply Finset.card_biUnion
              intro p1 hp1 p2 hp2 hne
              exact hdisj_pairs p1 (Finset.mem_filter.mp hp1).1 p2 (Finset.mem_filter.mp hp2).1 hne
          _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
      omega
    · dsimp [fresh, cost]
      rw [if_neg hrn, if_neg hrn]
      have hnot_inj : ¬ Function.Injective x := by
        intro hinj
        apply hrn
        dsimp [r]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hex_rep : ∃ i0 j0 : Fin n, i0 ≠ j0 ∧ x i0 = x j0 := by
        by_contra hall
        apply hnot_inj
        intro i j hij
        by_contra hne
        exact hall ⟨i, j, hne, hij⟩
      obtain ⟨i0, j0, hne0, hxeq0⟩ := hex_rep
      have hsurj : Function.Surjective f0 := by
        intro c
        by_contra hnot
        let f' : Fin n ⊕ Fin t → Fin q := fun u => if u = Sum.inl i0 then c else f0 u
        have hf'_prop : ∀ u v, G.Adj u v → f' u ≠ f' v := by
          intro u v huv
          dsimp [f']
          by_cases hu : u = Sum.inl i0
          · rw [if_pos hu]
            have hv : v ≠ Sum.inl i0 := by
              intro h; exact G.ne_of_adj huv (hu.trans h.symm)
            rw [if_neg hv]
            intro heq; exact hnot ⟨v, heq.symm⟩
          · rw [if_neg hu]
            by_cases hv : v = Sum.inl i0
            · rw [if_pos hv]; intro heq; exact hnot ⟨u, heq⟩
            · rw [if_neg hv]; exact hf0_prop u v huv
        have hy'_prop := (hprop (fun i => f' (Sum.inl i))).mp ⟨f', hf'_prop, fun _ => rfl⟩
        have heq_y : f' (Sum.inl i0) = f' (Sum.inl j0) := (hy'_prop i0 j0).mpr hxeq0
        dsimp [f'] at heq_y
        have hjne : (Sum.inl j0 : Fin n ⊕ Fin t) ≠ Sum.inl i0 := fun h => hne0 (Sum.inl.inj h).symm
        rw [if_pos rfl, if_neg hjne] at heq_y
        exact hnot ⟨Sum.inl j0, heq_y.symm⟩
      have hfresh_le : q - r ≤ t := by
        let miss := (Finset.univ : Finset (Fin q)) \ (Finset.univ.image x)
        have hmiss_sub : miss ⊆ (Finset.univ : Finset (Fin t)).image (fun k => f0 (Sum.inr k)) := by
          intro c hc
          have hc_not : c ∉ Finset.univ.image x := (Finset.mem_sdiff.mp hc).2
          obtain ⟨u, hu⟩ := hsurj c
          cases u with
          | inl i =>
            rw [hf0_ext] at hu
            exact False.elim (hc_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hu⟩))
          | inr k =>
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hu⟩
        have hmiss_card : miss.card = q - r := by
          dsimp [miss, r]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        calc q - r = miss.card := hmiss_card.symm
          _ ≤ ((Finset.univ : Finset (Fin t)).image (fun k => f0 (Sum.inr k))).card :=
              Finset.card_le_card hmiss_sub
          _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
          _ = t := by simp
      let T : Fin q → Finset (Fin n) := fun c => Finset.univ.filter (fun i => x i = c)
      let d : Fin q → Nat := fun c => (T c).card
      have hpair_ge : ∀ p ∈ P, 1 + (d p.1 - 1) + (d p.2 - 1) ≤ (pairEdges p.1 p.2).card := by
        intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hab : p.1 ≠ p.2 := ne_of_lt hlt
        have hge1_zero : ∀ (a b : Fin q), a ≠ b → d b = 0 → 1 ≤ (pairEdges a b).card := by
          intro a b hab' hdb0
          by_contra hlt1
          have hemp : pairEdges a b = ∅ := Finset.card_eq_zero.mp (by omega)
          let f1 : Fin n ⊕ Fin t → Fin q := fun u => if f0 u = b then a else f0 u
          have hf1_prop : ∀ u v, G.Adj u v → f1 u ≠ f1 v := by
            intro u v huv
            have hne := hf0_prop u v huv
            dsimp [f1]
            by_cases hu : f0 u = b
            · by_cases hv : f0 v = b
              · exact False.elim (hne (hu.trans hv.symm))
              · rw [if_pos hu, if_neg hv]
                intro hfa
                have hmem : s(u, v) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨SimpleGraph.mem_edgeFinset.mpr huv, by rw [hu, ← hfa, Sym2.eq_swap]⟩
                rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
            · by_cases hv : f0 v = b
              · rw [if_neg hu, if_pos hv]
                intro hfa
                have hmem : s(u, v) ∈ pairEdges a b := by
                  simp only [pairEdges, Finset.mem_filter, sym2_map_mk]
                  exact ⟨SimpleGraph.mem_edgeFinset.mpr huv, by rw [hfa, hv]⟩
                rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
              · rw [if_neg hu, if_neg hv]; exact hne
          have hf1_nob : ∀ u, f1 u ≠ b := by
            intro u; dsimp [f1]; split_ifs with h
            · exact hab'
            · exact h
          have hf1_ext : ∀ i, f1 (Sum.inl i) = x i := by
            intro i; dsimp [f1]; rw [hf0_ext]
            have hxb : x i ≠ b := by
              intro h
              have hmem : i ∈ T b := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
              have hpos : 0 < d b := Finset.card_pos.mpr ⟨i, hmem⟩
              omega
            rw [if_neg hxb]
          let f2 : Fin n ⊕ Fin t → Fin q := fun u => if u = Sum.inl i0 then b else f1 u
          have hf2_prop : ∀ u v, G.Adj u v → f2 u ≠ f2 v := by
            intro u v huv
            dsimp [f2]
            by_cases hu : u = Sum.inl i0
            · rw [if_pos hu]
              have hv : v ≠ Sum.inl i0 := fun h => G.ne_of_adj huv (hu.trans h.symm)
              rw [if_neg hv]; exact (hf1_nob v).symm
            · rw [if_neg hu]
              by_cases hv : v = Sum.inl i0
              · rw [if_pos hv]; exact hf1_nob u
              · rw [if_neg hv]; exact hf1_prop u v huv
          have hy2 := (hprop (fun i => f2 (Sum.inl i))).mp ⟨f2, hf2_prop, fun _ => rfl⟩
          have heq := (hy2 i0 j0).mpr hxeq0
          dsimp [f2] at heq
          have hjne : (Sum.inl j0 : Fin n ⊕ Fin t) ≠ Sum.inl i0 := fun h => hne0 (Sum.inl.inj h).symm
          rw [if_pos rfl, if_neg hjne] at heq
          exact hf1_nob (Sum.inl j0) heq.symm
        have hsame_comp : ∀ (a b : Fin q), a ≠ b → ∀ (ia : Fin n), x ia = a →
            ∀ (j : Fin n), (x j = a ∨ x j = b) →
              Sum.inl j ∈ comp (pairEdges a b) (Sum.inl ia) := by
          intro a b hab' ia hia j hj
          by_contra hnot
          let C := comp (pairEdges a b) (Sum.inl ia)
          let f' : Fin n ⊕ Fin t → Fin q := fun u =>
            if u ∈ C then (if f0 u = a then b else a) else f0 u
          have hf'_prop := hkempe a b hab' (Sum.inl ia) (Or.inl (by rw [hf0_ext, hia]))
          have hy' := (hprop (fun i => f' (Sum.inl i))).mp ⟨f', hf'_prop, fun _ => rfl⟩
          have hia_in : Sum.inl ia ∈ C := mem_comp_iff.mpr .refl
          have hf'_ia : f' (Sum.inl ia) = b := by
            dsimp [f']; rw [if_pos hia_in, hf0_ext, hia, if_pos rfl]
          have hf'_j : f' (Sum.inl j) = x j := by
            dsimp [f']; rw [if_neg hnot, hf0_ext]
          rcases hj with hja | hjb
          · have heq := (hy' ia j).mpr (hia.trans hja.symm)
            rw [hf'_ia, hf'_j, hja] at heq; exact hab'.symm heq
          · have hxeq := (hy' ia j).mp (by rw [hf'_ia, hf'_j, hjb])
            exact hab' (hia.symm.trans (hxeq.trans hjb))
        have hge_single : ∀ (a b : Fin q), a ≠ b → 2 ≤ d a → d a ≤ (pairEdges a b).card := by
          intro a b hab' hda2
          have hne_Ta : (T a).Nonempty := Finset.card_pos.mp (by dsimp [d] at hda2; omega)
          obtain ⟨i1, hi1⟩ := hne_Ta
          have hne_er : ((T a).erase i1).Nonempty := by
            apply Finset.card_pos.mp
            rw [Finset.card_erase_of_mem hi1]; dsimp [d] at hda2; omega
          obtain ⟨i2, hi2⟩ := hne_er
          have hi2_ne : i2 ≠ i1 := (Finset.mem_erase.mp hi2).1
          have hi1_x : x i1 = a := (Finset.mem_filter.mp hi1).2
          have hi2_x : x i2 = a := (Finset.mem_filter.mp (Finset.mem_erase.mp hi2).2).2
          let C := comp (pairEdges a b) (Sum.inl i1)
          have hi2_in : Sum.inl i2 ∈ C := hsame_comp a b hab' i1 hi1_x i2 (Or.inl hi2_x)
          have hrel12 : rel (pairEdges a b) (Sum.inl i1) (Sum.inl i2) := mem_comp_iff.mp hi2_in
          have hex_w : ∃ w ∈ C, f0 w = b := by
            cases hrel12 with
            | refl => exact False.elim (hi2_ne rfl)
            | @tail c _ h1c hcd =>
              have hmap := (Finset.mem_filter.mp hcd).2
              simp only [sym2_map_mk, Sym2.eq_iff] at hmap
              have hc_in : c ∈ C := mem_comp_iff.mpr h1c
              rcases hmap with ⟨hca, hdb⟩ | ⟨hcb, _⟩
              · rw [hf0_ext, hi2_x] at hdb; exact False.elim (hab' hdb)
              · exact ⟨c, hc_in, hcb⟩
          obtain ⟨w, hwC, hwb⟩ := hex_w
          let img := (T a).image (Sum.inl : Fin n → Fin n ⊕ Fin t)
          have hsub_C : insert w img ⊆ C := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | huimg
            · exact hwC
            · rcases Finset.mem_image.mp huimg with ⟨j, hj, rfl⟩
              exact hsame_comp a b hab' i1 hi1_x j (Or.inl (Finset.mem_filter.mp hj).2)
          have hw_not : w ∉ img := by
            intro h
            rcases Finset.mem_image.mp h with ⟨j, hj, rfl⟩
            rw [hf0_ext] at hwb
            exact hab' ((Finset.mem_filter.mp hj).2.symm.trans hwb)
          have hcard_le : d a + 1 ≤ C.card := by
            calc d a + 1 = img.card + 1 := by
                  rw [Finset.card_image_of_injective _ Sum.inl_injective]
              _ = (insert w img).card := (Finset.card_insert_of_notMem hw_not).symm
              _ ≤ C.card := Finset.card_le_card hsub_C
          have hcomp := comp_card_le_edges_add_one (pairEdges a b) (Sum.inl i1)
          dsimp only [C] at hcard_le
          omega
        by_cases ha0 : d p.1 = 0
        · by_cases hb0 : d p.2 = 0
          · have h1 := hge1_zero p.1 p.2 hab hb0; omega
          · by_cases hb1 : d p.2 = 1
            · have h1 := hge1_zero p.2 p.1 hab.symm ha0
              have heq : pairEdges p.2 p.1 = pairEdges p.1 p.2 := by
                ext e; simp only [pairEdges, Finset.mem_filter, Sym2.eq_swap]
              rw [heq] at h1; omega
            · have h2 := hge_single p.2 p.1 hab.symm (by omega)
              have heq : pairEdges p.2 p.1 = pairEdges p.1 p.2 := by
                ext e; simp only [pairEdges, Finset.mem_filter, Sym2.eq_swap]
              rw [heq] at h2; omega
        · by_cases hb0 : d p.2 = 0
          · by_cases ha1 : d p.1 = 1
            · have h1 := hge1_zero p.1 p.2 hab hb0; omega
            · have h2 := hge_single p.1 p.2 hab (by omega); omega
          · obtain ⟨ia, hia⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha0)
            have hia_x : x ia = p.1 := (Finset.mem_filter.mp hia).2
            let C := comp (pairEdges p.1 p.2) (Sum.inl ia)
            let U := (T p.1 ∪ T p.2).image (Sum.inl : Fin n → Fin n ⊕ Fin t)
            have hsub_C : U ⊆ C := by
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
              rcases Finset.mem_union.mp hj with h1 | h2
              · exact hsame_comp p.1 p.2 hab ia hia_x j (Or.inl (Finset.mem_filter.mp h1).2)
              · exact hsame_comp p.1 p.2 hab ia hia_x j (Or.inr (Finset.mem_filter.mp h2).2)
            have hdisj_T : Disjoint (T p.1) (T p.2) := by
              rw [Finset.disjoint_left]
              intro j h1 h2
              exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            have hU_card : U.card = d p.1 + d p.2 := by
              rw [Finset.card_image_of_injective _ Sum.inl_injective,
                Finset.card_union_of_disjoint hdisj_T]
            have hcomp := comp_card_le_edges_add_one (pairEdges p.1 p.2) (Sum.inl ia)
            have hle : U.card ≤ C.card := Finset.card_le_card hsub_C
            dsimp only [C] at hle
            omega
      have hsum_d : (∑ c : Fin q, d c) = n := by
        have hpart : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion T := by
          ext i; simp only [Finset.mem_univ, Finset.mem_biUnion, T, Finset.mem_filter, true_and, true_iff]
          exact ⟨x i, rfl⟩
        have hdisj_T : ∀ a ∈ (Finset.univ : Finset (Fin q)), ∀ b ∈ (Finset.univ : Finset (Fin q)),
            a ≠ b → Disjoint (T a) (T b) := by
          intro a _ b _ hne
          rw [Finset.disjoint_left]
          intro i h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hcard := Finset.card_biUnion hdisj_T
        rw [← hpart, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard.symm
      have hsum_dsub : (∑ c : Fin q, (d c - 1)) = n - r := by
        have hadd : (∑ c : Fin q, (d c - 1)) + r = ∑ c : Fin q, d c := by
          have hr_eq : r = ∑ c : Fin q, if 0 < d c then 1 else 0 := by
            rw [← Finset.card_filter]
            dsimp [r]
            congr 1
            ext c
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, d, T,
              Finset.card_pos, Finset.Nonempty]
          rw [hr_eq, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro c _
          by_cases hpos : 0 < d c
          · rw [if_pos hpos]; omega
          · rw [if_neg hpos]; omega
        omega
      have hsub_all : P.biUnion (fun p => pairEdges p.1 p.2) ⊆ G.edgeFinset := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨p, _, hep⟩
        exact (Finset.mem_filter.mp hep).1
      have hcost_le : Nat.choose q 2 + (q - 1) * (n - r) ≤ G.edgeFinset.card := by
        calc Nat.choose q 2 + (q - 1) * (n - r)
            = P.card + (q - 1) * ∑ c : Fin q, (d c - 1) := by
                rw [sum_ordered_pairs_const q, hsum_dsub]
          _ = (∑ _p ∈ P, 1) + ∑ p ∈ P, ((d p.1 - 1) + (d p.2 - 1)) := by
                rw [Finset.sum_const, smul_eq_mul, mul_one, sum_ordered_pairs_add q (fun c => d c - 1)]
          _ = ∑ p ∈ P, (1 + (d p.1 - 1) + (d p.2 - 1)) := by
                rw [← Finset.sum_add_distrib]
                apply Finset.sum_congr rfl; intro p _; omega
          _ ≤ ∑ p ∈ P, (pairEdges p.1 p.2).card := Finset.sum_le_sum hpair_ge
          _ = (P.biUnion (fun p => pairEdges p.1 p.2)).card := (Finset.card_biUnion hdisj_pairs).symm
          _ ≤ G.edgeFinset.card := Finset.card_le_card hsub_all
      exact ⟨le_trans hfresh_le hts, le_trans hcost_le hGb⟩
  · rintro ⟨hfs, hcb⟩
    by_cases hrn : r = n
    · dsimp [fresh, cost] at hfs hcb
      rw [if_pos hrn] at hfs hcb
      have hx_inj : Function.Injective x := by
        have hcard : (Finset.univ.image x).card = (Finset.univ : Finset (Fin n)).card := by
          simpa [r] using hrn
        intro i j hij
        by_contra hne
        have hlt : (Finset.univ.image x).card < (Finset.univ : Finset (Fin n)).card := by
          have hsub : Finset.univ.image x = ((Finset.univ : Finset (Fin n)).erase j).image x := by
            ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨k, rfl⟩
              by_cases hkj : k = j
              · exact ⟨i, ⟨hne, trivial⟩, by rw [hkj, hij]⟩
              · exact ⟨k, ⟨hkj, trivial⟩, rfl⟩
            · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
          rw [hsub]
          calc (((Finset.univ : Finset (Fin n)).erase j).image x).card
              ≤ ((Finset.univ : Finset (Fin n)).erase j).card := Finset.card_image_le
            _ < (Finset.univ : Finset (Fin n)).card := Finset.card_erase_lt_of_mem (Finset.mem_univ j)
        omega
      refine ⟨0, ⊤, Nat.zero_le s, ?_, ?_⟩
      · have hcard_top : (⊤ : SimpleGraph (Fin n ⊕ Fin 0)).edgeFinset.card = Nat.choose r 2 := by
          have h1 := card_clique_edges (Finset.univ : Finset (Fin n ⊕ Fin 0))
          rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_zero] at h1
          rw [hrn, ← h1]
          apply congrArg Finset.card
          ext e
          induction e using Sym2.ind with
          | _ u v => simp
        refine le_trans (le_of_eq ?_) hcb
        rw [← hcard_top]
        apply congrArg Finset.card
        ext e; simp only [SimpleGraph.mem_edgeFinset]
      · intro y
        constructor
        · rintro ⟨f, hf_prop, hf_ext⟩ i j
          constructor
          · intro hy
            have hfi : f (Sum.inl i) = f (Sum.inl j) := by rw [hf_ext, hf_ext, hy]
            by_cases hij : i = j
            · rw [hij]
            · exact False.elim (hf_prop (Sum.inl i) (Sum.inl j) (by simp [hij]) hfi)
          · intro hx
            have hij := hx_inj hx
            rw [hij]
        · intro hy
          refine ⟨fun u => match u with | Sum.inl i => y i | Sum.inr k => Fin.elim0 k, ?_, fun _ => rfl⟩
          intro u v huv
          cases u with
          | inr k => exact Fin.elim0 k
          | inl i =>
            cases v with
            | inr k => exact Fin.elim0 k
            | inl j =>
              have hij : i ≠ j := fun h => huv (by rw [h])
              intro heq
              exact hij (hx_inj ((hy i j).mp heq))
    · dsimp [fresh, cost] at hfs hcb
      rw [if_neg hrn] at hfs hcb
      let t := q - r
      let Im := Finset.univ.image x
      have hrep_ex : ∀ c ∈ Im, ∃ i : Fin n, x i = c := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      let rep : Fin q → Fin n := fun c =>
        if h : c ∈ Im then Classical.choose (hrep_ex c h) else
          Classical.choose (show ∃ i : Fin n, True by
            have hn_pos : 0 < n := by omega
            exact ⟨⟨0, hn_pos⟩, trivial⟩)
      have hrep_spec : ∀ c ∈ Im, x (rep c) = c := by
        intro c hc
        dsimp [rep]; rw [dif_pos hc]
        exact Classical.choose_spec (hrep_ex c hc)
      let R : Finset (Fin n) := Im.image rep
      have hrep_inj : Set.InjOn rep ↑Im := by
        intro c1 hc1 c2 hc2 heq
        rw [← hrep_spec c1 hc1, ← hrep_spec c2 hc2, heq]
      have hR_card : R.card = r := by
        dsimp [R, r, Im]
        exact Finset.card_image_of_injOn hrep_inj
      have hrep_mem_R : ∀ i : Fin n, rep (x i) ∈ R := fun i =>
        Finset.mem_image.mpr ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩
      have hrep_of_mem_R : ∀ i ∈ R, rep (x i) = i := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨c, hc, rfl⟩
        rw [hrep_spec c hc]
      let K : Finset (Fin n ⊕ Fin t) :=
        R.image Sum.inl ∪ (Finset.univ : Finset (Fin t)).image Sum.inr
      have hK_card : K.card = q := by
        have hdisj : Disjoint (R.image (Sum.inl : Fin n → Fin n ⊕ Fin t))
            ((Finset.univ : Finset (Fin t)).image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro u h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          cases h
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin, hR_card]
        dsimp [t]; omega
      let G : SimpleGraph (Fin n ⊕ Fin t) :=
        { Adj := fun u v =>
            (u ∈ K ∧ v ∈ K ∧ u ≠ v) ∨
            (∃ i : Fin n, i ∉ R ∧ u = Sum.inl i ∧ v ∈ K ∧ v ≠ Sum.inl (rep (x i))) ∨
            (∃ i : Fin n, i ∉ R ∧ v = Sum.inl i ∧ u ∈ K ∧ u ≠ Sum.inl (rep (x i)))
          symm := ⟨fun u v h => by
            rcases h with ⟨hu, hv, hne⟩ | h1 | h2
            · exact Or.inl ⟨hv, hu, hne.symm⟩
            · exact Or.inr (Or.inr h1)
            · exact Or.inr (Or.inl h2)⟩
          loopless := ⟨fun u h => by
            rcases h with ⟨_, _, hne⟩ | ⟨i, hiR, hu, hvK, _⟩ | ⟨i, hiR, hv, huK, _⟩
            · exact hne rfl
            · rw [hu] at hvK
              rcases Finset.mem_union.mp hvK with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨j, hjR, hj⟩
                exact hiR (Sum.inl.inj hj ▸ hjR)
              · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
            · rw [hv] at huK
              rcases Finset.mem_union.mp huK with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨j, hjR, hj⟩
                exact hiR (Sum.inl.inj hj ▸ hjR)
              · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h⟩ }
      refine ⟨t, G, hfs, ?_, ?_⟩
      · let E1 := Finset.univ.filter (fun e : Sym2 (Fin n ⊕ Fin t) => ¬ e.IsDiag ∧ ∀ w ∈ e, w ∈ K)
        let E2 := ((Finset.univ : Finset (Fin n)) \ R).biUnion (fun i =>
          (K.erase (Sum.inl (rep (x i)))).image (fun w => s(Sum.inl i, w)))
        have hE_eq : G.edgeFinset = E1 ∪ E2 := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, E1, E2, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image,
              Finset.mem_erase, sym2_mk_isDiag]
            constructor
            · intro h
              rcases h with ⟨hu, hv, hne⟩ | ⟨i, hiR, rfl, hvK, hvne⟩ | ⟨i, hiR, rfl, huK, hune⟩
              · refine Or.inl ⟨hne, fun w hw => ?_⟩
                rw [Sym2.mem_iff] at hw; rcases hw with rfl | rfl <;> assumption
              · exact Or.inr ⟨i, hiR, v, ⟨hvne, hvK⟩, rfl⟩
              · exact Or.inr ⟨i, hiR, u, ⟨hune, huK⟩, Sym2.eq_swap⟩
            · rintro (⟨hne, hK⟩ | ⟨i, hiR, w, ⟨hwne, hwK⟩, heq⟩)
              · exact Or.inl ⟨hK u (Sym2.mem_mk_left u v), hK v (Sym2.mem_mk_right u v), hne⟩
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inr (Or.inl ⟨i, hiR, rfl, hwK, hwne⟩)
                · exact Or.inr (Or.inr ⟨i, hiR, rfl, hwK, hwne⟩)
        have hdisj12 : Disjoint E1 E2 := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          have hK := (Finset.mem_filter.mp he1).2.2
          rcases Finset.mem_biUnion.mp he2 with ⟨i, hi, hw⟩
          have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2
          rcases Finset.mem_image.mp hw with ⟨w, _, rfl⟩
          have hinK : Sum.inl i ∈ K := hK (Sum.inl i) (Sym2.mem_mk_left _ _)
          rcases Finset.mem_union.mp hinK with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨j, hjR, hj⟩
            exact hiR (Sum.inl.inj hj ▸ hjR)
          · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
        have hE1_card : E1.card = Nat.choose q 2 := by
          have h1 := card_clique_edges K
          rw [hK_card] at h1
          rw [← h1]
          apply congrArg Finset.card
          ext e; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hE2_card : E2.card = (q - 1) * (n - r) := by
          rw [Finset.card_biUnion]
          · have heach : ∀ i ∈ (Finset.univ : Finset (Fin n)) \ R,
                ((K.erase (Sum.inl (rep (x i)))).image (fun w => s(Sum.inl i, w))).card = q - 1 := by
              intro i hi
              rw [Finset.card_image_of_injOn]
              · have hmemK : Sum.inl (rep (x i)) ∈ K :=
                  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep (x i), hrep_mem_R i, rfl⟩)
                rw [Finset.card_erase_of_mem hmemK, hK_card]
              · intro w1 hw1 w2 hw2 heq
                rw [Sym2.eq_iff] at heq
                rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
                · exact h2
                · have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2
                  have hw1K : w1 ∈ K := (Finset.mem_erase.mp hw1).2
                  rw [h2] at hw1K
                  rcases Finset.mem_union.mp hw1K with hA | hB
                  · rcases Finset.mem_image.mp hA with ⟨j, hjR, hj⟩
                    exact False.elim (hiR (Sum.inl.inj hj ▸ hjR))
                  · rcases Finset.mem_image.mp hB with ⟨_, _, h⟩; cases h
            rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul,
              Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin, hR_card, mul_comm]
          · intro i1 hi1 i2 hi2 hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases Finset.mem_image.mp he1 with ⟨w1, hw1, rfl⟩
            rcases Finset.mem_image.mp he2 with ⟨w2, hw2, heq⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne (Sum.inl.inj h1).symm
            · have hi2R : i2 ∉ R := (Finset.mem_sdiff.mp hi2).2
              have hw1K : w1 ∈ K := (Finset.mem_erase.mp hw1).2
              rw [← h1] at hw1K
              rcases Finset.mem_union.mp hw1K with hA | hB
              · rcases Finset.mem_image.mp hA with ⟨j, hjR, hj⟩
                exact hi2R (Sum.inl.inj hj ▸ hjR)
              · rcases Finset.mem_image.mp hB with ⟨_, _, h⟩; cases h
        refine le_trans (le_of_eq ?_) hcb
        rw [← hE1_card, ← hE2_card, ← Finset.card_union_of_disjoint hdisj12]
        apply congrArg Finset.card
        rw [← hE_eq]
        ext e; simp only [SimpleGraph.mem_edgeFinset]
      intro y
      constructor
      · rintro ⟨f, hf_prop, hf_ext⟩
        have hf_K_inj : Set.InjOn f ↑K := by
          intro u hu v hv heq
          by_contra hne
          exact hf_prop u v (Or.inl ⟨hu, hv, hne⟩) heq
        have hf_K_surj : K.image f = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_image_of_injOn hf_K_inj, hK_card, Fintype.card_fin]
        have hy_rep : ∀ i : Fin n, y i = y (rep (x i)) := by
          intro i
          by_cases hiR : i ∈ R
          · rw [hrep_of_mem_R i hiR]
          · have hmem : y i ∈ K.image f := by rw [hf_K_surj]; exact Finset.mem_univ _
            rcases Finset.mem_image.mp hmem with ⟨w, hwK, hfw⟩
            by_cases hw : w = Sum.inl (rep (x i))
            · rw [← hfw, hw, hf_ext]
            · have hadj : G.Adj (Sum.inl i) w := Or.inr (Or.inl ⟨i, hiR, rfl, hwK, hw⟩)
              exact False.elim (hf_prop (Sum.inl i) w hadj (by rw [hf_ext, hfw]))
        intro i j
        rw [hy_rep i, hy_rep j]
        constructor
        · intro heq
          have hfi : f (Sum.inl (rep (x i))) = f (Sum.inl (rep (x j))) := by
            rw [hf_ext, hf_ext, heq]
          have hu : Sum.inl (rep (x i)) ∈ K :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep (x i), hrep_mem_R i, rfl⟩)
          have hv : Sum.inl (rep (x j)) ∈ K :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep (x j), hrep_mem_R j, rfl⟩)
          have hrep_eq : rep (x i) = rep (x j) := Sum.inl.inj (hf_K_inj hu hv hfi)
          have hxi : x i ∈ Im := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have hxj : x j ∈ Im := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
          rw [← hrep_spec (x i) hxi, ← hrep_spec (x j) hxj, hrep_eq]
        · intro hx; rw [hx]
      · intro hy
        have hy_R_inj : Set.InjOn y ↑R := by
          intro i hi j hj heq
          have hxeq : x i = x j := (hy i j).mp heq
          rw [← hrep_of_mem_R i hi, ← hrep_of_mem_R j hj, hxeq]
        let used : Finset (Fin q) := R.image y
        let unused : Finset (Fin q) := Finset.univ \ used
        have hunused_card : unused.card = t := by
          dsimp [unused, used, t]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            Finset.card_image_of_injOn hy_R_inj, hR_card]
        have hequiv : Nonempty (Fin t ≃ {c : Fin q // c ∈ unused}) := by
          apply Fintype.card_eq.mp
          rw [Fintype.card_fin, Fintype.card_coe, hunused_card]
        obtain ⟨e⟩ := hequiv
        let f : Fin n ⊕ Fin t → Fin q := fun u =>
          match u with
          | Sum.inl i => y i
          | Sum.inr k => (e k).1
        have hf_K_inj : Set.InjOn f ↑K := by
          intro u hu v hv heq
          cases u with
          | inl i =>
            have hiR : i ∈ R := by
              rcases Finset.mem_union.mp hu with h1 | h2
              · rcases Finset.mem_image.mp h1 with ⟨j, hjR, hj⟩; exact Sum.inl.inj hj ▸ hjR
              · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
            cases v with
            | inl j =>
              have hjR : j ∈ R := by
                rcases Finset.mem_union.mp hv with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨k, hkR, hk⟩; exact Sum.inl.inj hk ▸ hkR
                · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
              exact congrArg Sum.inl (hy_R_inj hiR hjR heq)
            | inr k =>
              have hmem : y i ∈ used := Finset.mem_image.mpr ⟨i, hiR, rfl⟩
              have hnot : (e k).1 ∉ used := (Finset.mem_sdiff.mp (e k).2).2
              dsimp [f] at heq
              exact False.elim (hnot (heq ▸ hmem))
          | inr k =>
            cases v with
            | inl j =>
              have hjR : j ∈ R := by
                rcases Finset.mem_union.mp hv with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨m, hmR, hm⟩; exact Sum.inl.inj hm ▸ hmR
                · rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
              have hmem : y j ∈ used := Finset.mem_image.mpr ⟨j, hjR, rfl⟩
              have hnot : (e k).1 ∉ used := (Finset.mem_sdiff.mp (e k).2).2
              dsimp [f] at heq
              exact False.elim (hnot (heq.symm ▸ hmem))
            | inr l =>
              have hkl : e k = e l := Subtype.ext heq
              exact congrArg Sum.inr (e.injective hkl)
        refine ⟨f, ?_, fun _ => rfl⟩
        intro u v huv
        rcases huv with ⟨huK, hvK, hne⟩ | ⟨i, _, rfl, hvK, hvne⟩ | ⟨i, _, rfl, huK, hune⟩
        · exact fun heq => hne (hf_K_inj huK hvK heq)
        · have hyi : y i = y (rep (x i)) :=
            (hy i (rep (x i))).mpr (hrep_spec (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).symm
          have hrepK : Sum.inl (rep (x i)) ∈ K :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep (x i), hrep_mem_R i, rfl⟩)
          intro heq
          have heq' : f (Sum.inl (rep (x i))) = f v := by
            dsimp [f] at heq ⊢; rw [← hyi]; exact heq
          exact hvne (hf_K_inj hrepK hvK heq').symm
        · have hyi : y i = y (rep (x i)) :=
            (hy i (rep (x i))).mpr (hrep_spec (x i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).symm
          have hrepK : Sum.inl (rep (x i)) ∈ K :=
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨rep (x i), hrep_mem_R i, rfl⟩)
          intro heq
          have heq' : f u = f (Sum.inl (rep (x i))) := by
            dsimp [f] at heq ⊢; rw [← hyi]; exact heq
          exact hune (hf_K_inj huK hrepK heq')

end PEqualNP.Outside.L_lib_3128_aux

theorem PEqualNP.Outside.L_lib_3128 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n q : Nat, 2 ≤ q → ∀ x : Fin n → Fin q,
  let r := (Finset.univ.image x).card
  let fresh := if r = n then 0 else q-r
  let cost := if r = n then Nat.choose r 2 else Nat.choose q 2 + (q-1)*(n-r)
  ∀ s b : Nat,
    (∃ (t : Nat) (G : SimpleGraph (Fin n ⊕ Fin t)), t ≤ s ∧ G.edgeFinset.card ≤ b ∧
      ∀ y : Fin n → Fin q,
        (∃ f : (Fin n ⊕ Fin t) → Fin q,
          (∀ u v, G.Adj u v → f u ≠ f v) ∧ ∀ i, f (Sum.inl i) = y i) ↔
        (∀ i j, y i = y j ↔ x i = x j)) ↔
    fresh ≤ s ∧ cost ≤ b := by
  intro n q hq x r fresh cost s b
  convert PEqualNP.Outside.L_lib_3128_aux.main_thm n q hq x s b
