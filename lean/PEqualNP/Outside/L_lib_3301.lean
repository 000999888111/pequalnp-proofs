import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

namespace PEqualNP.Outside.L_lib_3301

open Finset

private noncomputable def tally {I A : Type} [Fintype I] [DecidableEq A]
    (f x : I → A) : Nat :=
  (univ.filter fun i => f i = x i).card

private lemma tally_total {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    (x : I → A) : (∑ a : A, tally x (fun _ => a)) = Fintype.card I := by
  unfold tally
  exact (card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := x) fun _ _ => mem_univ _).symm

private lemma quota_constant {I : Type} [Fintype I] {q t : Nat}
    (hsize : q * t ≤ Fintype.card I) (ht : 0 < t) (alternate : ∀ a : Fin q, ∃ b, b ≠ a)
    (f : I → Fin q)
    (forced : ∀ x : I → Fin q, (∀ a, t ≤ tally x (fun _ => a)) → t ≤ tally x f) :
    ∀ i j, f i = f j := by
  classical
  let D := Fin q × Fin t
  have hD : Fintype.card D ≤ Fintype.card I := by simpa [D] using hsize
  obtain ⟨e₀⟩ := Function.Embedding.nonempty_of_card_le hD
  let M (e : D ↪ I) : Finset D := univ.filter fun u => u.1 = f (e u)
  obtain ⟨e, _, hmin⟩ := exists_min_image (univ : Finset (D ↪ I))
    (fun e => (M e).card) ⟨e₀, mem_univ _⟩
  have match_iff (e' : D ↪ I) (u : D) : u ∈ M e' ↔ u.1 = f (e' u) := by
    simp [M]
  have hlarge : t ≤ (M e).card := by
    let x (i : I) : Fin q :=
      if h : ∃ u : D, e u = i then h.choose.1 else (alternate (f i)).choose
    have hx (u : D) : x (e u) = u.1 := by
      let h : ∃ v : D, e v = e u := ⟨u, rfl⟩
      rw [show x (e u) = h.choose.1 by exact dif_pos h, e.injective h.choose_spec]
    have hquota (a : Fin q) : t ≤ tally x (fun _ => a) := by
      let ea : Fin t ↪ I := ⟨fun b => e (a, b), fun _ _ h =>
        congrArg Prod.snd (e.injective h)⟩
      have hsub : univ.map ea ⊆ univ.filter (fun i => x i = a) := by
        intro i hi
        obtain ⟨b, _, rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _, hx (a, b)⟩
      simpa [tally] using card_le_card hsub
    have heq : univ.filter (fun i => x i = f i) = (M e).map e := by
      ext i
      constructor
      · intro hi
        have hxi := (mem_filter.mp hi).2
        by_cases h : ∃ u : D, e u = i
        · obtain ⟨u, rfl⟩ := h
          exact mem_map.mpr ⟨u, (match_iff e u).mpr ((hx u).symm.trans hxi), rfl⟩
        · exact False.elim ((alternate (f i)).choose_spec
            ((show x i = (alternate (f i)).choose from dif_neg h).symm.trans hxi))
      · rintro hi
        obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _, (hx u).trans ((match_iff e u).mp hu)⟩
    simpa [tally, heq] using forced x hquota
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le ht hlarge)
  have hfu := (match_iff e u).mp hu
  have no_swap (j : I) (hj : f j ≠ u.1)
      (hlabel : ∀ v : D, e v = j → v.1 ≠ u.1) : False := by
    let e' : D ↪ I := e.trans (Equiv.swap (e u) j).toEmbedding
    have hnot : u ∉ M e' := by
      rw [match_iff]
      change u.1 ≠ f (Equiv.swap (e u) j (e u))
      simpa using hj.symm
    have hsub : M e' ⊆ M e := by
      intro v hv
      have hvu : v ≠ u := fun h => hnot (h ▸ hv)
      have hevu : e v ≠ e u := fun h => hvu (e.injective h)
      have hnew := (match_iff e' v).mp hv
      change v.1 = f (Equiv.swap (e u) j (e v)) at hnew
      by_cases hvj : e v = j
      · rw [hvj, Equiv.swap_apply_right] at hnew
        exact False.elim (hlabel v hvj (hnew.trans hfu.symm))
      · rw [Equiv.swap_apply_of_ne_of_ne hevu hvj] at hnew
        exact (match_iff e v).mpr hnew
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hnot (h.symm ▸ hu)⟩)
    exact (Nat.not_lt_of_ge (hmin e' (mem_univ _))) hlt
  have same_label (v : D) (hv : v ∈ M e) : v.1 = u.1 := by
    by_contra h
    exact no_swap (e v) (fun he => h (((match_iff e v).mp hv).trans he))
      (fun w hw => (e.injective hw).symm ▸ h)
  let es : Fin t ↪ D := ⟨fun b => (u.1, b), fun _ _ h => congrArg Prod.snd h⟩
  let slots : Finset D := univ.map es
  have hslots (v : D) : v ∈ slots ↔ v.1 = u.1 := by
    constructor
    · intro hv
      obtain ⟨b, _, rfl⟩ := mem_map.mp hv
      rfl
    · intro hv
      exact mem_map.mpr ⟨v.2, mem_univ _, Prod.ext hv.symm rfl⟩
  have hsc : slots.card = t := by simp [slots]
  have hfull : M e = slots :=
    eq_of_subset_of_card_le (fun v hv => (hslots v).mpr (same_label v hv)) (hsc ▸ hlarge)
  have hall (j : I) : f j = u.1 := by
    by_contra hj
    apply no_swap j hj
    intro v hv hv'
    have hm : v ∈ M e := hfull.symm ▸ (hslots v).mpr hv'
    exact hj (hv ▸ (((match_iff e v).mp hm).symm.trans hv'))
  exact fun i j => (hall i).trans (hall j).symm

private def columns {q k : Nat} (z : Fin k → Equiv.Perm (Fin q)) :
    Option (Fin k) → Equiv.Perm (Fin q)
  | none => 1
  | some i => z i

private def word {q k : Nat} (v : Fin q) (y : Fin k → Fin q) :
    Option (Fin k) → Fin q
  | none => v
  | some i => y i

private noncomputable def decision {q k : Nat} (t : Nat) (z : Fin k → Equiv.Perm (Fin q))
    (v : Fin q) (y : Fin k → Fin q) : Bool := by
  classical
  exact decide (∃ g : Fin q, tally (fun i => columns z i g) (word v y) < t)

private lemma tally_option {q k : Nat} (f : Option (Fin k) → Fin q)
    (v : Fin q) (y : Fin k → Fin q) :
    tally f (word v y) =
      (if f none = v then 1 else 0) + (univ.filter fun i => f (some i) = y i).card := by
  classical
  let s : Finset (Fin k) := univ.filter fun i => f (some i) = y i
  let es : Fin k ↪ Option (Fin k) := ⟨some, Option.some_injective _⟩
  have hpre (i : Option (Fin k)) :
      i ∈ univ.filter (fun i => f i = word v y i) ↔ f i = word v y i :=
    ⟨fun hi => (mem_filter.mp hi).2, fun hi => mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  by_cases h : f none = v
  · have heq : univ.filter (fun i => f i = word v y i) = insert none (s.map es) := by
      ext i
      rw [hpre]
      cases i <;> simp [s, es, word, h, mem_map, mem_filter]
    rw [tally, heq, if_pos h, card_insert_of_notMem (by simp [es, mem_map]), card_map,
      Nat.add_comm]
  · have heq : univ.filter (fun i => f i = word v y i) = s.map es := by
      ext i
      rw [hpre]
      cases i <;> simp [s, es, word, h, mem_map, mem_filter]
    rw [tally, heq, if_neg h, card_map, Nat.zero_add]

private lemma decision_false {q k t : Nat} (z : Fin k → Equiv.Perm (Fin q))
    (v : Fin q) (y : Fin k → Fin q) :
    decision t z v y = false ↔
      ∀ g, t ≤ tally (fun i => columns z i g) (word v y) := by
  simp [decision, not_lt]

private lemma norm_count {I : Type} [Fintype I] {q : Nat} (E : I → Equiv.Perm (Fin q))
    (y : I → Fin q) (g : Fin q) :
    tally (fun i => E i g) y = tally (fun i => (E i).symm (y i)) (fun _ => g) := by
  unfold tally
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h ▸ (E i).symm_apply_apply g,
    fun h => h ▸ (E i).apply_symm_apply (y i)⟩

private lemma decision_short {q k t : Nat} (h : k + 1 < q * t)
    (z : Fin k → Equiv.Perm (Fin q)) (v : Fin q) (y : Fin k → Fin q) :
    decision t z v y = true := by
  by_contra hne
  have hf : decision t z v y = false := Bool.eq_false_of_not_eq_true hne
  have hgood := (decision_false z v y).mp hf
  have hsum : (∑ _ : Fin q, t) ≤ ∑ g : Fin q,
      tally (fun i => (columns z i).symm (word v y i)) (fun _ => g) := by
    apply sum_le_sum
    intro g _
    rw [← norm_count]
    exact hgood g
  rw [tally_total] at hsum
  simp at hsum
  omega

private lemma decision_injective {q k t : Nat} (hq : 2 ≤ q) (ht : 0 < t)
    (hlen : q * t ≤ k + 1) :
    Function.Injective (decision (q := q) (k := k) t) := by
  intro z z' heq
  have halt (a : Fin q) : ∃ b, b ≠ a := by
    let a₀ : Fin q := ⟨0, by omega⟩
    let a₁ : Fin q := ⟨1, by omega⟩
    by_cases h : a₀ = a
    · exact ⟨a₁, fun h' => by
        have hh := congrArg Fin.val (h'.trans h.symm)
        simp [a₁, a₀] at hh⟩
    · exact ⟨a₀, h⟩
  have hf (g : Fin q) :
      ∀ i j : Option (Fin k),
        (columns z i).symm (columns z' i g) = (columns z j).symm (columns z' j g) := by
    let f (i : Option (Fin k)) := (columns z i).symm (columns z' i g)
    apply quota_constant (q := q) (t := t) (by simpa using hlen) ht halt f
    intro x hx
    let y (i : Option (Fin k)) := columns z i (x i)
    have hy : word (y none) (fun i => y (some i)) = y := by
      funext i
      cases i <;> rfl
    have hz : decision t z (y none) (fun i => y (some i)) = false := by
      rw [decision_false, hy]
      intro a
      rw [norm_count]
      simpa [y] using hx a
    rw [heq, decision_false, hy] at hz
    have hpoint (i : Option (Fin k)) : columns z' i g = y i ↔ x i = f i := by
      dsimp [y, f]
      rw [Equiv.eq_symm_apply]
      exact eq_comm
    have hz' := hz g
    unfold tally at hz' ⊢
    have he : univ.filter (fun i => columns z' i g = y i) =
        univ.filter (fun i => x i = f i) := by
      ext i
      simp [hpoint i]
    rwa [← he]
  funext i
  apply Equiv.ext
  intro g
  have h := hf g (some i) none
  change (z i).symm (z' i g) = g at h
  simpa using (congrArg (z i) h).symm

private noncomputable def sectionSet {G : Type} [Group G] [DecidableEq G]
    (C : Finset G) (a : ↥C) : Finset G :=
  C.image (fun b => b * a.val⁻¹)

private lemma sectionSet_card {G : Type} [Group G] [DecidableEq G]
    (C : Finset G) (a : ↥C) : (sectionSet C a).card = C.card :=
  card_image_of_injective C (mul_left_injective a.val⁻¹)

private lemma mem_sectionSet {G : Type} [Group G] [DecidableEq G]
    (C : Finset G) (a : ↥C) (w : G) :
    w ∈ sectionSet C a ↔ w * a.val ∈ C := by
  unfold sectionSet
  constructor
  · rintro hw
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hw
    simpa [mul_assoc] using hb
  · intro hw
    exact mem_image.mpr ⟨w * a.val, hw, by simp [mul_assoc]⟩

private lemma sections_coset {G : Type} [Group G] [DecidableEq G]
    (C : Finset G) (a : ↥C) :
    (∀ b : ↥C, sectionSet C b = sectionSet C a) ↔
      ∃ (H : Subgroup G) (c : G), ∀ b : G, b ∈ C ↔ c⁻¹ * b ∈ H := by
  constructor
  · intro hsec
    let S : Set G := {x | a.val * x ∈ C}
    have hone : (1 : G) ∈ S := by
      change a.val * 1 ∈ C
      simpa using a.property
    have hdiv (x : G) (hx : x ∈ S) (y : G) (hy : y ∈ S) : x * y⁻¹ ∈ S := by
      let b : ↥C := ⟨a.val * x, hx⟩
      let c : ↥C := ⟨a.val * y, hy⟩
      have hw : b.val * c.val⁻¹ ∈ sectionSet C c :=
        mem_image_of_mem _ b.property
      rw [hsec c] at hw
      have hm := (mem_sectionSet C a _).mp hw
      change a.val * (x * y⁻¹) ∈ C
      simpa [b, c, mul_inv_rev, mul_assoc] using hm
    refine ⟨Subgroup.ofDiv S ⟨1, hone⟩ hdiv, a.val, fun b => ?_⟩
    change b ∈ C ↔ a.val * (a.val⁻¹ * b) ∈ C
    simp [← mul_assoc]
  · rintro ⟨H, c, hc⟩
    have hmem (b : ↥C) (w : G) : w ∈ sectionSet C b ↔ c⁻¹ * w * c ∈ H := by
      rw [mem_sectionSet, hc]
      have hb : c⁻¹ * b.val ∈ H := (hc b.val).mp b.property
      have hmul : c⁻¹ * (w * b.val) = (c⁻¹ * w * c) * (c⁻¹ * b.val) := by
        simp [mul_assoc]
      rw [hmul, H.mul_mem_cancel_right hb]
    intro b
    ext w
    exact (hmem b w).trans (hmem a w).symm

private noncomputable def box {G : Type} {k : Nat} (S : Finset G) :
    Finset (Fin k → G) := Fintype.piFinset (fun _ => S)

private lemma box_card {G : Type} {k : Nat} (S : Finset G) :
    (box (k := k) S).card = S.card ^ k :=
  Fintype.card_piFinset_const S k

private lemma box_inter {G : Type} [DecidableEq G] (k : Nat) [DecidableEq (Fin k → G)]
    (S T : Finset G) :
    box (k := k) S ∩ box T = box (S ∩ T) := by
  ext z
  simp only [mem_inter, box, Fintype.mem_piFinset, forall_and]

private lemma boxes_lower {G : Type} [DecidableEq G] {k q : Nat}
    [DecidableEq (Fin k → G)]
    (P : Finset (Finset G)) (hP : ∀ S ∈ P, S.card = q) :
    P.card * q ^ k ≤ (P.biUnion (box (k := k))).card + P.card.choose 2 * (q - 1) ^ k := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert S P hSP ih =>
    have hS := hP S (mem_insert_self _ _)
    have hrest (T : Finset G) (hT : T ∈ P) := hP T (mem_insert_of_mem hT)
    have hpair (T : Finset G) (hT : T ∈ P) :
        (box (k := k) S ∩ box T).card ≤ (q - 1) ^ k := by
      have hne : S ≠ T := fun h => hSP (h.symm ▸ hT)
      have hlt : (S ∩ T).card < q := by
        rw [← hS]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h => hne ?_⟩
        apply eq_of_subset_of_card_le
        · rw [← h]
          exact inter_subset_right
        · rw [hS, hrest T hT]
      rw [box_inter, box_card]
      exact Nat.pow_le_pow_left (by omega) _
    have hinter : (box (k := k) S ∩ P.biUnion box).card ≤ P.card * (q - 1) ^ k := by
      rw [inter_biUnion]
      exact card_biUnion_le_card_mul _ _ _ hpair
    have hunion := card_union_add_card_inter (box (k := k) S) (P.biUnion box)
    have hbox : (box (k := k) S).card = q ^ k := by rw [box_card, hS]
    have hprev := ih hrest
    have hc : (P.card + 1).choose 2 = P.card + P.card.choose 2 :=
      (Nat.choose_succ_succ' P.card 1).trans (by rw [Nat.choose_one_right])
    rw [biUnion_insert, card_insert_of_notMem hSP, hc, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

private lemma boxes_minimum {G : Type} [DecidableEq G] {k q : Nat}
    [DecidableEq (Fin k → G)]
    (i₀ : Fin k) (P : Finset (Finset G)) (S : Finset G) (hS : S ∈ P)
    (hP : ∀ T ∈ P, T.card = q) :
    (P.biUnion (box (k := k))).card = q ^ k ↔ ∀ T ∈ P, T = S := by
  classical
  constructor
  · intro h T hT
    have hfull (R : Finset G) (hR : R ∈ P) :
        box (k := k) R = P.biUnion box := by
      apply eq_of_subset_of_card_le
      · exact fun z hz => mem_biUnion.mpr ⟨R, hR, hz⟩
      · rw [h, box_card, hP R hR]
    apply eq_of_subset_of_card_le
    · intro g hg
      have hb : (fun _ : Fin k => g) ∈ box T := Fintype.mem_piFinset.mpr (fun _ => hg)
      rw [hfull T hT, ← hfull S hS] at hb
      exact Fintype.mem_piFinset.mp hb i₀
    · rw [hP S hS, hP T hT]
  · intro h
    have hp : P = {S} := by
      ext T
      simp only [mem_singleton]
      exact ⟨h T, fun e => e.symm ▸ hS⟩
    rw [hp, singleton_biUnion, box_card, hP S hS]

private def normalized {q k : Nat} {C : Finset (Equiv.Perm (Fin q))}
    (p : ↥C × (Fin k → ↥C)) : Fin k → Equiv.Perm (Fin q) :=
  fun i => (p.2 i).val * p.1.val⁻¹

private noncomputable def rawTally {q k : Nat} {C : Finset (Equiv.Perm (Fin q))}
    (p : ↥C × (Fin k → ↥C)) (v : Fin q) (y : Fin k → Fin q) (g : Fin q) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (if p.1.val g = v then 1 else 0) + (univ.filter (fun i => (p.2 i).val g = y i)).card

private noncomputable def rawDecision {q k : Nat} {C : Finset (Equiv.Perm (Fin q))}
    (t : Nat) (p : ↥C × (Fin k → ↥C)) (v : Fin q) (y : Fin k → Fin q) : Bool :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  decide (∃ g : Fin q, rawTally p v y g < t)

private lemma raw_normalized {q k t : Nat} {C : Finset (Equiv.Perm (Fin q))}
    (p : ↥C × (Fin k → ↥C)) :
    rawDecision t p = decision t (normalized p) := by
  funext v y
  unfold rawDecision decision
  apply decide_eq_decide.mpr
  have hrow (g : Fin q) :
      tally (fun i => columns (normalized p) i (p.1.val g)) (word v y) =
        rawTally p v y g := by
    rw [tally_option, rawTally]
    apply congrArg₂ (fun a b : Nat => a + b)
    · by_cases h : p.1.val g = v <;> simp [columns, h]
    · apply congrArg Finset.card
      ext i
      simp [mem_filter, columns, normalized, Equiv.Perm.mul_apply]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨p.1.val g, (hrow g).symm ▸ hg⟩
  · rintro ⟨g, hg⟩
    obtain ⟨g', rfl⟩ := p.1.val.surjective g
    exact ⟨g', hrow g' ▸ hg⟩

private noncomputable def sectionsOf {q : Nat} (C : Finset (Equiv.Perm (Fin q))) :
    Finset (Finset (Equiv.Perm (Fin q))) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  (univ : Finset ↥C).image (sectionSet C)

private noncomputable def tuplesOf {q k : Nat} (C : Finset (Equiv.Perm (Fin q))) :
    Finset (Fin k → Equiv.Perm (Fin q)) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  univ.filter (fun z => ∃ S ∈ sectionsOf C, ∀ i, z i ∈ S)

private lemma tuples_image {q k : Nat} (C : Finset (Equiv.Perm (Fin q))) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (univ : Finset (↥C × (Fin k → ↥C))).image normalized = tuplesOf (k := k) C := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have mem_section_image (a : ↥C) : sectionSet C a ∈ sectionsOf C := by
    unfold sectionsOf
    exact mem_image_of_mem (sectionSet C) (mem_univ a)
  ext z
  simp only [mem_image, mem_univ, true_and, tuplesOf, mem_filter]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨sectionSet C p.1, mem_section_image p.1, fun i => ?_⟩
    exact (mem_sectionSet C p.1 _).mpr (by simpa [normalized, mul_assoc] using (p.2 i).property)
  · rintro ⟨S, hS, hz⟩
    unfold sectionsOf at hS
    obtain ⟨a, _, rfl⟩ := mem_image.mp hS
    let b (i : Fin k) : ↥C := ⟨z i * a.val, (mem_sectionSet C a (z i)).mp (hz i)⟩
    refine ⟨(a, b), ?_⟩
    funext i
    simp [normalized, b, mul_assoc]

private lemma tuples_boxes {q k : Nat} (C : Finset (Equiv.Perm (Fin q))) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    tuplesOf (k := k) C = (sectionsOf C).biUnion box := by
  ext z
  simp only [tuplesOf, mem_filter, mem_univ, true_and, mem_biUnion, box, Fintype.mem_piFinset]

private noncomputable def rawCount {q k : Nat} (C : Finset (Equiv.Perm (Fin q)))
    (t : Nat) : Nat :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((univ : Finset (↥C × (Fin k → ↥C))).image (rawDecision t)).card

private theorem solve {q k t : Nat} (hq : 2 ≤ q) (ht : 0 < t)
    (C : Finset (Equiv.Perm (Fin q))) (hC : C.card = q) :
    (k + 1 < q * t → rawCount (k := k) C t = 1) ∧
    (q * t ≤ k + 1 → rawCount (k := k) C t = (tuplesOf (k := k) C).card ∧
      rawCount (k := k) C t ≤ (sectionsOf C).card * q ^ k ∧
      (sectionsOf C).card * q ^ k ≤
        rawCount (k := k) C t + (sectionsOf C).card.choose 2 * (q - 1) ^ k ∧
      (rawCount (k := k) C t = q ^ k ↔ ∃ (H : Subgroup (Equiv.Perm (Fin q)))
        (a : Equiv.Perm (Fin q)), ∀ b : Equiv.Perm (Fin q), b ∈ C ↔ a⁻¹ * b ∈ H)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  have hCpos : 0 < C.card := hC.symm ▸ (Nat.zero_lt_succ 1).trans_le hq
  obtain ⟨a₀, ha₀⟩ := card_pos.mp hCpos
  let a : ↥C := ⟨a₀, ha₀⟩
  have mem_section_image (b : ↥C) : sectionSet C b ∈ sectionsOf C := by
    unfold sectionsOf
    exact mem_image_of_mem (sectionSet C) (mem_univ b)
  have hsection (S : Finset (Equiv.Perm (Fin q))) (hS : S ∈ sectionsOf C) :
      S.card = q := by
    unfold sectionsOf at hS
    obtain ⟨b, _, rfl⟩ := mem_image.mp hS
    exact (sectionSet_card C b).trans hC
  constructor
  · intro hshort
    unfold rawCount
    have hp (p : ↥C × (Fin k → ↥C)) : rawDecision t p = fun _ _ => true := by
      rw [raw_normalized]
      funext v y
      exact decision_short hshort (normalized p) v y
    apply card_eq_one.mpr
    refine ⟨fun _ _ => true, ?_⟩
    ext r
    simp only [mem_image, mem_univ, true_and, mem_singleton]
    exact ⟨fun ⟨p, hpr⟩ => hpr.symm.trans (hp p),
      fun hr => ⟨(a, fun _ => a), (hp _).trans hr.symm⟩⟩
  · intro hlong
    have himage : (univ : Finset (↥C × (Fin k → ↥C))).image (rawDecision t) =
        (tuplesOf (k := k) C).image (decision t) := by
      rw [← tuples_image, image_image]
      congr 1
      funext p
      exact raw_normalized p
    have hcount : rawCount (k := k) C t = (tuplesOf (k := k) C).card := by
      unfold rawCount
      rw [himage, card_image_of_injective _ (decision_injective hq ht hlong)]
    refine ⟨hcount, ?_, ?_, ?_⟩
    · rw [hcount, tuples_boxes]
      exact card_biUnion_le_card_mul _ _ _ (fun S hS => by rw [box_card, hsection S hS])
    · rw [hcount, tuples_boxes]
      exact @boxes_lower _ _ k q (fun a b => Classical.propDecidable (a = b)) _ hsection
    · rw [hcount, tuples_boxes]
      have hqt : q ≤ q * t := by simpa using Nat.mul_le_mul_left q (Nat.succ_le_of_lt ht)
      have hk : 0 < k := Nat.le_of_succ_le_succ (hq.trans (hqt.trans hlong))
      let i₀ : Fin k := ⟨0, hk⟩
      rw [@boxes_minimum _ _ k q (fun a b => Classical.propDecidable (a = b))
        i₀ _ _ (mem_section_image a) hsection, ← sections_coset C a]
      constructor
      · intro h b
        exact h (sectionSet C b) (mem_section_image b)
      · intro h S hS
        unfold sectionsOf at hS
        obtain ⟨b, _, rfl⟩ := mem_image.mp hS
        exact h b

end PEqualNP.Outside.L_lib_3301

theorem PEqualNP.Outside.L_lib_3301 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q k t : Nat), 2 ≤ q → 0 < t →
  let Pm := Equiv.Perm (Fin q)
  ∀ (C : Finset Pm), C.card = q →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → ∀ g, a g ≠ b g) →
    let secOf := fun (a : ↥C) => C.image (fun b => b * a.val⁻¹)
    let pieces := (Finset.univ : Finset ↥C).image secOf
    let tuples := Finset.univ.filter (fun z : Fin k → Pm =>
      ∃ S ∈ pieces, ∀ i, z i ∈ S)
    let answer := fun (p : ↥C × (Fin k → ↥C)) (v : Fin q) (y : Fin k → Fin q) =>
      decide (∃ g : Fin q, (if p.1.val g = v then 1 else 0) +
        (Finset.univ.filter (fun i => (p.2 i).val g = y i)).card < t)
    let count := (Finset.univ.image answer).card
    (k+1 < q*t → count = 1) ∧
    (q*t ≤ k+1 → count = tuples.card ∧ count ≤ pieces.card * q^k ∧
      pieces.card * q^k ≤ count + pieces.card.choose 2 * (q-1)^k ∧
      (count = q^k ↔ ∃ (H : Subgroup Pm) (a : Pm), ∀ b : Pm, b ∈ C ↔ a⁻¹*b ∈ H)) := by
  dsimp only
  intro q k t hq ht C hC _
  exact PEqualNP.Outside.L_lib_3301.solve hq ht C hC
