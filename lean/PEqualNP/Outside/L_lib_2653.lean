import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

namespace PEqualNP.Outside.L_lib_2653

def low {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (v : Fin n → Fin d) (A : Finset (Fin n)) : Finset (Fin d) :=
  Finset.univ.filter (fun x => ∃ i ∈ A, R x (v i))

def high {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (v : Fin n → Fin d) (A : Finset (Fin n)) : Finset (Fin d) :=
  Finset.univ.filter (fun x => ∀ i : Fin n, i ∉ A → ¬ R (v i) x)

lemma low_is_ideal {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k)
    (v : Fin n → Fin d) (A : Finset (Fin n)) :
    ∀ x y, R x y → y ∈ low R v A → x ∈ low R v A := by
  intro x y hxy hy
  simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  rcases hy with ⟨i, hi, hyi⟩
  exact ⟨i, hi, htrans x y (v i) hxy hyi⟩

lemma high_is_ideal {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k)
    (v : Fin n → Fin d) (A : Finset (Fin n)) :
    ∀ x y, R x y → y ∈ high R v A → x ∈ high R v A := by
  intro x y hxy hy
  simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  intro i hi hix
  exact hy i hi (htrans (v i) x y hix hxy)

lemma low_trace {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (hrefl : ∀ i, R i i) (v : Fin n → Fin d) (hanti : ∀ i j, R (v i) (v j) → i = j)
    (A : Finset (Fin n)) (i : Fin n) :
    v i ∈ low R v A ↔ i ∈ A := by
  simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, hij⟩
    have := hanti i j hij
    subst this
    exact hj
  · intro hi
    exact ⟨i, hi, hrefl (v i)⟩

lemma high_trace {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (hrefl : ∀ i, R i i) (v : Fin n → Fin d) (hanti : ∀ i j, R (v i) (v j) → i = j)
    (A : Finset (Fin n)) (i : Fin n) :
    v i ∈ high R v A ↔ i ∈ A := by
  simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_contra hi
    exact h i hi (hrefl (v i))
  · intro hi j hj hji
    have := hanti j i hji
    subst this
    exact hj hi

lemma low_subset_high {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k)
    (v : Fin n → Fin d) (hanti : ∀ i j, R (v i) (v j) → i = j)
    (A : Finset (Fin n)) :
    low R v A ⊆ high R v A := by
  intro x hx
  simp only [low, high, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨i, hi, hxi⟩
  intro j hj hjx
  have := hanti j i (htrans (v j) x (v i) hjx hxi)
  subst this
  exact hj hi

lemma low_mono {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (v : Fin n → Fin d) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    low R v A ⊆ low R v B := by
  intro x hx
  simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  rcases hx with ⟨i, hi, hxi⟩
  exact ⟨i, hAB hi, hxi⟩

lemma high_mono {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (v : Fin n → Fin d) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    high R v A ⊆ high R v B := by
  intro x hx
  simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro i hi
  exact hx i (fun hA => hi (hAB hA))

lemma mem_between_iff {d n : Nat} (R : Fin d → Fin d → Prop) [DecidableRel R]
    (hrefl : ∀ i, R i i)
    (v : Fin n → Fin d)
    (A : Finset (Fin n)) (T : Finset (Fin d))
    (hT : ∀ i j, R i j → j ∈ T → i ∈ T) :
    (∀ i, v i ∈ T ↔ i ∈ A) ↔ (low R v A ⊆ T ∧ T ⊆ high R v A) := by
  constructor
  · intro htr
    constructor
    · intro x hx
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨i, hi, hxi⟩
      exact hT x (v i) hxi ((htr i).mpr hi)
    · intro x hx
      simp only [high, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi hix
      exact hi ((htr i).mp (hT (v i) x hix hx))
  · rintro ⟨hL, hU⟩ i
    constructor
    · intro hvi
      have h := hU hvi
      simp only [high, Finset.mem_filter, Finset.mem_univ, true_and] at h
      by_contra hi
      exact h i hi (hrefl (v i))
    · intro hi
      apply hL
      simp only [low, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, hrefl (v i)⟩

end PEqualNP.Outside.L_lib_2653

theorem PEqualNP.Outside.L_lib_2653 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let order := fun (d : Nat) (R : Fin d → Fin d → Prop) =>
    (∀ i, R i i) ∧ (∀ i j k, R i j → R j k → R i k) ∧
    (∀ i j, R i j → R j i → i = j)
  let ideals := fun (d : Nat) (R : Fin d → Fin d → Prop) =>
    (Finset.univ : Finset (Finset (Fin d))).filter
      (fun T => ∀ i j, R i j → j ∈ T → i ∈ T)
  ∀ (d n : Nat) (R : Fin d → Fin d → Prop) (v : Fin n → Fin d),
    order d R → Function.Injective v → (∀ i j, R (v i) (v j) → i = j) →
    let Mask := Finset (Fin n)
    let N := fun (A : Mask) => ((ideals d R).filter
      (fun T => (Finset.univ.filter (fun i => v i ∈ T)) = A)).card
    ∀ (X : Mask) (Q : Finset Mask),
      (∀ A ∈ Q, A ⊆ X) →
      (∀ A ∈ Q, ∃ K : Mask, K ⊆ A ∧ N K = 1) →
      (∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → ∃ K : Mask, A ∩ B ⊆ K ∧ N K = 1) →
      Q.prod N ≤ N X) := by
  dsimp only
  intro d n R v hord hv_inj hanti X Q hQX hbelow hinter
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  rcases hord with ⟨hrefl, htrans, hasym⟩
  let ideals := (Finset.univ : Finset (Finset (Fin d))).filter
    (fun T => ∀ i j, R i j → j ∈ T → i ∈ T)
  let fiber := fun (A : Finset (Fin n)) =>
    ideals.filter (fun T => (Finset.univ.filter (fun i => v i ∈ T)) = A)
  have hlow_mem : ∀ A, PEqualNP.Outside.L_lib_2653.low R v A ∈ fiber A := by
    intro A
    simp only [fiber, ideals, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨PEqualNP.Outside.L_lib_2653.low_is_ideal R htrans v A, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_2653.low_trace R hrefl v hanti A i
  have hhigh_mem : ∀ A, PEqualNP.Outside.L_lib_2653.high R v A ∈ fiber A := by
    intro A
    simp only [fiber, ideals, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨PEqualNP.Outside.L_lib_2653.high_is_ideal R htrans v A, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact PEqualNP.Outside.L_lib_2653.high_trace R hrefl v hanti A i
  have hfiber_iff : ∀ A T, T ∈ fiber A →
      (∀ i j, R i j → j ∈ T → i ∈ T) ∧
      PEqualNP.Outside.L_lib_2653.low R v A ⊆ T ∧
      T ⊆ PEqualNP.Outside.L_lib_2653.high R v A := by
    intro A T hmem
    simp only [fiber, ideals, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have htr : ∀ i, v i ∈ T ↔ i ∈ A := by
      intro i
      have := Finset.ext_iff.mp hmem.2 i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    have hbet := (PEqualNP.Outside.L_lib_2653.mem_between_iff R hrefl v A T hmem.1).mp htr
    exact ⟨hmem.1, hbet.1, hbet.2⟩
  have hcard_one : ∀ K, (fiber K).card = 1 →
      PEqualNP.Outside.L_lib_2653.low R v K = PEqualNP.Outside.L_lib_2653.high R v K := by
    intro K hK
    rcases Finset.card_eq_one.mp hK with ⟨T0, hT0⟩
    have hL : PEqualNP.Outside.L_lib_2653.low R v K = T0 := by
      have := hlow_mem K
      rw [hT0, Finset.mem_singleton] at this
      exact this
    have hU : PEqualNP.Outside.L_lib_2653.high R v K = T0 := by
      have := hhigh_mem K
      rw [hT0, Finset.mem_singleton] at this
      exact this
    exact hL.trans hU.symm
  let D := fun (A : Finset (Fin n)) =>
    PEqualNP.Outside.L_lib_2653.high R v A \ PEqualNP.Outside.L_lib_2653.low R v A
  have hD_above : ∀ A ∈ Q, ∀ x ∈ D A, ∃ i ∈ A, R (v i) x := by
    intro A hA x hx
    rcases hbelow A hA with ⟨K, hKA, hNK⟩
    have hLU := hcard_one K hNK
    simp only [D, Finset.mem_sdiff] at hx
    have hxU : x ∈ PEqualNP.Outside.L_lib_2653.high R v A := hx.1
    have hxnotL : x ∉ PEqualNP.Outside.L_lib_2653.low R v A := hx.2
    have hxnotLK : x ∉ PEqualNP.Outside.L_lib_2653.low R v K :=
      fun h => hxnotL (PEqualNP.Outside.L_lib_2653.low_mono R v hKA h)
    rw [hLU] at hxnotLK
    simp only [PEqualNP.Outside.L_lib_2653.high, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, Classical.not_not] at hxnotLK
    rcases hxnotLK with ⟨i, hiK, hix⟩
    have hiA : i ∈ A := by
      by_contra hiA
      simp only [PEqualNP.Outside.L_lib_2653.high, Finset.mem_filter, Finset.mem_univ, true_and] at hxU
      exact hxU i hiA hix
    exact ⟨i, hiA, hix⟩
  have hD_disj : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint (D A) (D B) := by
    intro A hA B hB hne
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases hinter A hA B hB hne with ⟨K, hABK, hNK⟩
    have hLU := hcard_one K hNK
    rcases hD_above A hA x hxA with ⟨i, hiA, hix⟩
    have hxUA : x ∈ PEqualNP.Outside.L_lib_2653.high R v A := (Finset.mem_sdiff.mp hxA).1
    have hxLA : x ∉ PEqualNP.Outside.L_lib_2653.low R v A := (Finset.mem_sdiff.mp hxA).2
    have hxUB : x ∈ PEqualNP.Outside.L_lib_2653.high R v B := (Finset.mem_sdiff.mp hxB).1
    have hxUK : x ∈ PEqualNP.Outside.L_lib_2653.high R v K := by
      simp only [PEqualNP.Outside.L_lib_2653.high, Finset.mem_filter, Finset.mem_univ, true_and] at hxUA hxUB ⊢
      intro j hjK
      by_cases hjA : j ∈ A
      · have hjB : j ∉ B := fun hB' => hjK (hABK (Finset.mem_inter.mpr ⟨hjA, hB'⟩))
        exact hxUB j hjB
      · exact hxUA j hjA
    rw [← hLU] at hxUK
    simp only [PEqualNP.Outside.L_lib_2653.low, Finset.mem_filter, Finset.mem_univ, true_and] at hxUK
    rcases hxUK with ⟨j, _, hxj⟩
    have hij : i = j := hanti i j (htrans (v i) x (v j) hix hxj)
    subst hij
    have hxeq : x = v i := hasym x (v i) hxj hix
    subst hxeq
    apply hxLA
    simp only [PEqualNP.Outside.L_lib_2653.low, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hiA, hrefl (v i)⟩
  have hD_sub_X : ∀ A ∈ Q, D A ⊆ PEqualNP.Outside.L_lib_2653.high R v X \ PEqualNP.Outside.L_lib_2653.low R v X := by
    intro A hA x hx
    rw [Finset.mem_sdiff]
    constructor
    · exact PEqualNP.Outside.L_lib_2653.high_mono R v (hQX A hA) (Finset.mem_sdiff.mp hx).1
    · intro hxLX
      rcases hD_above A hA x hx with ⟨i, hiA, hix⟩
      simp only [PEqualNP.Outside.L_lib_2653.low, Finset.mem_filter, Finset.mem_univ, true_and] at hxLX
      rcases hxLX with ⟨j, _, hxj⟩
      have hij : i = j := hanti i j (htrans (v i) x (v j) hix hxj)
      subst hij
      have hxeq : x = v i := hasym x (v i) hxj hix
      subst hxeq
      apply (Finset.mem_sdiff.mp hx).2
      simp only [PEqualNP.Outside.L_lib_2653.low, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hiA, hrefl (v i)⟩
  let Φ : (∀ A : ↥Q, ↥(fiber A.1)) → ↥(fiber X) := fun f =>
    ⟨PEqualNP.Outside.L_lib_2653.low R v X ∪
      Finset.univ.biUnion (fun A : ↥Q => (f A).1 \ PEqualNP.Outside.L_lib_2653.low R v A.1), by
      have hf_mem : ∀ A : ↥Q,
          (∀ y z, R y z → z ∈ (f A).1 → y ∈ (f A).1) ∧
          PEqualNP.Outside.L_lib_2653.low R v A.1 ⊆ (f A).1 ∧
          (f A).1 ⊆ PEqualNP.Outside.L_lib_2653.high R v A.1 :=
        fun A => hfiber_iff A.1 (f A).1 (f A).2
      have h_ideal : ∀ y z, R y z →
          z ∈ PEqualNP.Outside.L_lib_2653.low R v X ∪
            Finset.univ.biUnion (fun A : ↥Q => (f A).1 \ PEqualNP.Outside.L_lib_2653.low R v A.1) →
          y ∈ PEqualNP.Outside.L_lib_2653.low R v X ∪
            Finset.univ.biUnion (fun A : ↥Q => (f A).1 \ PEqualNP.Outside.L_lib_2653.low R v A.1) := by
        intro y z hyz hz
        rw [Finset.mem_union] at hz ⊢
        rcases hz with hzL | hzU
        · left
          exact PEqualNP.Outside.L_lib_2653.low_is_ideal R htrans v X y z hyz hzL
        · rw [Finset.mem_biUnion] at hzU
          rcases hzU with ⟨A, _, hzA⟩
          have hzT : z ∈ (f A).1 := (Finset.mem_sdiff.mp hzA).1
          have hyT : y ∈ (f A).1 := (hf_mem A).1 y z hyz hzT
          by_cases hyL : y ∈ PEqualNP.Outside.L_lib_2653.low R v A.1
          · left
            exact PEqualNP.Outside.L_lib_2653.low_mono R v (hQX A.1 A.2) hyL
          · right
            rw [Finset.mem_biUnion]
            exact ⟨A, Finset.mem_univ A, Finset.mem_sdiff.mpr ⟨hyT, hyL⟩⟩
      have h_sub_U : PEqualNP.Outside.L_lib_2653.low R v X ∪
          Finset.univ.biUnion (fun A : ↥Q => (f A).1 \ PEqualNP.Outside.L_lib_2653.low R v A.1) ⊆
          PEqualNP.Outside.L_lib_2653.high R v X := by
        intro x hx
        rw [Finset.mem_union] at hx
        rcases hx with hxL | hxU
        · exact PEqualNP.Outside.L_lib_2653.low_subset_high R htrans v hanti X hxL
        · rw [Finset.mem_biUnion] at hxU
          rcases hxU with ⟨A, _, hxA⟩
          have hxDA : x ∈ D A.1 :=
            Finset.mem_sdiff.mpr ⟨(hf_mem A).2.2 (Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxA).2⟩
          exact (Finset.mem_sdiff.mp (hD_sub_X A.1 A.2 hxDA)).1
      simp only [fiber, ideals, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h_ideal, ?_⟩
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (PEqualNP.Outside.L_lib_2653.mem_between_iff R hrefl v X _ h_ideal).mpr
        ⟨Finset.subset_union_left, h_sub_U⟩ i⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f g hfg
    have hval : (Φ f).1 = (Φ g).1 := congrArg Subtype.val hfg
    funext A
    apply Subtype.ext
    have hf_mem := (hfiber_iff A.1 (f A).1 (f A).2).2
    have hg_mem := (hfiber_iff A.1 (g A).1 (g A).2).2
    have hrec : ∀ (h : ∀ B : ↥Q, ↥(fiber B.1)),
        (∀ B : ↥Q, (h B).1 ⊆ PEqualNP.Outside.L_lib_2653.high R v B.1) →
        ∀ x, x ∈ (Φ h).1 ∧ x ∈ D A.1 ↔ x ∈ (h A).1 \ PEqualNP.Outside.L_lib_2653.low R v A.1 := by
      intro h hh x
      constructor
      · rintro ⟨hxΦ, hxDA⟩
        have hxnotLX : x ∉ PEqualNP.Outside.L_lib_2653.low R v X :=
          (Finset.mem_sdiff.mp (hD_sub_X A.1 A.2 hxDA)).2
        simp only [Φ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hxΦ
        rcases hxΦ with hxLX | ⟨B, hxB⟩
        · exact absurd hxLX hxnotLX
        · have hxDB : x ∈ D B.1 :=
            Finset.mem_sdiff.mpr ⟨hh B (Finset.mem_sdiff.mp hxB).1, (Finset.mem_sdiff.mp hxB).2⟩
          by_cases hAB : A.1 = B.1
          · have : A = B := Subtype.ext hAB
            subst this
            exact hxB
          · exact absurd hxDB (Finset.disjoint_left.mp (hD_disj A.1 A.2 B.1 B.2 hAB) hxDA)
      · intro hxA
        have hxDA : x ∈ D A.1 :=
          Finset.mem_sdiff.mpr ⟨hh A (Finset.mem_sdiff.mp hxA).1, (Finset.mem_sdiff.mp hxA).2⟩
        refine ⟨?_, hxDA⟩
        simp only [Φ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        right
        exact ⟨A, hxA⟩
    have hf_sub : ∀ B : ↥Q, (f B).1 ⊆ PEqualNP.Outside.L_lib_2653.high R v B.1 :=
      fun B => (hfiber_iff B.1 (f B).1 (f B).2).2.2
    have hg_sub : ∀ B : ↥Q, (g B).1 ⊆ PEqualNP.Outside.L_lib_2653.high R v B.1 :=
      fun B => (hfiber_iff B.1 (g B).1 (g B).2).2.2
    ext x
    by_cases hxL : x ∈ PEqualNP.Outside.L_lib_2653.low R v A.1
    · exact ⟨fun _ => hg_mem.1 hxL, fun _ => hf_mem.1 hxL⟩
    · have h1 := hrec f hf_sub x
      have h2 := hrec g hg_sub x
      rw [hval] at h1
      have hiff := h1.symm.trans h2
      simp only [Finset.mem_sdiff, hxL, not_false_eq_true, and_true] at hiff
      exact hiff
  have hle := Fintype.card_le_of_injective Φ hΦ_inj
  simp only [Fintype.card_pi, Fintype.card_coe] at hle
  have hprod : Q.prod (fun A => (fiber A).card) = ∏ A : ↥Q, (fiber A.1).card :=
    (Finset.prod_coe_sort Q (fun A => (fiber A).card)).symm
  show Q.prod (fun A => (fiber A).card) ≤ (fiber X).card
  rw [hprod]
  exact hle
