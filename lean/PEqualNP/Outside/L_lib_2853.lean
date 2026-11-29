import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_lib_2853

lemma perm_miss_step {t : Nat} (ht : 0 < t) (B : Finset (Fin (16 * t))) (hB : B.card = 15 * t)
    (S : Finset (Fin (16 * t))) (hS : S.card < t) (x : Fin (16 * t)) (hx : x ∉ S) :
    16 * (Finset.univ.filter (fun π : Equiv.Perm (Fin (16 * t)) => ∀ v ∈ insert x S, π v ∈ B)).card ≤
    15 * (Finset.univ.filter (fun π : Equiv.Perm (Fin (16 * t)) => ∀ v ∈ S, π v ∈ B)).card := by
  classical
  let V := Fin (16 * t)
  let GoodS : Finset (Equiv.Perm V) := Finset.univ.filter (fun π => ∀ v ∈ S, π v ∈ B)
  let GoodSx : Finset (Equiv.Perm V) := Finset.univ.filter (fun π => ∀ v ∈ insert x S, π v ∈ B)
  let Rem : Finset V := Finset.univ \ S
  have hRem_card : Rem.card = 16 * t - S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have h2 : (Finset.univ : Finset V).card = 16 * t := by simp [V]
    change Rem.card + S.card = (Finset.univ : Finset V).card at h1
    omega
  let Pairs : Finset (Equiv.Perm V × V) :=
    (GoodS ×ˢ Rem).filter (fun p => p.1 p.2 ∈ B)
  have hcount1 : Pairs.card = (15 * t - S.card) * GoodS.card := by
    have hbi : Pairs = GoodS.biUnion (fun π => (Rem.filter (fun z => π z ∈ B)).map
        ⟨fun z => (π, z), fun _ _ h => by injection h⟩) := by
      ext ⟨π, z⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hπ, hz⟩, hB'⟩
        exact ⟨π, hπ, z, ⟨hz, hB'⟩, rfl⟩
      · rintro ⟨π', hπ', z', ⟨hz', hB'⟩, heq⟩
        injection heq with h1 h2; subst h1; subst h2
        exact ⟨⟨hπ', hz'⟩, hB'⟩
    rw [hbi, Finset.card_biUnion]
    · have hfiber : ∀ π ∈ GoodS, ((Rem.filter (fun z => π z ∈ B)).map
          ⟨fun z => (π, z), fun _ _ h => by injection h⟩).card = 15 * t - S.card := by
        intro π hπ
        rw [Finset.card_map]
        have hπS : ∀ v ∈ S, π v ∈ B := (Finset.mem_filter.mp hπ).2
        have himg_sub : S.image π ⊆ B := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
          exact hπS v hv
        have himg_eq : (Rem.filter (fun z => π z ∈ B)).image π = B \ S.image π := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff, Rem, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨z, ⟨hzS, hπz⟩, rfl⟩
            refine ⟨hπz, ?_⟩
            rintro ⟨v, hvS, hveq⟩
            exact hzS (π.injective hveq ▸ hvS)
          · rintro ⟨hyB, hyni⟩
            refine ⟨π.symm y, ⟨?_, by simpa using hyB⟩, by simp⟩
            intro hmem
            exact hyni ⟨π.symm y, hmem, by simp⟩
        have hcard1 : ((Rem.filter (fun z => π z ∈ B)).image π).card = (Rem.filter (fun z => π z ∈ B)).card :=
          Finset.card_image_of_injective _ π.injective
        have hcard2 : (S.image π).card = S.card := Finset.card_image_of_injective _ π.injective
        have hcard3 := Finset.card_sdiff_add_card_eq_card himg_sub
        rw [← hcard1, himg_eq]
        omega
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
    · intro π1 _ π2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h2'⟩
      exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
  have hcount2 : Pairs.card = (16 * t - S.card) * GoodSx.card := by
    have hbi : Pairs = Rem.biUnion (fun z => (GoodS.filter (fun π => π z ∈ B)).map
        ⟨fun π => (π, z), fun _ _ h => by injection h⟩) := by
      ext ⟨π, z⟩
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨hπ, hz⟩, hB'⟩
        exact ⟨z, hz, π, ⟨hπ, hB'⟩, rfl⟩
      · rintro ⟨z', hz', π', ⟨hπ', hB'⟩, heq⟩
        injection heq with h1 h2; subst h1; subst h2
        exact ⟨⟨hπ', hz'⟩, hB'⟩
    rw [hbi, Finset.card_biUnion]
    · have hfiber : ∀ z ∈ Rem, ((GoodS.filter (fun π => π z ∈ B)).map
          ⟨fun π => (π, z), fun _ _ h => by injection h⟩).card = GoodSx.card := by
        intro z hz
        rw [Finset.card_map]
        have hzS : z ∉ S := (Finset.mem_sdiff.mp hz).2
        apply Finset.card_bij (fun π _ => π * Equiv.swap x z)
        · intro π hπ
          obtain ⟨hπS, hπz⟩ := Finset.mem_filter.mp hπ
          have hπS' : ∀ v ∈ S, π v ∈ B := (Finset.mem_filter.mp hπS).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hvS
          · simp [hπz]
          · have hvx : v ≠ x := fun h => hx (h ▸ hvS)
            have hvz : v ≠ z := fun h => hzS (h ▸ hvS)
            simp [Equiv.swap_apply_of_ne_of_ne hvx hvz, hπS' v hvS]
        · intro π1 _ π2 _ heq
          exact mul_right_cancel heq
        · intro π' hπ'
          have hπ'S : ∀ v ∈ insert x S, π' v ∈ B := (Finset.mem_filter.mp hπ').2
          refine ⟨π' * Equiv.swap x z, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro v hvS
              have hvx : v ≠ x := fun h => hx (h ▸ hvS)
              have hvz : v ≠ z := fun h => hzS (h ▸ hvS)
              simp [Equiv.swap_apply_of_ne_of_ne hvx hvz, hπ'S v (Finset.mem_insert_of_mem hvS)]
            · simp [hπ'S x (Finset.mem_insert_self _ _)]
          · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Nat.nsmul_eq_mul, hRem_card]
    · intro z1 _ z2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_map.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_map.mp h2 with ⟨_, _, h2'⟩
      exact hne ((congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm)
  have heq : (16 * t - S.card) * GoodSx.card = (15 * t - S.card) * GoodS.card :=
    hcount2.symm.trans hcount1
  have h1 : (16 * t - S.card) * (16 * GoodSx.card) = 16 * (15 * t - S.card) * GoodS.card := by
    calc (16 * t - S.card) * (16 * GoodSx.card)
        = 16 * ((16 * t - S.card) * GoodSx.card) := by ring
      _ = 16 * ((15 * t - S.card) * GoodS.card) := by rw [heq]
      _ = 16 * (15 * t - S.card) * GoodS.card := by ring
  have h2 : 16 * (15 * t - S.card) ≤ 15 * (16 * t - S.card) := by omega
  have h3 : (16 * t - S.card) * (16 * GoodSx.card) ≤ (16 * t - S.card) * (15 * GoodS.card) := by
    calc (16 * t - S.card) * (16 * GoodSx.card)
        = 16 * (15 * t - S.card) * GoodS.card := h1
      _ ≤ 15 * (16 * t - S.card) * GoodS.card := Nat.mul_le_mul_right _ h2
      _ = (16 * t - S.card) * (15 * GoodS.card) := by ring
  have hpos : 0 < 16 * t - S.card := by omega
  exact Nat.le_of_mul_le_mul_left h3 hpos

lemma perm_miss_bound {t : Nat} (ht : 0 < t) (S T : Finset (Fin (16 * t)))
    (hS : S.card = t) (hT : T.card = t) :
    16 ^ t * (Finset.univ.filter (fun π : Equiv.Perm (Fin (16 * t)) => ∀ v ∈ S, π v ∉ T)).card ≤
    15 ^ t * Fintype.card (Equiv.Perm (Fin (16 * t))) := by
  classical
  let V := Fin (16 * t)
  let B : Finset V := Finset.univ \ T
  have hB : B.card = 15 * t := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    have h2 : (Finset.univ : Finset V).card = 16 * t := by simp [V]
    change B.card + T.card = (Finset.univ : Finset V).card at h1
    omega
  have hind : ∀ S0 : Finset V, S0.card ≤ t →
      16 ^ S0.card * (Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ S0, π v ∈ B)).card ≤
      15 ^ S0.card * Fintype.card (Equiv.Perm V) := by
    intro S0
    induction S0 using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert x S' hx ih =>
      intro hle
      rw [Finset.card_insert_of_notMem hx] at hle ⊢
      have hlt : S'.card < t := by omega
      have hstep := perm_miss_step ht B hB S' hlt x hx
      have hih := ih (by omega)
      calc 16 ^ (S'.card + 1) * (Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ insert x S', π v ∈ B)).card
          = 16 ^ S'.card * (16 * (Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ insert x S', π v ∈ B)).card) := by
              rw [pow_succ]; ring
        _ ≤ 16 ^ S'.card * (15 * (Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ S', π v ∈ B)).card) :=
              Nat.mul_le_mul_left _ hstep
        _ = 15 * (16 ^ S'.card * (Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ S', π v ∈ B)).card) := by ring
        _ ≤ 15 * (15 ^ S'.card * Fintype.card (Equiv.Perm V)) := Nat.mul_le_mul_left _ hih
        _ = 15 ^ (S'.card + 1) * Fintype.card (Equiv.Perm V) := by rw [pow_succ]; ring
  have hres := hind S (le_of_eq hS)
  rw [hS] at hres
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ S, π v ∉ T) =
      Finset.univ.filter (fun π : Equiv.Perm V => ∀ v ∈ S, π v ∈ B) := by
    ext π; simp [B]
  rw [hfilt]
  exact hres

lemma const_ineq : 4 * 15 ^ 32 < 16 ^ 32 := by decide

lemma exists_hitting_perms_gen {t m : Nat} (ht : 0 < t)
    (hpow_lt : 4 ^ (16 * t) * 15 ^ (m * t) < 16 ^ (m * t)) :
    ∃ p : Fin m → Equiv.Perm (Fin (16 * t)),
      ∀ S T : Finset (Fin (16 * t)), S.card = t → T.card = t →
        ∃ i : Fin m, ∃ v ∈ S, p i v ∈ T := by
  classical
  let V := Fin (16 * t)
  let I := Fin m
  let P := Equiv.Perm V
  let All := (Finset.univ : Finset (I → P))
  let BadPair (S T : Finset V) : Finset (I → P) :=
    All.filter (fun p => ∀ i : I, ∀ v ∈ S, p i v ∉ T)
  have hbad_card : ∀ S T : Finset V, S.card = t → T.card = t →
      16 ^ (m * t) * (BadPair S T).card ≤ 15 ^ (m * t) * All.card := by
    intro S T hS hT
    let G1 : Finset P := Finset.univ.filter (fun π : P => ∀ v ∈ S, π v ∉ T)
    have hprod : (BadPair S T).card = G1.card ^ m := by
      have heq : BadPair S T = Fintype.piFinset (fun _ : I => G1) := by
        ext p
        simp [BadPair, All, G1, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
      simp [I]
    have hAll : All.card = (Fintype.card P) ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [hprod, hAll]
    have h1 := perm_miss_bound ht S T hS hT
    have hpow := Nat.pow_le_pow_left h1 m
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hpow
    have hcomm : t * m = m * t := mul_comm t m
    rw [hcomm] at hpow
    exact hpow
  let Rects : Finset (Finset V × Finset V) :=
    (Finset.powersetCard t (Finset.univ : Finset V)) ×ˢ (Finset.powersetCard t (Finset.univ : Finset V))
  have hRects_le : Rects.card ≤ 4 ^ (16 * t) := by
    have h1 : (Finset.powersetCard t (Finset.univ : Finset V)).card ≤ (Finset.univ : Finset (Finset V)).card :=
      Finset.card_le_univ _
    have h2 : (Finset.univ : Finset (Finset V)).card = 2 ^ (16 * t) := by
      simp [V, Fintype.card_finset]
    calc Rects.card
        = (Finset.powersetCard t (Finset.univ : Finset V)).card *
          (Finset.powersetCard t (Finset.univ : Finset V)).card := Finset.card_product _ _
      _ ≤ 2 ^ (16 * t) * 2 ^ (16 * t) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 ^ (16 * t) := by
          rw [← mul_pow]
          rfl
  let BadAll : Finset (I → P) := Rects.biUnion (fun st => BadPair st.1 st.2)
  have hBadAll_lt : BadAll.card < All.card := by
    have h1 : BadAll.card ≤ Rects.sum (fun st => (BadPair st.1 st.2).card) := Finset.card_biUnion_le
    have h2 : 16 ^ (m * t) * BadAll.card ≤ Rects.card * (15 ^ (m * t) * All.card) := by
      calc 16 ^ (m * t) * BadAll.card
          ≤ 16 ^ (m * t) * Rects.sum (fun st => (BadPair st.1 st.2).card) := Nat.mul_le_mul_left _ h1
        _ = Rects.sum (fun st => 16 ^ (m * t) * (BadPair st.1 st.2).card) := Finset.mul_sum _ _ _
        _ ≤ Rects.sum (fun _ => 15 ^ (m * t) * All.card) := by
            apply Finset.sum_le_sum
            intro ⟨S, T⟩ hst
            have hS := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hst).1).2
            have hT := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hst).2).2
            exact hbad_card S T hS hT
        _ = Rects.card * (15 ^ (m * t) * All.card) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    have hAll_pos : 0 < All.card := by
      rw [Finset.card_pos]
      exact ⟨fun _ => Equiv.refl _, Finset.mem_univ _⟩
    have hstrict : 16 ^ (m * t) * BadAll.card < 16 ^ (m * t) * All.card := by
      calc 16 ^ (m * t) * BadAll.card
          ≤ Rects.card * (15 ^ (m * t) * All.card) := h2
        _ ≤ 4 ^ (16 * t) * (15 ^ (m * t) * All.card) := Nat.mul_le_mul_right _ hRects_le
        _ = (4 ^ (16 * t) * 15 ^ (m * t)) * All.card := by ring
        _ < 16 ^ (m * t) * All.card := Nat.mul_lt_mul_of_pos_right hpow_lt hAll_pos
    exact Nat.lt_of_mul_lt_mul_left hstrict
  have hne : (All \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : All ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨p, hp⟩ := hne
  have hp_not : p ∉ BadAll := (Finset.mem_sdiff.mp hp).2
  refine ⟨p, ?_⟩
  intro S T hS hT
  by_contra hnone
  push Not at hnone
  apply hp_not
  rw [Finset.mem_biUnion]
  refine ⟨(S, T), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT⟩⟩, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩

lemma pow_lt_512 (t : Nat) (ht : 0 < t) : 4 ^ (16 * t) * 15 ^ (512 * t) < 16 ^ (512 * t) := by
  have hbase : 4 * 15 ^ 32 < 16 ^ 32 := const_ineq
  have hpow1 : (4 * 15 ^ 32) ^ (16 * t) < (16 ^ 32) ^ (16 * t) :=
    Nat.pow_lt_pow_left hbase (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow1
  have h512 : 32 * (16 * t) = 512 * t := by ring
  rw [h512] at hpow1
  exact hpow1

theorem main_proof_gen (t m : Nat) (ht : 0 < t) (hm : m = 512) :
    let V := Fin (16 * t)
    let I := Fin m
    let E := I × V
    let K := V ⊕ E
    ∃ p : I → Equiv.Perm V,
      let ok := fun D : Finset K => ∀ e : E, Sum.inr e ∈ D →
        Sum.inl e.2 ∉ D ∧ Sum.inl (p e.1 e.2) ∉ D
      ∀ A : Finset K, Fintype.card K ≤ 3 * A.card → Fintype.card K ≤ 3 * (Fintype.card K - A.card) →
        ∃ left right : Fin t → K,
          Function.Injective left ∧ Function.Injective right ∧
          (∀ i, left i ∈ A ∧ right i ∉ A) ∧
          ∀ X Y : Finset (Fin t), ok (X.image left ∪ Y.image right) ↔ Disjoint X Y := by
  classical
  intro V I E K
  obtain ⟨p, hp⟩ := exists_hitting_perms_gen ht (hm ▸ pow_lt_512 t ht)
  refine ⟨p, ?_⟩
  intro ok A hA_lb hAc_lb
  have hK_card : Fintype.card K = 513 * (16 * t) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
    ring
  let cross (e : E) : Prop :=
    (Sum.inr e ∈ A ∧ (Sum.inl e.2 ∉ A ∨ Sum.inl (p e.1 e.2) ∉ A)) ∨
    (Sum.inr e ∉ A ∧ (Sum.inl e.2 ∈ A ∨ Sum.inl (p e.1 e.2) ∈ A))
  let endpoints (e : E) : Finset V := {e.2, p e.1 e.2}
  let GoodPack (M : Finset E) : Prop :=
    (∀ e ∈ M, cross e) ∧
    (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint (endpoints e1) (endpoints e2))
  let AllPacks : Finset (Finset E) := Finset.univ.filter GoodPack
  have hemp_pack : GoodPack ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _)⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image AllPacks Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemp_pack⟩⟩
  have hM_good : GoodPack M := (Finset.mem_filter.mp hM_mem).2
  have hM_ge : t ≤ M.card := by
    by_contra hlt
    push Not at hlt
    let Used : Finset V := M.biUnion endpoints
    have hUsed_le : Used.card ≤ 2 * M.card := by
      calc Used.card
          ≤ M.sum (fun e => (endpoints e).card) := Finset.card_biUnion_le
        _ ≤ M.sum (fun _ => 2) := Finset.sum_le_sum (fun e _ => Finset.card_le_two)
        _ = 2 * M.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
    have hno_free_cross : ∀ e : E, e.2 ∉ Used → p e.1 e.2 ∉ Used → ¬ cross e := by
      intro e h1 h2 hc
      have he_notM : e ∉ M := by
        intro hmem
        exact h1 (Finset.mem_biUnion.mpr ⟨e, hmem, Finset.mem_insert_self _ _⟩)
      have hpack' : GoodPack (insert e M) := by
        refine ⟨?_, ?_⟩
        · intro e' he'
          rcases Finset.mem_insert.mp he' with rfl | he'M
          · exact hc
          · exact hM_good.1 e' he'M
        · intro e1 he1 e2 he2 hne
          rcases Finset.mem_insert.mp he1 with rfl | he1M <;> rcases Finset.mem_insert.mp he2 with rfl | he2M
          · exact absurd rfl hne
          · rw [Finset.disjoint_left]
            intro v hv1 hv2
            have hvU : v ∈ Used := Finset.mem_biUnion.mpr ⟨e2, he2M, hv2⟩
            simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hv1
            rcases hv1 with rfl | rfl
            · exact h1 hvU
            · exact h2 hvU
          · rw [Finset.disjoint_right]
            intro v hv2 hv1
            have hvU : v ∈ Used := Finset.mem_biUnion.mpr ⟨e1, he1M, hv1⟩
            simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hv2
            rcases hv2 with rfl | rfl
            · exact h1 hvU
            · exact h2 hvU
          · exact hM_good.2 e1 he1M e2 he2M hne
      have hle := hM_max (insert e M) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpack'⟩)
      rw [Finset.card_insert_of_notMem he_notM] at hle
      omega
    let Vin : Finset V := (Finset.univ \ Used).filter (fun v => Sum.inl v ∈ A)
    let Vout : Finset V := (Finset.univ \ Used).filter (fun v => Sum.inl v ∉ A)
    have hnot_both : ¬ (t ≤ Vin.card ∧ t ≤ Vout.card) := by
      rintro ⟨hin, hout⟩
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hin
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hout
      obtain ⟨i, v, hvS, hpvT⟩ := hp S T hScard hTcard
      have hv_in := hSsub hvS
      have hpv_out := hTsub hpvT
      have hv_nU : v ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv_in).1).2
      have hpv_nU : p i v ∉ Used := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpv_out).1).2
      have hvA : Sum.inl v ∈ A := (Finset.mem_filter.mp hv_in).2
      have hpvA : Sum.inl (p i v) ∉ A := (Finset.mem_filter.mp hpv_out).2
      apply hno_free_cross (i, v) hv_nU hpv_nU
      by_cases heA : Sum.inr (i, v) ∈ A
      · exact Or.inl ⟨heA, Or.inr hpvA⟩
      · exact Or.inr ⟨heA, Or.inl hvA⟩
    have hbound_side : ∀ (S_side : Finset K) (V_side : Finset V),
        (∀ v : V, Sum.inl v ∈ S_side → v ∈ Used ∨ v ∈ V_side) →
        (∀ e : E, Sum.inr e ∈ S_side → e.2 ∈ Used ∨ p e.1 e.2 ∈ Used ∨ e.2 ∈ V_side) →
        V_side.card < t → 3 * S_side.card < Fintype.card K := by
      intro S_side V_side hV_cov hE_cov hVlt
      let embV : V ↪ K := ⟨Sum.inl, Sum.inl_injective⟩
      let embE : E ↪ K := ⟨Sum.inr, Sum.inr_injective⟩
      let BadE : Finset E := Finset.univ.biUnion (fun i : I =>
        (Used ∪ Used.image (p i).symm ∪ V_side).map ⟨fun v => (i, v), fun _ _ h => by injection h⟩)
      have hSsub : S_side ⊆ (Used ∪ V_side).map embV ∪ BadE.map embE := by
        intro x hx
        rcases x with v | ⟨i, v⟩
        · apply Finset.mem_union_left
          exact Finset.mem_map.mpr ⟨v, Finset.mem_union.mpr (hV_cov v hx), rfl⟩
        · apply Finset.mem_union_right
          refine Finset.mem_map.mpr ⟨(i, v), ?_, rfl⟩
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ _, Finset.mem_map.mpr ⟨v, ?_, rfl⟩⟩
          rcases hE_cov (i, v) hx with h1 | h2 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
          · apply Finset.mem_union_left
            apply Finset.mem_union_right
            exact Finset.mem_image.mpr ⟨p i v, h2, by simp⟩
          · exact Finset.mem_union_right _ h3
      have hBadE_card : BadE.card ≤ 512 * (2 * Used.card + V_side.card) := by
        calc BadE.card
            ≤ (Finset.univ : Finset I).sum (fun i =>
                ((Used ∪ Used.image (p i).symm ∪ V_side).map
                  ⟨fun v => (i, v), fun _ _ h => by injection h⟩).card) := Finset.card_biUnion_le
          _ ≤ (Finset.univ : Finset I).sum (fun _ => 2 * Used.card + V_side.card) := by
              apply Finset.sum_le_sum
              intro i _
              rw [Finset.card_map]
              have h1 := Finset.card_union_le (Used ∪ Used.image (p i).symm) V_side
              have h2 := Finset.card_union_le Used (Used.image (p i).symm)
              have h3 := Finset.card_image_le (s := Used) (f := (p i).symm)
              omega
          _ = 512 * (2 * Used.card + V_side.card) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm, Nat.nsmul_eq_mul]
      have hS_le : S_side.card ≤ (Used.card + V_side.card) + 512 * (2 * Used.card + V_side.card) := by
        have h1 := Finset.card_le_card hSsub
        have h2 := Finset.card_union_le ((Used ∪ V_side).map embV) (BadE.map embE)
        rw [Finset.card_map, Finset.card_map] at h2
        have h3 := Finset.card_union_le Used V_side
        omega
      rw [hK_card]
      omega
    by_cases hVin_lt : Vin.card < t
    · have hbad := hbound_side A Vin
        (fun v hvA => by
          by_cases hvU : v ∈ Used
          · exact Or.inl hvU
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩, hvA⟩))
        (fun e heA => by
          by_cases h1 : e.2 ∈ Used
          · exact Or.inl h1
          · by_cases h2 : p e.1 e.2 ∈ Used
            · exact Or.inr (Or.inl h2)
            · right; right
              by_contra hni
              have hvA : Sum.inl e.2 ∉ A := fun h => hni (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, h⟩)
              exact hno_free_cross e h1 h2 (Or.inl ⟨heA, Or.inl hvA⟩))
        hVin_lt
      omega
    · have hVout_lt : Vout.card < t := by omega
      have hbad := hbound_side (Finset.univ \ A) Vout
        (fun v hvAc => by
          have hvA : Sum.inl v ∉ A := (Finset.mem_sdiff.mp hvAc).2
          by_cases hvU : v ∈ Used
          · exact Or.inl hvU
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩, hvA⟩))
        (fun e heAc => by
          have heA : Sum.inr e ∉ A := (Finset.mem_sdiff.mp heAc).2
          by_cases h1 : e.2 ∈ Used
          · exact Or.inl h1
          · by_cases h2 : p e.1 e.2 ∈ Used
            · exact Or.inr (Or.inl h2)
            · right; right
              by_contra hni
              have hvA : Sum.inl e.2 ∈ A := by
                by_contra hnot
                exact hni (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩, hnot⟩)
              exact hno_free_cross e h1 h2 (Or.inr ⟨heA, Or.inl hvA⟩))
        hVout_lt
      have hsd : (Finset.univ \ A).card + A.card = Fintype.card K := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A), Finset.card_univ]
      omega
  obtain ⟨M0, hM0_sub, hM0_card⟩ := Finset.exists_subset_card_eq hM_ge
  let eM0 : Fin t ≃ M0 := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hM0_card])).symm
  let ed : Fin t → E := fun j => (eM0 j).1
  have hed_mem : ∀ j, ed j ∈ M := fun j => hM0_sub (eM0 j).2
  have hed_inj : Function.Injective ed := fun j1 j2 h => eM0.injective (Subtype.ext h)
  have hed_disj : ∀ j1 j2 : Fin t, j1 ≠ j2 → Disjoint (endpoints (ed j1)) (endpoints (ed j2)) :=
    fun j1 j2 hne => hM_good.2 (ed j1) (hed_mem j1) (ed j2) (hed_mem j2) (fun h => hne (hed_inj h))
  have hpick : ∀ j : Fin t, ∃ u : V, u ∈ endpoints (ed j) ∧
      ((Sum.inr (ed j) ∈ A ∧ Sum.inl u ∉ A) ∨ (Sum.inr (ed j) ∉ A ∧ Sum.inl u ∈ A)) := by
    intro j
    rcases hM_good.1 (ed j) (hed_mem j) with ⟨heA, h1 | h2⟩ | ⟨heA, h1 | h2⟩
    · exact ⟨(ed j).2, Finset.mem_insert_self _ _, Or.inl ⟨heA, h1⟩⟩
    · exact ⟨p (ed j).1 (ed j).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inl ⟨heA, h2⟩⟩
    · exact ⟨(ed j).2, Finset.mem_insert_self _ _, Or.inr ⟨heA, h1⟩⟩
    · exact ⟨p (ed j).1 (ed j).2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Or.inr ⟨heA, h2⟩⟩
  let ep : Fin t → V := fun j => (hpick j).choose
  have hep_mem : ∀ j, ep j ∈ endpoints (ed j) := fun j => (hpick j).choose_spec.1
  have hep_cross : ∀ j, (Sum.inr (ed j) ∈ A ∧ Sum.inl (ep j) ∉ A) ∨ (Sum.inr (ed j) ∉ A ∧ Sum.inl (ep j) ∈ A) :=
    fun j => (hpick j).choose_spec.2
  have hep_inj : Function.Injective ep := by
    intro j1 j2 heq
    by_contra hne
    have hdj := hed_disj j1 j2 hne
    exact Finset.disjoint_left.mp hdj (hep_mem j1) (heq ▸ hep_mem j2)
  let left : Fin t → K := fun j => if Sum.inr (ed j) ∈ A then Sum.inr (ed j) else Sum.inl (ep j)
  let right : Fin t → K := fun j => if Sum.inr (ed j) ∈ A then Sum.inl (ep j) else Sum.inr (ed j)
  have hlr_mem : ∀ j, left j ∈ A ∧ right j ∉ A := by
    intro j
    dsimp [left, right]
    rcases hep_cross j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨h1, h2⟩
    · rw [ite_eq_right h1, ite_eq_right h1]; exact ⟨h2, h1⟩
  have hleft_inj : Function.Injective left := by
    intro j1 j2 heq
    dsimp [left] at heq
    by_cases h1 : Sum.inr (ed j1) ∈ A <;> by_cases h2 : Sum.inr (ed j2) ∈ A
    · rw [ite_eq_left h1, ite_eq_left h2] at heq; exact hed_inj (Sum.inr.inj heq)
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; exact absurd heq Sum.inr_ne_inl
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; exact absurd heq Sum.inl_ne_inr
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; exact hep_inj (Sum.inl.inj heq)
  have hright_inj : Function.Injective right := by
    intro j1 j2 heq
    dsimp [right] at heq
    by_cases h1 : Sum.inr (ed j1) ∈ A <;> by_cases h2 : Sum.inr (ed j2) ∈ A
    · rw [ite_eq_left h1, ite_eq_left h2] at heq; exact hep_inj (Sum.inl.inj heq)
    · rw [ite_eq_left h1, ite_eq_right h2] at heq; exact absurd heq Sum.inl_ne_inr
    · rw [ite_eq_right h1, ite_eq_left h2] at heq; exact absurd heq Sum.inr_ne_inl
    · rw [ite_eq_right h1, ite_eq_right h2] at heq; exact hed_inj (Sum.inr.inj heq)
  refine ⟨left, right, hleft_inj, hright_inj, hlr_mem, ?_⟩
  intro X Y
  constructor
  · intro hok
    rw [Finset.disjoint_left]
    intro j hjX hjY
    have h1 : left j ∈ X.image left ∪ Y.image right := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hjX)
    have h2 : right j ∈ X.image left ∪ Y.image right := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjY)
    have hboth : Sum.inr (ed j) ∈ X.image left ∪ Y.image right ∧ Sum.inl (ep j) ∈ X.image left ∪ Y.image right := by
      dsimp [left, right] at h1 h2
      by_cases heA : Sum.inr (ed j) ∈ A
      · rw [ite_eq_left heA] at h1 h2; exact ⟨h1, h2⟩
      · rw [ite_eq_right heA] at h1 h2; exact ⟨h2, h1⟩
    have hforb := hok (ed j) hboth.1
    have hmem := hep_mem j
    simp only [endpoints, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h] at hboth; exact hforb.1 hboth.2
    · rw [h] at hboth; exact hforb.2 hboth.2
  · intro hdj e heD
    have hfrom_edge : ∃ j : Fin t, ed j = e ∧ ((j ∈ X ∧ Sum.inr (ed j) ∈ A) ∨ (j ∈ Y ∧ Sum.inr (ed j) ∉ A)) := by
      rcases Finset.mem_union.mp heD with hX | hY
      · rcases Finset.mem_image.mp hX with ⟨j, hjX, hlj⟩
        dsimp [left] at hlj
        by_cases heA : Sum.inr (ed j) ∈ A
        · rw [ite_eq_left heA] at hlj
          exact ⟨j, Sum.inr.inj hlj, Or.inl ⟨hjX, heA⟩⟩
        · rw [ite_eq_right heA] at hlj
          exact absurd hlj Sum.inl_ne_inr
      · rcases Finset.mem_image.mp hY with ⟨j, hjY, hrj⟩
        dsimp [right] at hrj
        by_cases heA : Sum.inr (ed j) ∈ A
        · rw [ite_eq_left heA] at hrj
          exact absurd hrj Sum.inl_ne_inr
        · rw [ite_eq_right heA] at hrj
          exact ⟨j, Sum.inr.inj hrj, Or.inr ⟨hjY, heA⟩⟩
    obtain ⟨j, rfl, hj_side⟩ := hfrom_edge
    have hnot_ep : ∀ v ∈ endpoints (ed j), Sum.inl v ∉ X.image left ∪ Y.image right := by
      intro v hv hvD
      have hfrom_v : ∃ j' : Fin t, ep j' = v ∧ ((j' ∈ X ∧ Sum.inr (ed j') ∉ A) ∨ (j' ∈ Y ∧ Sum.inr (ed j') ∈ A)) := by
        rcases Finset.mem_union.mp hvD with hX | hY
        · rcases Finset.mem_image.mp hX with ⟨j', hj'X, hlj'⟩
          dsimp [left] at hlj'
          by_cases heA : Sum.inr (ed j') ∈ A
          · rw [ite_eq_left heA] at hlj'; exact absurd hlj' Sum.inr_ne_inl
          · rw [ite_eq_right heA] at hlj'; exact ⟨j', Sum.inl.inj hlj', Or.inl ⟨hj'X, heA⟩⟩
        · rcases Finset.mem_image.mp hY with ⟨j', hj'Y, hrj'⟩
          dsimp [right] at hrj'
          by_cases heA : Sum.inr (ed j') ∈ A
          · rw [ite_eq_left heA] at hrj'; exact ⟨j', Sum.inl.inj hrj', Or.inr ⟨hj'Y, heA⟩⟩
          · rw [ite_eq_right heA] at hrj'; exact absurd hrj' Sum.inr_ne_inl
      obtain ⟨j', rfl, hj'_side⟩ := hfrom_v
      have hjj' : j = j' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hed_disj j j' hne) hv (hep_mem j')
      subst hjj'
      rcases hj_side with ⟨hjX, hA⟩ | ⟨hjY, hA⟩ <;> rcases hj'_side with ⟨hj'X, hA'⟩ | ⟨hj'Y, hA'⟩
      · exact hA' hA
      · exact Finset.disjoint_left.mp hdj hjX hj'Y
      · exact Finset.disjoint_left.mp hdj hj'X hjY
      · exact hA hA'
    exact ⟨hnot_ep _ (Finset.mem_insert_self _ _), hnot_ep _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

lemma main_wrap (t m : Nat) (ht : 0 < t) (hm : m = 512) (d : ∀ P : Prop, Decidable P) :
    letI : ∀ P : Prop, Decidable P := d
    let V := Fin (16 * t)
    let I := Fin m
    let E := I × V
    let K := V ⊕ E
    ∃ p : I → Equiv.Perm V,
      let ok := fun D : Finset K => ∀ e : E, Sum.inr e ∈ D →
        Sum.inl e.2 ∉ D ∧ Sum.inl (p e.1 e.2) ∉ D
      ∀ A : Finset K, Fintype.card K ≤ 3 * A.card → Fintype.card K ≤ 3 * Aᶜ.card →
        ∃ left right : Fin t → K,
          Function.Injective left ∧ Function.Injective right ∧
          (∀ i, left i ∈ A ∧ right i ∉ A) ∧
          ∀ X Y : Finset (Fin t), ok (X.image left ∪ Y.image right) ↔ Disjoint X Y := by
  intro V I E K
  obtain ⟨p, hp⟩ := main_proof_gen t m ht hm
  refine ⟨p, ?_⟩
  intro ok A hA hAc
  have hAc' : Fintype.card K ≤ 3 * (Fintype.card K - A.card) := by
    rwa [Finset.card_compl] at hAc
  obtain ⟨left, right, hl, hr, hlr, hok⟩ := hp A hA hAc'
  refine ⟨left, right, hl, hr, hlr, ?_⟩
  intro X Y
  convert hok X Y using 2
  ext x; simp

end PEqualNP.Outside.L_lib_2853

theorem PEqualNP.Outside.L_lib_2853 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t : ℕ, 0 < t →
  let V := Fin (16*t)
  let I := Fin 512
  let E := I × V
  let K := V ⊕ E
  ∃ p : I → Equiv.Perm V,
    let ok := fun D : Finset K => ∀ e : E, Sum.inr e ∈ D →
      Sum.inl e.2 ∉ D ∧ Sum.inl (p e.1 e.2) ∉ D
    ∀ A : Finset K, Fintype.card K ≤ 3*A.card → Fintype.card K ≤ 3*Aᶜ.card →
      ∃ left right : Fin t → K,
        Function.Injective left ∧ Function.Injective right ∧
        (∀ i, left i ∈ A ∧ right i ∉ A) ∧
        ∀ X Y : Finset (Fin t), ok (X.image left ∪ Y.image right) ↔ Disjoint X Y) := by
  intro t ht
  exact PEqualNP.Outside.L_lib_2853.main_wrap t 512 ht rfl Classical.propDecidable
