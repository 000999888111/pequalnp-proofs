import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2928_aux

noncomputable section

open Classical

private lemma empty_case (k q t r L : Nat)
    (hz : L * q * Nat.choose (k - q) 2 = 0) :
    ∃ (X : Finset (Fin k)) (N : Fin (L * q * Nat.choose (k - q) 2) → Finset (Fin k))
      (hole : Fin (L * q * Nat.choose (k - q) 2) → Fin k → Option (Fin 3)),
      X.card ≤ t ∧ (∀ j, (N j).card = 3) ∧
      (∀ j, ∀ i ∈ N j, hole j i ≠ none → i ∈ X ∧ hole j i = some 1) ∧
      (∀ j, ((N j).filter (fun i => hole j i ≠ none)).card ≤ 1) ∧
      ∀ S : Finset (Fin (L * q * Nat.choose (k - q) 2)), S ≠ Finset.univ →
        ∃ (x : Fin k → Fin 3) (D : Finset (Fin k))
          (E : Finset (Fin (L * q * Nat.choose (k - q) 2))), D.card ≤ r ∧ E.card < L ∧
          (∃ j : Fin (L * q * Nat.choose (k - q) 2), j ∉ E ∧
            ∀ c : Fin 3, ∃ i ∈ N j, i ∉ D ∧ hole j i ≠ some (x i) ∧ x i = c) ∧
          (∀ j ∈ S, j ∉ E → ¬ ∀ c : Fin 3, ∃ i ∈ N j,
            i ∉ D ∧ hole j i ≠ some (x i) ∧ x i = c) := by
  have hempty : IsEmpty (Fin (L * q * Nat.choose (k - q) 2)) :=
    ⟨fun j => by have := j.isLt; omega⟩
  refine ⟨∅, fun j => False.elim (hempty.false j), fun j => False.elim (hempty.false j),
    by simp, fun j => False.elim (hempty.false j),
    fun j => False.elim (hempty.false j), fun j => False.elim (hempty.false j), ?_⟩
  intro S hS
  exfalso
  apply hS
  ext j
  exact False.elim (hempty.false j)

private lemma pos_case (k q t r L : Nat) (hqk : q ≤ k) (hqr : q ≤ r + 1 ∨ q ≤ r + t)
    (hpos : 0 < L * q * Nat.choose (k - q) 2) :
    ∃ (X : Finset (Fin k)) (N : Fin (L * q * Nat.choose (k - q) 2) → Finset (Fin k))
      (hole : Fin (L * q * Nat.choose (k - q) 2) → Fin k → Option (Fin 3)),
      X.card ≤ t ∧ (∀ j, (N j).card = 3) ∧
      (∀ j, ∀ i ∈ N j, hole j i ≠ none → i ∈ X ∧ hole j i = some 1) ∧
      (∀ j, ((N j).filter (fun i => hole j i ≠ none)).card ≤ 1) ∧
      ∀ S : Finset (Fin (L * q * Nat.choose (k - q) 2)), S ≠ Finset.univ →
        ∃ (x : Fin k → Fin 3) (D : Finset (Fin k))
          (E : Finset (Fin (L * q * Nat.choose (k - q) 2))), D.card ≤ r ∧ E.card < L ∧
          (∃ j : Fin (L * q * Nat.choose (k - q) 2), j ∉ E ∧
            ∀ c : Fin 3, ∃ i ∈ N j, i ∉ D ∧ hole j i ≠ some (x i) ∧ x i = c) ∧
          (∀ j ∈ S, j ∉ E → ¬ ∀ c : Fin 3, ∃ i ∈ N j,
            i ∉ D ∧ hole j i ≠ some (x i) ∧ x i = c) := by
  let I := Fin k
  let C := Fin 3
  let J := Fin (L * q * Nat.choose (k - q) 2)
  have hLq : 0 < L * q := Nat.pos_of_mul_pos_right hpos
  have hL : 0 < L := Nat.pos_of_mul_pos_right hLq
  have hq : 0 < q := Nat.pos_of_mul_pos_left hLq
  have hch : 0 < Nat.choose (k - q) 2 := Nat.pos_of_mul_pos_left hpos
  have hkq : 2 ≤ k - q := by
    by_contra h
    have hz : Nat.choose (k - q) 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  let P2 : Finset (Finset (Fin (k - q))) :=
    (Finset.univ : Finset (Fin (k - q))).powersetCard 2
  have hcard : Fintype.card J = Fintype.card (Fin L × Fin q × ↥P2) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    dsimp [P2]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
  let e : J ≃ Fin L × Fin q × ↥P2 := Fintype.equivOfCardEq hcard
  let anc : Fin q → I := fun a => ⟨a.val, by omega⟩
  let leaf : Fin (k - q) → I := fun u => ⟨q + u.val, by omega⟩
  have anc_inj : Function.Injective anc := fun a b h => Fin.ext (Fin.mk.inj h)
  have leaf_inj : Function.Injective leaf := fun u v h => by
    have hv : q + u.val = q + v.val := Fin.mk.inj h
    exact Fin.ext (by omega)
  have anc_ne_leaf : ∀ a u, anc a ≠ leaf u := fun a u h => by
    have hv : a.val = q + u.val := Fin.mk.inj h
    have ha : a.val < q := a.isLt
    omega
  let m : Nat := if q ≤ r + 1 then 0 else q - r
  have hm_t : m ≤ t := by
    dsimp [m]
    split_ifs <;> omega
  let X : Finset I := (Finset.univ.filter (fun a : Fin q => a.val < m)).image anc
  let N : J → Finset I := fun j => insert (anc (e j).2.1) ((e j).2.2.1.image leaf)
  let hole : J → I → Option C := fun j i =>
    if i = anc (e j).2.1 ∧ (e j).2.1.val < m then some 1 else none
  refine ⟨X, N, hole, ?_, ?_, ?_, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    have hle : (Finset.univ.filter (fun a : Fin q => a.val < m)).card ≤
        (Finset.range m).card := by
      refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
      · intro a ha
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
      · intro a _ b _ h
        exact Fin.ext h
    rw [Finset.card_range] at hle
    exact hle.trans hm_t
  · intro j
    have hp2 : (e j).2.2.1.card = 2 := (Finset.mem_powersetCard.mp (e j).2.2.2).2
    have hnot : anc (e j).2.1 ∉ (e j).2.2.1.image leaf := by
      intro hmem
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
      exact anc_ne_leaf (e j).2.1 u hu.symm
    dsimp [N]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ leaf_inj, hp2]
  · intro j i _ hi
    dsimp [hole] at hi
    split_ifs at hi with h
    · refine ⟨?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨(e j).2.1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, h.1.symm⟩
      · dsimp [hole]
        simp [h]
    · exact False.elim (hi rfl)
  · intro j
    refine Finset.card_le_one.mpr ?_
    intro i₁ hi₁ i₂ hi₂
    have h₁ : hole j i₁ ≠ none := (Finset.mem_filter.mp hi₁).2
    have h₂ : hole j i₂ ≠ none := (Finset.mem_filter.mp hi₂).2
    dsimp [hole] at h₁ h₂
    split_ifs at h₁ with c₁
    · split_ifs at h₂ with c₂
      · exact c₁.1.trans c₂.1.symm
      · exact False.elim (h₂ rfl)
    · exact False.elim (h₁ rfl)
  · intro S hS
    have hj0_ex : ∃ j0 : J, j0 ∉ S := by
      by_contra h
      apply hS
      ext j
      refine ⟨fun _ => Finset.mem_univ j, fun _ => ?_⟩
      by_contra hj
      exact h ⟨j, hj⟩
    obtain ⟨j0, hj0⟩ := hj0_ex
    let l0 := (e j0).1
    let a0 := (e j0).2.1
    let p0 := (e j0).2.2
    have hp0_card : p0.1.card = 2 := (Finset.mem_powersetCard.mp p0.2).2
    obtain ⟨u0, v0, huv, hp0_eq⟩ := Finset.card_eq_two.mp hp0_card
    let x : I → C := fun i =>
      if i.val < q then
        if i = anc a0 then 0 else 1
      else
        if i = leaf u0 then 1
        else if i = leaf v0 then 2
        else 0
    have hx_a0 : x (anc a0) = 0 := by
      dsimp [x, anc]
      simp [a0.isLt]
    have hx_a_ne : ∀ a : Fin q, a ≠ a0 → x (anc a) = 1 := by
      intro a ha
      have hlt : (anc a).val < q := a.isLt
      have hne : anc a ≠ anc a0 := fun h => ha (anc_inj h)
      dsimp [x]
      simp [hlt, hne]
    have hx_u0 : x (leaf u0) = 1 := by
      dsimp [x]
      have hn : ¬ (leaf u0).val < q := by dsimp [leaf]; omega
      simp [hn]
    have hx_v0 : x (leaf v0) = 2 := by
      dsimp [x]
      have hn : ¬ (leaf v0).val < q := by dsimp [leaf]; omega
      have hne : leaf v0 ≠ leaf u0 := fun h => huv (leaf_inj h).symm
      simp [hn, hne]
    have hx_w : ∀ w : Fin (k - q), w ≠ u0 → w ≠ v0 → x (leaf w) = 0 := by
      intro w hwu hwv
      dsimp [x]
      have hn : ¬ (leaf w).val < q := by dsimp [leaf]; omega
      have h1 : leaf w ≠ leaf u0 := fun h => hwu (leaf_inj h)
      have h2 : leaf w ≠ leaf v0 := fun h => hwv (leaf_inj h)
      simp [hn, h1, h2]
    let D : Finset I := ((Finset.univ.filter (fun a : Fin q => m ≤ a.val)).erase a0).image anc
    let E : Finset J := S.filter (fun j => (e j).2.1 = a0 ∧ (e j).2.2 = p0)
    refine ⟨x, D, E, ?_, ?_, ?_, ?_⟩
    · refine Finset.card_image_le.trans ?_
      by_cases hqr1 : q ≤ r + 1
      · have hm0 : m = 0 := by dsimp [m]; simp [hqr1]
        have ha0_mem : a0 ∈ Finset.univ.filter (fun a : Fin q => m ≤ a.val) := by
          simp [hm0]
        rw [Finset.card_erase_of_mem ha0_mem]
        have hle : (Finset.univ.filter (fun a : Fin q => m ≤ a.val)).card ≤ q := by
          simpa [Finset.card_univ, Fintype.card_fin] using
            (Finset.card_filter_le (Finset.univ : Finset (Fin q)) (fun a => m ≤ a.val))
        omega
      · have hm_eq : m = q - r := by dsimp [m]; simp [hqr1]
        refine Finset.card_erase_le.trans ?_
        have hle : (Finset.univ.filter (fun a : Fin q => m ≤ a.val)).card ≤
            (Finset.range r).card := by
          refine Finset.card_le_card_of_injOn (fun a => a.val - m) ?_ ?_
          · intro a ha
            have hma : q - r ≤ a.val := by
              rw [← hm_eq]
              exact (Finset.mem_filter.mp ha).2
            have haq : a.val < q := a.isLt
            dsimp only
            rw [hm_eq]
            exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            have hma : q - r ≤ a.val := by
              rw [← hm_eq]
              exact (Finset.mem_filter.mp ha).2
            have hmb : q - r ≤ b.val := by
              rw [← hm_eq]
              exact (Finset.mem_filter.mp hb).2
            dsimp only at hab
            rw [hm_eq] at hab
            exact Fin.ext (by omega)
        rwa [Finset.card_range] at hle
    · have hE_le : E.card ≤ ((Finset.univ : Finset (Fin L)).erase l0).card := by
        refine Finset.card_le_card_of_injOn (fun j => (e j).1) ?_ ?_
        · intro j hj
          have hmem := Finset.mem_filter.mp hj
          have hne : (e j).1 ≠ l0 := by
            intro hl
            have heq : e j = e j0 := Prod.ext hl (Prod.ext hmem.2.1 hmem.2.2)
            exact hj0 (e.injective heq ▸ hmem.1)
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        · intro j1 hj1 j2 hj2 he1
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          have heq : e j1 = e j2 :=
            Prod.ext he1 (Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm))
          exact e.injective heq
      rw [Finset.card_erase_of_mem (Finset.mem_univ l0), Finset.card_univ, Fintype.card_fin] at hE_le
      omega
    · refine ⟨j0, ?_, ?_⟩
      · intro hmem
        exact hj0 (Finset.mem_filter.mp hmem).1
      · intro c
        fin_cases c
        · refine ⟨anc a0, Finset.mem_insert_self _ _, ?_, ?_, hx_a0⟩
          · intro hmem
            obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_erase.mp ha).1 (anc_inj heq)
          · rw [hx_a0]
            dsimp [hole]
            split_ifs <;> simp
        · refine ⟨leaf u0, ?_, ?_, ?_, hx_u0⟩
          · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem leaf ?_)
            rw [hp0_eq]
            simp
          · intro hmem
            obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hmem
            exact anc_ne_leaf a u0 heq
          · dsimp [hole]
            have hne : leaf u0 ≠ anc (e j0).2.1 := fun h => anc_ne_leaf (e j0).2.1 u0 h.symm
            simp [hne]
        · refine ⟨leaf v0, ?_, ?_, ?_, hx_v0⟩
          · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem leaf ?_)
            rw [hp0_eq]
            simp
          · intro hmem
            obtain ⟨a, _, heq⟩ := Finset.mem_image.mp hmem
            exact anc_ne_leaf a v0 heq
          · dsimp [hole]
            have hne : leaf v0 ≠ anc (e j0).2.1 := fun h => anc_ne_leaf (e j0).2.1 v0 h.symm
            simp [hne]
    · intro j hjS hjE hbad
      have hnot_eq : ¬ ((e j).2.1 = a0 ∧ (e j).2.2 = p0) := by
        intro h
        exact hjE (Finset.mem_filter.mpr ⟨hjS, h⟩)
      let U : Finset I := (N j).filter (fun i => i ∉ D ∧ hole j i ≠ some (x i))
      have hU_sub : Finset.univ ⊆ U.image x := by
        intro c _
        obtain ⟨i, hiN, hiD, hiHole, hic⟩ := hbad c
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hiN, hiD, hiHole⟩, hic⟩
      have h3_le_U : 3 ≤ (U.image x).card := by
        have h := Finset.card_le_card hU_sub
        dsimp [C] at h
        simpa [Finset.card_univ, Fintype.card_fin] using h
      have hNj_card : (N j).card = 3 := by
        have hp2 : (e j).2.2.1.card = 2 := (Finset.mem_powersetCard.mp (e j).2.2.2).2
        have hnot : anc (e j).2.1 ∉ (e j).2.2.1.image leaf := by
          intro hmem
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
          exact anc_ne_leaf (e j).2.1 u hu.symm
        dsimp [N]
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ leaf_inj, hp2]
      by_cases ha : (e j).2.1 = a0
      · have hp : (e j).2.2 ≠ p0 := fun h => hnot_eq ⟨ha, h⟩
        have hp_val : (e j).2.2.1 ≠ p0.1 := fun h => hp (Subtype.ext h)
        have hp_card : (e j).2.2.1.card = 2 := (Finset.mem_powersetCard.mp (e j).2.2.2).2
        have hw_ex : ∃ w ∈ (e j).2.2.1, w ∉ p0.1 := by
          by_contra hsub
          apply hp_val
          refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by omega)
          by_contra hw'
          exact hsub ⟨w, hw, hw'⟩
        obtain ⟨w, hw_mem, hw_not⟩ := hw_ex
        have hwu : w ≠ u0 := fun h => hw_not (by rw [hp0_eq, h]; simp)
        have hwv : w ≠ v0 := fun h => hw_not (by rw [hp0_eq, h]; simp)
        have hxw : x (leaf w) = 0 := hx_w w hwu hwv
        have hlw_mem : leaf w ∈ N j :=
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem leaf hw_mem)
        have ha0_mem : anc a0 ∈ N j := by
          dsimp [N]
          rw [ha]
          exact Finset.mem_insert_self _ _
        have hne_lw : anc a0 ≠ leaf w := anc_ne_leaf a0 w
        have himg : (N j).image x ⊆ ((N j).erase (leaf w)).image x := by
          intro c hc
          obtain ⟨i, hiN, hic⟩ := Finset.mem_image.mp hc
          by_cases hil : i = leaf w
          · refine Finset.mem_image.mpr ⟨anc a0, Finset.mem_erase.mpr ⟨hne_lw, ha0_mem⟩, ?_⟩
            rw [hx_a0, ← hic, hil, hxw]
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hil, hiN⟩, hic⟩
        have hle1 : (U.image x).card ≤ ((N j).image x).card :=
          Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
        have hle2 : ((N j).image x).card ≤ (((N j).erase (leaf w)).image x).card :=
          Finset.card_le_card himg
        have hle3 : (((N j).erase (leaf w)).image x).card ≤ ((N j).erase (leaf w)).card :=
          Finset.card_image_le
        rw [Finset.card_erase_of_mem hlw_mem, hNj_card] at hle3
        omega
      · have hanc_mem : anc (e j).2.1 ∈ N j := Finset.mem_insert_self _ _
        have hanc_not : anc (e j).2.1 ∉ U := by
          intro hmem
          obtain ⟨_, hnotD, hnotH⟩ := Finset.mem_filter.mp hmem
          by_cases hm : (e j).2.1.val < m
          · apply hnotH
            dsimp [hole]
            simp [hm, hx_a_ne (e j).2.1 ha]
          · apply hnotD
            exact Finset.mem_image.mpr ⟨(e j).2.1,
              Finset.mem_erase.mpr ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩, rfl⟩
        have hU_erase : U ⊆ (N j).erase (anc (e j).2.1) := by
          intro i hi
          exact Finset.mem_erase.mpr ⟨fun h => hanc_not (h ▸ hi), (Finset.mem_filter.mp hi).1⟩
        have hle1 : (U.image x).card ≤ U.card := Finset.card_image_le
        have hle2 : U.card ≤ ((N j).erase (anc (e j).2.1)).card := Finset.card_le_card hU_erase
        rw [Finset.card_erase_of_mem hanc_mem, hNj_card] at hle2
        omega

end

end PEqualNP.Outside.L_lib_2928_aux

theorem PEqualNP.Outside.L_lib_2928 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k q t r L : Nat), q ≤ k → (q ≤ r+1 ∨ q ≤ r+t) →
  let I := Fin k
  let C := Fin 3
  let J := Fin (L * q * Nat.choose (k-q) 2)
  ∃ (X : Finset I) (N : J → Finset I) (hole : J → I → Option C),
    X.card ≤ t ∧ (∀ j, (N j).card = 3) ∧
    (∀ j, ∀ i ∈ N j, hole j i ≠ none → i ∈ X ∧ hole j i = some 1) ∧
    (∀ j, ((N j).filter (fun i => hole j i ≠ none)).card ≤ 1) ∧
    ∀ S : Finset J, S ≠ Finset.univ →
      ∃ (x : I → C) (D : Finset I) (E : Finset J), D.card ≤ r ∧ E.card < L ∧
        let bad := fun j : J => ∀ c : C, ∃ i ∈ N j,
          i ∉ D ∧ hole j i ≠ some (x i) ∧ x i = c
        (∃ j : J, j ∉ E ∧ bad j) ∧ (∀ j ∈ S, j ∉ E → ¬ bad j)) := by
  intro k q t r L hqk hqr
  dsimp only
  by_cases hpos : 0 < L * q * Nat.choose (k - q) 2
  · convert PEqualNP.Outside.L_lib_2928_aux.pos_case k q t r L hqk hqr hpos
  · convert PEqualNP.Outside.L_lib_2928_aux.empty_case k q t r L (Nat.eq_zero_of_not_pos hpos)
