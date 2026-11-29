import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2901

open Finset

theorem triple (r q : Nat) (T : Finset (Fin (r+3) × Fin (r+3))) (hT : T.card ≤ 2*q)
    (hq : 24*q ≤ (r+3)*(r+2)) (d : Fin (r+3) → Nat) (hd : ∑ x, d x = T.card) :
    ∃ x y z : Fin (r+3), x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (x,y) ∉ T ∧ (x,z) ∉ T ∧ (y,z) ∉ T ∧ d x + d y + d z ≤ 8*q/(r+3) := by
  classical
  let D : Finset (Fin (r+3) × Fin (r+3) × Fin (r+3)) :=
    univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have memD : ∀ t, t ∈ D ↔ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t; simp [D]
  have first : ∀ g : Fin (r+3) → Nat, ∑ t ∈ D, g t.1 = (r+2)*(r+1) * ∑ x, g x := by
    intro g
    rw [Finset.sum_finset_product D univ (fun x => (univ.erase x).offDiag)]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hc : (univ.erase x).offDiag.card = (r+2)*(r+1) := by
        rw [Finset.offDiag_card, Finset.card_erase_of_mem (mem_univ x), card_univ,
          Fintype.card_fin]
        have h1 : r+3-1 = r+2 := by omega
        have h2 : (r+2)*(r+2) = (r+2)*(r+1) + (r+2) := by ring
        rw [h1, h2, Nat.add_sub_cancel]
      simp [hc]
    · intro t
      rw [memD]
      simp only [mem_univ, true_and, mem_offDiag, mem_erase, and_true]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3⟩
  have second : ∑ t ∈ D, d t.2.1 = ∑ t ∈ D, d t.1 := by
    apply Finset.sum_nbij' (fun t => (t.2.1, t.1, t.2.2)) (fun t => (t.2.1, t.1, t.2.2))
    · intro t ht0
      have ht := (memD t).1 ht0
      exact (memD _).2 ⟨ht.1.symm, ht.2.2, ht.2.1⟩
    · intro t ht0
      have ht := (memD t).1 ht0
      exact (memD _).2 ⟨ht.1.symm, ht.2.2, ht.2.1⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  have third : ∑ t ∈ D, d t.2.2 = ∑ t ∈ D, d t.1 := by
    apply Finset.sum_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1))
    · intro t ht0
      have ht := (memD t).1 ht0
      exact (memD _).2 ⟨ht.2.2.symm, ht.2.1.symm, ht.1.symm⟩
    · intro t ht0
      have ht := (memD t).1 ht0
      exact (memD _).2 ⟨ht.2.2.symm, ht.2.1.symm, ht.1.symm⟩
    · intro t _; rfl
    · intro t _; rfl
    · intro t _; rfl
  have total : ∑ t ∈ D, (d t.1 + d t.2.1 + d t.2.2) = 3 * ((r+2)*(r+1) * T.card) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, second, third, first d, hd]
    ring
  have cardD : D.card = (r+3)*(r+2)*(r+1) := by
    rw [Finset.card_eq_sum_ones, first (fun _ => 1)]
    simp
    ring
  have two : ∀ p ∈ T, p.1 ≠ p.2 → ((univ.erase p.1).erase p.2).card = r+1 := by
    intro p _ hp
    rw [Finset.card_erase_of_mem (by simp [hp.symm]),
      Finset.card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega
  have count : ∀ pl : Fin (r+3) × Fin (r+3) → Fin (r+3) → Fin (r+3) × Fin (r+3) × Fin (r+3),
      ∀ S : Finset (Fin (r+3) × Fin (r+3) × Fin (r+3)),
      (∀ t ∈ S, ∃ p ∈ T, p.1 ≠ p.2 ∧ ∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧ pl p z = t) →
      S.card ≤ T.card * (r+1) := by
    intro pl S hS
    have hsub : S ⊆ (T.filter (fun p => p.1 ≠ p.2)).biUnion
        (fun p => ((univ.erase p.1).erase p.2).image (pl p)) := by
      intro t ht
      obtain ⟨p, hp, hne, z, z1, z2, e⟩ := hS t ht
      rw [mem_biUnion]
      exact ⟨p, mem_filter.2 ⟨hp, hne⟩, mem_image.2 ⟨z, by simp [z1, z2], e⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ (r+1) ?_).trans ?_
    · intro p hp
      rw [mem_filter] at hp
      exact card_image_le.trans (two p hp.1 hp.2).le
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  let B1 := D.filter (fun t => (t.1, t.2.1) ∈ T)
  let B2 := D.filter (fun t => (t.1, t.2.2) ∈ T)
  let B3 := D.filter (fun t => (t.2.1, t.2.2) ∈ T)
  have c1 : B1.card ≤ T.card * (r+1) := by
    apply count (fun p z => (p.1, p.2, z))
    intro t ht
    simp only [B1, mem_filter, memD] at ht
    exact ⟨(t.1, t.2.1), ht.2, ht.1.1, t.2.2, ht.1.2.1.symm, ht.1.2.2.symm, rfl⟩
  have c2 : B2.card ≤ T.card * (r+1) := by
    apply count (fun p z => (p.1, z, p.2))
    intro t ht
    simp only [B2, mem_filter, memD] at ht
    exact ⟨(t.1, t.2.2), ht.2, ht.1.2.1, t.2.1, ht.1.1.symm, ht.1.2.2, rfl⟩
  have c3 : B3.card ≤ T.card * (r+1) := by
    apply count (fun p z => (z, p.1, p.2))
    intro t ht
    simp only [B3, mem_filter, memD] at ht
    exact ⟨(t.2.1, t.2.2), ht.2, ht.1.2.2, t.1, ht.1.1, ht.1.2.1, rfl⟩
  by_contra hcon
  let G := D \ (B1 ∪ B2 ∪ B3)
  have hG : D.card ≤ G.card + 3 * (T.card * (r+1)) := by
    have h1 : D.card ≤ G.card + (B1 ∪ B2 ∪ B3).card := by
      have : D ⊆ G ∪ (B1 ∪ B2 ∪ B3) := by
        intro t ht
        by_cases h : t ∈ B1 ∪ B2 ∪ B3
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.2 ⟨ht, h⟩)
      exact (card_le_card this).trans (card_union_le _ _)
    have h2 := card_union_le (B1 ∪ B2) B3
    have h3 := card_union_le B1 B2
    omega
  have hbig : ∀ t ∈ G, 8*q/(r+3) + 1 ≤ d t.1 + d t.2.1 + d t.2.2 := by
    intro t ht
    obtain ⟨hD, hnb⟩ := mem_sdiff.1 ht
    have h := (memD t).1 hD
    have n1 : (t.1, t.2.1) ∉ T := fun m =>
      hnb (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hD, m⟩)))
    have n2 : (t.1, t.2.2) ∉ T := fun m =>
      hnb (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hD, m⟩)))
    have n3 : (t.2.1, t.2.2) ∉ T := fun m =>
      hnb (mem_union_right _ (mem_filter.2 ⟨hD, m⟩))
    by_contra hlt
    exact hcon ⟨t.1, t.2.1, t.2.2, h.1, h.2.1, h.2.2, n1, n2, n3, by omega⟩
  have hsum : G.card * (8*q/(r+3) + 1) ≤ 3 * ((r+2)*(r+1) * T.card) := by
    rw [← total, ← smul_eq_mul]
    exact (card_nsmul_le_sum G _ _ hbig).trans (sum_le_sum_of_subset sdiff_subset)
  have hdiv : 8*q+1 ≤ (r+3) * (8*q/(r+3) + 1) := by
    have h1 := Nat.div_add_mod (8*q) (r+3)
    have h2 := Nat.mod_lt (8*q) (show 0 < r+3 by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbad : 4 * (3 * (T.card * (r+1))) ≤ D.card := by
    rw [cardD]
    calc 4 * (3 * (T.card * (r+1))) = (12 * T.card) * (r+1) := by ring
      _ ≤ (24 * q) * (r+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ ((r+3)*(r+2)) * (r+1) := Nat.mul_le_mul_right _ hq
  have h34 : 3 * D.card ≤ 4 * G.card := by omega
  have hpos : 0 < D.card := by
    rw [cardD]; positivity
  have key : 3 * D.card * (8*q+1) ≤ 3 * D.card * (2 * T.card * 2) := by
    calc 3 * D.card * (8*q+1)
        ≤ 4 * G.card * ((r+3) * (8*q/(r+3) + 1)) := Nat.mul_le_mul h34 hdiv
      _ = 4 * (r+3) * (G.card * (8*q/(r+3) + 1)) := by ring
      _ ≤ 4 * (r+3) * (3 * ((r+2)*(r+1) * T.card)) := Nat.mul_le_mul_left _ hsum
      _ = 3 * D.card * (2 * T.card * 2) := by rw [cardD]; ring
  have := Nat.le_of_mul_le_mul_left key (by omega)
  omega

theorem perms : ∀ t : Fin 3 → Fin 3,
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => ∀ i, σ i ≠ t i)).card ≤ 2 := by
  decide

theorem third3 : ∀ i i' : Fin 3, i ≠ i' →
    ∃ l : Fin 3, (i = l+1 ∧ i' = l+2) ∨ (i = l+2 ∧ i' = l+1) := by
  decide

theorem core (n q : Nat) (hn : 3 ≤ n) (hq : 24*q ≤ n*(n-1))
    (ask : Fin q → Fin n × Fin n) (F : Finset (Fin n → Fin 3))
    (H : ∀ G : SimpleGraph (Fin n),
      (∀ s : Finset (Fin n × Fin n), (∀ e ∈ s, e.1 < e.2 ∧ G.Adj e.1 e.2) → s.card ≤ 2*n-3) →
      (∀ i, ¬ G.Adj (ask i).1 (ask i).2) →
      (∃ c : Fin n → Fin 3, ∀ x y, G.Adj x y → c x ≠ c y) →
      ∃ c : Fin n → Fin 3, (∀ x y, G.Adj x y → c x ≠ c y) ∧ ∃ m ∈ F, ∀ v, c v ≠ m v) :
    ∃ boxes : Finset (Fin (n-3-(8*q)/n) → Fin 3),
      boxes.card ≤ 2*F.card ∧
      ∀ w : Fin (n-3-(8*q)/n) → Fin 3, ∃ m ∈ boxes, ∀ v, w v ≠ m v := by
  classical
  obtain ⟨r, rfl⟩ : ∃ r, n = r+3 := ⟨n-3, by omega⟩
  have hq' : 24*q ≤ (r+3)*(r+2) := by
    have h : r+3-1 = r+2 := by omega
    rwa [h] at hq
  let T : Finset (Fin (r+3) × Fin (r+3)) :=
    univ.image ask ∪ univ.image (fun i => (ask i).swap)
  have hT : T.card ≤ 2*q := by
    have h1 : (univ.image ask).card ≤ q := card_image_le.trans (by simp)
    have h2 : (univ.image (fun i => (ask i).swap)).card ≤ q := card_image_le.trans (by simp)
    exact (card_union_le _ _).trans (by omega)
  have Tsym : ∀ u v, (u,v) ∈ T → (v,u) ∈ T := by
    intro u v h
    rcases mem_union.1 h with h | h
    · obtain ⟨i, _, hi⟩ := mem_image.1 h
      exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, by rw [hi]; rfl⟩)
    · obtain ⟨i, _, hi⟩ := mem_image.1 h
      refine mem_union_left _ (mem_image.2 ⟨i, mem_univ _, ?_⟩)
      have := congrArg Prod.swap hi
      simpa using this
  let N := fun x : Fin (r+3) => univ.filter (fun y => (x,y) ∈ T)
  have hd : ∑ x, (N x).card = T.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro x _
    have : T.filter (fun p => p.1 = x) = (N x).image (fun y => (x,y)) := by
      ext ⟨a, b⟩
      simp only [N, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl, rfl⟩
      · rintro ⟨y, h, rfl, rfl⟩; exact ⟨h, rfl⟩
    rw [this, card_image_of_injective]
    intro a b h
    exact (Prod.mk.inj h).2
  obtain ⟨x, y, z, xy, xz, yz, nxy, nxz, nyz, hdeg⟩ :=
    triple r q T hT hq' (fun x => (N x).card) hd
  let A : Fin 3 → Fin (r+3) := ![x,y,z]
  have A0 : A 0 = x := rfl
  have A1 : A 1 = y := rfl
  have A2 : A 2 = z := rfl
  have f3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have Ainj : Function.Injective A := by
    intro i j h
    rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl <;>
      simp only [A0, A1, A2] at h <;>
      first
        | rfl
        | exact absurd h xy | exact absurd h.symm xy
        | exact absurd h xz | exact absurd h.symm xz
        | exact absurd h yz | exact absurd h.symm yz
  have Aclean : ∀ i j : Fin 3, i ≠ j → (A i, A j) ∉ T := by
    intro i j h hm
    rcases f3 i with rfl | rfl | rfl <;> rcases f3 j with rfl | rfl | rfl <;>
      simp only [A0, A1, A2] at hm <;>
      first
        | exact h rfl
        | exact nxy hm | exact nxy (Tsym _ _ hm)
        | exact nxz hm | exact nxz (Tsym _ _ hm)
        | exact nyz hm | exact nyz (Tsym _ _ hm)
  let bad := ({x,y,z} : Finset (Fin (r+3))) ∪ (N x ∪ N y ∪ N z)
  have hbad : bad.card ≤ 3 + 8*q/(r+3) := by
    have h0 : ({x,y,z} : Finset (Fin (r+3))).card ≤ 3 := card_le_three
    have h1 := card_union_le ({x,y,z} : Finset (Fin (r+3))) (N x ∪ N y ∪ N z)
    have h2 := card_union_le (N x ∪ N y) (N z)
    have h3 := card_union_le (N x) (N y)
    simp only [bad]
    omega
  have hgood : r+3-3-8*q/(r+3) ≤ (univ \ bad).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨S, hS, hScard⟩ := exists_subset_card_eq hgood
  let f : Fin (r+3-3-8*q/(r+3)) → Fin (r+3) :=
    fun j => ((S.equivFin.symm (Fin.cast hScard.symm j)) : Fin (r+3))
  have finj : Function.Injective f := by
    intro i j h
    have := S.equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  have fbad : ∀ j, f j ∉ bad := by
    intro j
    exact (mem_sdiff.1 (hS (S.equivFin.symm (Fin.cast hScard.symm j)).2)).2
  have fA : ∀ j i, f j ≠ A i := by
    intro j i h
    apply fbad j
    rw [h]
    apply mem_union_left
    rcases f3 i with rfl | rfl | rfl <;> simp [A0, A1, A2]
  have fT : ∀ j i, (A i, f j) ∉ T := by
    intro j i h
    apply fbad j
    apply mem_union_right
    have hm : ∀ a, (a, f j) ∈ T → f j ∈ N a := fun a h => mem_filter.2 ⟨mem_univ _, h⟩
    rcases f3 i with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (hm _ h))
    · exact mem_union_left _ (mem_union_right _ (hm _ h))
    · exact mem_union_right _ (hm _ h)
  refine ⟨F.biUnion (fun m =>
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => ∀ i, σ i ≠ m (A i))).image
      (fun σ j => σ.symm (m (f j)))), ?_, ?_⟩
  · refine card_biUnion_le.trans ?_
    refine (sum_le_card_nsmul _ _ 2 ?_).trans (by rw [smul_eq_mul, Nat.mul_comm])
    intro m _
    refine card_image_le.trans ?_
    convert perms (fun i => m (A i))
  · intro w
    let R := fun u v : Fin (r+3) =>
      (∃ i i', i ≠ i' ∧ u = A i ∧ v = A i') ∨ (∃ j i, i ≠ w j ∧ u = f j ∧ v = A i)
    let G := SimpleGraph.fromRel R
    have hk : r+3-3-8*q/(r+3) ≤ r := by omega
    have hE : ∀ s : Finset (Fin (r+3) × Fin (r+3)),
        (∀ e ∈ s, e.1 < e.2 ∧ G.Adj e.1 e.2) → s.card ≤ 2*(r+3)-3 := by
      intro s hs
      let L1 : Finset (Sym2 (Fin (r+3))) := univ.image (fun l : Fin 3 => s(A (l+1), A (l+2)))
      let L2 : Finset (Sym2 (Fin (r+3))) := univ.biUnion (fun j =>
        (univ.erase (w j)).image (fun i => s(f j, A i)))
      have h1 : L1.card ≤ 3 := card_image_le.trans (by simp)
      have h2 : L2.card ≤ (r+3-3-8*q/(r+3)) * 2 := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 ?_).trans (by simp))
        intro j _
        refine card_image_le.trans ?_
        simp
      have hR : ∀ u v, R u v → s(u,v) ∈ L1 ∪ L2 := by
        intro u v h
        rcases h with ⟨i, i', hne, rfl, rfl⟩ | ⟨j, i, hne, rfl, rfl⟩
        · apply mem_union_left
          obtain ⟨l, h | h⟩ := third3 i i' hne
          · exact mem_image.2 ⟨l, mem_univ _, by rw [h.1, h.2]⟩
          · exact mem_image.2 ⟨l, mem_univ _, by rw [h.1, h.2, Sym2.eq_swap]⟩
        · apply mem_union_right
          exact mem_biUnion.2 ⟨j, mem_univ _, mem_image.2 ⟨i, by simp [hne], rfl⟩⟩
      have hle : s.card ≤ (L1 ∪ L2).card := by
        apply card_le_card_of_injOn (fun e => s(e.1, e.2))
        · intro e he
          obtain ⟨_, _, h | h⟩ := hs e he
          · exact hR _ _ h
          · have := hR _ _ h
            rw [Sym2.eq_swap] at this
            exact this
        · intro a ha b hb h
          have la := (hs a ha).1
          have lb := (hs b hb).1
          rcases Sym2.eq_iff.1 h with ⟨p, q⟩ | ⟨p, q⟩
          · exact Prod.ext p q
          · rw [p, q] at la
            exact absurd (la.trans lb) (lt_irrefl _)
      have := card_union_le L1 L2
      omega
    have hasked : ∀ i, ¬ G.Adj (ask i).1 (ask i).2 := by
      intro i h
      have m1 : ((ask i).1, (ask i).2) ∈ T :=
        mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)
      have m2 := Tsym _ _ m1
      obtain ⟨_, h | h⟩ := h
      · rcases h with ⟨a, b, hne, e1, e2⟩ | ⟨j, a, _, e1, e2⟩
        · rw [e1, e2] at m1; exact Aclean a b hne m1
        · rw [e1, e2] at m2; exact fT j a m2
      · rcases h with ⟨a, b, hne, e1, e2⟩ | ⟨j, a, _, e1, e2⟩
        · rw [e1, e2] at m2; exact Aclean a b hne m2
        · rw [e1, e2] at m1; exact fT j a m1
    let col : Fin (r+3) → Fin 3 := fun v =>
      if h : ∃ j, f j = v then w h.choose
      else if v = A 1 then 1 else if v = A 2 then 2 else 0
    have colf : ∀ j, col (f j) = w j := by
      intro j
      have h : ∃ j', f j' = f j := ⟨j, rfl⟩
      simp only [col, dif_pos h]
      rw [finj h.choose_spec]
    have colA : ∀ i, col (A i) = i := by
      intro i
      have h : ¬ ∃ j, f j = A i := fun ⟨j, e⟩ => fA j i e
      simp only [col, dif_neg h, Ainj.eq_iff]
      rcases f3 i with rfl | rfl | rfl <;> decide
    have hcol : ∀ u v, R u v → col u ≠ col v := by
      intro u v h
      rcases h with ⟨i, i', hne, rfl, rfl⟩ | ⟨j, i, hne, rfl, rfl⟩
      · rw [colA, colA]; exact hne
      · rw [colf, colA]; exact hne.symm
    have hproper : ∀ u v, G.Adj u v → col u ≠ col v := by
      intro u v h
      obtain ⟨_, h | h⟩ := h
      · exact hcol _ _ h
      · exact (hcol _ _ h).symm
    obtain ⟨c, hc, m, hm, hav⟩ := H G hE hasked ⟨col, hproper⟩
    have adjA : ∀ i i', i ≠ i' → G.Adj (A i) (A i') := by
      intro i i' h
      exact ⟨fun e => h (Ainj e), Or.inl (Or.inl ⟨i, i', h, rfl, rfl⟩)⟩
    have sinj : Function.Injective (fun i => c (A i)) := by
      intro i i' h
      by_contra hne
      exact hc _ _ (adjA i i' hne) h
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 sinj)
    have σa : ∀ i, σ i = c (A i) := fun i => rfl
    have cf : ∀ j, c (f j) = σ (w j) := by
      intro j
      obtain ⟨l, hl⟩ := σ.surjective (c (f j))
      by_cases h : l = w j
      · rw [← hl, h]
      · have hadj : G.Adj (f j) (A l) :=
          ⟨fA j l, Or.inl (Or.inr ⟨j, l, h, rfl, rfl⟩)⟩
        exact absurd (hl.symm.trans (σa l)) (hc _ _ hadj)
    refine ⟨fun j => σ.symm (m (f j)), mem_biUnion.2 ⟨m, hm, mem_image.2 ⟨σ, ?_, rfl⟩⟩, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      rw [σa]; exact hav _
    · intro j h
      apply hav (f j)
      rw [cf, h, Equiv.apply_symm_apply]

end PEqualNP.Outside.L_lib_2901

theorem PEqualNP.Outside.L_lib_2901 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n q : Nat, 3 ≤ n → 24*q ≤ n*(n-1) →
  let V := Fin n
  let Tr := Fin q → Bool
  let Word := V → Fin 3
  let proper := fun (G : SimpleGraph V) (c : Word) =>
    ∀ x y, G.Adj x y → c x ≠ c y
  ∀ (ask : Fin q → Tr → V × V) (family : Tr → Finset Word),
    (∀ (i : Fin q) (a b : Tr), (∀ j, j < i → a j = b j) → ask i a = ask i b) →
    (∀ (G : SimpleGraph V) (a : Tr),
      ((Finset.univ : Finset (V × V)).filter
        (fun e => e.1 < e.2 ∧ G.Adj e.1 e.2)).card ≤ 2*n-3 →
      (∀ i, a i = true ↔ G.Adj (ask i a).1 (ask i a).2) →
      ((∃ c, proper G c) ↔
        ∃ c, proper G c ∧ ∃ m ∈ family a, ∀ v, c v ≠ m v)) →
    let k := n-3-(8*q)/n
    ∃ boxes : Finset (Fin k → Fin 3),
      boxes.card ≤ 2*(family (fun _ => false)).card ∧
      ∀ w : Fin k → Fin 3, ∃ m ∈ boxes, ∀ v, w v ≠ m v) := by
  intro n q hn hq V Tr Word proper ask family _ hsound
  intro k
  apply PEqualNP.Outside.L_lib_2901.core n q hn hq (fun i => ask i (fun _ => false))
    (family (fun _ => false))
  intro G hE hasked hcol
  refine (hsound G (fun _ => false) ?_ ?_).1 hcol
  · apply hE
    intro e he
    simp only [Finset.mem_filter] at he
    exact he.2
  · intro i
    simp only [Bool.false_eq_true, false_iff]
    exact hasked i
