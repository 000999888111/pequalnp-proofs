import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3127_aux

open Finset

variable {V : Type*} [Fintype V]

omit [Fintype V] in

theorem card_K (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (K : SimpleGraph V) (inst : Fintype K.edgeSet)
    (hK : ∀ u v, K.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)) :
    K.edgeFinset.card = S.card.choose 2 - 1 := by
  classical
  have h : K.edgeFinset = (S.offDiag.image (Function.uncurry Sym2.mk)).erase s(x, y) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hK, mem_erase, mem_image]
      constructor
      · rintro ⟨hu, hv, huv, h1, h2⟩
        refine ⟨fun h => ?_, (u, v), mem_offDiag.2 ⟨hu, hv, huv⟩, rfl⟩
        rcases Sym2.eq_iff.1 h with h | h
        · exact h1 h
        · exact h2 h
      · rintro ⟨hne, ⟨a, b⟩, hab, he⟩
        obtain ⟨ha, hb, hab⟩ := mem_offDiag.1 hab
        have he' : s(a, b) = s(u, v) := he
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        · rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact Ne.symm hab
        · rintro ⟨rfl, rfl⟩
          exact hne rfl
        · rintro ⟨rfl, rfl⟩
          exact hne Sym2.eq_swap
  have hmem : s(x, y) ∈ S.offDiag.image (Function.uncurry Sym2.mk) :=
    mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨hx, hy, hxy⟩, rfl⟩
  rw [h, card_erase_of_mem hmem, Sym2.card_image_offDiag]

theorem lower (q : ℕ) (G : SimpleGraph V) [Fintype G.edgeSet]
    (hG : ¬ ∃ f : V → Fin q, ∀ u v, G.Adj u v → f u ≠ f v) :
    (q + 1).choose 2 ≤ G.edgeFinset.card := by
  classical
  let P : (V → V) → Prop := fun f => ∀ u v, G.Adj u v → f u ≠ f v
  have hid : P id := fun u v h => G.ne_of_adj h
  obtain ⟨f, hf, hmin⟩ := exists_min_image (univ.filter P) (fun f => (univ.image f).card)
    ⟨id, mem_filter.2 ⟨mem_univ _, hid⟩⟩
  have hf' : P f := (mem_filter.1 hf).2
  have hmin' : ∀ f', P f' → (univ.image f).card ≤ (univ.image f').card :=
    fun f' hf'' => hmin f' (mem_filter.2 ⟨mem_univ _, hf''⟩)
  set T := univ.image f with hT
  have join : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∃ u v, G.Adj u v ∧ f u = i ∧ f v = j := by
    intro i hi j hj hij
    by_contra hno
    push Not at hno
    let g : V → V := fun v => if f v = j then i else f v
    have hg : P g := by
      intro u v huv
      by_cases hu : f u = j <;> by_cases hv : f v = j
      · exact absurd (hu.trans hv.symm) (hf' u v huv)
      · simp only [g, hu, hv, ite_true, ite_false]
        intro h
        exact hno v u (G.adj_symm huv) h.symm hu
      · simp only [g, hu, hv, ite_true, ite_false]
        intro h
        exact hno u v huv h hv
      · simp only [g, hu, hv, ite_false]
        exact hf' u v huv
    have hsub : univ.image g ⊆ T.erase j := by
      intro c hc
      obtain ⟨v, -, rfl⟩ := mem_image.1 hc
      by_cases h : f v = j
      · simp only [g, h, ite_true]
        exact mem_erase.2 ⟨hij, hi⟩
      · simp only [g, h, ite_false]
        exact mem_erase.2 ⟨h, mem_image_of_mem f (mem_univ v)⟩
    have h1 := hmin' g hg
    have h2 := card_le_card hsub
    rw [card_erase_of_mem hj] at h2
    have h3 : 0 < T.card := card_pos.2 ⟨i, hi⟩
    omega
  have hTq : q + 1 ≤ T.card := by
    by_contra hlt
    push Not at hlt
    apply hG
    refine ⟨fun v => Fin.castLE (by omega) (T.equivFin ⟨f v, mem_image_of_mem f (mem_univ v)⟩),
      ?_⟩
    intro u v huv h
    apply hf' u v huv
    have h1 := T.equivFin.injective (Fin.castLE_injective _ h)
    exact congrArg Subtype.val h1
  have hsurj : T.offDiag.image (Function.uncurry Sym2.mk) ⊆ G.edgeFinset.image (Sym2.map f) := by
    intro p hp
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.1 hp
    obtain ⟨hi, hj, hij⟩ := mem_offDiag.1 hij
    obtain ⟨u, v, huv, rfl, rfl⟩ := join i hi j hj hij
    exact mem_image.2 ⟨s(u, v), by rw [SimpleGraph.mem_edgeFinset]; exact huv, rfl⟩
  calc (q + 1).choose 2 ≤ T.card.choose 2 := Nat.choose_le_choose 2 hTq
    _ = (T.offDiag.image (Function.uncurry Sym2.mk)).card := (Sym2.card_image_offDiag T).symm
    _ ≤ (G.edgeFinset.image (Sym2.map f)).card := card_le_card hsurj
    _ ≤ G.edgeFinset.card := card_image_le

theorem core (q : ℕ) (hq : q < Fintype.card V) (G H : SimpleGraph V) (f : V → Fin q)
    (hf : ∀ u v, G.Adj u v → f u ≠ f v) (x y : V) (hxy : H.Adj x y) (hfxy : f x = f y) :
    ∃ (S : Finset V) (K : SimpleGraph V),
      S.card = q + 1 ∧ x ∈ S ∧ y ∈ S ∧
      (∀ u v, K.Adj u v ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)) ∧
      (∃ g : V → Fin q, ∀ u v, (G ⊔ K).Adj u v → g u ≠ g v) ∧
      ¬ ∃ h : V → Fin q, ∀ u v, (H ⊔ K).Adj u v → h u ≠ h v := by
  classical
  have hxy' : x ≠ y := H.ne_of_adj hxy
  have hq0 : 0 < q := (f x).pos
  let P : (V → Fin q) → Prop := fun g => (∀ u v, G.Adj u v → g u ≠ g v) ∧ g x = g y
  obtain ⟨g, hg, hmax⟩ := exists_max_image (univ.filter P) (fun g => (univ.image g).card)
    ⟨f, mem_filter.2 ⟨mem_univ _, hf, hfxy⟩⟩
  have hmax' : ∀ g', P g' → (univ.image g').card ≤ (univ.image g).card :=
    fun g' hg' => hmax g' (mem_filter.2 ⟨mem_univ _, hg'⟩)
  obtain ⟨hgp, hgxy⟩ := (mem_filter.1 hg).2
  have hsurj : ∀ c, ∃ v, g v = c := by
    intro c
    by_contra hc
    push Not at hc
    have hcard : (univ.erase c).card < (univ.erase y).card := by
      rw [card_erase_of_mem (mem_univ _), card_erase_of_mem (mem_univ _), card_univ,
        card_univ, Fintype.card_fin]
      omega
    obtain ⟨a, ha, b, hb, hab, habg⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := g)
      (fun v _ => mem_coe.2 (mem_erase.2 ⟨hc v, mem_univ _⟩))
    obtain ⟨w, u, hwx, hwy, huw, hgu⟩ : ∃ w u, w ≠ x ∧ w ≠ y ∧ u ≠ w ∧ g u = g w := by
      have hay : a ≠ y := (mem_erase.1 ha).1
      have hby : b ≠ y := (mem_erase.1 hb).1
      by_cases hax : a = x
      · exact ⟨b, a, fun h => hab (hax.trans h.symm), hby, hab, habg⟩
      · exact ⟨a, b, hax, hay, Ne.symm hab, habg.symm⟩
    let g' := Function.update g w c
    have hP' : P g' := by
      refine ⟨?_, ?_⟩
      · intro u' v' huv
        by_cases hu : u' = w
        · subst hu
          have hv : v' ≠ u' := (G.ne_of_adj huv).symm
          simp only [g', Function.update_self, Function.update_of_ne hv]
          exact fun h => hc v' h.symm
        · by_cases hv : v' = w
          · subst hv
            simp only [g', Function.update_self, Function.update_of_ne hu]
            exact hc u'
          · simp only [g', Function.update_of_ne hu, Function.update_of_ne hv]
            exact hgp u' v' huv
      · simp only [g', Function.update_of_ne (Ne.symm hwx), Function.update_of_ne (Ne.symm hwy)]
        exact hgxy
    have hsub : insert c (univ.image g) ⊆ univ.image g' := by
      intro d hd
      rcases mem_insert.1 hd with rfl | hd
      · exact mem_image.2 ⟨w, mem_univ _, by simp only [g', Function.update_self]⟩
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hd
        by_cases hv : v = w
        · subst hv
          exact mem_image.2 ⟨u, mem_univ _, by simp only [g', Function.update_of_ne huw, hgu]⟩
        · exact mem_image.2 ⟨v, mem_univ _, by simp only [g', Function.update_of_ne hv]⟩
    have hcn : c ∉ univ.image g := by
      intro h
      obtain ⟨v, -, hv⟩ := mem_image.1 h
      exact hc v hv
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hcn] at h1
    have h2 := hmax' g' hP'
    omega
  choose r hr using hsurj
  have hrinj : Function.Injective r := fun c d h => by rw [← hr c, ← hr d, h]
  set T := (univ.erase (g x)).image r with hT
  have colT : ∀ w ∈ T, g w ≠ g x := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hw
    rw [hr c]
    exact (mem_erase.1 hc).1
  have injT : ∀ w ∈ T, ∀ w' ∈ T, g w = g w' → w = w' := by
    intro w hw w' hw' h
    obtain ⟨c, -, rfl⟩ := mem_image.1 hw
    obtain ⟨d, -, rfl⟩ := mem_image.1 hw'
    rw [hr c, hr d] at h
    rw [h]
  have hxT : x ∉ T := fun h => colT x h rfl
  have hyT : y ∉ T := fun h => colT y h hgxy.symm
  have hTcard : T.card = q - 1 := by
    rw [card_image_of_injective _ hrinj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  set S := insert x (insert y T) with hS
  have hxS' : x ∉ insert y T := by
    rw [mem_insert]
    rintro (h | h)
    · exact hxy' h
    · exact hxT h
  have hScard : S.card = q + 1 := by
    rw [hS, card_insert_of_notMem hxS', card_insert_of_notMem hyT, hTcard]
    omega
  have memS : ∀ w ∈ S, w = x ∨ w = y ∨ w ∈ T := by
    intro w hw
    rw [hS, mem_insert, mem_insert] at hw
    exact hw
  let K : SimpleGraph V :=
    { Adj := fun u v => u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)
      symm := ⟨fun u v ⟨hu, hv, huv, h1, h2⟩ =>
        ⟨hv, hu, Ne.symm huv, fun h => h2 ⟨h.2, h.1⟩, fun h => h1 ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨fun u h => h.2.2.1 rfl⟩ }
  refine ⟨S, K, hScard, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
    fun u v => Iff.rfl, ⟨g, ?_⟩, ?_⟩
  · intro u v huv
    rcases (SimpleGraph.sup_adj _ _ _ _).1 huv with huv | ⟨hu, hv, huv, h1, h2⟩
    · exact hgp u v huv
    · rcases memS u hu with hux | huy | huT <;> rcases memS v hv with hvx | hvy | hvT
      · exact absurd (hux.trans hvx.symm) huv
      · exact absurd ⟨hux, hvy⟩ h1
      · rw [hux]
        exact (colT v hvT).symm
      · exact absurd ⟨huy, hvx⟩ h2
      · exact absurd (huy.trans hvy.symm) huv
      · rw [huy, ← hgxy]
        exact (colT v hvT).symm
      · rw [hvx]
        exact colT u huT
      · rw [hvy, ← hgxy]
        exact colT u huT
      · exact fun h => huv (injT u huT v hvT h)
  · rintro ⟨h, hh⟩
    have hcard : (univ : Finset (Fin q)).card < S.card := by
      rw [card_univ, Fintype.card_fin, hScard]
      omega
    obtain ⟨a, ha, b, hb, hab, habh⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := h)
      (fun _ _ => mem_coe.2 (mem_univ _))
    by_cases h1 : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h1
      exact hh a b ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hxy)) habh
    · by_cases h2 : a = y ∧ b = x
      · obtain ⟨rfl, rfl⟩ := h2
        exact hh a b ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl hxy.symm)) habh
      · exact hh a b ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr ⟨ha, hb, hab, h1, h2⟩)) habh

omit [Fintype V] in

theorem card_one (a b : V) (H : SimpleGraph V) (inst : Fintype H.edgeSet)
    (hH : ∀ u v, H.Adj u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) : H.edgeFinset.card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨s(a, b), ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton, Sym2.eq_iff,
      hH]

theorem final (q : ℕ) (a b : V) (H J : SimpleGraph V)
    (hH : ∀ u v, H.Adj u v ↔ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) (inst : Fintype J.edgeSet)
    (hnok : ¬ ∃ f : V → Fin q, ∀ u v, (H ⊔ J).Adj u v → f u ≠ f v) :
    (q + 1).choose 2 - 1 ≤ J.edgeFinset.card := by
  classical
  have hlow := lower q (H ⊔ J) hnok
  have hsub : (H ⊔ J).edgeFinset ⊆ insert s(a, b) J.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup] at he
    rw [Finset.mem_insert, SimpleGraph.mem_edgeFinset]
    rcases he with he | he
    · left
      induction e using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeSet, hH] at he
        rw [Sym2.eq_iff]
        exact he
    · exact Or.inr he
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

end PEqualNP.Outside.L_lib_3127_aux

theorem PEqualNP.Outside.L_lib_3127 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n q : Nat, 2 ≤ q → q < n →
  let V := Fin n
  let ok := fun (G : SimpleGraph V) =>
    ∃ f : V → Fin q, ∀ u v, G.Adj u v → f u ≠ f v
  let distinguishes := fun (G H J : SimpleGraph V) =>
    ok (G ⊔ J) ∧ ¬ ok (H ⊔ J)
  let cost := Nat.choose (q+1) 2 - 1
  (∀ G H : SimpleGraph V, (∃ J, distinguishes G H J) →
    ∃ (S : Finset V) (x y : V) (K : SimpleGraph V),
      S.card = q+1 ∧ x ∈ S ∧ y ∈ S ∧ H.Adj x y ∧
      (∀ u v, K.Adj u v ↔
        u ∈ S ∧ v ∈ S ∧ u ≠ v ∧ ¬ (u = x ∧ v = y) ∧ ¬ (u = y ∧ v = x)) ∧
      K.edgeFinset.card = cost ∧ distinguishes G H K) ∧
  (∃ H : SimpleGraph V, H.edgeFinset.card = 1 ∧
    (∃ J, distinguishes ⊥ H J) ∧
    ∀ J, distinguishes ⊥ H J → cost ≤ J.edgeFinset.card)) := by
  intro n q hq2 hqn V ok distinguishes cost
  have hcardV : q < Fintype.card V := by
    show q < Fintype.card (Fin n)
    rw [Fintype.card_fin]
    exact hqn
  refine ⟨?_, ?_⟩
  · rintro G H ⟨J, ⟨f, hf⟩, hH⟩
    have hbad : ∃ x y, H.Adj x y ∧ f x = f y := by
      by_contra hno
      push Not at hno
      apply hH
      refine ⟨f, fun u v huv => ?_⟩
      rcases (SimpleGraph.sup_adj _ _ _ _).1 huv with h | h
      · exact hno u v h
      · exact hf u v ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inr h))
    obtain ⟨x, y, hxy, hfxy⟩ := hbad
    obtain ⟨S, K, hS, hx, hy, hK, hok, hnok⟩ := L_lib_3127_aux.core q hcardV G H f
      (fun u v h => hf u v ((SimpleGraph.sup_adj _ _ _ _).2 (Or.inl h))) x y hxy hfxy
    refine ⟨S, x, y, K, hS, hx, hy, hxy, hK, ?_, hok, hnok⟩
    exact (L_lib_3127_aux.card_K S x y hx hy (H.ne_of_adj hxy) K _ hK).trans (by rw [hS])
  · have h0 : 0 < n := by omega
    have h1 : 1 < n := by omega
    let a : V := ⟨0, h0⟩
    let b : V := ⟨1, h1⟩
    have hab : a ≠ b := by
      intro h
      have := congrArg Fin.val h
      simp [a, b] at this
    let H : SimpleGraph V :=
      { Adj := fun u v => (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        symm := ⟨fun u v h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨h2, h1⟩
          · exact Or.inl ⟨h2, h1⟩⟩
        loopless := ⟨fun u h => by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hab (h1.symm.trans h2)
          · exact hab (h2.symm.trans h1)⟩ }
    have hHab : H.Adj a b := Or.inl ⟨rfl, rfl⟩
    refine ⟨H, L_lib_3127_aux.card_one a b H _ (fun u v => Iff.rfl), ?_, ?_⟩
    · obtain ⟨S, K, -, -, -, -, hok, hnok⟩ := L_lib_3127_aux.core q hcardV ⊥ H
        (fun _ => ⟨0, by omega⟩) (fun u v h => ((SimpleGraph.bot_adj u v).1 h).elim) a b hHab rfl
      exact ⟨K, hok, hnok⟩
    · rintro J ⟨-, hnok⟩
      exact L_lib_3127_aux.final q a b H J (fun u v => Iff.rfl) _ hnok
