import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3319

lemma hall (q : Nat) (hq : 3 ≤ q) (x : Fin q → Fin q) :
    (∃ g : Fin q → Fin q, Function.Injective g ∧ ∀ i, g i ≠ x i) ↔ ¬ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨g, hg, h⟩ hc
    have i0 : Fin q := ⟨0, by omega⟩
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hg (x i0)
    exact h i (hi.trans (hc i0 i))
  · intro hx
    have key : ∀ S : Finset (Fin q), S.card ≤ (S.biUnion (fun i => Finset.univ.erase (x i))).card := by
      intro S
      rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
      · simp [h]
      by_cases hS : ∀ j ∈ S, x j = x i
      · have h1 : Finset.univ.erase (x i) ⊆ S.biUnion (fun i => Finset.univ.erase (x i)) := by
          intro a ha
          exact Finset.mem_biUnion.2 ⟨i, hi, ha⟩
        have h2 : S ≠ Finset.univ := by
          intro h
          apply hx
          intro a b
          rw [hS a (h ▸ Finset.mem_univ a), hS b (h ▸ Finset.mem_univ b)]
        have h3 := Finset.card_lt_card (Finset.ssubset_univ_iff.2 h2)
        have h4 := Finset.card_le_card h1
        rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at h4
        simp only [Finset.card_univ, Fintype.card_fin] at h3 h4
        omega
      · push Not at hS
        obtain ⟨j, hj, hne⟩ := hS
        have : S.biUnion (fun i => Finset.univ.erase (x i)) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro a
          rw [Finset.mem_biUnion]
          by_cases ha : a = x i
          · exact ⟨j, hj, Finset.mem_erase.2 ⟨ha ▸ hne.symm, Finset.mem_univ _⟩⟩
          · exact ⟨i, hi, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩⟩
        rw [this]
        exact Finset.card_le_univ _
    obtain ⟨g, hg, h⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 key
    exact ⟨g, hg, fun i => (Finset.mem_erase.1 (h i)).1⟩

lemma comp_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (r : V) (S : Finset V) (hS : ∀ v ∈ S, G.Reachable r v)
    (E : Finset (Sym2 V)) (hE : ∀ v w, G.Adj v w → G.Reachable r v → s(v, w) ∈ E) :
    S.card ≤ E.card + 1 := by
  have step : ∀ v ∈ S.erase r, ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
    intro v hv
    rw [Finset.mem_erase] at hv
    obtain ⟨p, hp⟩ := (hS v hv.2).symm.exists_walk_length_eq_dist
    cases p with
    | nil => exact absurd rfl hv.1
    | cons h p' =>
      refine ⟨_, h, ?_⟩
      have := SimpleGraph.dist_le p'
      simp at hp
      omega
  choose! f hf using step
  have : (S.erase r).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun v => s(v, f v)) ?_ ?_
    · intro v hv
      have hv' : v ∈ S.erase r := hv
      exact hE _ _ (hf v hv').1 (hS v (Finset.mem_of_mem_erase hv'))
    · intro v hv w hw h
      have hv' : v ∈ S.erase r := hv
      have hw' : w ∈ S.erase r := hw
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact h1
      · have a := (hf v hv').2
        have b := (hf w hw').2
        rw [h2] at a
        rw [← h1] at b
        omega
  have := Finset.pred_card_le_card_erase (s := S) (a := r)
  omega

lemma pair_sum (q : Nat) (m : Fin q → Nat) [DecidablePred (fun z : Sym2 (Fin q) => ¬ z.IsDiag)]
    [∀ z : Sym2 (Fin q), DecidablePred (fun a => a ∈ z)] :
    ∑ z ∈ Finset.univ.filter (fun z : Sym2 (Fin q) => ¬ z.IsDiag),
      (1 + ∑ a ∈ Finset.univ.filter (fun a => a ∈ z), m a)
    = Nat.choose q 2 + (q - 1) * ∑ a, m a := by
  classical
  have hc : (Finset.univ.filter (fun z : Sym2 (Fin q) => ¬ z.IsDiag)).card = Nat.choose q 2 := by
    have := Sym2.card_subtype_not_diag (α := Fin q)
    rw [Fintype.card_subtype, Fintype.card_fin] at this
    convert this
  rw [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, mul_one, Finset.mul_sum]
  congr 1
  have e1 : ∀ z : Sym2 (Fin q), ∑ a ∈ Finset.univ.filter (fun a => a ∈ z), m a
      = ∑ a, if a ∈ z then m a else 0 := by
    intro z
    rw [Finset.sum_filter]
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (Finset.univ.filter (fun z : Sym2 (Fin q) => ¬ z.IsDiag)).filter (fun z => a ∈ z)
      = (Finset.univ.erase a).image (fun b => s(a, b)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase,
      and_true]
    constructor
    · rintro ⟨hd, ha⟩
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 ha
      exact ⟨b, fun h => hd (by simp [h]), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by simpa using hb.symm, Sym2.mem_mk_left _ _⟩
  rw [this, Finset.card_image_of_injective, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  intro b c h
  exact Sym2.congr_right.1 h

end PEqualNP.Outside.L_lib_3319

open PEqualNP.Outside.L_lib_3319 in
theorem PEqualNP.Outside.L_lib_3319 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q s k : Nat, 3 ≤ q → 1 ≤ s → 1 ≤ k → k ≤ q →
  ∀ B : Fin k → Fin q → Finset (Fin s),
  (∀ j i, (B j i).Nonempty) →
  (∀ j l, j ≠ l → ∀ i, Disjoint (B j i) (B l i)) →
  (k = q → ∀ i, ∀ u : Fin s, ∃ j, u ∈ B j i) →
  (k + 1 = q → ∃ i, ∀ u : Fin s, ∃ j, u ∈ B j i) →
  let T := Fin q × Fin s
  let A := Fin q → Fin s
  let D := Finset.univ.filter (fun x : A => ∃ j, ∀ i, x i ∈ B j i)
  let used := Finset.univ.sum (fun j => Finset.univ.sum (fun i => (B j i).card))
  let edges := Nat.choose q 2 + (q - 1)*(used - k)
  let fresh := q - k - (q*s - used)
  let works := fun (t : Nat) (H : SimpleGraph (T ⊕ Fin t)) =>
    ∀ F : Finset A,
      (∃ c : (T ⊕ Fin t) → Fin q,
        (∀ v w, H.Adj v w → c v ≠ c w) ∧
        ∀ y ∈ F, ∃ g : Fin q → Fin q, Function.Injective g ∧
          ∀ i, g i ≠ c (Sum.inl (i, y i))) ↔ Disjoint F D
  (∀ t : Nat, ∀ H : SimpleGraph (T ⊕ Fin t),
    works t H → edges ≤ H.edgeFinset.card ∧ fresh ≤ t) ∧
  (∃ H : SimpleGraph (T ⊕ Fin fresh), works fresh H ∧ H.edgeFinset.card = edges)) := by
  classical
  intro q s k hq hs hk hkq B hne hdisj hfull hone T A D used edges fresh works
  choose b hb using hne
  let i0 : Fin q := ⟨0, by omega⟩
  let i1 : Fin q := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have other : ∀ i : Fin q, ∃ i', i' ≠ i := by
    intro i
    by_cases h : i = i0
    · exact ⟨i1, h ▸ h01.symm⟩
    · exact ⟨i0, Ne.symm h⟩
  have uniq : ∀ i u j l, u ∈ B j i → u ∈ B l i → j = l := by
    intro i u j l h1 h2
    by_contra h
    exact Finset.disjoint_left.1 (hdisj j l h i) h1 h2
  let V : Fin k → Finset T := fun j => Finset.univ.filter (fun v => v.2 ∈ B j v.1)
  have hV : ∀ j v, v ∈ V j ↔ v.2 ∈ B j v.1 := by
    intro j v
    simp [V]
  have hbV : ∀ j i, (i, b j i) ∈ V j := fun j i => (hV _ _).2 (hb j i)
  have Vcard : ∀ j, (V j).card = ∑ i, (B j i).card := by
    intro j
    have : V j = Finset.univ.biUnion (fun i => (B j i).image (fun u => (i, u))) := by
      ext ⟨i, u⟩
      simp only [hV, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨i, u, h, rfl⟩, fun ⟨a, c, h, e⟩ => by cases e; exact h⟩
    rw [this, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun i _ => Finset.card_image_of_injective _ ?_)
      intro x y h
      exact (Prod.ext_iff.1 h).2
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
      exact hxy (Prod.ext_iff.1 h).1.symm
  have Vsum : ∑ j, (V j).card = used := Finset.sum_congr rfl (fun j _ => Vcard j)
  have V2 : ∀ j, ∀ v ∈ V j, ∃ w ∈ V j, w ≠ v := by
    intro j v _
    obtain ⟨i, hi⟩ := other v.1
    exact ⟨_, hbV j i, fun h => hi (congrArg Prod.fst h)⟩
  have Vdisj : ∀ j l v, v ∈ V j → v ∈ V l → j = l := by
    intro j l v h1 h2
    exact uniq _ _ _ _ ((hV _ _).1 h1) ((hV _ _).1 h2)
  let Bx : Finset T := Finset.univ.biUnion V
  have Bxcard : Bx.card = used := by
    rw [← Vsum]
    apply Finset.card_biUnion
    intro j _ l _ h
    rw [Function.onFun, Finset.disjoint_left]
    intro v h1 h2
    exact h (Vdisj _ _ _ h1 h2)
  have Ncard : (Finset.univ \ Bx).card = q*s - used := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Bxcard]
    simp [T]
  have usedk : ∑ j, ((V j).card - 1) = used - k := by
    have : ∑ j, ((V j).card - 1) + k = used := by
      have h1 : ∑ j : Fin k, (((V j).card - 1) + 1) = used := by
        rw [← Vsum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have : 0 < (V j).card := Finset.card_pos.2 ⟨_, hbV j i0⟩
        omega
      rw [Finset.sum_add_distrib] at h1
      simpa using h1
    omega
  have hDm : ∀ y : A, y ∈ D ↔ ∃ j, ∀ i, y i ∈ B j i := fun y => by simp [D]
  have lower : ∀ t : Nat, ∀ H : SimpleGraph (T ⊕ Fin t),
      works t H → edges ≤ H.edgeFinset.card ∧ fresh ≤ t := by
    intro t H hw
    have hD : ∀ c : (T ⊕ Fin t) → Fin q, (∀ v w, H.Adj v w → c v ≠ c w) →
        ∀ y : A, y ∈ D → ∀ i i', c (Sum.inl (i, y i)) = c (Sum.inl (i', y i')) := by
      intro c hc y hy
      by_contra hn
      have := (hw {y}).1 ⟨c, hc, fun z hz => by
        rw [Finset.mem_singleton] at hz
        subst hz
        exact (hall q hq _).2 hn⟩
      exact Finset.disjoint_singleton_left.1 this hy
    have hmono : ∀ c : (T ⊕ Fin t) → Fin q, (∀ v w, H.Adj v w → c v ≠ c w) →
        ∀ j, ∀ v ∈ V j, ∀ w ∈ V j, c (Sum.inl v) = c (Sum.inl w) := by
      intro c hc j
      have diff : ∀ v ∈ V j, ∀ w ∈ V j, v.1 ≠ w.1 → c (Sum.inl v) = c (Sum.inl w) := by
        intro v hv w hw' h
        let y : A := Function.update (Function.update (b j) v.1 v.2) w.1 w.2
        have hy : y ∈ D := by
          refine (hDm _).2 ⟨j, fun i => ?_⟩
          simp only [y, Function.update_apply]
          split_ifs with h1 h2
          · exact h1 ▸ (hV _ _).1 hw'
          · exact h2 ▸ (hV _ _).1 hv
          · exact hb j i
        have e1 : y v.1 = v.2 := by simp [y, Function.update_of_ne h]
        have e2 : y w.1 = w.2 := by simp [y]
        have := hD c hc y hy v.1 w.1
        rwa [e1, e2] at this
      intro v hv w hw'
      by_cases h : v.1 = w.1
      · obtain ⟨i, hi⟩ := other v.1
        rw [diff v hv _ (hbV j i) hi.symm]
        exact (diff w hw' _ (hbV j i) (h ▸ hi.symm)).symm
      · exact diff v hv w hw' h
    obtain ⟨c0, hc0, hg⟩ := (hw (Finset.univ \ D)).2 Finset.sdiff_disjoint
    have nm : ∀ y : A, (∀ i i', c0 (Sum.inl (i, y i)) = c0 (Sum.inl (i', y i'))) → y ∈ D := by
      intro y hy
      by_contra h
      exact (hall q hq _).1 (hg y (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩)) hy
    let κ : Fin k → Fin q := fun j => c0 (Sum.inl (i0, b j i0))
    have hκ : ∀ j, ∀ v ∈ V j, c0 (Sum.inl v) = κ j :=
      fun j v hv => hmono c0 hc0 j v hv _ (hbV j i0)
    have κinj : Function.Injective κ := by
      intro j l h
      let y : A := Function.update (b j) i1 (b l i1)
      have hy : y ∈ D := by
        apply nm
        have : ∀ i, c0 (Sum.inl (i, y i)) = κ j := by
          intro i
          by_cases hi : i = i1
          · subst hi
            have : y i1 = b l i1 := by simp [y]
            rw [this, h]
            exact hκ l _ (hbV l i1)
          · have : y i = b j i := by simp [y, Function.update_of_ne hi]
            rw [this]
            exact hκ j _ (hbV j i)
        intro i i'
        rw [this, this]
      obtain ⟨m, hm⟩ := (hDm _).1 hy
      have a1 : m = l := by
        have := hm i1
        simp only [y, Function.update_self] at this
        exact uniq _ _ _ _ this (hb l i1)
      have a0 : m = j := by
        have := hm i0
        simp only [y, Function.update_of_ne h01] at this
        exact uniq _ _ _ _ this (hb j i0)
      exact a0.symm.trans a1
    have nbr : ∀ c : (T ⊕ Fin t) → Fin q, (∀ v w, H.Adj v w → c v ≠ c w) →
        ∀ j, ∀ v ∈ V j, ∀ a, a ≠ c (Sum.inl v) → ∃ w, H.Adj (Sum.inl v) w ∧ c w = a := by
      intro c hc j v hv a ha
      by_contra hn
      push Not at hn
      let c' := Function.update c (Sum.inl v) a
      have hc' : ∀ x y, H.Adj x y → c' x ≠ c' y := by
        intro x y hxy
        simp only [c', Function.update_apply]
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hxy.ne
        · exact (hn y (h1 ▸ hxy)).symm
        · exact hn x (h2 ▸ hxy.symm)
        · exact hc x y hxy
      obtain ⟨w, hw', hwv⟩ := V2 j v hv
      have := hmono c' hc' j v hv w hw'
      have e1 : c' (Sum.inl v) = a := by simp [c']
      have e2 : c' (Sum.inl w) = c (Sum.inl w) :=
        Function.update_of_ne (fun h => hwv (Sum.inl_injective h)) _ _
      rw [e1, e2, hmono c hc j w hw' v hv] at this
      exact ha this
    let n : Fin q → Nat := fun a => if h : ∃ j, κ j = a then (V h.choose).card else 1
    have nocc : ∀ j, n (κ j) = (V j).card := by
      intro j
      have h : ∃ l, κ l = κ j := ⟨j, rfl⟩
      simp only [n, dif_pos h]
      rw [κinj h.choose_spec]
    have nfree : ∀ a, (¬ ∃ j, κ j = a) → n a = 1 := fun a h => dif_neg h
    have npos : ∀ a, 1 ≤ n a := by
      intro a
      by_cases h : ∃ j, κ j = a
      · obtain ⟨j, rfl⟩ := h
        rw [nocc]
        exact Finset.card_pos.2 ⟨_, hbV j i0⟩
      · rw [nfree a h]
    have fiber : ∀ a c : Fin q, a ≠ c →
        n a + n c - 1 ≤ (H.edgeFinset.filter (fun e => Sym2.map c0 e = s(a, c))).card := by
      intro a d had
      set F := H.edgeFinset.filter (fun e => Sym2.map c0 e = s(a, d)) with hF
      let G : SimpleGraph (T ⊕ Fin t) :=
        { Adj := fun x y => H.Adj x y ∧ s(c0 x, c0 y) = s(a, d)
          symm := ⟨fun x y h => ⟨h.1.symm, Sym2.eq_swap.trans h.2⟩⟩
          loopless := ⟨fun x h => H.irrefl h.1⟩ }
      have GF : ∀ x y, G.Adj x y → s(x, y) ∈ F := by
        intro x y h
        rw [hF, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨h.1, by rw [Sym2.map_mk]; exact h.2⟩
      have occ : ∀ j (e : Fin q), κ j ≠ e → s(κ j, e) = s(a, d) →
          (∀ v ∈ V j, G.Reachable (Sum.inl (i0, b j i0)) (Sum.inl v)) ∧
          ∃ w, G.Adj (Sum.inl (i0, b j i0)) w ∧ c0 w = e := by
        intro j e hje hse
        set r : T ⊕ Fin t := Sum.inl (i0, b j i0) with hr
        have hr0 : c0 r = κ j := rfl
        have col : ∀ x, G.Reachable r x → c0 x = κ j ∨ c0 x = e := by
          intro x hx
          rw [SimpleGraph.reachable_iff_reflTransGen] at hx
          induction hx with
          | refl => exact Or.inl hr0
          | tail _ h _ =>
            have h2 := h.2.trans hse.symm
            rcases Sym2.eq_iff.1 h2 with ⟨_, h3⟩ | ⟨_, h3⟩
            · exact Or.inr h3
            · exact Or.inl h3
        constructor
        · intro v hv
          by_contra hn
          let c' := fun x => if G.Reachable r x then Equiv.swap (κ j) e (c0 x) else c0 x
          have mix : ∀ x y, H.Adj x y → G.Reachable r x → ¬ G.Reachable r y →
              Equiv.swap (κ j) e (c0 x) ≠ c0 y := by
            intro x y hxy hx hy h
            apply hy
            refine hx.trans (SimpleGraph.Adj.reachable (show G.Adj x y from ⟨hxy, ?_⟩))
            rw [← hse, ← h]
            rcases col x hx with h1 | h1
            · rw [h1, Equiv.swap_apply_left]
            · rw [h1, Equiv.swap_apply_right]
              exact Sym2.eq_swap
          have hc' : ∀ x y, H.Adj x y → c' x ≠ c' y := by
            intro x y hxy
            simp only [c']
            split_ifs with h1 h2 h2
            · exact fun h => hc0 x y hxy ((Equiv.swap (κ j) e).injective h)
            · exact mix x y hxy h1 h2
            · exact (mix y x hxy.symm h2 h1).symm
            · exact hc0 x y hxy
          have := hmono c' hc' j _ (hbV j i0) v hv
          have e1 : c' r = e := by
            simp only [c', if_pos (SimpleGraph.Reachable.refl r), hr0, Equiv.swap_apply_left]
          have e2 : c' (Sum.inl v) = κ j := by
            simp only [c', if_neg hn]
            exact hκ j v hv
          change c' r = c' (Sum.inl v) at this
          rw [e1, e2] at this
          exact hje this.symm
        · obtain ⟨w, hw1, hw2⟩ := nbr c0 hc0 j _ (hbV j i0) e hje.symm
          refine ⟨w, ⟨hw1, ?_⟩, hw2⟩
          show s(c0 r, c0 w) = s(a, d)
          rw [hr0, hw2]
          exact hse
      have single : ∀ j (e : Fin q), κ j ≠ e → s(κ j, e) = s(a, d) →
          (V j).card ≤ (F.filter (fun z => ∀ x ∈ z,
            G.Reachable (Sum.inl (i0, b j i0)) x)).card := by
        intro j e hje hse
        obtain ⟨h1, w, hw1, hw2⟩ := occ j e hje hse
        have := comp_bound G (Sum.inl (i0, b j i0)) (insert w ((V j).image Sum.inl)) (by
          intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv
          · exact hw1.reachable
          · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
            exact h1 v' hv') (F.filter (fun z => ∀ x ∈ z,
            G.Reachable (Sum.inl (i0, b j i0)) x)) (by
          intro v v' h hr
          refine Finset.mem_filter.2 ⟨GF _ _ h, fun x hx => ?_⟩
          rcases Sym2.mem_iff.1 hx with rfl | rfl
          · exact hr
          · exact hr.trans h.reachable)
        have hw3 : w ∉ (V j).image Sum.inl := by
          intro h
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
          exact hje ((hκ j v hv).symm.trans hw2)
        rw [Finset.card_insert_of_notMem hw3, Finset.card_image_of_injective _ Sum.inl_injective]
          at this
        omega
      have one : ∀ j (e : Fin q), κ j ≠ e → s(κ j, e) = s(a, d) → (¬ ∃ l, κ l = e) →
          n (κ j) + n e - 1 ≤ F.card := by
        intro j e hje hse he
        rw [nocc, nfree e he]
        have := (single j e hje hse).trans (Finset.card_filter_le _ _)
        omega
      by_cases ha : ∃ j, κ j = a
      · obtain ⟨j, hj⟩ := ha
        by_cases hd : ∃ l, κ l = d
        · obtain ⟨l, hl⟩ := hd
          have hjd : κ j ≠ d := hj ▸ had
          have hla : κ l ≠ a := hl ▸ had.symm
          have s1 : s(κ j, d) = s(a, d) := by rw [hj]
          have s2 : s(κ l, a) = s(a, d) := by rw [hl]; exact Sym2.eq_swap
          have na : n a = (V j).card := hj ▸ nocc j
          have nd : n d = (V l).card := hl ▸ nocc l
          rw [na, nd]
          by_cases hr : G.Reachable (Sum.inl (i0, b j i0)) (Sum.inl (i0, b l i0))
          · have := comp_bound G (Sum.inl (i0, b j i0)) ((V j ∪ V l).image Sum.inl) (by
              intro v hv
              obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
              rcases Finset.mem_union.1 hv' with h | h
              · exact (occ j d hjd s1).1 v' h
              · exact hr.trans ((occ l a hla s2).1 v' h)) F (fun v w h _ => GF v w h)
            have dj : Disjoint (V j) (V l) := by
              rw [Finset.disjoint_left]
              intro v h1 h2
              have := Vdisj _ _ _ h1 h2
              subst this
              exact had (hj.symm.trans hl)
            rw [Finset.card_image_of_injective _ Sum.inl_injective,
              Finset.card_union_of_disjoint dj] at this
            omega
          · have c1 := single j d hjd s1
            have c2 := single l a hla s2
            have dj : Disjoint (F.filter (fun z => ∀ x ∈ z,
                G.Reachable (Sum.inl (i0, b j i0)) x))
                (F.filter (fun z => ∀ x ∈ z, G.Reachable (Sum.inl (i0, b l i0)) x)) := by
              rw [Finset.disjoint_left]
              intro z h1 h2
              induction z using Sym2.ind with
              | h x y =>
                have p := (Finset.mem_filter.1 h1).2 x (Sym2.mem_mk_left _ _)
                have p' := (Finset.mem_filter.1 h2).2 x (Sym2.mem_mk_left _ _)
                exact hr (p.trans p'.symm)
            have := Finset.card_le_card (Finset.union_subset
              (Finset.filter_subset (fun z => ∀ x ∈ z, G.Reachable (Sum.inl (i0, b j i0)) x) F)
              (Finset.filter_subset (fun z => ∀ x ∈ z, G.Reachable (Sum.inl (i0, b l i0)) x) F))
            rw [Finset.card_union_of_disjoint dj] at this
            omega
        · subst hj
          exact one j d had rfl hd
      · by_cases hd : ∃ l, κ l = d
        · obtain ⟨l, hl⟩ := hd
          subst hl
          have := one l a had.symm Sym2.eq_swap ha
          omega
        · rw [nfree a ha, nfree d hd]
          show 1 ≤ F.card
          rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
          intro h0
          let c' := fun x => if c0 x = d then a else c0 x
          have noad : ∀ x y, H.Adj x y → c0 x = d → c0 y ≠ a := by
            intro x y hxy h1 h2
            have : s(x, y) ∈ F := GF x y ⟨hxy, by rw [h1, h2]; exact Sym2.eq_swap⟩
            rw [h0] at this
            simp at this
          have hc' : ∀ x y, H.Adj x y → c' x ≠ c' y := by
            intro x y hxy
            simp only [c']
            split_ifs with h1 h2 h2
            · exact absurd (h1.trans h2.symm) (hc0 x y hxy)
            · exact (noad x y hxy h1).symm
            · exact noad y x hxy.symm h2
            · exact hc0 x y hxy
          let j : Fin k := ⟨0, by omega⟩
          have e1 : c' (Sum.inl (i0, b j i0)) = κ j := by
            have : c0 (Sum.inl (i0, b j i0)) ≠ d := fun h => hd ⟨j, h⟩
            simp only [c', if_neg this]
            rfl
          obtain ⟨w, _, hw2⟩ := nbr c' hc' j _ (hbV j i0) d (by
            rw [e1]
            exact fun h => hd ⟨j, h.symm⟩)
          simp only [c'] at hw2
          split_ifs at hw2 with h
          · exact had hw2
          · exact h hw2
    constructor
    · have total : H.edgeFinset.card = ∑ z : Sym2 (Fin q),
          (H.edgeFinset.filter (fun e => Sym2.map c0 e = z)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      have le1 : ∑ z ∈ Finset.univ.filter (fun z : Sym2 (Fin q) => ¬ z.IsDiag),
          (1 + ∑ a ∈ Finset.univ.filter (fun a => a ∈ z), (n a - 1)) ≤ H.edgeFinset.card := by
        rw [total]
        refine le_trans (Finset.sum_le_sum (fun z hz => ?_))
          (Finset.sum_le_sum_of_subset (Finset.filter_subset
            (fun z : Sym2 (Fin q) => ¬ z.IsDiag) Finset.univ))
        have hz' := (Finset.mem_filter.1 hz).2
        induction z using Sym2.ind with
        | h a d =>
          have had : a ≠ d := by simpa using hz'
          have : Finset.univ.filter (fun x => x ∈ s(a, d)) = {a, d} := by
            ext x
            simp
          rw [this, Finset.sum_pair had]
          have := fiber a d had
          have := npos a
          have := npos d
          omega
      rw [pair_sum] at le1
      have : ∑ a, (n a - 1) = used - k := by
        rw [← usedk]
        have h1 : ∑ a ∈ Finset.univ.image κ, (n a - 1) = ∑ a, (n a - 1) := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          rw [nfree a (fun ⟨j, hj⟩ => ha (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩))]
          try exact Nat.sub_self 1
        rw [← h1, Finset.sum_image (fun x _ y _ h => κinj h)]
        exact Finset.sum_congr rfl (fun j _ => by rw [nocc])
      rw [this] at le1
      exact le1
    · let M := Finset.univ \ Finset.univ.image κ
      have Mc : M.card = q - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ κinj]
        simp
      let W : Finset (T ⊕ Fin t) := (Finset.univ \ Bx).image Sum.inl ∪ Finset.univ.image Sum.inr
      have : M ⊆ W.image c0 := by
        intro a ha
        have ha' : ∀ j, κ j ≠ a := fun j h =>
          (Finset.mem_sdiff.1 ha).2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, h⟩)
        let j : Fin k := ⟨0, by omega⟩
        obtain ⟨w, _, hw2⟩ := nbr c0 hc0 j _ (hbV j i0) a (ha' j).symm
        refine Finset.mem_image.2 ⟨w, ?_, hw2⟩
        rcases w with v | x
        · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, ?_, rfl⟩)
          refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩
          obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 h
          exact ha' l ((hκ l v hl).symm.trans hw2)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h1 := (Finset.card_le_card this).trans (Finset.card_image_le)
      have h2 := h1.trans (Finset.card_union_le _ _)
      rw [Mc, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Ncard] at h2
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      simp only [fresh]
      omega
  refine ⟨lower, ?_⟩
  let W : Finset (T ⊕ Fin fresh) := (Finset.univ \ Bx).image Sum.inl ∪ Finset.univ.image Sum.inr
  let M : Finset (Fin q) := Finset.univ.filter (fun a => k ≤ a.val)
  have Wc : M.card ≤ W.card := by
    have h1 : M.card = q - k := by
      have h2 : (Finset.univ.filter (fun a : Fin q => a.val < k)).card = k := by
        have : Finset.univ.filter (fun a : Fin q => a.val < k)
            = Finset.univ.image (Fin.castLE hkq) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro h
            exact ⟨⟨a.val, h⟩, rfl⟩
          · rintro ⟨j, rfl⟩
            exact j.isLt
        rw [this, Finset.card_image_of_injective _ (Fin.castLE_injective hkq)]
        simp
      have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun a : Fin q => a.val < k)
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at h3
      simp only [M]
      omega
    have : W.card = (q*s - used) + fresh := by
      simp only [W]
      rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective, Ncard]
      · simp
      · rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, _, h⟩ := Finset.mem_image.1 h2
        cases h
    rw [h1, this]
    simp only [fresh]
    omega
  obtain ⟨ρ⟩ : Nonempty (M ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using Wc)
  have ρN : ∀ a : M, ∀ v : T, (ρ a).1 = Sum.inl v → v ∉ Bx := by
    intro a v h
    have := (ρ a).2
    rw [h] at this
    rcases Finset.mem_union.1 this with h' | h'
    · obtain ⟨v', hv', e⟩ := Finset.mem_image.1 h'
      rw [← Sum.inl_injective e]
      exact (Finset.mem_sdiff.1 hv').2
    · obtain ⟨_, _, e⟩ := Finset.mem_image.1 h'
      cases e
  have ρinj : ∀ a a' : M, (ρ a).1 = (ρ a').1 → a = a' :=
    fun a a' h => ρ.injective (Subtype.ext h)
  have filler : ∃ f : T → Fin q, (∀ v, v ∉ Bx → k ≤ (f v).val) ∧
      (∀ a : M, ∀ v, (ρ a).1 = Sum.inl v → f v = a.1) ∧
      (∀ a : Fin q, k ≤ a.val → ∃ i, ∀ u, (i, u) ∉ Bx → f (i, u) ≠ a) := by
    have build : ∀ g : T → Fin q, (∀ v, k ≤ (g v).val ∨ v ∈ Bx) →
        (∀ a : Fin q, k ≤ a.val → ∃ i, ∀ u, (i, u) ∉ Bx →
          (∀ a' : M, (ρ a').1 = Sum.inl (i, u) → a'.1 ≠ a) ∧
          ((¬ ∃ a' : M, (ρ a').1 = Sum.inl (i, u)) → g (i, u) ≠ a)) →
        ∃ f : T → Fin q, (∀ v, v ∉ Bx → k ≤ (f v).val) ∧
          (∀ a : M, ∀ v, (ρ a).1 = Sum.inl v → f v = a.1) ∧
          (∀ a : Fin q, k ≤ a.val → ∃ i, ∀ u, (i, u) ∉ Bx → f (i, u) ≠ a) := by
      intro g hg h3
      let f : T → Fin q := fun v =>
        if h : ∃ a : M, (ρ a).1 = Sum.inl v then h.choose.1 else g v
      have f1 : ∀ a : M, ∀ v, (ρ a).1 = Sum.inl v → f v = a.1 := by
        intro a v h
        have he : ∃ a : M, (ρ a).1 = Sum.inl v := ⟨a, h⟩
        simp only [f, dif_pos he]
        rw [ρinj _ _ (he.choose_spec.trans h.symm)]
      refine ⟨f, ?_, f1, ?_⟩
      · intro v hv
        by_cases h : ∃ a : M, (ρ a).1 = Sum.inl v
        · obtain ⟨a, ha⟩ := h
          rw [f1 a v ha]
          exact (Finset.mem_filter.1 a.2).2
        · simp only [f, dif_neg h]
          exact (hg v).resolve_right hv
      · intro a ha
        obtain ⟨i, hi⟩ := h3 a ha
        refine ⟨i, fun u hu => ?_⟩
        by_cases h : ∃ a' : M, (ρ a').1 = Sum.inl (i, u)
        · obtain ⟨a', ha'⟩ := h
          rw [f1 a' _ ha']
          exact (hi u hu).1 a' ha'
        · simp only [f, dif_neg h]
          exact (hi u hu).2 h
    have full : ∀ i, (∀ u : Fin s, ∃ j, u ∈ B j i) → ∀ u, (i, u) ∈ Bx := by
      intro i h u
      obtain ⟨j, hj⟩ := h u
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, (hV _ _).2 hj⟩
    rcases (by omega : k = q ∨ k + 1 = q ∨ k + 2 ≤ q) with h | h | h
    · have all : ∀ v : T, v ∈ Bx := fun v => full v.1 (hfull h v.1) v.2
      refine ⟨fun _ => i0, fun v hv => absurd (all v) hv, fun a => ?_,
        fun a _ => ⟨i0, fun u hu => absurd (all _) hu⟩⟩
      have := (Finset.mem_filter.1 a.2).2
      have := a.1.isLt
      omega
    · obtain ⟨i, hi⟩ := hone h
      let r : Fin q := ⟨k, by omega⟩
      have only : ∀ a : Fin q, k ≤ a.val → a = r := by
        intro a ha
        apply Fin.ext
        have := a.isLt
        simp only [r]
        omega
      refine ⟨fun _ => r, fun _ _ => le_refl _, ?_,
        fun a _ => ⟨i, fun u hu => absurd (full i hi u) hu⟩⟩
      intro a v _
      exact (only a.1 (Finset.mem_filter.1 a.2).2).symm
    · let r : Fin q := ⟨k, by omega⟩
      let r' : Fin q := ⟨k+1, by omega⟩
      have hrr : r ≠ r' := by simp [r, r', Fin.ext_iff]
      let rM : M := ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_refl _⟩⟩
      obtain ⟨p, hp⟩ : ∃ p : Fin q, ∀ u, (ρ rM).1 ≠ Sum.inl (p, u) := by
        rcases hx : (ρ rM).1 with v | x
        · obtain ⟨p, hp⟩ := other v.1
          exact ⟨p, fun u h => hp (congrArg Prod.fst (Sum.inl_injective h)).symm⟩
        · exact ⟨i0, fun u h => by cases h⟩
      refine build (fun v => if v.1 = p then r' else r) ?_ ?_
      · intro v
        left
        try dsimp only
        split_ifs <;> simp [r, r']
      intro a _
      by_cases har : a = r
      · refine ⟨p, fun u _ => ⟨?_, ?_⟩⟩
        · intro a' ha' h
          have : a' = rM := Subtype.ext (h.trans har)
          exact hp u (this ▸ ha')
        · intro _
          simp only [if_true]
          rw [har]
          exact hrr.symm
      · have : ∃ i : Fin q, i ≠ p ∧ ∀ a' : M, a'.1 = a → ∀ u, (ρ a').1 ≠ Sum.inl (i, u) := by
          let avoid : Fin q := if h : ∃ v : T, ∃ a' : M, a'.1 = a ∧ (ρ a').1 = Sum.inl v
            then h.choose.1 else p
          obtain ⟨i, hi⟩ : ∃ i : Fin q, i ∉ ({p, avoid} : Finset (Fin q)) := by
            by_contra hn
            push Not at hn
            have := Finset.card_le_card (s := Finset.univ) (t := {p, avoid}) (fun x _ => hn x)
            have h2 := Finset.card_le_two (a := p) (b := avoid)
            simp only [Finset.card_univ, Fintype.card_fin] at this
            omega
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          refine ⟨i, hi.1, fun a' ha' u h => ?_⟩
          have he : ∃ v : T, ∃ a' : M, a'.1 = a ∧ (ρ a').1 = Sum.inl v := ⟨_, a', ha', h⟩
          apply hi.2
          simp only [avoid, dif_pos he]
          obtain ⟨a'', ha'', h''⟩ := he.choose_spec
          have e1 : a'' = a' := Subtype.ext (ha''.trans ha'.symm)
          rw [e1] at h''
          exact congrArg Prod.fst (Sum.inl_injective (h.symm.trans h''))
        obtain ⟨i, hip, hi⟩ := this
        refine ⟨i, fun u _ => ⟨fun a' ha' h => hi a' h u ha', fun _ => ?_⟩⟩
        simp only [if_neg hip]
        exact Ne.symm har
  obtain ⟨f, f1, f2, f3⟩ := filler
  let box : T ⊕ Fin fresh → Prop := fun x => ∃ v ∈ Bx, x = Sum.inl v
  let col : T ⊕ Fin fresh → Fin q := Sum.elim
    (fun v => if h : ∃ j, v ∈ V j then Fin.castLE hkq h.choose else f v)
    (fun x => if h : ∃ a : M, (ρ a).1 = Sum.inr x then h.choose.1 else i0)
  have colbox : ∀ j, ∀ v ∈ V j, col (Sum.inl v) = Fin.castLE hkq j := by
    intro j v hv
    have h : ∃ j, v ∈ V j := ⟨j, hv⟩
    simp only [col, Sum.elim_inl, dif_pos h]
    rw [Vdisj _ _ _ h.choose_spec hv]
  have colN : ∀ v, v ∉ Bx → col (Sum.inl v) = f v := by
    intro v hv
    have h : ¬ ∃ j, v ∈ V j := fun ⟨j, hj⟩ =>
      hv (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp only [col, Sum.elim_inl, dif_neg h]
  let rep : Fin q → T ⊕ Fin fresh := fun a =>
    if h : a.val < k then Sum.inl (i0, b ⟨a.val, h⟩ i0)
    else (ρ ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩⟩).1
  have colrep : ∀ a, col (rep a) = a := by
    intro a
    by_cases h : a.val < k
    · simp only [rep, dif_pos h]
      rw [colbox _ _ (hbV _ i0)]
      rfl
    · simp only [rep, dif_neg h]
      set aM : M := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩⟩ with haM
      rcases hx : (ρ aM).1 with v | x
      · rw [colN v (ρN aM v hx), f2 aM v hx]
      · have he : ∃ a : M, (ρ a).1 = Sum.inr x := ⟨aM, hx⟩
        simp only [col, Sum.elim_inr, dif_pos he]
        rw [ρinj _ _ (he.choose_spec.trans hx.symm)]
  let H : SimpleGraph (T ⊕ Fin fresh) :=
    { Adj := fun x y => col x ≠ col y ∧
        ((x = rep (col x) ∧ (y = rep (col y) ∨ box y)) ∨ (box x ∧ y = rep (col y)))
      symm := ⟨fun x y h => ⟨h.1.symm, by
        rcases h.2 with ⟨a, c | c⟩ | ⟨a, c⟩
        · exact Or.inl ⟨c, Or.inl a⟩
        · exact Or.inr ⟨c, a⟩
        · exact Or.inl ⟨c, Or.inr a⟩⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have works_H : works fresh H := by
    intro F
    constructor
    · rintro ⟨c, hc, hg⟩
      rw [Finset.disjoint_left]
      intro y hy hyD
      obtain ⟨j, hj⟩ := (hDm _).1 hyD
      have cinj : Function.Injective (fun a => c (rep a)) := by
        intro a a' h
        by_contra hne
        refine hc (rep a) (rep a') (show H.Adj _ _ from ⟨?_, Or.inl ⟨?_, Or.inl ?_⟩⟩) h
        · rwa [colrep, colrep]
        · rw [colrep]
        · rw [colrep]
      have csur := Finite.surjective_of_injective cinj
      have same : ∀ v ∈ V j, c (Sum.inl v) = c (rep (Fin.castLE hkq j)) := by
        intro v hv
        obtain ⟨a, ha⟩ := csur (c (Sum.inl v))
        dsimp only at ha
        by_cases haj : a = Fin.castLE hkq j
        · rw [← ha, haj]
        exfalso
        have hcv := colbox j v hv
        refine hc (Sum.inl v) (rep a) (show H.Adj _ _ from ⟨?_, Or.inr ⟨?_, ?_⟩⟩) ha.symm
        · rw [hcv, colrep]
          exact Ne.symm haj
        · exact ⟨v, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hv⟩, rfl⟩
        · rw [colrep]
      refine (hall q hq _).1 (hg y hy) (fun i i' => ?_)
      rw [same _ ((hV j (i, y i)).2 (hj i)), same _ ((hV j (i', y i')).2 (hj i'))]
    · intro hF
      refine ⟨col, fun v w h => h.1, fun y hy => (hall q hq _).2 (fun hm => ?_)⟩
      apply Finset.disjoint_left.1 hF hy
      refine (hDm _).2 ?_
      by_cases h : (col (Sum.inl (i0, y i0))).val < k
      · refine ⟨⟨_, h⟩, fun i => ?_⟩
        by_cases hb' : (i, y i) ∈ Bx
        · obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hb'
          have : l = ⟨_, h⟩ := by
            apply Fin.ext
            have := congrArg Fin.val ((colbox l _ hl).symm.trans (hm i i0))
            simpa using this
          rw [← this]
          exact (hV l (i, y i)).1 hl
        · exfalso
          have h1 := f1 _ hb'
          rw [← colN _ hb', hm i i0] at h1
          omega
      · exfalso
        have nb : ∀ i, (i, y i) ∉ Bx := by
          intro i hb'
          obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.1 hb'
          have := congrArg Fin.val ((colbox l _ hl).symm.trans (hm i i0))
          simp only [Fin.val_castLE] at this
          have := l.isLt
          omega
        obtain ⟨i, hi⟩ := f3 _ (not_lt.1 h)
        apply hi (y i) (nb i)
        rw [← colN _ (nb i)]
        exact hm i i0
  refine ⟨H, works_H, le_antisymm ?_ (lower fresh H works_H).1⟩
  let X1 := (Finset.univ.filter (fun z : Sym2 (Fin q) => ¬ z.IsDiag)).image (Sym2.map rep)
  let R := Finset.univ.image (fun j : Fin k => (i0, b j i0))
  let P := (Bx \ R).sigma (fun v => Finset.univ.erase (col (Sum.inl v)))
  let X2 := P.image (fun p => s(Sum.inl p.1, rep p.2))
  have sub : ∀ e, e ∈ H.edgeSet → e ∈ X1 ∪ X2 := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet] at he
      have both : ∀ x y : T ⊕ Fin fresh, col x ≠ col y → x = rep (col x) → y = rep (col y) →
          s(x, y) ∈ X1 := by
        intro x y h h1 h2
        refine Finset.mem_image.2 ⟨s(col x, col y), ?_, ?_⟩
        · simpa using h
        · rw [Sym2.map_mk, ← h1, ← h2]
      have half : ∀ x y : T ⊕ Fin fresh, col x ≠ col y → box x → y = rep (col y) →
          s(x, y) ∈ X1 ∪ X2 := by
        intro x y h h1 h2
        by_cases hx : x = rep (col x)
        · exact Finset.mem_union_left _ (both x y h hx h2)
        obtain ⟨v, hv, rfl⟩ := h1
        refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨v, col y⟩, ?_, ?_⟩)
        · refine Finset.mem_sigma.2 ⟨Finset.mem_sdiff.2 ⟨hv, fun hR => ?_⟩,
            Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ _⟩⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hR
          apply hx
          have hj' : (i0, b j i0) = v := hj
          have hcv : col (Sum.inl v) = Fin.castLE hkq j := colbox j v (hj' ▸ hbV j i0)
          rw [hcv]
          have hlt : (Fin.castLE hkq j).val < k := j.isLt
          simp only [rep, dif_pos hlt]
          exact congrArg Sum.inl hj'.symm
        · dsimp only
          rw [← h2]
      have he' : col x ≠ col y ∧
        ((x = rep (col x) ∧ (y = rep (col y) ∨ box y)) ∨ (box x ∧ y = rep (col y))) := he
      rcases he'.2 with ⟨a, c | c⟩ | ⟨a, c⟩
      · exact Finset.mem_union_left _ (both x y he'.1 a c)
      · rw [Sym2.eq_swap]
        exact half y x he'.1.symm c a
      · exact half x y he'.1 a c
  have c1 : X1.card ≤ Nat.choose q 2 := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    have := Sym2.card_subtype_not_diag (α := Fin q)
    rw [Fintype.card_subtype, Fintype.card_fin] at this
    convert this
  have Rc : (Bx \ R).card = used - k := by
    have hR : R ⊆ Bx := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hbV j i0⟩
    rw [Finset.card_sdiff_of_subset hR, Bxcard, Finset.card_image_of_injective]
    · simp
    · intro j l h
      have h2 : b j i0 = b l i0 := (Prod.ext_iff.1 h).2
      exact uniq i0 _ j l (hb j i0) (h2 ▸ hb l i0)
  have c2 : X2.card ≤ (q - 1) * (used - k) := by
    refine Finset.card_image_le.trans (le_of_eq ?_)
    simp only [P, Finset.card_sigma, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
    rw [Rc, mul_comm]
  have fin : ∀ E : Finset (Sym2 (T ⊕ Fin fresh)), (∀ e ∈ E, e ∈ H.edgeSet) → E.card ≤ edges := by
    intro E hE
    have h1 : E ⊆ X1 ∪ X2 := fun e he => sub e (hE e he)
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    exact h2.trans (Nat.add_le_add c1 c2)
  refine fin _ ?_
  intro e he
  simpa only [SimpleGraph.mem_edgeFinset] using he
