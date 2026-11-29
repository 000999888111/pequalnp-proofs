import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2941 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n d : Nat, 9 ≤ n → 0 < d →
  let V := Fin n
  let Word := V → Fin 3
  let deg := fun (G : SimpleGraph V) (v : V) =>
    (Finset.univ.filter (fun w => G.Adj v w)).card
  let h := (d+27)/28
  ∀ (P : SimpleGraph V) (B : Finset (Fin (n-2*h) → Fin 3)),
    (∀ v, deg P v = d) →
    (∀ w : Fin (n-2*h) → Fin 3, ∃ b ∈ B, ∀ v, w v ≠ b v) →
    ∃ choose : Equiv.Perm V → SimpleGraph V → Finset Word,
      (∀ s G H, (∀ x y, P.Adj (s x) (s y) → (G.Adj x y ↔ H.Adj x y)) →
        choose s G = choose s H) ∧
      (∀ s G, (choose s G).card ≤ 2^h*B.card) ∧
      ∀ G, (∀ v, 1 ≤ deg G v ∧ deg G v ≤ 4) →
        let bad := (Finset.univ : Finset (Equiv.Perm V)).filter (fun s =>
          ∃ c : Word, (∀ x y, G.Adj x y → c x ≠ c y) ∧
            ¬ ∃ mask ∈ choose s G, ∀ v, c v ≠ mask v)
        d*bad.card ≤ 16*n.factorial) := by
  classical
  intro n d hn hd V Word deg h P B hreg hB
  have hh : 0 < h := by
    show 0 < (d+27)/28
    omega

  let Has : SimpleGraph V → Prop := fun O =>
    ∃ M : Fin h × Fin 2 → V, Function.Injective M ∧ ∀ i, O.Adj (M (i,0)) (M (i,1))
  have build : ∀ M : Fin h × Fin 2 → V, Function.Injective M →
      ∃ F : Finset Word, F.card ≤ 2^h*B.card ∧
        ∀ c : Word, (∀ i, c (M (i,0)) ≠ c (M (i,1))) → ∃ mask ∈ F, ∀ v, c v ≠ mask v := by
    intro M hM
    have h1 : Fintype.card (Set.range M) = h*2 := by
      rw [Set.card_range_of_injective hM]; simp
    have h2 : Fintype.card {v : V // v ∉ Set.range M} = n-2*h := by
      have := Fintype.card_subtype_compl (fun v : V => v ∈ Set.range M)
      rw [this]
      have e : Fintype.card {v : V // v ∈ Set.range M} = h*2 := by
        rw [← h1]
      rw [e]
      have : Fintype.card V = n := Fintype.card_fin n
      omega
    let E : (Fin h × Fin 2) ⊕ Fin (n-2*h) ≃ V :=
      (Equiv.sumCongr (Equiv.ofInjective M hM)
        (Fintype.equivFinOfCardEq h2).symm).trans (Equiv.sumCompl (fun v => v ∈ Set.range M))
    have hE : ∀ p, E (Sum.inl p) = M p := by
      intro p; simp [E]
    let col : Bool → Fin 2 → Fin 3 := fun t j =>
      if j = 0 then (if t then 0 else 1) else (if t then 1 else 0)
    let mk : (Fin h → Bool) × (Fin (n-2*h) → Fin 3) → Word := fun q v =>
      Sum.elim (fun p => col (q.1 p.1) p.2) q.2 (E.symm v)
    refine ⟨((Finset.univ : Finset (Fin h → Bool)) ×ˢ B).image mk, ?_, ?_⟩
    · refine le_trans Finset.card_image_le ?_
      rw [Finset.card_product]
      simp
    · intro c hc
      have key : ∀ a b : Fin 3, a ≠ b → ∃ t : Bool, a ≠ col t 0 ∧ b ≠ col t 1 := by
        simp only [col]
        decide
      choose σ hσ using fun i => key _ _ (hc i)
      obtain ⟨b, hb, hbc⟩ := hB (fun j => c (E (Sum.inr j)))
      refine ⟨mk (σ, b), Finset.mem_image.mpr ⟨(σ, b), by simp [hb], rfl⟩, ?_⟩
      intro v
      obtain ⟨q, rfl⟩ := E.surjective v
      simp only [mk, Equiv.symm_apply_apply]
      rcases q with ⟨i, j⟩ | j
      · rw [hE]
        simp only [Sum.elim_inl]
        have hj : j = 0 ∨ j = 1 := by omega
        rcases hj with rfl | rfl
        · exact (hσ i).1
        · exact (hσ i).2
      · simpa using hbc j
  choose fam hfamcard hfamcov using build
  let f : SimpleGraph V → Finset Word := fun O =>
    if H : Has O then fam (Classical.choose H) (Classical.choose_spec H).1 else ∅
  refine ⟨fun s G => f (G ⊓ SimpleGraph.comap s P), ?_, ?_, ?_⟩
  · intro s G H hGH
    have : G ⊓ SimpleGraph.comap s P = H ⊓ SimpleGraph.comap s P := by
      ext x y
      simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj]
      exact and_congr_left (hGH x y)
    show f _ = f _
    rw [this]
  · intro s G
    show (f _).card ≤ _
    simp only [f]
    split
    · exact hfamcard _ _
    · simp
  · intro G hG bad
    let E : Finset (V × V) := Finset.univ.filter (fun e => G.Adj e.1 e.2 ∧ e.1 < e.2)
    have memE : ∀ e : V × V, e ∈ E ↔ G.Adj e.1 e.2 ∧ e.1 < e.2 := by
      intro e; simp [E]
    let J : Equiv.Perm V → V → V → ℝ := fun s x y => if P.Adj (s x) (s y) then 1 else 0
    let X : Equiv.Perm V → ℝ := fun s => ∑ e ∈ E, J s e.1 e.2

    have hbadX : ∀ s ∈ bad, 4 * X s < d := by
      intro s hs
      by_contra hcon
      push Not at hcon
      let F := E.filter (fun e => P.Adj (s e.1) (s e.2))
      have hXF : X s = (F.card : ℝ) := by
        simp only [X, J, F]
        rw [Finset.sum_boole]
      have hdF : d ≤ 4 * F.card := by
        rw [hXF] at hcon
        exact_mod_cast hcon
      let meets : V × V → V × V → Prop := fun e t =>
        e.1 = t.1 ∨ e.1 = t.2 ∨ e.2 = t.1 ∨ e.2 = t.2
      have msymm : ∀ e t, meets e t → meets t e := by
        intro e t he
        rcases he with h' | h' | h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr (Or.inr (Or.inl h'.symm))
        · exact Or.inr (Or.inl h'.symm)
        · exact Or.inr (Or.inr (Or.inr h'.symm))
      let 𝒯 := F.powerset.filter (fun T => ∀ e ∈ T, ∀ t ∈ T, e ≠ t → ¬ meets e t)
      have hne : 𝒯.Nonempty := ⟨∅, by simp [𝒯]⟩
      obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image 𝒯 Finset.card hne
      simp only [𝒯, Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hTF, hTd⟩ := hT
      have hcover : F ⊆ T.biUnion (fun t => F.filter (fun e => meets e t)) := by
        intro e he
        rw [Finset.mem_biUnion]
        by_contra hno
        push Not at hno
        have hno' : ∀ t ∈ T, ¬ meets e t := fun t ht hm =>
          hno t ht (Finset.mem_filter.mpr ⟨he, hm⟩)
        have heT : e ∉ T := fun h' => hno' e h' (Or.inl rfl)
        have hins : insert e T ∈ 𝒯 := by
          simp only [𝒯, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset he hTF, ?_⟩
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with ha' | ha'
          · rcases Finset.mem_insert.mp hb with hb' | hb'
            · exact absurd (ha'.trans hb'.symm) hab
            · rw [ha']; exact hno' b hb'
          · rcases Finset.mem_insert.mp hb with hb' | hb'
            · rw [hb']; exact fun hm => hno' a ha' (msymm _ _ hm)
            · exact hTd a ha' b hb' hab
        have := hmax _ hins
        rw [Finset.card_insert_of_notMem heT] at this
        omega
      have hseven : ∀ t ∈ T, (F.filter (fun e => meets e t)).card ≤ 7 := by
        intro t ht
        let I : V → Finset (V × V) := fun a => F.filter (fun e => e.1 = a ∨ e.2 = a)
        have hI : ∀ a, (I a).card ≤ 4 := by
          intro a
          have hmap : (I a).card ≤ (Finset.univ.filter (fun w => G.Adj a w)).card := by
            refine Finset.card_le_card_of_injOn (fun e => if e.1 = a then e.2 else e.1) ?_ ?_
            · intro e he
              simp only [I, F, Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, memE] at he
              obtain ⟨⟨⟨hadj, hlt⟩, _⟩, hor⟩ := he
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
              split
              · rename_i h1; rw [← h1]; exact hadj
              · rename_i h1
                have h2 := hor.resolve_left h1
                rw [← h2]; exact hadj.symm
            · intro e he e' he' heq
              simp only [I, F, Finset.coe_filter, Finset.mem_filter, Set.mem_setOf_eq, memE] at he he'
              obtain ⟨⟨⟨_, hlt⟩, _⟩, hor⟩ := he
              obtain ⟨⟨⟨_, hlt'⟩, _⟩, hor'⟩ := he'
              simp only at heq
              by_cases h1 : e.1 = a
              · by_cases h1' : e'.1 = a
                · rw [if_pos h1, if_pos h1'] at heq
                  exact Prod.ext (h1.trans h1'.symm) heq
                · rw [if_pos h1, if_neg h1'] at heq
                  have h2' := hor'.resolve_left h1'
                  rw [h1, heq] at hlt
                  rw [h2'] at hlt'
                  exact absurd (lt_trans hlt hlt') (lt_irrefl _)
              · have h2 := hor.resolve_left h1
                by_cases h1' : e'.1 = a
                · rw [if_neg h1, if_pos h1'] at heq
                  rw [h2, heq] at hlt
                  rw [h1'] at hlt'
                  exact absurd (lt_trans hlt hlt') (lt_irrefl _)
                · rw [if_neg h1, if_neg h1'] at heq
                  have h2' := hor'.resolve_left h1'
                  exact Prod.ext heq (h2.trans h2'.symm)
          exact le_trans hmap (hG a).2
        have hsub : F.filter (fun e => meets e t) ⊆ I t.1 ∪ I t.2 := by
          intro e he
          rw [Finset.mem_filter] at he
          obtain ⟨heF, hm⟩ := he
          simp only [I, Finset.mem_union, Finset.mem_filter]
          rcases hm with h' | h' | h' | h'
          · exact Or.inl ⟨heF, Or.inl h'⟩
          · exact Or.inr ⟨heF, Or.inl h'⟩
          · exact Or.inl ⟨heF, Or.inr h'⟩
          · exact Or.inr ⟨heF, Or.inr h'⟩
        have htF := hTF ht
        have hint : 0 < (I t.1 ∩ I t.2).card := by
          refine Finset.card_pos.mpr ⟨t, ?_⟩
          simp [I, htF]
        have := Finset.card_union_add_card_inter (I t.1) (I t.2)
        have := Finset.card_le_card hsub
        have := hI t.1
        have := hI t.2
        omega
      have hFT : F.card ≤ T.card * 7 :=
        le_trans (Finset.card_le_card hcover) (Finset.card_biUnion_le_card_mul _ _ _ hseven)
      have hhT : h ≤ T.card := by
        show (d+27)/28 ≤ T.card
        omega
      obtain ⟨T', hT'T, hT'c⟩ := Finset.exists_subset_card_eq hhT
      let t : Fin h → V × V := fun i => ((Finset.equivFinOfCardEq hT'c).symm i).1
      have htT : ∀ i, t i ∈ T := fun i => hT'T ((Finset.equivFinOfCardEq hT'c).symm i).2
      have htinj : Function.Injective t := by
        intro i j hij
        exact (Finset.equivFinOfCardEq hT'c).symm.injective (Subtype.ext hij)
      have htE : ∀ i, G.Adj (t i).1 (t i).2 ∧ (t i).1 < (t i).2 ∧ P.Adj (s (t i).1) (s (t i).2) := by
        intro i
        have := hTF (htT i)
        simp only [F, Finset.mem_filter, memE] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      let M : Fin h × Fin 2 → V := fun p => if p.2 = 0 then (t p.1).1 else (t p.1).2
      have hMinj : Function.Injective M := by
        rintro ⟨i, a⟩ ⟨j, b⟩ hab
        have hij : i = j := by
          by_contra hne'
          apply hTd _ (htT i) _ (htT j) (fun h' => hne' (htinj h'))
          simp only [M] at hab
          split at hab <;> split at hab
          · exact Or.inl hab
          · exact Or.inr (Or.inl hab)
          · exact Or.inr (Or.inr (Or.inl hab))
          · exact Or.inr (Or.inr (Or.inr hab))
        subst hij
        have hlt := (htE i).2.1
        have ha : a = 0 ∨ a = 1 := by omega
        have hb : b = 0 ∨ b = 1 := by omega
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · simp [M] at hab
          exact absurd hab (ne_of_lt hlt)
        · simp [M] at hab
          exact absurd hab.symm (ne_of_lt hlt)
        · rfl
      have hHas : Has (G ⊓ SimpleGraph.comap s P) := by
        refine ⟨M, hMinj, fun i => ?_⟩
        simp only [SimpleGraph.inf_adj, SimpleGraph.comap_adj, M]
        simpa using ⟨(htE i).1, (htE i).2.2⟩
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨c, hc, hcov⟩ := hs
      apply hcov
      have hf : f (G ⊓ SimpleGraph.comap s P)
          = fam (Classical.choose hHas) (Classical.choose_spec hHas).1 := by
        simp only [f]
        rw [dif_pos hHas]
      rw [hf]
      apply hfamcov
      intro i
      exact hc _ _ ((Classical.choose_spec hHas).2 i).1

    have hJsymm : ∀ s x y, J s x y = J s y x := by
      intro s x y
      simp only [J, SimpleGraph.adj_comm]
    have hJself : ∀ s x, J s x x = 0 := by
      intro s x; simp [J]
    have hJsq : ∀ s x y, J s x y * J s x y = J s x y := by
      intro s x y; simp only [J]; split <;> simp
    have hJ0 : ∀ s x y, 0 ≤ J s x y := by
      intro s x y; simp only [J]; split <;> norm_num
    have hrow : ∀ (s : Equiv.Perm V) x, ∑ y, J s x y = (d:ℝ) := by
      intro s x
      have e := Equiv.sum_comp s (fun w => if P.Adj (s x) w then (1:ℝ) else 0)
      simp only [J]
      rw [e, Finset.sum_boole]
      exact_mod_cast hreg (s x)
    have hJmul : ∀ (s τ : Equiv.Perm V) (x y : V), J (s * τ) x y = J s (τ x) (τ y) :=
      fun _ _ _ _ => rfl
    have hperm : ∀ (τ : Equiv.Perm V) (F : Equiv.Perm V → ℝ), ∑ s, F (s * τ) = ∑ s, F s :=
      fun τ F => Equiv.sum_comp (Equiv.mulRight τ) F
    let N : ℝ := (n.factorial : ℝ)
    have hN : (Fintype.card (Equiv.Perm V) : ℝ) = N := by
      simp [N, V, Fintype.card_perm]
    have hN0 : 0 < N := by
      simp only [N]; exact_mod_cast Nat.factorial_pos n
    have hn9 : (9:ℝ) ≤ n := by exact_mod_cast hn
    have hn1 : (0:ℝ) < (n:ℝ) - 1 := by linarith
    have hn2 : (0:ℝ) < (n:ℝ) - 2 := by linarith
    have hn3 : (0:ℝ) < (n:ℝ) - 3 := by linarith
    have hdn : (d:ℝ) ≤ (n:ℝ) - 1 := by
      have v0 : V := ⟨0, by omega⟩
      have hsub : Finset.univ.filter (fun w => P.Adj v0 w) ⊆ Finset.univ.erase v0 := by
        intro w hw
        rw [Finset.mem_filter] at hw
        exact Finset.mem_erase.mpr ⟨hw.2.ne', Finset.mem_univ _⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at this
      have hc : (Finset.univ : Finset V).card = n := Finset.card_fin n
      have hd' : (Finset.univ.filter (fun w => P.Adj v0 w)).card = d := hreg v0
      have : d + 1 ≤ n := by omega
      have : (d:ℝ) + 1 ≤ n := by exact_mod_cast this
      linarith
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
    let p : ℝ := (d:ℝ) / ((n:ℝ) - 1)
    have hp0 : 0 ≤ p := div_nonneg (by positivity) hn1.le
    have hpm : p * ((n:ℝ)-1) = d := div_mul_cancel₀ _ hn1.ne'
    have hA : ∀ x y : V, x ≠ y → ∑ s, J s x y = N * p := by
      intro x y hxy
      have hsame : ∀ z ∈ Finset.univ.erase x, ∑ s, J s x z = ∑ s, J s x y := by
        intro z hz
        have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
        rw [← hperm (Equiv.swap y z) (fun s => J s x y)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hJmul, Equiv.swap_apply_of_ne_of_ne hxy hzx.symm, Equiv.swap_apply_left]
      have h1 : ∑ z ∈ Finset.univ.erase x, ∑ s, J s x z = ((n:ℝ)-1) * ∑ s, J s x y := by
        rw [Finset.sum_congr rfl hsame, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), nsmul_eq_mul]
        have hc : (Finset.univ : Finset V).card = n := Finset.card_fin n
        rw [hc, Nat.cast_sub (by omega)]
        simp
      have h2 : ∑ z ∈ Finset.univ.erase x, ∑ s, J s x z = N * d := by
        rw [Finset.sum_comm]
        have : ∀ s : Equiv.Perm V, ∑ z ∈ Finset.univ.erase x, J s x z = d := by
          intro s
          rw [Finset.sum_erase _ (hJself s x), hrow]
        rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hN]
      have : ((n:ℝ)-1) * ∑ s, J s x y = ((n:ℝ)-1) * (N * p) := by
        rw [← h1, h2, ← hpm]; ring
      exact mul_left_cancel₀ hn1.ne' this
    have hScard : ∀ x y : V, x ≠ y → (Finset.univ \ {x,y} : Finset V).card = n - 2 := by
      intro x y hxy
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hxy]
      simp [V]
    have hSsum : ∀ (x y : V), x ≠ y → ∀ g : V → ℝ,
        ∑ z ∈ Finset.univ \ {x,y}, g z = (∑ z, g z) - (g x + g y) := by
      intro x y hxy g
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _), Finset.sum_pair hxy]
    have hmemS : ∀ x y z : V, z ∈ (Finset.univ \ {x,y} : Finset V) ↔ z ≠ x ∧ z ≠ y := by
      intro x y z; simp
    have hC : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
        ((n:ℝ)-2) * ∑ s, J s x y * J s x z = ((d:ℝ)-1) * (N*p) := by
      intro x y z hxy hxz hyz
      have hsame : ∀ w ∈ (Finset.univ \ {x,y} : Finset V),
          ∑ s, J s x y * J s x w = ∑ s, J s x y * J s x z := by
        intro w hw
        obtain ⟨hwx, hwy⟩ := (hmemS _ _ _).mp hw
        rw [← hperm (Equiv.swap z w) (fun s => J s x y * J s x z)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hJmul, hJmul, Equiv.swap_apply_of_ne_of_ne hxz hwx.symm,
          Equiv.swap_apply_of_ne_of_ne hyz hwy.symm,
          Equiv.swap_apply_left]
      have h1 : ∑ w ∈ (Finset.univ \ {x,y} : Finset V), ∑ s, J s x y * J s x w
          = ((n:ℝ)-2) * ∑ s, J s x y * J s x z := by
        rw [Finset.sum_congr rfl hsame, Finset.sum_const, hScard x y hxy, nsmul_eq_mul,
          Nat.cast_sub (by omega)]
        simp
      rw [← h1, Finset.sum_comm, ← hA x y hxy, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.mul_sum, hSsum x y hxy, hrow, hJself]
      linear_combination (-1:ℝ) * hJsq s x y
    have hD : ∀ x y z w : V, x ≠ y → z ≠ w → z ≠ x → z ≠ y → w ≠ x → w ≠ y →
        (((n:ℝ)-2)*((n:ℝ)-3)) * ∑ s, J s x y * J s z w
          = ((n:ℝ)*d - 4*d + 2) * (N*p) := by
      intro x y z w hxy hzw hzx hzy hwx hwy
      let S : Finset V := Finset.univ \ {x,y}
      have hsame : ∀ q ∈ S.offDiag,
          ∑ s, J s x y * J s q.1 q.2 = ∑ s, J s x y * J s z w := by
        rintro ⟨z', w'⟩ hq
        rw [Finset.mem_offDiag] at hq
        obtain ⟨hz', hw', hzw'⟩ := hq
        obtain ⟨hz'x, hz'y⟩ := (hmemS _ _ _).mp hz'
        obtain ⟨hw'x, hw'y⟩ := (hmemS _ _ _).mp hw'
        simp only at hzw' ⊢
        let τ1 : Equiv.Perm V := Equiv.swap z z'
        let u : V := τ1 w'
        have hτ1x : τ1 x = x := Equiv.swap_apply_of_ne_of_ne hzx.symm hz'x.symm
        have hτ1y : τ1 y = y := Equiv.swap_apply_of_ne_of_ne hzy.symm hz'y.symm

        have hτ : ∃ τ : Equiv.Perm V, τ x = x ∧ τ y = y ∧ τ z = z' ∧ τ w = w' := by
          let v : V := τ1 w
          have hvx : v ≠ x := fun h' => hwx (τ1.injective (h'.trans hτ1x.symm))
          have hvy : v ≠ y := fun h' => hwy (τ1.injective (h'.trans hτ1y.symm))
          have hτ1z : τ1 z = z' := Equiv.swap_apply_left _ _
          have hvz : v ≠ z' := fun h' => hzw.symm (τ1.injective (h'.trans hτ1z.symm))
          refine ⟨Equiv.swap v w' * τ1, ?_, ?_, ?_, ?_⟩
          · rw [Equiv.Perm.mul_apply, hτ1x]
            exact Equiv.swap_apply_of_ne_of_ne hvx.symm hw'x.symm
          · rw [Equiv.Perm.mul_apply, hτ1y]
            exact Equiv.swap_apply_of_ne_of_ne hvy.symm hw'y.symm
          · rw [Equiv.Perm.mul_apply, hτ1z]
            exact Equiv.swap_apply_of_ne_of_ne hvz.symm hzw'
          · rw [Equiv.Perm.mul_apply]
            exact Equiv.swap_apply_left _ _
        obtain ⟨τ, t1, t2, t3, t4⟩ := hτ
        rw [← hperm τ (fun s => J s x y * J s z w)]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hJmul, hJmul, t1, t2, t3, t4]
      have h1 : ∑ q ∈ S.offDiag, ∑ s, J s x y * J s q.1 q.2
          = (((n:ℝ)-2)*((n:ℝ)-3)) * ∑ s, J s x y * J s z w := by
        rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
        have hc : S.card = n - 2 := hScard x y hxy
        have : n - 2 ≤ (n-2)*(n-2) := Nat.le_mul_self _
        rw [hc, Nat.cast_sub this, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]
        push_cast
        ring
      have h2 : ∀ s : Equiv.Perm V, ∑ q ∈ S.offDiag, J s q.1 q.2
          = (n:ℝ)*d - 4*d + 2 * J s x y := by
        intro s
        have e1 : ∑ q ∈ S.offDiag, J s q.1 q.2 = ∑ q ∈ S ×ˢ S, J s q.1 q.2 := by
          apply Finset.sum_subset
          · intro q hq
            rw [Finset.mem_offDiag] at hq
            exact Finset.mem_product.mpr ⟨hq.1, hq.2.1⟩
          · intro q hq hq'
            rw [Finset.mem_product] at hq
            rw [Finset.mem_offDiag] at hq'
            have : q.1 = q.2 := by
              by_contra hc
              exact hq' ⟨hq.1, hq.2, hc⟩
            rw [this, hJself]
        have e2 : ∀ a, ∑ b ∈ S, J s a b = (d:ℝ) - (J s x a + J s y a) := by
          intro a
          rw [hSsum x y hxy, hrow, hJsymm s a x, hJsymm s a y]
        rw [e1, Finset.sum_product]
        rw [Finset.sum_congr rfl (fun a _ => e2 a), hSsum x y hxy]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hrow, hrow, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have : (Fintype.card V : ℝ) = n := by simp [V]
        rw [this, hJself, hJself, hJsymm s y x]
        ring
      rw [← h1, Finset.sum_comm, ← hA x y hxy, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.mul_sum, h2]
      linear_combination (2:ℝ) * hJsq s x y
    let δ : ℝ := 2 / (((n:ℝ)-2)*((n:ℝ)-3))
    have hδ0 : 0 ≤ δ := div_nonneg (by norm_num) (mul_pos hn2 hn3).le
    have hδm : δ * (((n:ℝ)-2)*((n:ℝ)-3)) = 2 := div_mul_cancel₀ _ (mul_pos hn2 hn3).ne'
    have hNp : 0 ≤ N*p := mul_nonneg hN0.le hp0
    have hadj : ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z →
        ∑ s, J s x y * J s x z ≤ N*p*(p+δ) := by
      intro x y z hxy hxz hyz
      have h1 := hC x y z hxy hxz hyz
      have h2 : (d:ℝ) - 1 ≤ ((n:ℝ)-2) * p := by
        have : ((n:ℝ)-2) * p = d - p := by rw [← hpm]; ring
        rw [this]
        have : p ≤ 1 := (div_le_one hn1).mpr hdn
        linarith
      have h3 : ((n:ℝ)-2) * ∑ s, J s x y * J s x z ≤ ((n:ℝ)-2) * (N*p*p) := by
        rw [h1]
        calc ((d:ℝ)-1) * (N*p) ≤ (((n:ℝ)-2) * p) * (N*p) := mul_le_mul_of_nonneg_right h2 hNp
          _ = ((n:ℝ)-2) * (N*p*p) := by ring
      have h4 := le_of_mul_le_mul_left h3 hn2
      have : 0 ≤ N*p*δ := mul_nonneg hNp hδ0
      linarith [mul_add (N*p) p δ]
    have hdisj : ∀ x y z w : V, x ≠ y → z ≠ w → z ≠ x → z ≠ y → w ≠ x → w ≠ y →
        ∑ s, J s x y * J s z w ≤ N*p*(p+δ) := by
      intro x y z w hxy hzw hzx hzy hwx hwy
      have h1 := hD x y z w hxy hzw hzx hzy hwx hwy
      have hpos : 0 < ((n:ℝ)-2)*((n:ℝ)-3) := mul_pos hn2 hn3
      have h2 : (n:ℝ)*d - 4*d + 2 ≤ (((n:ℝ)-2)*((n:ℝ)-3)) * (p+δ) := by
        have e : (((n:ℝ)-2)*((n:ℝ)-3)) * (p+δ) = (((n:ℝ)-2)*((n:ℝ)-3)) * p + 2 := by
          rw [mul_add]; congr 1; rw [mul_comm]; exact hδm
        have e2 : (((n:ℝ)-2)*((n:ℝ)-3)) * p = (n:ℝ)*d - 4*d + 2*p := by
          linear_combination ((n:ℝ)-4) * hpm
        rw [e, e2]
        linarith
      have h3 : (((n:ℝ)-2)*((n:ℝ)-3)) * ∑ s, J s x y * J s z w
          ≤ (((n:ℝ)-2)*((n:ℝ)-3)) * (N*p*(p+δ)) := by
        rw [h1]
        calc ((n:ℝ)*d - 4*d + 2) * (N*p)
            ≤ ((((n:ℝ)-2)*((n:ℝ)-3)) * (p+δ)) * (N*p) := mul_le_mul_of_nonneg_right h2 hNp
          _ = (((n:ℝ)-2)*((n:ℝ)-3)) * (N*p*(p+δ)) := by ring
      exact le_of_mul_le_mul_left h3 hpos
    have hpair : ∀ e ∈ E, ∀ g ∈ E, ∑ s, J s e.1 e.2 * J s g.1 g.2
        ≤ (if e = g then N*p else 0) + N*p*(p+δ) := by
      rintro ⟨a, b⟩ he ⟨c, e⟩ hg
      rw [memE] at he hg
      simp only at he hg ⊢
      have hab : a ≠ b := ne_of_lt he.2
      have hce : c ≠ e := ne_of_lt hg.2
      have hrest : 0 ≤ N*p*(p+δ) := mul_nonneg hNp (add_nonneg hp0 hδ0)
      by_cases heq : (a, b) = (c, e)
      · rw [if_pos heq]
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [Finset.sum_congr rfl (fun s _ => hJsq s a b), hA a b hab]
        linarith
      rw [if_neg heq, zero_add]
      by_cases h1 : a = c
      · subst h1
        have hbe : b ≠ e := fun h' => heq (by rw [h'])
        exact hadj a b e hab hce hbe
      by_cases h2 : a = e
      · subst h2
        have hbc : b ≠ c := by
          intro h'
          subst h'
          exact absurd (lt_trans he.2 hg.2) (lt_irrefl _)
        rw [Finset.sum_congr rfl (fun s _ => by rw [hJsymm s c a])]
        exact hadj a b c hab hce.symm hbc
      by_cases h3 : b = c
      · subst h3
        rw [Finset.sum_congr rfl (fun s _ => by rw [hJsymm s a b])]
        exact hadj b a e hab.symm hce h2
      by_cases h4 : b = e
      · subst h4
        rw [Finset.sum_congr rfl (fun s _ => by rw [hJsymm s a b, hJsymm s c b])]
        exact hadj b a c hab.symm hce.symm h1
      exact hdisj a b c e hab hce (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4)

    have hm2 : (∑ v : V, deg G v) = 2 * E.card := by
      let E' : Finset (V × V) := Finset.univ.filter (fun e => G.Adj e.1 e.2 ∧ e.2 < e.1)
      have h1 : (∑ v : V, deg G v) = (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).card := by
        simp only [deg, Finset.card_filter]
        rw [Fintype.sum_prod_type]
      have h2 : Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2) = E ∪ E' := by
        ext e
        simp only [Finset.mem_union, memE, E', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h'
          rcases lt_or_gt_of_ne h'.ne with hl | hl
          · exact Or.inl ⟨h', hl⟩
          · exact Or.inr ⟨h', hl⟩
        · rintro (h' | h') <;> exact h'.1
      have h3 : Disjoint E E' := by
        rw [Finset.disjoint_left]
        intro e he he'
        rw [memE] at he
        simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact absurd (lt_trans he.2 he'.2) (lt_irrefl _)
      have h4 : E'.card = E.card := by
        refine Finset.card_bij' (fun e _ => e.swap) (fun e _ => e.swap) ?_ ?_ ?_ ?_
        · intro e he
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [memE]; exact ⟨he.1.symm, he.2⟩
        · intro e he
          rw [memE] at he
          simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he.1.symm, he.2⟩
        · intro e _; simp
        · intro e _; simp
      rw [h1, h2, Finset.card_union_of_disjoint h3, h4]
      omega
    have hmlo : n ≤ 2 * E.card := by
      rw [← hm2]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => (hG v).1)
      simpa [V] using this
    have hmhi : 2 * E.card ≤ 4 * n := by
      rw [← hm2]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => (hG v).2)
      simpa [V, mul_comm] using this
    let m : ℝ := (E.card : ℝ)
    have hm0 : 0 ≤ m := by positivity
    have hmlo' : (n:ℝ) ≤ 2*m := by simp only [m]; exact_mod_cast hmlo
    have hmhi' : m ≤ 2*(n:ℝ) := by
      have : E.card ≤ 2*n := by omega
      simp only [m]; exact_mod_cast this
    have hmδ : m * δ ≤ 1 := by
      have h1 : 2*m ≤ ((n:ℝ)-2)*((n:ℝ)-3) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hδ0
      have h3 : (((n:ℝ)-2)*((n:ℝ)-3)) * δ = 2 := by rw [mul_comm]; exact hδm
      rw [h3] at h2
      linarith
    let μ : ℝ := m * p
    have hX1 : ∑ s, X s = N * μ := by
      simp only [X]
      rw [Finset.sum_comm]
      have : ∀ e ∈ E, ∑ s, J s e.1 e.2 = N*p := by
        intro e he
        rw [memE] at he
        exact hA _ _ (ne_of_lt he.2)
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      simp only [μ, m]; ring
    have hX2 : ∑ s, X s * X s ≤ m * (N*p) + m*m*(N*p*(p+δ)) := by
      have e : ∑ s, X s * X s = ∑ e ∈ E, ∑ g ∈ E, ∑ s, J s e.1 e.2 * J s g.1 g.2 := by
        simp only [X, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
      rw [e]
      refine le_trans (Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb =>
        hpair a ha b hb))) (le_of_eq ?_)
      have : ∀ a ∈ E, ∑ b ∈ E, ((if a = b then N*p else 0) + N*p*(p+δ))
          = N*p + m * (N*p*(p+δ)) := by
        intro a ha
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos ha, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      simp only [m]; ring
    have hvar : ∑ s, (X s - μ)^2 ≤ 2 * N * μ := by
      have e : ∑ s, (X s - μ)^2 = (∑ s, X s * X s) - 2*μ*(∑ s, X s) + N*μ^2 := by
        have : ∀ s ∈ (Finset.univ : Finset (Equiv.Perm V)),
            (X s - μ)^2 = X s * X s - 2*μ*X s + μ^2 := fun s _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
      rw [e, hX1]
      have h1 : m*(N*p) * (m*δ) ≤ m*(N*p) * 1 :=
        mul_le_mul_of_nonneg_left hmδ (mul_nonneg hm0 hNp)
      have h2 : m * (N*p) + m*m*(N*p*(p+δ)) - 2*μ*(N*μ) + N*μ^2
          = m*(N*p) + m*(N*p)*(m*δ) := by
        simp only [μ]; ring
      have h3 : 2*N*μ = m*(N*p) + m*(N*p)*1 := by
        simp only [μ]; ring
      linarith
    have hμ : (d:ℝ)/2 ≤ μ := by
      have h1 : ((n:ℝ)-1) * p ≤ (2*m) * p := mul_le_mul_of_nonneg_right (by linarith) hp0
      have h2 : ((n:ℝ)-1) * p = d := by rw [mul_comm]; exact hpm
      simp only [μ]
      linarith
    have hμ0 : 0 < μ := by linarith
    have hcheb : (bad.card : ℝ) * (μ^2/4) ≤ 2*N*μ := by
      have h1 : ∀ s ∈ bad, μ^2/4 ≤ (X s - μ)^2 := by
        intro s hs
        have := hbadX s hs
        have h2 : μ/2 ≤ μ - X s := by linarith
        have h3 := mul_le_mul h2 h2 (by linarith) (le_trans (by linarith) h2)
        nlinarith
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      refine le_trans h2 (le_trans ?_ hvar)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun s _ _ => sq_nonneg _)
    have h8 : (bad.card : ℝ) * μ ≤ 8 * N := by
      have : ((bad.card : ℝ) * μ) * μ ≤ (8*N) * μ := by nlinarith
      exact le_of_mul_le_mul_right this hμ0
    have h16 : (d:ℝ) * bad.card ≤ 16 * N := by
      have := mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg (α := ℝ) bad.card)
      nlinarith
    simp only [N] at h16
    exact_mod_cast h16
