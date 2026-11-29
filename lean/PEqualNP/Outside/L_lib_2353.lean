import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_2353 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) → (∀ x y z, le x y → le y z → le x z) →
  (∀ x y, le x y → le y x → x = y) →
  let X := Fin n
  let U := Finset X
  let ideal := fun (I : U) => ∀ x y, le x y → y ∈ I → x ∈ I
  ∀ c : X → Bool → Nat,
    let bit := fun (I : U) x => decide (x ∈ I)
    let score := fun (I : U) => ∑ x : X, c x (bit I x)
    let floorCost := ∑ x : X, min (c x false) (c x true)
    let hits := fun (A : U) => ∀ u v, le u v → c u false < c u true →
      c v true < c v false → ∃ x ∈ A, le u x ∧ le x v
    let agree := fun (A I K : U) => ∀ x ∈ A, (x ∈ I ↔ x ∈ K)
    (∀ A : U, hits A ↔ ∀ I : U, ideal I →
      ∃ K : U, ideal K ∧ agree A I K ∧ ∀ x : X,
        (∃ F G : U, ideal F ∧ ideal G ∧ agree A I F ∧ agree A I G ∧ x ∈ F ∧ x ∉ G) →
        c x (bit K x) = min (c x false) (c x true)) ∧
    ∀ I : U, ideal I →
      let A := Finset.univ.filter (fun x => min (c x false) (c x true) < c x (bit I x))
      hits A ∧ floorCost + A.card ≤ score I) := by
  intro n le hrefl htrans _hanti X U ideal c bit score floorCost hits agree
  classical
  have hb1 : ∀ (I : U) (x : X), x ∈ I → bit I x = true := by intro I x h; simp [bit, h]
  have hb0 : ∀ (I : U) (x : X), x ∉ I → bit I x = false := by intro I x h; simp [bit, h]
  have memF : ∀ (p : X → Prop) {inst : DecidablePred p} (x : X),
      x ∈ @Finset.filter X p inst Finset.univ ↔ p x := by
    intro p inst x; simp
  refine ⟨?_, ?_⟩
  · intro A
    constructor
    · intro hA I hI
      let P : U := Finset.univ.filter (fun x => ∃ a ∈ A, a ∈ I ∧ le x a)
      let N : U := Finset.univ.filter (fun x => ∃ a ∈ A, a ∉ I ∧ le a x)
      let K : U := Finset.univ.filter (fun x => x ∈ P ∨
        ∃ y, y ∉ P ∧ y ∉ N ∧ c y true < c y false ∧ le x y)
      have mP : ∀ x, x ∈ P ↔ ∃ a ∈ A, a ∈ I ∧ le x a := by
        intro x; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      have mN : ∀ x, x ∈ N ↔ ∃ a ∈ A, a ∉ I ∧ le a x := by
        intro x; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      have mK : ∀ x, x ∈ K ↔ (x ∈ P ∨ ∃ y, y ∉ P ∧ y ∉ N ∧ c y true < c y false ∧ le x y) := by
        intro x; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      refine ⟨K, ?_, ?_, ?_⟩
      · intro x y hxy hy
        rw [mK] at hy ⊢
        rcases hy with hy | ⟨z, hz1, hz2, hz3, hz4⟩
        · obtain ⟨a, ha, haI, hya⟩ := (mP y).1 hy
          exact Or.inl ((mP x).2 ⟨a, ha, haI, htrans x y a hxy hya⟩)
        · exact Or.inr ⟨z, hz1, hz2, hz3, htrans x y z hxy hz4⟩
      · intro a ha
        constructor
        · intro haI; exact (mK a).2 (Or.inl ((mP a).2 ⟨a, ha, haI, hrefl a⟩))
        · intro haK
          rcases (mK a).1 haK with h | ⟨z, hz1, hz2, -, hz4⟩
          · obtain ⟨a', ha', ha'I, haa'⟩ := (mP a).1 h
            exact hI a a' haa' ha'I
          · by_contra haI
            exact hz2 ((mN z).2 ⟨a, ha, haI, hz4⟩)
      · rintro x ⟨F, G, hF, hG, hAF, hAG, hxF, hxG⟩
        have hxP : x ∉ P := by
          intro h
          obtain ⟨a, ha, haI, hxa⟩ := (mP x).1 h
          exact hxG (hG x a hxa ((hAG a ha).1 haI))
        have hxN : x ∉ N := by
          intro h
          obtain ⟨a, ha, haI, hax⟩ := (mN x).1 h
          exact haI ((hAF a ha).2 (hF a x hax hxF))
        rcases lt_trichotomy (c x true) (c x false) with h | h | h
        · rw [hb1 K x ((mK x).2 (Or.inr ⟨x, hxP, hxN, h, hrefl x⟩))]; omega
        · by_cases hxK : x ∈ K
          · rw [hb1 K x hxK]; omega
          · rw [hb0 K x hxK]; omega
        · have hxK : x ∉ K := by
            intro hK
            rcases (mK x).1 hK with h' | ⟨z, hz1, hz2, hz3, hz4⟩
            · exact hxP h'
            · obtain ⟨a, ha, hxa, haz⟩ := hA x z hz4 h hz3
              by_cases haI : a ∈ I
              · exact hxP ((mP x).2 ⟨a, ha, haI, hxa⟩)
              · exact hz2 ((mN z).2 ⟨a, ha, haI, haz⟩)
          rw [hb0 K x hxK]; omega
    · intro hall
      by_contra hnot
      have hnot' : ∃ u v, le u v ∧ c u false < c u true ∧ c v true < c v false ∧
          ∀ x ∈ A, ¬ (le u x ∧ le x v) := by
        by_contra h'
        apply hnot
        intro u v huv hu hv
        by_contra h''
        apply h'
        refine ⟨u, v, huv, hu, hv, ?_⟩
        intro x hx hxx
        exact h'' ⟨x, hx, hxx.1, hxx.2⟩
      obtain ⟨u, v, huv, hu, hv, hgap⟩ := hnot'
      let I : U := Finset.univ.filter (fun x => le x v)
      have mI : ∀ x, x ∈ I ↔ le x v := by
        intro x; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      have hI : ideal I := by
        intro x y hxy hy
        rw [mI] at hy ⊢
        exact htrans x y v hxy hy
      let G : U := Finset.univ.filter (fun x => le x v ∧ ¬ le u x)
      have mG : ∀ x, x ∈ G ↔ (le x v ∧ ¬ le u x) := by
        intro x; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      have hG : ideal G := by
        intro x y hxy hy
        rw [mG] at hy ⊢
        exact ⟨htrans x y v hxy hy.1, fun h => hy.2 (htrans u x y h hxy)⟩
      have hAI : agree A I I := fun a _ => Iff.rfl
      have hAG : agree A I G := by
        intro a ha
        rw [mI, mG]
        constructor
        · intro hav; exact ⟨hav, fun hua => hgap a ha ⟨hua, hav⟩⟩
        · intro h; exact h.1
      obtain ⟨K, hK, -, hmin⟩ := hall I hI
      have hu' := hmin u ⟨I, G, hI, hG, hAI, hAG, (mI u).2 huv, fun h => ((mG u).1 h).2 (hrefl u)⟩
      have hv' := hmin v ⟨I, G, hI, hG, hAI, hAG, (mI v).2 (hrefl v), fun h => ((mG v).1 h).2 huv⟩
      have hvK : v ∈ K := by
        by_contra h
        rw [hb0 K v h] at hv'
        omega
      have huK : u ∈ K := hK u v huv hvK
      rw [hb1 K u huK] at hu'
      omega
  · intro I hI A
    have mA : ∀ x, x ∈ A ↔ min (c x false) (c x true) < c x (bit I x) := by
      intro x; exact memF _ x
    refine ⟨?_, ?_⟩
    · intro u v huv hu hv
      by_cases hvI : v ∈ I
      · have huI : u ∈ I := hI u v huv hvI
        refine ⟨u, (mA u).2 ?_, hrefl u, huv⟩
        rw [hb1 I u huI]; omega
      · refine ⟨v, (mA v).2 ?_, huv, hrefl v⟩
        rw [hb0 I v hvI]; omega
    · show floorCost + A.card ≤ score I
      have hcard : A.card = ∑ x : X, if x ∈ A then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hcard]
      show (∑ x : X, min (c x false) (c x true)) + (∑ x : X, if x ∈ A then 1 else 0) ≤
        ∑ x : X, c x (bit I x)
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ A
      · rw [ite_cond_eq_true _ _ (eq_true hx)]; have := (mA x).1 hx; omega
      · rw [ite_cond_eq_false _ _ (eq_false hx)]
        have : min (c x false) (c x true) ≤ c x (bit I x) := by
          cases bit I x <;> omega
        omega
