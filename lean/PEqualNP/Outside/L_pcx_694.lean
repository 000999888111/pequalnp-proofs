import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_694

private def third (a b : Fin 3) : Fin 3 := -(a + b)

private lemma third_spec : ∀ a b : Fin 3, a ≠ b →
    third a b ≠ a ∧ third a b ≠ b ∧ ∀ x : Fin 3, x = a ∨ x = b ∨ x = third a b := by
  decide

private lemma pairs_card : (Finset.univ.filter (fun ab : Fin 3 × Fin 3 => ab.1 ≠ ab.2)).card = 6 := by
  decide

private def mkP {n a b : ℕ} (cL cR : Fin 3) (z : Fin n → Bool) :
    (Fin (a + 1) ⊕ (Fin n × Bool) → Fin 3) × (Fin (b + 1) ⊕ (Fin n × Bool) → Fin 3) :=
  (fun x => match x with
    | Sum.inl _ => cL
    | Sum.inr (i, e) => if e = z i then third cL cR else cL,
   fun y => match y with
    | Sum.inl _ => cR
    | Sum.inr (j, f) => if f = z j then third cL cR else cR)

private lemma main_proof :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n a b : ℕ), 0 < n → ∀ F : Fin n → Bool → Fin n → Bool → Prop,
      let L := Fin (a+1) ⊕ (Fin n × Bool)
      let R := Fin (b+1) ⊕ (Fin n × Bool)
      let lp := fun (i : Fin n) (e : Bool) => (Sum.inr (i,e) : L)
      let rp := fun (i : Fin n) (e : Bool) => (Sum.inr (i,e) : R)
      let E := fun (x : L) (y : R) => ∀ i e j f,
        x = lp i e → y = rp j f → (i = j ∧ e ≠ f) ∨ F i e j f
      let X : Finset L := Finset.univ
      let Y : Finset R := Finset.univ
      let ok := fun p : (L → Fin 3) × (R → Fin 3) =>
        (∀ i, p.1 (lp i false) ≠ p.1 (lp i true)) ∧
        (∀ i, p.2 (rp i false) ≠ p.2 (rp i true)) ∧
        ∀ x y, E x y → p.1 x ≠ p.2 y
      let read := fun (p : (L → Fin 3) × (R → Fin 3)) (i : Fin n) =>
        decide (p.1 (lp i true) ≠ p.1 (Sum.inl 0))
      let sat := fun z : Fin n → Bool => ∀ i j, ¬ F i (z i) j (z j)
      X.card = a+1+2*n ∧ Y.card = b+1+2*n ∧
      (∀ x, (Y.filter (fun y => ¬ E x y)).card ≤ 2*n-1) ∧
      (∀ y, (X.filter (fun x => ¬ E x y)).card ≤ 2*n-1) ∧
      (∀ p, ok p → (X.image p.1).card = 2 ∧ (Y.image p.2).card = 2 ∧
        (X.image p.1 ∩ Y.image p.2).card = 1) ∧
      (∀ z, (Finset.univ.filter (fun p => ok p ∧ read p = z)).card = if sat z then 6 else 0) ∧
      (Finset.univ.filter ok).card = 6 * (Finset.univ.filter sat).card := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n a b hn F
  intro L R lp rp E X Y ok read sat
  have hE_inl_L : ∀ (u : Fin (a + 1)) (y : R), E (Sum.inl u) y := by
    intro u y i e j f h _; cases h
  have hE_inl_R : ∀ (x : L) (v : Fin (b + 1)), E x (Sum.inl v) := by
    intro x v i e j f _ h; cases h
  have hE_opp : ∀ (i : Fin n) (e : Bool), E (lp i e) (rp i (!e)) := by
    intro i e i' e' j' f' h1 h2
    cases h1; cases h2
    left
    refine ⟨rfl, ?_⟩
    cases e <;> simp
  have hXcard : X.card = a + 1 + 2 * n := by
    simp [X, L]; ring
  have hYcard : Y.card = b + 1 + 2 * n := by
    simp [Y, R]; ring
  have hYdeg : ∀ x, (Y.filter (fun y => ¬ E x y)).card ≤ 2 * n - 1 := by
    intro x
    cases x with
    | inl u =>
      have hemp : Y.filter (fun y => ¬ E (Sum.inl u) y) = ∅ := by
        ext y; simp [hE_inl_L u y]
      rw [hemp]; simp
    | inr ie =>
      rcases ie with ⟨i, e⟩
      let S : Finset R := Finset.univ.image (Sum.inr : Fin n × Bool → R)
      have hsub : Y.filter (fun y => ¬ E (lp i e) y) ⊆ S.erase (rp i (!e)) := by
        intro y hy
        simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq; exact hy (hE_opp i e)
        · cases y with
          | inl v => exact (hy (hE_inl_R (lp i e) v)).elim
          | inr jf => exact Finset.mem_image.mpr ⟨jf, Finset.mem_univ _, rfl⟩
      have hmem : rp i (!e) ∈ S := Finset.mem_image.mpr ⟨(i, !e), Finset.mem_univ _, rfl⟩
      have hScard : S.card = 2 * n := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        simp [Nat.mul_comm]
      calc (Y.filter (fun y => ¬ E (lp i e) y)).card
          ≤ (S.erase (rp i (!e))).card := Finset.card_le_card hsub
        _ = S.card - 1 := Finset.card_erase_of_mem hmem
        _ = 2 * n - 1 := by rw [hScard]
  have hXdeg : ∀ y, (X.filter (fun x => ¬ E x y)).card ≤ 2 * n - 1 := by
    intro y
    cases y with
    | inl v =>
      have hemp : X.filter (fun x => ¬ E x (Sum.inl v)) = ∅ := by
        ext x; simp [hE_inl_R x v]
      rw [hemp]; simp
    | inr jf =>
      rcases jf with ⟨j, f⟩
      let S : Finset L := Finset.univ.image (Sum.inr : Fin n × Bool → L)
      have hsub : X.filter (fun x => ¬ E x (rp j f)) ⊆ S.erase (lp j (!f)) := by
        intro x hx
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro heq; subst heq
          have h := hE_opp j (!f)
          simp only [Bool.not_not] at h
          exact hx h
        · cases x with
          | inl u => exact (hx (hE_inl_L u (rp j f))).elim
          | inr ie => exact Finset.mem_image.mpr ⟨ie, Finset.mem_univ _, rfl⟩
      have hmem : lp j (!f) ∈ S := Finset.mem_image.mpr ⟨(j, !f), Finset.mem_univ _, rfl⟩
      have hScard : S.card = 2 * n := by
        rw [Finset.card_image_of_injective _ Sum.inr_injective]
        simp [Nat.mul_comm]
      calc (X.filter (fun x => ¬ E x (rp j f))).card
          ≤ (S.erase (lp j (!f))).card := Finset.card_le_card hsub
        _ = S.card - 1 := Finset.card_erase_of_mem hmem
        _ = 2 * n - 1 := by rw [hScard]
  have hok_struct : ∀ p, ok p →
      p.1 (Sum.inl 0) ≠ p.2 (Sum.inl 0) ∧
      p = mkP (p.1 (Sum.inl 0)) (p.2 (Sum.inl 0)) (read p) ∧
      sat (read p) := by
    intro p hp
    rcases hp with ⟨h1, h2, hE⟩
    set cL := p.1 (Sum.inl 0)
    set cR := p.2 (Sum.inl 0)
    have hcne : cL ≠ cR := hE (Sum.inl 0) (Sum.inl 0) (hE_inl_L 0 (Sum.inl 0))
    have hts := third_spec cL cR hcne
    set cS := third cL cR
    have hSL : cS ≠ cL := hts.1
    have hSR : cS ≠ cR := hts.2.1
    have htri : ∀ c : Fin 3, c = cL ∨ c = cR ∨ c = cS := hts.2.2
    have hp1_ne_cR : ∀ x : L, p.1 x ≠ cR := fun x => hE x (Sum.inl 0) (hE_inl_R x 0)
    have hp2_ne_cL : ∀ y : R, p.2 y ≠ cL := fun y => (hE (Sum.inl 0) y (hE_inl_L 0 y)).symm
    have hp1_cases : ∀ x : L, p.1 x = cL ∨ p.1 x = cS := by
      intro x
      rcases htri (p.1 x) with h | h | h
      · exact Or.inl h
      · exact absurd h (hp1_ne_cR x)
      · exact Or.inr h
    have hp2_cases : ∀ y : R, p.2 y = cR ∨ p.2 y = cS := by
      intro y
      rcases htri (p.2 y) with h | h | h
      · exact absurd h (hp2_ne_cL y)
      · exact Or.inl h
      · exact Or.inr h
    let i0 : Fin n := ⟨0, hn⟩
    have hp1_pad : ∀ u : Fin (a + 1), p.1 (Sum.inl u) = cL := by
      intro u
      have hf := hE (Sum.inl u) (rp i0 false) (hE_inl_L u _)
      have ht := hE (Sum.inl u) (rp i0 true) (hE_inl_L u _)
      have hne := h2 i0
      rcases hp2_cases (rp i0 false) with hrf | hrf <;>
        rcases hp2_cases (rp i0 true) with hrt | hrt
      · exact absurd (hrf.trans hrt.symm) hne
      · rcases hp1_cases (Sum.inl u) with h | h
        · exact h
        · exact absurd (h.trans hrt.symm) ht
      · rcases hp1_cases (Sum.inl u) with h | h
        · exact h
        · exact absurd (h.trans hrf.symm) hf
      · exact absurd (hrf.trans hrt.symm) hne
    have hp2_pad : ∀ v : Fin (b + 1), p.2 (Sum.inl v) = cR := by
      intro v
      have hf := (hE (lp i0 false) (Sum.inl v) (hE_inl_R _ v)).symm
      have ht := (hE (lp i0 true) (Sum.inl v) (hE_inl_R _ v)).symm
      have hne := h1 i0
      rcases hp1_cases (lp i0 false) with hlf | hlf <;>
        rcases hp1_cases (lp i0 true) with hlt | hlt
      · exact absurd (hlf.trans hlt.symm) hne
      · rcases hp2_cases (Sum.inl v) with h | h
        · exact h
        · exact absurd (h.trans hlt.symm) ht
      · rcases hp2_cases (Sum.inl v) with h | h
        · exact h
        · exact absurd (h.trans hlf.symm) hf
      · exact absurd (hlf.trans hlt.symm) hne
    have hp1_port : ∀ i e, p.1 (lp i e) = if e = read p i then cS else cL := by
      intro i e
      have hne := h1 i
      cases hrz : read p i
      · have ht : p.1 (lp i true) = cL := by
          have : ¬ (p.1 (lp i true) ≠ cL) := by
            simpa [read, cL] using hrz
          exact Classical.not_not.mp this
        have hf : p.1 (lp i false) = cS := by
          rcases hp1_cases (lp i false) with h | h
          · exact absurd (h.trans ht.symm) hne
          · exact h
        cases e <;> simp [hf, ht]
      · have ht : p.1 (lp i true) = cS := by
          have hnt : p.1 (lp i true) ≠ cL := by
            simpa [read, cL] using hrz
          rcases hp1_cases (lp i true) with h | h
          · exact absurd h hnt
          · exact h
        have hf : p.1 (lp i false) = cL := by
          rcases hp1_cases (lp i false) with h | h
          · exact h
          · exact absurd (h.trans ht.symm) hne
        cases e <;> simp [hf, ht]
    have hp2_port : ∀ j f, p.2 (rp j f) = if f = read p j then cS else cR := by
      intro j f
      have hne := h2 j
      have hopp := hE (lp j (read p j)) (rp j (!(read p j))) (hE_opp j (read p j))
      rw [hp1_port j (read p j)] at hopp
      simp only [↓reduceIte] at hopp
      have hnot : p.2 (rp j (!(read p j))) = cR := by
        rcases hp2_cases (rp j (!(read p j))) with h | h
        · exact h
        · exact absurd h.symm hopp
      have hsame : p.2 (rp j (read p j)) = cS := by
        rcases hp2_cases (rp j (read p j)) with h | h
        · cases hrz : read p j
          · rw [hrz] at h hnot; exact absurd (h.trans hnot.symm) hne
          · rw [hrz] at h hnot; exact absurd (hnot.trans h.symm) hne
        · exact h
      by_cases hfj : f = read p j
      · subst hfj; simp [hsame]
      · have hfn : f = !(read p j) := by
          cases f <;> cases hrz : read p j <;> simp_all
        subst hfn; simp [hfj, hnot]
    have hpeq : p = mkP cL cR (read p) := by
      apply Prod.ext
      · funext x
        cases x with
        | inl u => exact hp1_pad u
        | inr ie =>
          rcases ie with ⟨i, e⟩
          change p.1 (lp i e) = _
          rw [hp1_port i e]
          dsimp [mkP]
          split_ifs <;> rfl
      · funext y
        cases y with
        | inl v => exact hp2_pad v
        | inr jf =>
          rcases jf with ⟨j, f⟩
          change p.2 (rp j f) = _
          rw [hp2_port j f]
          dsimp [mkP]
          split_ifs <;> rfl
    have hsat : sat (read p) := by
      intro i j hF
      have he : E (lp i (read p i)) (rp j (read p j)) := by
        intro i' e' j' f' h1' h2'
        cases h1'; cases h2'
        exact Or.inr hF
      have hne := hE _ _ he
      rw [hp1_port, hp2_port] at hne
      simp at hne
    exact ⟨hcne, hpeq, hsat⟩
  have hmkP_ok : ∀ cL cR z, cL ≠ cR → sat z → ok (mkP cL cR z) ∧ read (mkP cL cR z) = z := by
    intro cL cR z hcne hsat
    have hts := third_spec cL cR hcne
    set cS := third cL cR
    have hSL : cS ≠ cL := hts.1
    have hSR : cS ≠ cR := hts.2.1
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      cases hzi : z i <;> simp [mkP, lp, hzi, cS, hSL, hSL.symm]
    · intro i
      cases hzi : z i <;> simp [mkP, rp, hzi, cS, hSR, hSR.symm]
    · intro x y hxy
      cases x with
      | inl u =>
        cases y with
        | inl v => exact hcne
        | inr jf =>
          rcases jf with ⟨j, f⟩
          dsimp [mkP]
          split_ifs
          · exact hSL.symm
          · exact hcne
      | inr ie =>
        rcases ie with ⟨i, e⟩
        cases y with
        | inl v =>
          dsimp [mkP]
          split_ifs
          · exact hSR
          · exact hcne
        | inr jf =>
          rcases jf with ⟨j, f⟩
          dsimp [mkP]
          split_ifs with he hf
          · exfalso
            have h := hxy i e j f rfl rfl
            rcases h with ⟨hij, hef⟩ | hF
            · subst hij; exact hef (he.trans hf.symm)
            · subst he; subst hf; exact hsat i j hF
          · exact hSR
          · exact hSL.symm
          · exact hcne
    · funext i
      cases hzi : z i <;> simp [read, mkP, lp, hzi, cS, hSL]
  have himg : ∀ p, ok p → (X.image p.1).card = 2 ∧ (Y.image p.2).card = 2 ∧
      (X.image p.1 ∩ Y.image p.2).card = 1 := by
    intro p hp
    obtain ⟨hcne, hpeq, _⟩ := hok_struct p hp
    set cL := p.1 (Sum.inl 0)
    set cR := p.2 (Sum.inl 0)
    set cS := third cL cR
    have hts := third_spec cL cR hcne
    have hSL : cS ≠ cL := hts.1
    have hSR : cS ≠ cR := hts.2.1
    let i0 : Fin n := ⟨0, hn⟩
    let z0 : Bool := read p i0
    have hXimg : X.image p.1 = {cL, cS} := by
      ext c
      simp only [X, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl⟩
        rw [hpeq]
        cases x with
        | inl u => left; rfl
        | inr ie => dsimp [mkP]; split_ifs <;> simp [cS]
      · rintro (rfl | rfl)
        · exact ⟨Sum.inl 0, rfl⟩
        · refine ⟨lp i0 z0, ?_⟩
          rw [hpeq]; simp [mkP, lp, cS, z0]
    have hYimg : Y.image p.2 = {cR, cS} := by
      ext c
      simp only [Y, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl⟩
        rw [hpeq]
        cases y with
        | inl v => left; rfl
        | inr jf => dsimp [mkP]; split_ifs <;> simp [cS]
      · rintro (rfl | rfl)
        · exact ⟨Sum.inl 0, rfl⟩
        · refine ⟨rp i0 z0, ?_⟩
          rw [hpeq]; simp [mkP, rp, cS, z0]
    have hXY : X.image p.1 ∩ Y.image p.2 = {cS} := by
      rw [hXimg, hYimg]
      ext c
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · rcases h2 with h | h
          · exact absurd h hcne
          · exact h
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, Or.inr rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hXimg, Finset.card_pair hSL.symm]
    · rw [hYimg, Finset.card_pair hSR.symm]
    · rw [hXY, Finset.card_singleton]
  have hfiber : ∀ z, (Finset.univ.filter (fun p => ok p ∧ read p = z)).card = if sat z then 6 else 0 := by
    intro z
    split_ifs with hz
    · let P : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun ab => ab.1 ≠ ab.2)
      have hbij : Finset.univ.filter (fun p => ok p ∧ read p = z) = P.image (fun ab => mkP ab.1 ab.2 z) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        constructor
        · rintro ⟨hokp, hrz⟩
          obtain ⟨hcne, hpeq, _⟩ := hok_struct p hokp
          refine ⟨(p.1 (Sum.inl 0), p.2 (Sum.inl 0)), hcne, ?_⟩
          rw [← hrz]; exact hpeq.symm
        · rintro ⟨⟨cL, cR⟩, hcne, rfl⟩
          exact hmkP_ok cL cR z hcne hz
      rw [hbij, Finset.card_image_of_injOn]
      · rw [← pairs_card]
        congr 1
        ext ab
        simp [P]
      · intro ab1 hab1 ab2 hab2 heq
        have h1 : ab1.1 = ab2.1 := by
          have := congrArg (fun p : (L → Fin 3) × (R → Fin 3) => p.1 (Sum.inl 0)) heq
          simpa [mkP] using this
        have h2 : ab1.2 = ab2.2 := by
          have := congrArg (fun p : (L → Fin 3) × (R → Fin 3) => p.2 (Sum.inl 0)) heq
          simpa [mkP] using this
        exact Prod.ext h1 h2
    · have hemp : Finset.univ.filter (fun p => ok p ∧ read p = z) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hokp, rfl⟩
        exact hz (hok_struct p hokp).2.2
      rw [hemp]; simp
  have htotal : (Finset.univ.filter ok).card = 6 * (Finset.univ.filter sat).card := by
    have hpart : (Finset.univ.filter ok).card =
        ∑ z : Fin n → Bool, (Finset.univ.filter (fun p => ok p ∧ read p = z)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := read) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      ext p
      simp [and_comm]
    rw [hpart]
    simp_rw [hfiber]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  exact ⟨hXcard, hYcard, hYdeg, hXdeg, himg, hfiber, htotal⟩

end PEqualNP.Outside.L_pcx_694

theorem PEqualNP.Outside.L_pcx_694 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n a b : ℕ), 0 < n → ∀ F : Fin n → Bool → Fin n → Bool → Prop,
  let L := Fin (a+1) ⊕ (Fin n × Bool)
  let R := Fin (b+1) ⊕ (Fin n × Bool)
  let lp := fun (i : Fin n) (e : Bool) => (Sum.inr (i,e) : L)
  let rp := fun (i : Fin n) (e : Bool) => (Sum.inr (i,e) : R)
  let E := fun (x : L) (y : R) => ∀ i e j f,
    x = lp i e → y = rp j f → (i = j ∧ e ≠ f) ∨ F i e j f
  let X : Finset L := Finset.univ
  let Y : Finset R := Finset.univ
  let ok := fun p : (L → Fin 3) × (R → Fin 3) =>
    (∀ i, p.1 (lp i false) ≠ p.1 (lp i true)) ∧
    (∀ i, p.2 (rp i false) ≠ p.2 (rp i true)) ∧
    ∀ x y, E x y → p.1 x ≠ p.2 y
  let read := fun (p : (L → Fin 3) × (R → Fin 3)) (i : Fin n) =>
    decide (p.1 (lp i true) ≠ p.1 (Sum.inl 0))
  let sat := fun z : Fin n → Bool => ∀ i j, ¬ F i (z i) j (z j)
  X.card = a+1+2*n ∧ Y.card = b+1+2*n ∧
  (∀ x, (Y.filter (fun y => ¬ E x y)).card ≤ 2*n-1) ∧
  (∀ y, (X.filter (fun x => ¬ E x y)).card ≤ 2*n-1) ∧
  (∀ p, ok p → (X.image p.1).card = 2 ∧ (Y.image p.2).card = 2 ∧
    (X.image p.1 ∩ Y.image p.2).card = 1) ∧
  (∀ z, (Finset.univ.filter (fun p => ok p ∧ read p = z)).card = if sat z then 6 else 0) ∧
  (Finset.univ.filter ok).card = 6 * (Finset.univ.filter sat).card :=
  PEqualNP.Outside.L_pcx_694.main_proof
