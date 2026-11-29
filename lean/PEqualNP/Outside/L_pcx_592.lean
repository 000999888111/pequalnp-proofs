import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_592_aux

private def readG {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (π : Equiv.Perm I) : ℤ :=
  ∏ i : I, if (i, π i) ∈ M then (-1 : ℤ) else 1

private def corrG {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}
    (U V : Fin g → Finset (I × I)) (π : Equiv.Perm I) : ℤ :=
  ∏ a : Fin g, if readG (U a) π = -1 ∧ readG (V a) π = -1 then (-1 : ℤ) else 1

private def xorFinset {α : Type*} [DecidableEq α] (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

private lemma readG_empty {I : Type} [Fintype I] [DecidableEq I] (π : Equiv.Perm I) :
    readG (∅ : Finset (I × I)) π = 1 := by
  simp [readG]

private lemma readG_sq {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (π : Equiv.Perm I) :
    readG M π * readG M π = 1 := by
  dsimp only [readG]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

private lemma readG_eq_pm_one {I : Type} [Fintype I] [DecidableEq I]
    (M : Finset (I × I)) (π : Equiv.Perm I) :
    readG M π = 1 ∨ readG M π = -1 := by
  have h := readG_sq M π
  have h1 : (readG M π - 1) * (readG M π + 1) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · left; linarith
  · right; linarith

private lemma readG_xorFinset {I : Type} [Fintype I] [DecidableEq I]
    (A B : Finset (I × I)) (π : Equiv.Perm I) :
    readG (xorFinset A B) π = readG A π * readG B π := by
  dsimp only [readG, xorFinset]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Finset.mem_union, Finset.mem_sdiff]
  by_cases ha : (i, π i) ∈ A <;> by_cases hb : (i, π i) ∈ B <;> simp [ha, hb]

private def foldXor {α : Type*} [DecidableEq α] : ∀ {p : ℕ}, (Fin p → Finset α) → Finset α
  | 0, _ => ∅
  | _ + 1, F => xorFinset (F 0) (foldXor fun i => F i.succ)

private lemma readG_foldXor {I : Type} [Fintype I] [DecidableEq I] :
    ∀ {p : ℕ} (F : Fin p → Finset (I × I)) (π : Equiv.Perm I),
      readG (foldXor F) π = ∏ a : Fin p, readG (F a) π
  | 0, _, _ => by simp [foldXor, readG_empty]
  | _ + 1, F, π => by
    rw [foldXor, readG_xorFinset, readG_foldXor, Fin.prod_univ_succ]

private lemma read_fixed_one_formula {I : Type} [Fintype I] [DecidableEq I]
    (hcard : 2 ≤ Fintype.card I) (u : I) (M : Finset (I × I))
    (hfix : ∀ τ : Equiv.Perm I, τ u = u → readG M τ = 1) :
    ∃ (c0 : ℤ) (f g : I → ℤ),
      ∀ σ : Equiv.Perm I, σ u ≠ u → readG M σ = c0 * f (σ u) * g (σ.symm u) := by
  let mv : I → I → ℤ := fun x y => if (x, y) ∈ M then (-1 : ℤ) else 1
  have hmv_sq : ∀ x y : I, mv x y * mv x y = 1 := fun x y => by dsimp [mv]; split_ifs <;> norm_num
  have hrect : ∀ x y z w : I, x ≠ u → y ≠ u → z ≠ u → w ≠ u →
      mv x z * mv y w = mv x w * mv y z := by
    intro x y z w hxu hyu hzu hwu
    by_cases hxy : x = y
    · subst hxy; ring
    · by_cases hzw : z = w
      · subst hzw; ring
      · let τ1 : Equiv.Perm I := Equiv.swap x z
        have hτ1u : τ1 u = u := Equiv.swap_apply_of_ne_of_ne hxu.symm hzu.symm
        have hτ1x : τ1 x = z := Equiv.swap_apply_left x z
        have hτ1y_ne_u : τ1 y ≠ u := fun h => hyu (τ1.injective (h.trans hτ1u.symm))
        have hτ1y_ne_z : τ1 y ≠ z := fun h => hxy (τ1.injective (h.trans hτ1x.symm)).symm
        let τ2 : Equiv.Perm I := Equiv.swap (τ1 y) w
        have hτ2u : τ2 u = u := Equiv.swap_apply_of_ne_of_ne hτ1y_ne_u.symm hwu.symm
        have hτ2z : τ2 z = z := Equiv.swap_apply_of_ne_of_ne hτ1y_ne_z.symm hzw
        let τ : Equiv.Perm I := τ2 * τ1
        have hτu : τ u = u := by change τ2 (τ1 u) = u; rw [hτ1u, hτ2u]
        have hτx : τ x = z := by change τ2 (τ1 x) = z; rw [hτ1x, hτ2z]
        have hτy : τ y = w := by change τ2 (τ1 y) = w; exact Equiv.swap_apply_left _ _
        let τ' : Equiv.Perm I := Equiv.swap z w * τ
        have hτ'u : τ' u = u := by
          change Equiv.swap z w (τ u) = u
          rw [hτu]; exact Equiv.swap_apply_of_ne_of_ne hzu.symm hwu.symm
        have hτ'x : τ' x = w := by change Equiv.swap z w (τ x) = w; rw [hτx]; exact Equiv.swap_apply_left z w
        have hτ'y : τ' y = z := by change Equiv.swap z w (τ y) = z; rw [hτy]; exact Equiv.swap_apply_right z w
        have hτ'other : ∀ a : I, a ≠ x → a ≠ y → τ' a = τ a := by
          intro a hax hay
          change Equiv.swap z w (τ a) = τ a
          have h1 : τ a ≠ z := fun h => hax (τ.injective (h.trans hτx.symm))
          have h2 : τ a ≠ w := fun h => hay (τ.injective (h.trans hτy.symm))
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
        have h1 : readG M τ = 1 := hfix τ hτu
        have h2 : readG M τ' = 1 := hfix τ' hτ'u
        have hsplit : ∀ (ρ : Equiv.Perm I),
            readG M ρ = mv x (ρ x) * mv y (ρ y) * ∏ a ∈ (Finset.univ.erase x).erase y, mv a (ρ a) := by
          intro ρ
          change ∏ a : I, mv a (ρ a) = _
          have hx_mem : x ∈ (Finset.univ : Finset I) := Finset.mem_univ x
          have hy_mem : y ∈ (Finset.univ.erase x : Finset I) := Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩
          rw [← Finset.mul_prod_erase Finset.univ _ hx_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase x) _ hy_mem, mul_assoc]
        have hprod_eq : ∏ a ∈ (Finset.univ.erase x).erase y, mv a (τ' a) =
            ∏ a ∈ (Finset.univ.erase x).erase y, mv a (τ a) := by
          refine Finset.prod_congr rfl fun a ha => ?_
          have hay : a ≠ y := (Finset.mem_erase.mp ha).1
          have hax : a ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          rw [hτ'other a hax hay]
        have hP_sq : (∏ a ∈ (Finset.univ.erase x).erase y, mv a (τ a)) *
            (∏ a ∈ (Finset.univ.erase x).erase y, mv a (τ a)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun a _ => hmv_sq a (τ a)
        rw [hsplit τ, hτx, hτy] at h1
        rw [hsplit τ', hτ'x, hτ'y, hprod_eq] at h2
        have heq := h1.trans h2.symm
        have hmul := congrArg (· * ∏ a ∈ (Finset.univ.erase x).erase y, mv a (τ a)) heq
        simp only [mul_assoc, hP_sq, mul_one] at hmul
        exact hmul
  have hex_x0 : ∃ x0 : I, x0 ≠ u := by
    have hpos : 0 < (Finset.univ.erase u : Finset I).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
    rcases Finset.card_pos.mp hpos with ⟨x0, hx0⟩
    exact ⟨x0, (Finset.mem_erase.mp hx0).1⟩
  rcases hex_x0 with ⟨x0, hx0u⟩
  let r : I → ℤ := fun i => mv i x0 * mv x0 x0
  let c : I → ℤ := fun j => mv x0 j
  have hr_sq : ∀ i : I, r i * r i = 1 := fun i => by
    dsimp [r]
    calc mv i x0 * mv x0 x0 * (mv i x0 * mv x0 x0)
        = (mv i x0 * mv i x0) * (mv x0 x0 * mv x0 x0) := by ring
      _ = 1 := by rw [hmv_sq, hmv_sq, mul_one]
  have hc_sq : ∀ j : I, c j * c j = 1 := fun j => hmv_sq x0 j
  have hmv_rc : ∀ i j : I, i ≠ u → j ≠ u → mv i j = r i * c j := by
    intro i j hiu hju
    have h1 := hrect i x0 j x0 hiu hx0u hju hx0u
    have h2 := congrArg (· * mv x0 x0) h1
    dsimp only [r, c]
    calc mv i j = mv i j * (mv x0 x0 * mv x0 x0) := by rw [hmv_sq, mul_one]
      _ = mv i j * mv x0 x0 * mv x0 x0 := by ring
      _ = mv i x0 * mv x0 j * mv x0 x0 := h2
      _ = mv i x0 * mv x0 x0 * mv x0 j := by ring
  let Pr : ℤ := ∏ i ∈ Finset.univ.erase u, r i
  let Pc : ℤ := ∏ j ∈ Finset.univ.erase u, c j
  have hPrPc : Pr * Pc = mv u u := by
    have hid : readG M 1 = 1 := hfix 1 rfl
    change ∏ i : I, mv i i = 1 at hid
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u)] at hid
    have hprod_eq : ∏ i ∈ Finset.univ.erase u, mv i i = Pr * Pc := by
      dsimp only [Pr, Pc]
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => hmv_rc i i (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hi).1
    rw [hprod_eq] at hid
    calc Pr * Pc = mv u u * (mv u u * (Pr * Pc)) := by rw [← mul_assoc, hmv_sq, one_mul]
      _ = mv u u * 1 := by rw [hid]
      _ = mv u u := mul_one _
  refine ⟨mv u u, fun y => mv u y * c y, fun x => mv x u * r x, fun σ hσu => ?_⟩
  let v := σ u
  let w := σ.symm u
  have hvu : v ≠ u := hσu
  have hwu : w ≠ u := fun h => by
    have h1 : σ w = u := Equiv.apply_symm_apply σ u
    rw [h] at h1
    exact hσu h1
  have hw_mem : w ∈ (Finset.univ.erase u : Finset I) := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
  have hv_mem : v ∈ (Finset.univ.erase u : Finset I) := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
  let T : Finset I := (Finset.univ.erase u).erase w
  have hsplit : readG M σ = mv u v * mv w u * ∏ i ∈ T, mv i (σ i) := by
    change ∏ i : I, mv i (σ i) = _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.mul_prod_erase (Finset.univ.erase u) _ hw_mem, mul_assoc]
    have hσw : σ w = u := Equiv.apply_symm_apply σ u
    rw [hσw]
  have hT_rc : ∏ i ∈ T, mv i (σ i) = (∏ i ∈ T, r i) * (∏ i ∈ T, c (σ i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hiw : i ≠ w := (Finset.mem_erase.mp hi).1
    have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hσiu : σ i ≠ u := fun h => hiw (σ.injective (h.trans (Equiv.apply_symm_apply σ u).symm))
    exact hmv_rc i (σ i) hiu hσiu
  have hTr : ∏ i ∈ T, r i = r w * Pr := by
    have h1 : Pr = r w * ∏ i ∈ T, r i := (Finset.mul_prod_erase (Finset.univ.erase u) r hw_mem).symm
    calc ∏ i ∈ T, r i = (r w * r w) * ∏ i ∈ T, r i := by rw [hr_sq, one_mul]
      _ = r w * (r w * ∏ i ∈ T, r i) := by ring
      _ = r w * Pr := by rw [← h1]
  have hTc : ∏ i ∈ T, c (σ i) = c v * Pc := by
    have him : T.image σ = (Finset.univ.erase u).erase v := by
      ext j
      simp only [T, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨i, ⟨hiw, hiu⟩, rfl⟩
        exact ⟨fun h => hiu (σ.injective h), fun h => hiw (σ.injective (h.trans (Equiv.apply_symm_apply σ u).symm))⟩
      · rintro ⟨hjv, hju⟩
        refine ⟨σ.symm j, ⟨fun h => hju (by rw [← Equiv.apply_symm_apply σ j, h]; exact Equiv.apply_symm_apply σ u),
          fun h => hjv (by rw [← Equiv.apply_symm_apply σ j, h])⟩, Equiv.apply_symm_apply σ j⟩
    have h2 : ∏ i ∈ T, c (σ i) = ∏ j ∈ (Finset.univ.erase u).erase v, c j := by
      rw [← him, Finset.prod_image fun a _ b _ h => σ.injective h]
    rw [h2]
    have h1 : Pc = c v * ∏ j ∈ (Finset.univ.erase u).erase v, c j :=
      (Finset.mul_prod_erase (Finset.univ.erase u) c hv_mem).symm
    calc ∏ j ∈ (Finset.univ.erase u).erase v, c j
        = (c v * c v) * ∏ j ∈ (Finset.univ.erase u).erase v, c j := by rw [hc_sq, one_mul]
      _ = c v * (c v * ∏ j ∈ (Finset.univ.erase u).erase v, c j) := by ring
      _ = c v * Pc := by rw [← h1]
  rw [hsplit, hT_rc, hTr, hTc]
  calc mv u v * mv w u * (r w * Pr * (c v * Pc))
      = (Pr * Pc) * (mv u v * c v) * (mv w u * r w) := by ring
    _ = mv u u * (mv u v * c v) * (mv w u * r w) := by rw [hPrPc]

private def liftPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin 2 × Fin m) where
  toFun p := if p.1 = 0 then (1, π p.2) else (0, p.2)
  invFun p := if p.1 = 0 then (1, p.2) else (0, π.symm p.2)
  left_inv p := by
    rcases p with ⟨b, x⟩
    fin_cases b <;> simp
  right_inv p := by
    rcases p with ⟨b, x⟩
    fin_cases b <;> simp

private def swapHalves (m : ℕ) : Equiv.Perm (Fin 2 × Fin m) where
  toFun p := if p.1 = 0 then (1, p.2) else (0, p.2)
  invFun p := if p.1 = 0 then (1, p.2) else (0, p.2)
  left_inv p := by rcases p with ⟨b, x⟩; fin_cases b <;> simp
  right_inv p := by rcases p with ⟨b, x⟩; fin_cases b <;> simp

private def emb0 {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin 2 × Fin m) where
  toFun p := if p.1 = 0 then (0, π p.2) else (1, p.2)
  invFun p := if p.1 = 0 then (0, π.symm p.2) else (1, p.2)
  left_inv p := by rcases p with ⟨b, x⟩; fin_cases b <;> simp
  right_inv p := by rcases p with ⟨b, x⟩; fin_cases b <;> simp

private lemma liftPerm_eq {m : ℕ} (π : Equiv.Perm (Fin m)) :
    liftPerm π = swapHalves m * emb0 π := by
  ext ⟨b, x⟩ <;> fin_cases b <;> simp [liftPerm, swapHalves, emb0]

private lemma sign_emb0 {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (emb0 π) = Equiv.Perm.sign π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : emb0 (1 : Equiv.Perm (Fin m)) = 1 := by
      ext ⟨b, x⟩ <;> fin_cases b <;> simp [emb0]
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    have hm : emb0 (Equiv.swap x y * f) = Equiv.swap ((0 : Fin 2), x) ((0 : Fin 2), y) * emb0 f := by
      apply Equiv.ext
      rintro ⟨b, z⟩
      fin_cases b
      · change ((0 : Fin 2), Equiv.swap x y (f z)) =
            Equiv.swap ((0 : Fin 2), x) ((0 : Fin 2), y) ((0 : Fin 2), f z)
        by_cases h1 : f z = x
        · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases h2 : f z = y
          · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            have ha : ((0 : Fin 2), f z) ≠ ((0 : Fin 2), x) := fun h => h1 (congrArg Prod.snd h)
            have hb : ((0 : Fin 2), f z) ≠ ((0 : Fin 2), y) := fun h => h2 (congrArg Prod.snd h)
            rw [Equiv.swap_apply_of_ne_of_ne ha hb]
      · change ((1 : Fin 2), z) = Equiv.swap ((0 : Fin 2), x) ((0 : Fin 2), y) ((1 : Fin 2), z)
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have ha : ((1 : Fin 2), z) ≠ ((0 : Fin 2), x) := fun h => h10 (congrArg Prod.fst h)
        have hb : ((1 : Fin 2), z) ≠ ((0 : Fin 2), y) := fun h => h10 (congrArg Prod.fst h)
        rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    have hne : ((0 : Fin 2), x) ≠ ((0 : Fin 2), y) := fun h => hxy (congrArg Prod.snd h)
    rw [hm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne,
      Equiv.Perm.sign_swap hxy, ih]

private lemma readG_lift_exists {m : ℕ} (hm : 0 < m) (M : Finset ((Fin 2 × Fin m) × (Fin 2 × Fin m))) :
    ∃ M' : Finset (Fin m × Fin m), ∀ π : Equiv.Perm (Fin m), readG M (liftPerm π) = readG M' π := by
  let P01 : Finset (Fin m × Fin m) := Finset.univ.filter fun p => (((0 : Fin 2), p.1), ((1 : Fin 2), p.2)) ∈ M
  let c10 : ℤ := ∏ y : Fin m, if (((1 : Fin 2), y), ((0 : Fin 2), y)) ∈ M then (-1 : ℤ) else 1
  have hsplit : ∀ π : Equiv.Perm (Fin m), readG M (liftPerm π) = c10 * readG P01 π := by
    intro π
    dsimp only [readG, P01, c10]
    rw [Fintype.prod_prod_type, Fin.prod_univ_two]
    have h0 : (∏ x : Fin m, if (((0 : Fin 2), x), liftPerm π ((0 : Fin 2), x)) ∈ M then (-1 : ℤ) else 1) =
        ∏ x : Fin m, if (x, π x) ∈ Finset.univ.filter (fun p : Fin m × Fin m => (((0 : Fin 2), p.1), ((1 : Fin 2), p.2)) ∈ M)
          then (-1 : ℤ) else 1 := by
      refine Finset.prod_congr rfl fun x _ => ?_
      simp [liftPerm]
    have h1 : (∏ y : Fin m, if (((1 : Fin 2), y), liftPerm π ((1 : Fin 2), y)) ∈ M then (-1 : ℤ) else 1) =
        ∏ y : Fin m, if (((1 : Fin 2), y), ((0 : Fin 2), y)) ∈ M then (-1 : ℤ) else 1 := by
      refine Finset.prod_congr rfl fun y _ => ?_
      simp [liftPerm]
    rw [h0, h1, mul_comm]
  have hc10_pm : c10 = 1 ∨ c10 = -1 := by
    have hsq : c10 * c10 = 1 := by
      dsimp only [c10]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun y _ => by split_ifs <;> norm_num
    have h1 : (c10 - 1) * (c10 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · left; linarith
    · right; linarith
  rcases hc10_pm with h1 | hm1
  · exact ⟨P01, fun π => by rw [hsplit π, h1, one_mul]⟩
  · let R0 : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 = ⟨0, hm⟩
    refine ⟨xorFinset P01 R0, fun π => ?_⟩
    rw [hsplit π, hm1, readG_xorFinset]
    have hR0 : readG R0 π = -1 := by
      dsimp only [readG, R0]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m))]
      have hrest : ∏ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
          (if (i, π i) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = ⟨0, hm⟩) then (-1 : ℤ) else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ ⟨0, hm⟩ := (Finset.mem_erase.mp hi).1
        simp [hne]
      rw [hrest, mul_one]
      simp
    rw [hR0]; ring

private lemma reduce_to_single_copy (m p k : ℕ)
    (owner : Fin p → Fin 2 × Fin m)
    (D : Finset ((Fin 2 × Fin m) × (Fin 2 × Fin m))) (f : Bool)
    (A B : Fin p → Finset ((Fin 2 × Fin m) × (Fin 2 × Fin m)))
    (P Q : Fin k → Finset ((Fin 2 × Fin m) × (Fin 2 × Fin m)))
    (hsign : ∀ σ : Equiv.Perm (Fin 2 × Fin m), (Equiv.Perm.sign σ : ℤ) =
      (if f then -1 else 1) * readG D σ * corrG A B σ * corrG P Q σ)
    (hown : ∀ (a : Fin p) (σ : Equiv.Perm (Fin 2 × Fin m)), σ (owner a) = owner a →
      readG (A a) σ = 1 ∧ readG (B a) σ = 1) :
    ∃ (C : Finset (Fin m × Fin m)) (flip : Bool) (U V : Fin k → Finset (Fin m × Fin m)),
      ∀ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) =
        (if flip then -1 else 1) * readG C π * corrG U V π := by
  by_cases hm2 : m < 2
  · refine ⟨∅, false, fun _ => ∅, fun _ => ∅, fun π => ?_⟩
    have hπ1 : π = 1 := by
      ext x; have hx := x.isLt; have hπx := (π x).isLt; omega
    subst hπ1
    simp [readG, corrG]
  · have hm : 2 ≤ m := by omega
    have hm0 : 0 < m := by omega
    have hcardI : 2 ≤ Fintype.card (Fin 2 × Fin m) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
    have hD' := readG_lift_exists hm0 D
    rcases hD' with ⟨D', hD'_eq⟩
    have hU_ex : ∀ a : Fin k, ∃ M' : Finset (Fin m × Fin m), ∀ π, readG (P a) (liftPerm π) = readG M' π :=
      fun a => readG_lift_exists hm0 (P a)
    have hV_ex : ∀ a : Fin k, ∃ M' : Finset (Fin m × Fin m), ∀ π, readG (Q a) (liftPerm π) = readG M' π :=
      fun a => readG_lift_exists hm0 (Q a)
    let U : Fin k → Finset (Fin m × Fin m) := fun a => Classical.choose (hU_ex a)
    let V : Fin k → Finset (Fin m × Fin m) := fun a => Classical.choose (hV_ex a)
    have hU_eq : ∀ a π, readG (P a) (liftPerm π) = readG (U a) π := fun a => Classical.choose_spec (hU_ex a)
    have hV_eq : ∀ a π, readG (Q a) (liftPerm π) = readG (V a) π := fun a => Classical.choose_spec (hV_ex a)
    have hPQ_eq : ∀ π : Equiv.Perm (Fin m), corrG P Q (liftPerm π) = corrG U V π := fun π => by
      dsimp only [corrG]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [hU_eq a π, hV_eq a π]
    have hS_ex : ∀ a : Fin p, ∃ S : Finset (Fin m × Fin m), ∀ π : Equiv.Perm (Fin m),
        (if readG (A a) (liftPerm π) = -1 ∧ readG (B a) (liftPerm π) = -1 then (-1 : ℤ) else 1) = readG S π := by
      intro a
      rcases read_fixed_one_formula hcardI (owner a) (A a) (fun σ hσ => (hown a σ hσ).1) with ⟨cA, fA, gA, hA⟩
      rcases read_fixed_one_formula hcardI (owner a) (B a) (fun σ hσ => (hown a σ hσ).2) with ⟨cB, fB, gB, hB⟩
      have hne_fix : ∀ π : Equiv.Perm (Fin m), liftPerm π (owner a) ≠ owner a := by
        intro π heq
        have h1 := congrArg Prod.fst heq
        rcases hown_e : owner a with ⟨b, z⟩
        rw [hown_e] at h1
        fin_cases b <;> simp [liftPerm] at h1
      rcases hown_eq : owner a with ⟨b, z⟩
      fin_cases b
      · let cond : Fin m → Prop := fun y =>
          cA * fA ((1 : Fin 2), y) * gA ((1 : Fin 2), z) = -1 ∧
          cB * fB ((1 : Fin 2), y) * gB ((1 : Fin 2), z) = -1
        let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 = z ∧ cond p.2
        refine ⟨S, fun π => ?_⟩
        have hlu : liftPerm π (owner a) = ((1 : Fin 2), π z) := by rw [hown_eq]; simp [liftPerm]
        have hlsu : (liftPerm π).symm (owner a) = ((1 : Fin 2), z) := by rw [hown_eq]; simp [liftPerm]
        have hAπ := hA (liftPerm π) (hne_fix π)
        have hBπ := hB (liftPerm π) (hne_fix π)
        rw [hlu, hlsu] at hAπ hBπ
        rw [hAπ, hBπ]
        dsimp only [readG, S]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ z)]
        have hrest : ∏ i ∈ Finset.univ.erase z,
            (if (i, π i) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = z ∧ cond p.2) then (-1 : ℤ) else 1) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i ≠ z := (Finset.mem_erase.mp hi).1
          simp [hne]
        rw [hrest, mul_one]
        simp [cond]
      · let cond : Fin m → Prop := fun x =>
          cA * fA ((0 : Fin 2), z) * gA ((0 : Fin 2), x) = -1 ∧
          cB * fB ((0 : Fin 2), z) * gB ((0 : Fin 2), x) = -1
        let S : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.2 = z ∧ cond p.1
        refine ⟨S, fun π => ?_⟩
        have hlu : liftPerm π (owner a) = ((0 : Fin 2), z) := by rw [hown_eq]; simp [liftPerm]
        have hlsu : (liftPerm π).symm (owner a) = ((0 : Fin 2), π.symm z) := by rw [hown_eq]; simp [liftPerm]
        have hAπ := hA (liftPerm π) (hne_fix π)
        have hBπ := hB (liftPerm π) (hne_fix π)
        rw [hlu, hlsu] at hAπ hBπ
        rw [hAπ, hBπ]
        dsimp only [readG, S]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (π.symm z))]
        have hrest : ∏ i ∈ Finset.univ.erase (π.symm z),
            (if (i, π i) ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 = z ∧ cond p.1) then (-1 : ℤ) else 1) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i ≠ π.symm z := (Finset.mem_erase.mp hi).1
          have hπne : π i ≠ z := fun h => hne (π.injective (h.trans (Equiv.apply_symm_apply π z).symm))
          simp [hπne]
        rw [hrest, mul_one]
        simp [cond]
    let S : Fin p → Finset (Fin m × Fin m) := fun a => Classical.choose (hS_ex a)
    have hS_eq : ∀ a π,
        (if readG (A a) (liftPerm π) = -1 ∧ readG (B a) (liftPerm π) = -1 then (-1 : ℤ) else 1) =
        readG (S a) π := fun a => Classical.choose_spec (hS_ex a)
    let C : Finset (Fin m × Fin m) := xorFinset D' (foldXor S)
    have hC_eq : ∀ π : Equiv.Perm (Fin m),
        readG D (liftPerm π) * corrG A B (liftPerm π) = readG C π := by
      intro π
      rw [hD'_eq π, readG_xorFinset, readG_foldXor]
      congr 1
      dsimp only [corrG]
      exact Finset.prod_congr rfl fun a _ => hS_eq a π
    let sSwap : ℤ := (Equiv.Perm.sign (swapHalves m) : ℤ)
    have hsSwap_sq : sSwap * sSwap = 1 := by
      dsimp only [sSwap]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (swapHalves m)) with h | h <;> simp [h]
    let flip : Bool := decide (sSwap * (if f then (-1 : ℤ) else 1) = -1)
    have hflip_eq : (if flip then (-1 : ℤ) else 1) = sSwap * (if f then (-1 : ℤ) else 1) := by
      dsimp only [flip]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (swapHalves m)) with h | h <;>
        cases f <;> simp [sSwap, h]
    refine ⟨C, flip, U, V, fun π => ?_⟩
    have h1 := hsign (liftPerm π)
    rw [mul_assoc (if f then (-1 : ℤ) else 1), hC_eq π, hPQ_eq π] at h1
    rw [liftPerm_eq π, Equiv.Perm.sign_mul, sign_emb0 π, Units.val_mul] at h1
    change sSwap * (Equiv.Perm.sign π : ℤ) = _ at h1
    calc (Equiv.Perm.sign π : ℤ)
        = (sSwap * sSwap) * (Equiv.Perm.sign π : ℤ) := by rw [hsSwap_sq, one_mul]
      _ = sSwap * (sSwap * (Equiv.Perm.sign π : ℤ)) := by ring
      _ = sSwap * ((if f then (-1 : ℤ) else 1) * (readG C π * corrG U V π)) := by rw [h1]; ring
      _ = (sSwap * (if f then (-1 : ℤ) else 1)) * readG C π * corrG U V π := by ring
      _ = (if flip then (-1 : ℤ) else 1) * readG C π * corrG U V π := by rw [hflip_eq]

private lemma det_gram_le_prod_diag {m : ℕ} :
    ∀ {k : ℕ} (M : Matrix (Fin k) (Fin m) ℚ),
      (M * M.transpose).det ≤ ∏ i : Fin k, (M * M.transpose) i i
  | 0, M => by simp
  | k + 1, M => by
    let v : Fin m → ℚ := fun r => M 0 r
    let s : ℚ := ∑ r : Fin m, (v r) ^ 2
    have hG00 : (M * M.transpose) 0 0 = s := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, v, s, sq]
    have hs_nn : 0 ≤ s := Finset.sum_nonneg fun r _ => sq_nonneg _
    by_cases hs0 : s = 0
    · have hv0 : ∀ r : Fin m, v r = 0 := by
        intro r
        have hle : (v r) ^ 2 ≤ s :=
          Finset.single_le_sum (f := fun j : Fin m => (v j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
        have hsq0 : (v r) ^ 2 = 0 := le_antisymm (hs0 ▸ hle) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      have hrow0 : ∀ j : Fin (k + 1), (M * M.transpose) 0 j = 0 := by
        intro j
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.sum_eq_zero fun r _ => by change v r * M j r = 0; rw [hv0 r, zero_mul]
      have hdet0 : (M * M.transpose).det = 0 := by
        rw [Matrix.det_succ_row_zero]
        exact Finset.sum_eq_zero fun j _ => by rw [hrow0 j, mul_zero, zero_mul]
      rw [hdet0, Fin.prod_univ_succ, hG00, hs0, zero_mul]
    · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
      let c : Fin (k + 1) → ℚ := fun i => (∑ r : Fin m, M i r * v r) / s
      let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := fun i j =>
        if i = j then 1 else if j = 0 then - c i else 0
      have hL_lt : L.IsLowerTriangular := by
        intro i j hij
        have hne : i ≠ j := ne_of_lt hij
        have hj0 : j ≠ 0 := by
          intro h; rw [h] at hij; exact absurd hij (Fin.not_lt_zero i)
        simp [L, hne, hj0]
      have hL_det : L.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular L hL_lt]
        exact Finset.prod_eq_one fun i _ => by simp [L]
      let N : Matrix (Fin (k + 1)) (Fin m) ℚ := L * M
      have hN0 : ∀ r : Fin m, N 0 r = v r := by
        intro r
        simp only [N, Matrix.mul_apply]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]
        have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)), L 0 j * M j r = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          simp [L, hj0, Ne.symm hj0]
        rw [hrest, add_zero]
        simp [L, v]
      have hNsucc : ∀ (i : Fin k) (r : Fin m), N i.succ r = M i.succ r - c i.succ * v r := by
        intro i r
        simp only [N, Matrix.mul_apply]
        have h0ne : (0 : Fin (k + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
        have h0mem : (0 : Fin (k + 1)) ∈ Finset.univ.erase i.succ := Finset.mem_erase.mpr ⟨h0ne, Finset.mem_univ 0⟩
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i.succ),
            ← Finset.add_sum_erase (Finset.univ.erase i.succ) _ h0mem]
        have hrest : ∑ j ∈ (Finset.univ.erase i.succ).erase 0, L i.succ j * M j r = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hji : j ≠ i.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [L, hj0, Ne.symm hji]
        rw [hrest, add_zero]
        simp only [L, ↓reduceIte, h0ne.symm, one_mul, v]
        ring
      have hNN00 : (N * N.transpose) 0 0 = s := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hN0, s, sq]
      have hNN0s : ∀ i : Fin k, (N * N.transpose) 0 i.succ = 0 := by
        intro i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hN0, hNsucc]
        have h1 : ∑ r : Fin m, v r * (M i.succ r - c i.succ * v r) =
            (∑ r : Fin m, M i.succ r * v r) - c i.succ * (∑ r : Fin m, (v r) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [h1]
        change (∑ r : Fin m, M i.succ r * v r) - ((∑ r : Fin m, M i.succ r * v r) / s) * s = 0
        rw [div_mul_cancel₀ _ hs0, sub_self]
      let N' : Matrix (Fin k) (Fin m) ℚ := fun i r => N i.succ r
      have hsub_eq : (N * N.transpose).submatrix Fin.succ (0 : Fin (k + 1)).succAbove = N' * N'.transpose := by
        ext i j
        rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
        rfl
      have hdet_N : (N * N.transpose).det = s * (N' * N'.transpose).det := by
        rw [Matrix.det_succ_row_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]
        have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (-1 : ℚ) ^ j.val * (N * N.transpose) 0 j * ((N * N.transpose).submatrix Fin.succ j.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          rcases Fin.exists_succ_eq.mpr hj0 with ⟨i, rfl⟩
          rw [hNN0s i, mul_zero, zero_mul]
        rw [hrest, add_zero, hNN00, hsub_eq]
        simp
      have hdet_eq : (M * M.transpose).det = (N * N.transpose).det := by
        have hmul : N * N.transpose = L * (M * M.transpose) * L.transpose := by
          dsimp only [N]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        rw [hmul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one]
      have hih := det_gram_le_prod_diag N'
      have hdiag_le : ∀ i : Fin k, 0 ≤ (N' * N'.transpose) i i ∧
          (N' * N'.transpose) i i ≤ (M * M.transpose) i.succ i.succ := by
        intro i
        constructor
        · rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
        · rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [Matrix.transpose_apply]
          simp only [N', hNsucc]
          have hexp : ∑ r : Fin m, (M i.succ r - c i.succ * v r) * (M i.succ r - c i.succ * v r) =
              (∑ r : Fin m, M i.succ r * M i.succ r) - (c i.succ) ^ 2 * s := by
            have h1 : ∑ r : Fin m, (M i.succ r - c i.succ * v r) * (M i.succ r - c i.succ * v r) =
                (∑ r : Fin m, M i.succ r * M i.succ r) - 2 * c i.succ * (∑ r : Fin m, M i.succ r * v r) +
                (c i.succ) ^ 2 * (∑ r : Fin m, (v r) ^ 2) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => by ring
            rw [h1]
            have hdot : ∑ r : Fin m, M i.succ r * v r = c i.succ * s := by
              dsimp only [c]; rw [div_mul_cancel₀ _ hs0]
            rw [hdot]
            change (∑ r : Fin m, M i.succ r * M i.succ r) - 2 * c i.succ * (c i.succ * s) +
              (c i.succ) ^ 2 * s = (∑ r : Fin m, M i.succ r * M i.succ r) - (c i.succ) ^ 2 * s
            ring
          rw [hexp]
          have hnn : 0 ≤ (c i.succ) ^ 2 * s := mul_nonneg (sq_nonneg _) hs_nn
          linarith
      have hprod_le : ∏ i : Fin k, (N' * N'.transpose) i i ≤
          ∏ i : Fin k, (M * M.transpose) i.succ i.succ := by
        have hgen : ∀ S : Finset (Fin k), ∏ i ∈ S, (N' * N'.transpose) i i ≤
            ∏ i ∈ S, (M * M.transpose) i.succ i.succ := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a t hat ih =>
            rw [Finset.prod_insert hat, Finset.prod_insert hat]
            have hnn_t : 0 ≤ ∏ i ∈ t, (N' * N'.transpose) i i :=
              Finset.prod_nonneg fun i _ => (hdiag_le i).1
            have hnn_a : 0 ≤ (M * M.transpose) a.succ a.succ :=
              le_trans (hdiag_le a).1 (hdiag_le a).2
            exact mul_le_mul (hdiag_le a).2 ih hnn_t hnn_a
        exact hgen Finset.univ
      rw [hdet_eq, hdet_N, Fin.prod_univ_succ, hG00]
      exact mul_le_mul_of_nonneg_left (le_trans hih hprod_le) hs_nn

private lemma hadamard_pm_one {m : ℕ} (M : Finset (Fin m × Fin m)) :
    ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG M π : ℤ) : ℚ) ^ 2 ≤ (m : ℚ) ^ m := by
  let A : Matrix (Fin m) (Fin m) ℚ := fun j i => if (i, j) ∈ M then (-1 : ℚ) else 1
  have hdet_eq : A.det = ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG M π : ℤ) : ℚ) := by
    rw [Matrix.det_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Int.cast_mul, Units.smul_def, zsmul_eq_mul]
    congr 1
    dsimp only [A, readG]
    rw [Int.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> norm_num
  rw [← hdet_eq]
  have hsq : A.det ^ 2 = (A * A.transpose).det := by
    rw [sq, Matrix.det_mul, Matrix.det_transpose]
  rw [hsq]
  have hle := det_gram_le_prod_diag A
  have hdiag : ∀ i : Fin m, (A * A.transpose) i i = (m : ℚ) := by
    intro i
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp only [A]
    have h1 : ∀ j : Fin m, (if (j, i) ∈ M then (-1 : ℚ) else 1) * (if (j, i) ∈ M then (-1 : ℚ) else 1) = 1 :=
      fun j => by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  rw [Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  exact hle

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℚ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℚ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : (0 : ℚ) ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℚ) * ∑ x ∈ s, (f x) ^ 2) - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℚ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have ha : ∑ y ∈ s, (f x - f y) ^ 2 =
          ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) :=
        Finset.sum_congr rfl fun y _ => by ring
      rw [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = 2 * (∑ x ∈ s, f x) ^ 2 := by
      have hb : ∑ x ∈ s, 2 * f x * (∑ y ∈ s, f y) = (∑ x ∈ s, f x) * (2 * ∑ y ∈ s, f y) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [hb]; ring
    rw [hmid]; ring
  linarith

private lemma factorial_sq_bound (m k : ℕ)
    (C : Finset (Fin m × Fin m)) (flip : Bool) (U V : Fin k → Finset (Fin m × Fin m))
    (hsign : ∀ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) =
      (if flip then -1 else 1) * readG C π * corrG U V π) :
    (m.factorial) ^ 2 ≤ 4 ^ k * m ^ m := by
  let sgn4 : Fin 4 → ℤ := fun t => if t.val = 3 then -1 else 1
  let mask4 : Fin k → Fin 4 → Finset (Fin m × Fin m) := fun a t =>
    if t.val = 0 then ∅
    else if t.val = 1 then U a
    else if t.val = 2 then V a
    else xorFinset (U a) (V a)
  have h4_id : ∀ (a : Fin k) (π : Equiv.Perm (Fin m)),
      ∑ t : Fin 4, sgn4 t * readG (mask4 a t) π =
      2 * (if readG (U a) π = -1 ∧ readG (V a) π = -1 then (-1 : ℤ) else 1) := by
    intro a π
    rw [Fin.sum_univ_four]
    dsimp only [sgn4, mask4]
    have h3 : (3 : Fin 4).val = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, ↓reduceIte, readG_empty]
    rcases readG_eq_pm_one (U a) π with hu | hu <;> rcases readG_eq_pm_one (V a) π with hv | hv <;>
      simp [readG_xorFinset, hu, hv]
  let s0 : ℤ := if flip then -1 else 1
  let coef : (Fin k → Fin 4) → ℤ := fun τ => s0 * ∏ a : Fin k, sgn4 (τ a)
  let Mτ : (Fin k → Fin 4) → Finset (Fin m × Fin m) := fun τ =>
    xorFinset C (foldXor fun a => mask4 a (τ a))
  have hexp_perm : ∀ π : Equiv.Perm (Fin m),
      (2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ) = ∑ τ : Fin k → Fin 4, coef τ * readG (Mτ τ) π := by
    intro π
    have hprod : ∏ a : Fin k, ∑ t : Fin 4, sgn4 t * readG (mask4 a t) π =
        (2 : ℤ) ^ k * corrG U V π := by
      rw [Finset.prod_congr rfl fun a _ => h4_id a π, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    rw [Fintype.prod_sum] at hprod
    calc (2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ)
        = s0 * readG C π * ((2 : ℤ) ^ k * corrG U V π) := by rw [hsign π]; dsimp only [s0]; ring
      _ = s0 * readG C π * ∑ τ : Fin k → Fin 4, ∏ a : Fin k, (sgn4 (τ a) * readG (mask4 a (τ a)) π) := by
          rw [← hprod]
      _ = ∑ τ : Fin k → Fin 4, s0 * readG C π * ∏ a : Fin k, (sgn4 (τ a) * readG (mask4 a (τ a)) π) := by
          rw [Finset.mul_sum]
      _ = ∑ τ : Fin k → Fin 4, coef τ * readG (Mτ τ) π := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.prod_mul_distrib, ← readG_foldXor]
          dsimp only [coef, Mτ]
          rw [readG_xorFinset]
          ring
  have hsum_id : (2 : ℤ) ^ k * (m.factorial : ℤ) =
      ∑ τ : Fin k → Fin 4, coef τ * ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π := by
    have h1 : ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * ((2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ)) =
        (2 : ℤ) ^ k * (m.factorial : ℤ) := by
      have hterm : ∀ π : Equiv.Perm (Fin m),
          (Equiv.Perm.sign π : ℤ) * ((2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ)) = (2 : ℤ) ^ k := fun π => by
        have hsq : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
        calc (Equiv.Perm.sign π : ℤ) * ((2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ))
            = (2 : ℤ) ^ k * ((Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ)) := by ring
          _ = (2 : ℤ) ^ k := by rw [hsq, mul_one]
      rw [Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [← h1]
    calc ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * ((2 : ℤ) ^ k * (Equiv.Perm.sign π : ℤ))
        = ∑ π : Equiv.Perm (Fin m), ∑ τ : Fin k → Fin 4,
            (Equiv.Perm.sign π : ℤ) * (coef τ * readG (Mτ τ) π) := by
          refine Finset.sum_congr rfl fun π _ => by rw [hexp_perm π, Finset.mul_sum]
      _ = ∑ τ : Fin k → Fin 4, ∑ π : Equiv.Perm (Fin m),
            (Equiv.Perm.sign π : ℤ) * (coef τ * readG (Mτ τ) π) := Finset.sum_comm
      _ = ∑ τ : Fin k → Fin 4, coef τ * ∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun π _ => by ring
  have hq_id : ((2 : ℚ) ^ k * (m.factorial : ℚ)) =
      ∑ τ : Fin k → Fin 4, (coef τ : ℚ) *
        ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π : ℤ) : ℚ) := by
    have hcast := congrArg (Int.cast (R := ℚ)) hsum_id
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow] using hcast
  have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin k → Fin 4))
    (fun τ => (coef τ : ℚ) * ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π : ℤ) : ℚ))
  rw [← hq_id, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow] at hcs
  have hcoef_sq : ∀ τ : Fin k → Fin 4, (coef τ : ℚ) ^ 2 = 1 := by
    intro τ
    have h1 : coef τ * coef τ = 1 := by
      dsimp only [coef]
      have hs0 : s0 * s0 = 1 := by dsimp only [s0]; cases flip <;> norm_num
      have hp : (∏ a : Fin k, sgn4 (τ a)) * (∏ a : Fin k, sgn4 (τ a)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun a _ => by dsimp only [sgn4]; split_ifs <;> norm_num
      calc s0 * (∏ a : Fin k, sgn4 (τ a)) * (s0 * (∏ a : Fin k, sgn4 (τ a)))
          = (s0 * s0) * ((∏ a : Fin k, sgn4 (τ a)) * (∏ a : Fin k, sgn4 (τ a))) := by ring
        _ = 1 := by rw [hs0, hp, mul_one]
    have h2 := congrArg (Int.cast (R := ℚ)) h1
    push_cast at h2
    linarith
  have hsum_le : (∑ τ : Fin k → Fin 4, ((coef τ : ℚ) *
      ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π : ℤ) : ℚ)) ^ 2) ≤
      (4 : ℚ) ^ k * (m : ℚ) ^ m := by
    have hterm : ∀ τ : Fin k → Fin 4,
        ((coef τ : ℚ) * ((∑ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) * readG (Mτ τ) π : ℤ) : ℚ)) ^ 2 ≤
        (m : ℚ) ^ m := by
      intro τ
      rw [mul_pow, hcoef_sq τ, one_mul]
      exact hadamard_pm_one (Mτ τ)
    have hle := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) => hterm τ
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] using hle
  have h4pos : (0 : ℚ) < (4 : ℚ) ^ k := by positivity
  have hmul_le : ((4 : ℚ) ^ k) * ((m.factorial : ℚ) ^ 2) ≤ (4 : ℚ) ^ k * ((4 : ℚ) ^ k * (m : ℚ) ^ m) := by
    have hlhs : ((2 : ℚ) ^ k * (m.factorial : ℚ)) ^ 2 = (4 : ℚ) ^ k * (m.factorial : ℚ) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    rw [← hlhs]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_le (le_of_lt h4pos))
  have hfinal_q : (m.factorial : ℚ) ^ 2 ≤ (4 : ℚ) ^ k * (m : ℚ) ^ m :=
    le_of_mul_le_mul_left hmul_le h4pos
  exact_mod_cast hfinal_q

private lemma two_pow_le_factorial : ∀ j : ℕ, 1 ≤ j → 2 ^ (j - 1) ≤ j.factorial
  | 0, h => by omega
  | 1, _ => by decide
  | j + 2, _ => by
    have ih := two_pow_le_factorial (j + 1) (by omega)
    have h1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have h2 : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
    change 2 ^ (j + 1) ≤ (j + 2).factorial
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_mul_fact_le_pow (m : ℕ) : ∀ j : ℕ, m.choose j * j.factorial ≤ m ^ j
  | 0 => by simp
  | j + 1 => by
    by_cases hj : j + 1 ≤ m
    · have h1 := Nat.choose_mul_factorial_mul_factorial hj
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m)
      have hfact : (m - j).factorial = (m - j) * (m - (j + 1)).factorial := by
        have hmj : m - j = (m - (j + 1)) + 1 := by omega
        rw [hmj, Nat.factorial_succ]
      rw [hfact] at h2
      have hpos : 0 < (m - (j + 1)).factorial := Nat.factorial_pos _
      have hstep : m.choose (j + 1) * (j + 1).factorial = m.choose j * j.factorial * (m - j) := by
        have h3 : m.choose (j + 1) * (j + 1).factorial * (m - (j + 1)).factorial =
            m.choose j * j.factorial * (m - j) * (m - (j + 1)).factorial := by
          rw [h1, ← h2]; ring
        exact Nat.eq_of_mul_eq_mul_right hpos h3
      rw [hstep, pow_succ]
      exact Nat.mul_le_mul (choose_mul_fact_le_pow m j) (by omega)
    · have h0 : m.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, zero_mul]; exact Nat.zero_le _

private lemma succ_pow_lt_three_mul_pow (m : ℕ) (hm : 1 ≤ m) :
    (m + 1) ^ m < 3 * m ^ m := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by positivity
  have h1 : (((m + 1 : ℕ) : ℚ) / (m : ℚ)) ^ m =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) / (m : ℚ) ^ j := by
    have hbase : ((m + 1 : ℕ) : ℚ) / (m : ℚ) = (1 : ℚ) / (m : ℚ) + 1 := by
      push_cast; field_simp; ring
    rw [hbase, add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, one_div, inv_pow, div_eq_mul_inv, mul_comm]
  have hsum_split : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℚ) / (m : ℚ) ^ j =
      1 + ∑ j ∈ Finset.range m, (m.choose (j + 1) : ℚ) / (m : ℚ) ^ (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hterm : ∀ j ∈ Finset.range m,
      (m.choose (j + 1) : ℚ) / (m : ℚ) ^ (j + 1) ≤ (1 : ℚ) / (2 : ℚ) ^ j := by
    intro j _
    have hnat : 2 ^ j * m.choose (j + 1) ≤ m ^ (j + 1) :=
      le_trans (Nat.mul_le_mul_right _ (two_pow_le_factorial (j + 1) (by omega)))
        (by rw [mul_comm]; exact choose_mul_fact_le_pow m (j + 1))
    have hq : (2 : ℚ) ^ j * (m.choose (j + 1) : ℚ) ≤ (m : ℚ) ^ (j + 1) := by exact_mod_cast hnat
    have hd1 : (0 : ℚ) < (m : ℚ) ^ (j + 1) := by positivity
    have hd2 : (0 : ℚ) < (2 : ℚ) ^ j := by positivity
    rw [div_le_div_iff₀ hd1 hd2]
    linarith
  have hgeom : ∀ t : ℕ, ∑ j ∈ Finset.range t, (1 : ℚ) / (2 : ℚ) ^ j = 2 - 2 / (2 : ℚ) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpos : (2 : ℚ) ^ t ≠ 0 := by positivity
      field_simp
      ring
  have hlt_q : (((m + 1 : ℕ) : ℚ) / (m : ℚ)) ^ m < 3 := by
    rw [h1, hsum_split]
    have hle := Finset.sum_le_sum hterm
    rw [hgeom m] at hle
    have hpos : (0 : ℚ) < 2 / (2 : ℚ) ^ m := by positivity
    linarith
  have hpow_pos : (0 : ℚ) < (m : ℚ) ^ m := by positivity
  rw [div_pow, div_lt_iff₀ hpow_pos] at hlt_q
  exact_mod_cast hlt_q

private lemma four_pow_div3_sub_one_lt_ge11 : ∀ m : ℕ, 11 ≤ m →
    4 ^ (m / 3 - 1) * m ^ m < (m.factorial) ^ 2 := by
  intro m hge11
  induction m, hge11 using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep1 : (n + 1) / 3 - 1 ≤ (n / 3 - 1) + 1 := by omega
    have hpow4 : 4 ^ ((n + 1) / 3 - 1) ≤ 4 * 4 ^ (n / 3 - 1) := by
      calc 4 ^ ((n + 1) / 3 - 1) ≤ 4 ^ ((n / 3 - 1) + 1) := Nat.pow_le_pow_right (by omega) hstep1
        _ = 4 * 4 ^ (n / 3 - 1) := by rw [pow_succ, mul_comm]
    have hsucc := succ_pow_lt_three_mul_pow n (by omega)
    have h4n : 4 * (n + 1) ^ (n + 1) < (n + 1) ^ 2 * n ^ n := by
      calc 4 * (n + 1) ^ (n + 1) = 4 * (n + 1) * (n + 1) ^ n := by rw [pow_succ]; ring
        _ < 4 * (n + 1) * (3 * n ^ n) := Nat.mul_lt_mul_of_pos_left hsucc (by omega)
        _ = 12 * (n + 1) * n ^ n := by ring
        _ ≤ (n + 1) * (n + 1) * n ^ n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = (n + 1) ^ 2 * n ^ n := by ring
    have h4pos : 0 < 4 ^ (n / 3 - 1) := Nat.pow_pos (by omega)
    calc 4 ^ ((n + 1) / 3 - 1) * (n + 1) ^ (n + 1)
        ≤ 4 * 4 ^ (n / 3 - 1) * (n + 1) ^ (n + 1) := Nat.mul_le_mul_right _ hpow4
      _ = 4 ^ (n / 3 - 1) * (4 * (n + 1) ^ (n + 1)) := by ring
      _ < 4 ^ (n / 3 - 1) * ((n + 1) ^ 2 * n ^ n) := Nat.mul_lt_mul_of_pos_left h4n h4pos
      _ = (n + 1) ^ 2 * (4 ^ (n / 3 - 1) * n ^ n) := by ring
      _ < (n + 1) ^ 2 * (n.factorial) ^ 2 := Nat.mul_lt_mul_of_pos_left ih (by positivity)
      _ = ((n + 1).factorial) ^ 2 := by rw [Nat.factorial_succ]; ring

private lemma four_pow_div3_sub_one_lt (m : ℕ) (hm : 3 ≤ m) :
    4 ^ (m / 3 - 1) * m ^ m < (m.factorial) ^ 2 := by
  by_cases h11 : m ≤ 11
  · interval_cases m <;> decide
  · exact four_pow_div3_sub_one_lt_ge11 m (by omega)

private lemma div_three_le_of_fact_sq (m k : ℕ) (h : (m.factorial) ^ 2 ≤ 4 ^ k * m ^ m) :
    m / 3 ≤ k := by
  by_cases hm3 : m < 3
  · omega
  · by_contra hlt
    have hk : k ≤ m / 3 - 1 := by omega
    have h1 := four_pow_div3_sub_one_lt m (by omega)
    have h2 : 4 ^ k * m ^ m ≤ 4 ^ (m / 3 - 1) * m ^ m :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)
    omega

private theorem main_proof :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let read := fun {I : Type} [Fintype I] [DecidableEq I]
  (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
let corrections := fun {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}
  (U V : Fin g → Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then (-1 : ℤ) else 1
∀ (m p k : ℕ),
  let I := Fin 2 × Fin m
  ∀ (owner : Fin p → I) (D : Finset (I × I)) (f : Bool)
    (A B : Fin p → Finset (I × I)) (P Q : Fin k → Finset (I × I)),
    (∀ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℤ) =
      (if f then -1 else 1) * read D σ * corrections A B σ * corrections P Q σ) →
    (∀ (a : Fin p) (σ : Equiv.Perm I), σ (owner a) = owner a →
      read (A a) σ = 1 ∧ read (B a) σ = 1) →
    (∃ (C : Finset (Fin m × Fin m)) (flip : Bool) (U V : Fin k → Finset (Fin m × Fin m)),
      ∀ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) =
        (if flip then -1 else 1) * read C π * corrections U V π) ∧
    m / 3 ≤ k ∧ (m.factorial)^2 ≤ 4^k * m^m := by
  intro read corrections m p k I owner D f A B P Q hsign hown
  have hread_eq : ∀ {J : Type} [Fintype J] [DecidableEq J] (M : Finset (J × J)) (π : Equiv.Perm J),
      read M π = readG M π := by
    intro J _ _ M π
    dsimp only [read, readG]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : (i, π i) ∈ M <;> simp [h]
  have hcorr_eq : ∀ {J : Type} [Fintype J] [DecidableEq J] {g : ℕ}
      (U V : Fin g → Finset (J × J)) (π : Equiv.Perm J),
      corrections U V π = corrG U V π := by
    intro J _ _ g U V π
    dsimp only [corrections, corrG]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [hread_eq (U a) π, hread_eq (V a) π]
    by_cases h : readG (U a) π = -1 ∧ readG (V a) π = -1 <;> simp [h]
  have hsign_dec : ∀ {J : Type} [Fintype J] (d1 d2 : DecidableEq J) (π : Equiv.Perm J),
      @Equiv.Perm.sign J d1 _ π = @Equiv.Perm.sign J d2 _ π := fun d1 d2 π => by
    have h : d1 = d2 := Subsingleton.elim d1 d2
    subst h; rfl
  have hsign' : ∀ σ : Equiv.Perm (Fin 2 × Fin m), (Equiv.Perm.sign σ : ℤ) =
      (if f then -1 else 1) * readG D σ * corrG A B σ * corrG P Q σ := by
    intro σ
    have h1 := hsign σ
    rw [hread_eq D σ, hcorr_eq A B σ, hcorr_eq P Q σ] at h1
    rw [hsign_dec (fun a b => Classical.propDecidable (a = b)) inferInstance σ] at h1
    cases f <;> simpa using h1
  have hown' : ∀ (a : Fin p) (σ : Equiv.Perm (Fin 2 × Fin m)), σ (owner a) = owner a →
      readG (A a) σ = 1 ∧ readG (B a) σ = 1 := by
    intro a σ hσ
    rcases hown a σ hσ with ⟨h1, h2⟩
    rw [hread_eq (A a) σ] at h1
    rw [hread_eq (B a) σ] at h2
    exact ⟨h1, h2⟩
  rcases reduce_to_single_copy m p k owner D f A B P Q hsign' hown' with ⟨C, flip, U, V, hred⟩
  have hfact : (m.factorial) ^ 2 ≤ 4 ^ k * m ^ m := factorial_sq_bound m k C flip U V hred
  have hdiv : m / 3 ≤ k := div_three_le_of_fact_sq m k hfact
  refine ⟨⟨C, flip, U, V, fun π => ?_⟩, hdiv, hfact⟩
  have h1 := hred π
  rw [hread_eq C π, hcorr_eq U V π]
  rw [hsign_dec (fun a b => Classical.propDecidable (a = b)) inferInstance π]
  cases flip <;> simpa using h1

end PEqualNP.Outside.L_pcx_592_aux

theorem PEqualNP.Outside.L_pcx_592 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
let read := fun {I : Type} [Fintype I] [DecidableEq I]
  (M : Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ i, if (i,π i) ∈ M then (-1 : ℤ) else 1
let corrections := fun {I : Type} [Fintype I] [DecidableEq I] {g : ℕ}
  (U V : Fin g → Finset (I × I)) (π : Equiv.Perm I) =>
    ∏ a, if read (U a) π = -1 ∧ read (V a) π = -1 then (-1 : ℤ) else 1
∀ (m p k : ℕ),
  let I := Fin 2 × Fin m
  ∀ (owner : Fin p → I) (D : Finset (I × I)) (f : Bool)
    (A B : Fin p → Finset (I × I)) (P Q : Fin k → Finset (I × I)),
    (∀ σ : Equiv.Perm I, (Equiv.Perm.sign σ : ℤ) =
      (if f then -1 else 1) * read D σ * corrections A B σ * corrections P Q σ) →
    (∀ (a : Fin p) (σ : Equiv.Perm I), σ (owner a) = owner a →
      read (A a) σ = 1 ∧ read (B a) σ = 1) →
    (∃ (C : Finset (Fin m × Fin m)) (flip : Bool) (U V : Fin k → Finset (Fin m × Fin m)),
      ∀ π : Equiv.Perm (Fin m), (Equiv.Perm.sign π : ℤ) =
        (if flip then -1 else 1) * read C π * corrections U V π) ∧
    m / 3 ≤ k ∧ (m.factorial)^2 ≤ 4^k * m^m := by
  exact PEqualNP.Outside.L_pcx_592_aux.main_proof
