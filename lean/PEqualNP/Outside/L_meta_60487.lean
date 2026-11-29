import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_60487

open Module

private abbrev F := ZMod 2
private abbrev V (r : ℕ) := Fin r → F
private abbrev Gad := F × F × F × F

private def dot {r : ℕ} (a x : V r) : F := ∑ i, a i * x i
private def price {r : ℕ} (X : Finset (V r)) (a : V r) : ℕ :=
  (X.filter (fun x => dot a x = 0)).card
private def triple {r : ℕ} (X : Finset (V r)) : Prop := (0 : V r) ∉ X ∧ X.card = 3
private def constantMask {r : ℕ} (s : V r) (X : Finset (V r)) (a : V r) : Prop :=
  ∀ x ∈ X, dot a x = dot a s
private abbrev MaskedTriples {r : ℕ} (s : V r) (S : Finset (V r)) :=
  {X : Finset (V r) // triple X ∧ X.sum id = s ∧ ∀ a ∈ S, constantMask s X a}

-- The anchor form and the minor and realization lemmas are adapted from
-- cdd8516c9a7a94ac835a0fa1afd0f242d9220793:lean/PEqualNP/Outside/L_meta_59377.lean.
private def q (v : Gad) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

private def G1 : Gad := (1,1,0,1)
private def G2 : Gad := (1,1,1,0)
private def G3 : Gad := (0,1,0,0)
private def G4 : Gad := (1,0,0,0)

private def seeds : Fin 10 → Gad :=
  ![G1, G2, G3, G4, G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
private def offsets : Fin 4 → Gad := ![G2, G3, G4, G1+G2]
private def choiceOffset (b : Bool) : Gad := (G2 + G3) + (if b then G1 else 0)

private theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel
private theorem q_zero : q 0 ≠ 0 := by decide +kernel
private theorem seeds_inj : Function.Injective seeds := by decide +kernel
private theorem offsets_inj : Function.Injective offsets := by decide +kernel
private theorem choiceOffset_inj : Function.Injective choiceOffset := by decide +kernel
private theorem seeds_ne : ∀ i, seeds i ≠ 0 := by decide +kernel
private theorem offsets_ne : ∀ i, offsets i ≠ 0 := by decide +kernel
private theorem choiceOffset_ne : ∀ i, choiceOffset i ≠ 0 := by decide +kernel
private theorem choiceOffset_disj : ∀ b j, choiceOffset b ≠ offsets j := by decide +kernel
private theorem seed_q : ∀ i, q (seeds i) = 0 := by decide +kernel
private theorem offset_q : ∀ i (c : F), q (offsets i + c • G1) = 0 := by decide +kernel
private theorem choiceOffset_q : ∀ c : F, q (choiceOffset (decide (c ≠ 0)) + c • G1) = 0 := by
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
private theorem anchor_test : ∀ g1 : Gad, q g1 = 0 → ∀ g2 : Gad, q g2 = 0 → q (g1 + g2) = 0 →
    ∀ g3 : Gad, q g3 = 0 → q (g1 + g3) = 0 → q (g2 + g3) = 0 →
    ∀ g4 : Gad, q g4 = 0 → q (g1 + g4) = 0 → q (g2 + g4) = 0 → q (g3 + g4) = 0 →
    q ((g2 + g3) + g1) ≠ 0 ∧
    ∀ t : Gad, q (t + g2) = 0 → q (t + g3) = 0 → q (t + g4) = 0 →
      q (t + (g1 + g2)) = 0 → t = 0 ∨ t = g1 := by
  decide +kernel

private theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det = ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Finset.piecewise, hi, hne]

private def restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2)) (R : Finset ι) :
    Matrix ι ι (ZMod 2) :=
  fun i j => if j ∈ R then H i j else 0

private theorem det_sub_restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2))
    (R J : Finset ι) :
    ((restr H R).submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det =
      if J ⊆ R then (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det else 0 := by
  split_ifs with h
  · congr 1
    ext i j
    simp [restr, h j.2]
  · obtain ⟨j, hjJ, hjR⟩ := Finset.not_subset.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hjJ⟩ (fun i => by simp [restr, hjR])

private def minorSum {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) : ZMod 2 :=
  ∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
    (fun J => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))

private theorem minorSum_empty {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2)) :
    minorSum H ∅ = 1 := by
  have hf : ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ∅)) = {∅} := by
    ext J
    simp [Finset.image_eq_empty]
  rw [minorSum, hf, Finset.sum_singleton]
  exact Matrix.det_isEmpty

private theorem compress {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det =
      ∑ U' ∈ U.powerset, minorSum H U' := by
  rw [det_one_add]
  simp only [det_sub_restr]
  rw [← Finset.sum_filter]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Fin s × Fin 2))).filter
      (fun J => J ⊆ U ×ˢ (Finset.univ : Finset (Fin 2))),
      J.image Prod.fst ∈ U.powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp ((Finset.mem_filter.mp hJ).2 hx)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U' hU' => ?_
  rw [minorSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_powerset.mp hU' ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ hx


private def e2 : Fin 2 ≃ Fin 1 × Fin 2 where
  toFun := fun p => (0, p)
  invFun := fun i => i.2
  left_inv := fun _ => rfl
  right_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl

private theorem crit (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum H U ≠ 0) ↔
      q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) = 0 := by
  have hc := compress H (Finset.univ : Finset (Fin 1))
  have hr : restr H ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 2))) = H := by
    ext i j
    exact if_pos (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
  rw [hr, hp, Finset.sum_pair (by decide), minorSum_empty] at hc
  have hdet : (1 + H).det = q (H (0,0) (0,0), H (0,1) (0,1), H (0,0) (0,1), H (0,1) (0,0)) := by
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
    have h2 : ∀ x y : F, x - y = x + y := by decide
    rw [h2]
    simp [e2, q]
  rw [← hdet, hc]
  constructor
  · rintro ⟨U, hU, hne⟩
    have hUu : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      ext b
      constructor
      · intro _
        exact Finset.mem_univ _
      · intro _
        rw [Subsingleton.elim b a]
        exact ha
    rw [hUu] at hne
    rcases zmod2_cases (minorSum H Finset.univ) with h | h
    · exact absurd h hne
    · rw [h]; decide
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    intro h0
    rw [h0] at h
    exact absurd h (by decide)

private theorem realize {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] Gad) :
    ∃ (t : K) (f0 f1 : K →ₗ[F] F), ∀ n,
      (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = Ψ n := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push_neg at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p
  refine ⟨t, ((LinearMap.fst F F (F × F × F) ∘ₗ Ψ).coprod (LinearMap.fst F F F ∘ₗ
      LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g,
    ((LinearMap.snd F F F ∘ₗ LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ
      Ψ).coprod (LinearMap.fst F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g, ?_⟩
  intro n
  have e1 : ι n * 1 = T (n, 0) := by rw [hT, map_zero, zero_mul, add_zero, mul_one]
  have e2 : ι n * t = T (0, n) := by rw [hT, map_zero, zero_add]
  rw [e1, e2]
  simp [hg', LinearMap.coprod_apply]

private abbrev Domain (r : ℕ) := Gad × V r
private abbrev CalIndex (r : ℕ) := Fin 10 ⊕ (Fin 4 × Fin r)
private def unit {r : ℕ} (i : Fin r) : V r := Pi.single i 1

private theorem unit_ne {r : ℕ} (i : Fin r) : unit i ≠ 0 := by
  intro h
  have h' := congrFun h i
  simpa [unit] using h'

private theorem unit_inj {r : ℕ} : Function.Injective (@unit r) := by
  intro i j h
  by_contra hij
  have h' := congrFun h i
  simpa [unit, Pi.single_apply, hij] using h'

private def calPoint {r : ℕ} : CalIndex r → Domain r
  | .inl i => (seeds i, 0)
  | .inr (j, i) => (offsets j, unit i)

private def pinPoint {r : ℕ} (p : Fin r × Bool) : Domain r :=
  (choiceOffset p.2, unit p.1)

private theorem calPoint_inj {r : ℕ} : Function.Injective (@calPoint r) := by
  intro i j h
  rcases i with i | ⟨m, i⟩ <;> rcases j with j | ⟨n, j⟩
  · exact congrArg Sum.inl (seeds_inj (congrArg Prod.fst h))
  · exact False.elim (unit_ne j (congrArg Prod.snd h).symm)
  · exact False.elim (unit_ne i (congrArg Prod.snd h))
  · exact congrArg Sum.inr (Prod.ext (offsets_inj (congrArg Prod.fst h))
      (unit_inj (congrArg Prod.snd h)))

private theorem calPoint_fst {r : ℕ} (i : CalIndex r) : (calPoint i).1 ≠ 0 := by
  rcases i with i | ⟨j, i⟩
  · exact seeds_ne i
  · exact offsets_ne j

private theorem pinPoint_inj {r : ℕ} : Function.Injective (@pinPoint r) := by
  intro p p' h
  exact Prod.ext (unit_inj (congrArg Prod.snd h)) (choiceOffset_inj (congrArg Prod.fst h))

private theorem pinPoint_disj {r : ℕ} (p : Fin r × Bool) (j : CalIndex r) :
    pinPoint p ≠ calPoint j := by
  intro h
  rcases j with j | ⟨j, i⟩
  · exact unit_ne p.1 (congrArg Prod.snd h)
  · exact choiceOffset_disj _ j (congrArg Prod.fst h)

private theorem dot_unit {r : ℕ} (a : V r) (i : Fin r) : dot a (unit i) = a i := by
  classical
  simp [dot, unit, Pi.single_apply, mul_ite]

private def dotHom {r : ℕ} (a : V r) : V r →ₗ[F] F where
  toFun := dot a
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [dot, Finset.mul_sum, mul_left_comm]

private def prescribed {r : ℕ} (a : V r) : Domain r →ₗ[F] Gad :=
  LinearMap.id.coprod (LinearMap.toSpanSingleton F Gad G1 ∘ₗ dotHom a)

private theorem prescribed_apply {r : ℕ} (a x : V r) (v : Gad) :
    prescribed a (v, x) = v + dot a x • G1 := by
  simp [prescribed, LinearMap.coprod_apply, dotHom] <;> rfl

private theorem prescribed_cal {r : ℕ} (a : V r) (j : CalIndex r) :
    q (prescribed a (calPoint j)) = 0 := by
  rcases j with j | ⟨m, i⟩
  · simpa [calPoint, prescribed_apply, dot] using seed_q j
  · simpa only [calPoint, prescribed_apply] using offset_q m (dot a (unit i))

private theorem prescribed_pin {r : ℕ} (a : V r) (i : Fin r) :
    q (prescribed a (pinPoint (i, decide (a i ≠ 0)))) = 0 := by
  simpa [pinPoint, prescribed_apply, dot_unit] using choiceOffset_q (a i)

private theorem calibrated {r : ℕ} (a : V r) (Φ : Domain r →ₗ[F] Gad)
    (hc : ∀ j, q (Φ (calPoint j)) = 0)
    (hp : ∀ i, q (Φ (pinPoint (i, decide (a i ≠ 0)))) = 0) (x : V r) :
    q (Φ (0, x)) = 0 ↔ dot a x ≠ 0 := by
  let g (v : Gad) := Φ (v, 0)
  let h : V r →ₗ[F] Gad := Φ ∘ₗ LinearMap.inr F Gad (V r)
  have gadd (v w : Gad) : g (v+w) = g v + g w := by
    change Φ (v+w, 0) = Φ (v, 0) + Φ (w, 0)
    rw [← map_add]; simp
  have split (v : Gad) (u : V r) : Φ (v, u) = g v + h u := by
    change Φ (v, u) = Φ (v, 0) + Φ (0, u)
    rw [← map_add]; simp
  have hs : ∀ j, q (g (seeds j)) = 0 := fun j => hc (.inl j)
  have h1 : q (g G1) = 0 := hs 0
  have h2 : q (g G2) = 0 := hs 1
  have h3 : q (g G3) = 0 := hs 2
  have h4 : q (g G4) = 0 := hs 3
  have h12 : q (g G1 + g G2) = 0 := by rw [← gadd]; exact hs 4
  have h13 : q (g G1 + g G3) = 0 := by rw [← gadd]; exact hs 5
  have h14 : q (g G1 + g G4) = 0 := by rw [← gadd]; exact hs 6
  have h23 : q (g G2 + g G3) = 0 := by rw [← gadd]; exact hs 7
  have h24 : q (g G2 + g G4) = 0 := by rw [← gadd]; exact hs 8
  have h34 : q (g G3 + g G4) = 0 := by rw [← gadd]; exact hs 9
  obtain ⟨hbad, hshift⟩ := anchor_test _ h1 _ h2 h12 _ h3 h13 h23 _ h4 h14 h24 h34
  have ht (i : Fin r) : h (unit i) = a i • g G1 := by
    have hc' (m : Fin 4) : q (h (unit i) + g (offsets m)) = 0 := by
      rw [add_comm, ← split]; exact hc (.inr (m, i))
    have ht' := hshift (h (unit i)) (hc' 0) (hc' 1) (hc' 2)
      (by rw [← gadd]; exact hc' 3)
    have hpin := hp i
    change q (Φ (choiceOffset (decide (a i ≠ 0)), unit i)) = 0 at hpin
    rw [split] at hpin
    rcases zmod2_cases (a i) with ha | ha
    · rw [ha, zero_smul]
      rcases ht' with h0 | hG
      · exact h0
      · exfalso
        have hd : decide (a i ≠ 0) = false := by simp [ha]
        exact hbad (by simpa [hd, choiceOffset, gadd, hG] using hpin)
    · rw [ha, one_smul]
      rcases ht' with h0 | hG
      · exfalso
        have hd : decide (a i ≠ 0) = true := by simp [ha]
        exact hbad (by simpa [hd, choiceOffset, gadd, h0] using hpin)
      · exact hG
  have hexp : ∑ i, x i • unit i = x := by
    simpa only [Pi.basisFun_apply, Pi.basisFun_repr, unit] using (Pi.basisFun F (Fin r)).sum_repr x
  have hx := congrArg h hexp
  simp only [map_sum, map_smul, ht, smul_smul] at hx
  simp_rw [mul_comm (x _), ← Finset.sum_smul] at hx
  change q (h x) = 0 ↔ dot a x ≠ 0
  rw [← hx]
  change q (dot a x • g G1) = 0 ↔ dot a x ≠ 0
  rcases zmod2_cases (dot a x) with hz | hz
  · simp [hz, q_zero]
  · simp [hz, h1]


private def pairForm {K : Type} [Field K] [Algebra F K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → K →ₗ[F] F) : K →ₗ[F] Gad :=
  (f (0,0) ∘ₗ LinearMap.mulRight F (u (0,0))).prod
    ((f (0,1) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
      ((f (0,0) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
        (f (0,1) ∘ₗ LinearMap.mulRight F (u (0,0)))))

private def RawServed {K : Type} [Field K] [Algebra F K] (Y : Finset K) : Prop :=
  ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → K →ₗ[F] F),
    ∀ z ∈ Y, q (pairForm u f z⁻¹) = 0

private theorem extend_domain {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {r : ℕ} (ι : V r →ₗ[F] K) (hι : Function.Injective ι)
    (hk : r + 4 ≤ finrank F K) :
    ∃ E : Domain r →ₗ[F] K, Function.Injective E ∧ (∀ x, E (0,x) = ι x) ∧
      ∀ p, E p ∈ ι.range → p.1 = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl ι.range
  have hdim := Submodule.finrank_add_eq_of_isCompl hC
  have hrange : finrank F ι.range = r := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hgad : finrank F Gad = 4 := by simp [Gad, Module.finrank_prod]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F Gad ≤ finrank F C by omega)
  let E := (C.subtype ∘ₗ j).coprod ι
  have he (v : Gad) (x : V r) : E (v,x) = (j v : K) + ι x := rfl
  have he0 (x : V r) : E (0,x) = ι x := by simp [he]
  have hleft (p : Domain r) (hp : E p ∈ ι.range) : p.1 = 0 := by
    rcases p with ⟨v,x⟩
    have hv : (j v : K) ∈ ι.range := by
      simpa only [he, add_sub_cancel_right] using
        ι.range.sub_mem hp (LinearMap.mem_range_self ι x)
    have hv0 : (j v : K) = 0 := by
      have hm : (j v : K) ∈ ι.range ⊓ C := Submodule.mem_inf.mpr ⟨hv, (j v).2⟩
      rw [hC.inf_eq_bot] at hm
      exact (Submodule.mem_bot F).mp hm
    exact hj (Subtype.ext (by simpa using hv0))
  refine ⟨E, (injective_iff_map_eq_zero E).mpr ?_, he0, hleft⟩
  rintro ⟨v,x⟩ h
  have hv : v = 0 := hleft (v,x) (h ▸ ι.range.zero_mem)
  subst v
  have hx : x = 0 := hι (by simpa [he0] using h)
  subst x
  rfl

private theorem deletion_gadget {K : Type} [Field K] [DecidableEq K] [Algebra F K]
    [FiniteDimensional F K] {r : ℕ} (odd : finrank F K % 2 = 1)
    (hk : 2 * (r + 4) ≤ finrank F K) (ι : V r →ₗ[F] K) (hι : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10 + 4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
      ∀ Srv : Finset K → Prop, (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔ RawServed Y)) →
        ∀ (X : Finset (V r)), (0 : V r) ∉ X → ∀ (a : V r) (d : ℕ),
          let Z := X.image (fun x => (ι x)⁻¹)
          let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
          (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ Srv ((Z \ D) ∪ T)) ↔ price X a ≤ d := by
  classical
  obtain ⟨E, hE, hE0, hEout⟩ := extend_domain ι hι (by omega)
  have hdim : 2 * finrank F (Domain r) < finrank F K := by
    have h : finrank F (Domain r) = 4 + r := by
      simp [Domain, Gad, V, Module.finrank_prod]
    rw [h]
    omega
  let key (p : Domain r) := (E p)⁻¹
  have key_inj : Function.Injective key := fun _ _ h => hE (inv_injective h)
  have key_out (p : Domain r) (hp : p.1 ≠ 0) : key p ≠ 0 ∧ (key p)⁻¹ ∉ ι.range := by
    refine ⟨?_, ?_⟩
    · intro h
      have h0 : E p = 0 := inv_eq_zero.mp h
      apply hp (hEout p ?_)
      rw [h0]; exact ι.range.zero_mem
    · intro h
      exact hp (hEout p (by simpa [key] using h))
  let C : Finset K := Finset.univ.image (key ∘ calPoint)
  let pin := key ∘ (@pinPoint r)
  have hC (z : K) (hz : z ∈ C) : z ≠ 0 ∧ z⁻¹ ∉ ι.range := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact key_out _ (calPoint_fst j)
  have hinj : Function.Injective pin := key_inj.comp pinPoint_inj
  have hpin (p : Fin r × Bool) : pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range := by
    obtain ⟨h0, hout⟩ := key_out (pinPoint p) (choiceOffset_ne p.2)
    refine ⟨h0, ?_, hout⟩
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    exact pinPoint_disj p j (key_inj hj.symm)
  refine ⟨C, pin, ?_, hC, hinj, hpin, ?_⟩
  · change ((Finset.univ : Finset (CalIndex r)).image (key ∘ calPoint)).card = _
    rw [Finset.card_image_of_injective _ (key_inj.comp calPoint_inj)]
    simp [CalIndex, Fintype.card_sum, Fintype.card_prod]
  intro Srv hSrv X hX a d Z T
  let value (x : V r) := (ι x)⁻¹
  have hvalue (x : V r) : value x = key (0,x) := by simp [value, key, hE0]
  have hvinj : Function.Injective value := fun _ _ h => hι (inv_injective h)
  have hTmem (z : K) : z ∈ T ↔
      (∃ j : CalIndex r, z = key (calPoint j)) ∨
      (∃ i : Fin r, z = key (pinPoint (i, decide (a i ≠ 0)))) := by
    simp only [T, C, pin, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply]
    constructor <;> rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
    · exact Or.inl ⟨i, hi.symm⟩
    · exact Or.inr ⟨i, hi.symm⟩
  have served (U : Finset K) (hUZ : U ⊆ Z) :
      Srv (U ∪ T) ↔ ∀ x ∈ X, value x ∈ U → dot a x ≠ 0 := by
    have hY : (0 : K) ∉ U ∪ T := by
      intro hz
      rcases Finset.mem_union.mp hz with hu | hT
      · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hUZ hu)
        exact hX (hι ((inv_eq_zero.mp he).trans (map_zero ι).symm) ▸ hx)
      · rcases (hTmem 0).mp hT with ⟨j, hj⟩ | ⟨i, hi⟩
        · exact (key_out _ (calPoint_fst j)).1 hj.symm
        · exact (hpin (i, decide (a i ≠ 0))).1 hi.symm
    rw [hSrv _ hY]
    constructor
    · rintro ⟨u, f, hq⟩ x hx hu
      let Φ := pairForm u f ∘ₗ E
      have hgood (n : Domain r) (hn : key n ∈ U ∪ T) : q (Φ n) = 0 := by
        simpa only [Φ, LinearMap.comp_apply, key, inv_inv] using hq (key n) hn
      apply (calibrated a Φ (fun j => hgood _ (Finset.mem_union_right _
        ((hTmem _).mpr (Or.inl ⟨j, rfl⟩)))) (fun i => hgood _ (Finset.mem_union_right _
        ((hTmem _).mpr (Or.inr ⟨i, rfl⟩)))) x).mp
      apply hgood _ (Finset.mem_union_left _ ?_)
      rwa [← hvalue]
    · intro hgood
      obtain ⟨t, f0, f1, hreal⟩ := realize E hE hdim (prescribed a)
      refine ⟨fun p => if p.2 = 0 then 1 else t, fun p => if p.2 = 0 then f0 else f1, ?_⟩
      have hreal' (n : Domain r) : q (pairForm (fun p => if p.2 = 0 then 1 else t)
          (fun p => if p.2 = 0 then f0 else f1) (key n)⁻¹) = q (prescribed a n) := by
        rw [show (key n)⁻¹ = E n by simp [key]]
        change q (f0 (E n * 1), f1 (E n * t), f0 (E n * t), f1 (E n * 1)) = _
        rw [hreal]
      intro z hz
      rcases Finset.mem_union.mp hz with hu | hT
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hUZ hu)
        have ha := (zmod2_cases (dot a x)).resolve_left (hgood x hx hu)
        change q (pairForm _ _ (value x)⁻¹) = 0
        rw [hvalue, hreal', prescribed_apply, ha, one_smul, zero_add]
        exact seed_q 0
      · rcases (hTmem z).mp hT with ⟨j, rfl⟩ | ⟨i, rfl⟩
        · exact (hreal' _).trans (prescribed_cal a j)
        · exact (hreal' _).trans (prescribed_pin a i)
  let bad := (X.filter (fun x => dot a x = 0)).image value
  have hbad : bad.card = price X a := Finset.card_image_of_injective _ hvinj
  have hbadZ : bad ⊆ Z := Finset.image_subset_image (Finset.filter_subset _ _)
  constructor
  · rintro ⟨D, hDZ, hDd, hS⟩
    rw [← hbad]
    refine (Finset.card_le_card ?_).trans hDd
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_contra hd
    have hx' := Finset.mem_filter.mp hx
    exact (served (Z \ D) Finset.sdiff_subset).mp hS x hx'.1
      (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem value hx'.1, hd⟩) hx'.2
  · intro h
    refine ⟨bad, hbadZ, hbad.trans_le h, (served (Z \ bad) Finset.sdiff_subset).mpr ?_⟩
    intro x hx hu hn
    exact (Finset.mem_sdiff.mp hu).2
      (Finset.mem_image_of_mem value (Finset.mem_filter.mpr ⟨hx, hn⟩))


open scoped BigOperators

private theorem tally_dot_sum {r : ℕ} (a : V r) (X : Finset (V r)) :
    dot a (X.sum id) = ∑ x ∈ X, dot a x := by
  simp only [dot, Finset.sum_apply, id_eq, Finset.mul_sum]
  exact Finset.sum_comm

private theorem tally_bit_eq_one (b : F) (hb : b ≠ 0) : b = 1 := by
  have hlt := ZMod.val_lt b
  have hne : b.val ≠ 0 := fun h => hb ((ZMod.val_eq_zero b).mp h)
  apply ZMod.val_injective 2
  rw [show (1 : F).val = 1 by decide]
  omega

private theorem tally_price_le {r : ℕ} {X : Finset (V r)} (hX : triple X) (a : V r) :
    price X a ≤ 3 := by
  simpa only [price, hX.2] using (Finset.card_filter_le X (fun x => dot a x = 0))

private theorem tally_price_parity {r : ℕ} {X : Finset (V r)} {s : V r}
    (hX : triple X) (hs : X.sum id = s) (a : V r) :
    dot a s = ((3 - price X a : ℕ) : F) := by
  classical
  have hcard : (X.filter (fun x => dot a x ≠ 0)).card = 3 - price X a := by
    have h := Finset.card_filter_add_card_filter_not (s := X) (fun x => dot a x = 0)
    change price X a + (X.filter (fun x => dot a x ≠ 0)).card = X.card at h
    rw [hX.2] at h
    omega
  have hzero : (∑ x ∈ X.filter (fun x => dot a x = 0), dot a x) = 0 :=
    Finset.sum_eq_zero fun _ hx => (Finset.mem_filter.mp hx).2
  have hone : (∑ x ∈ X.filter (fun x => dot a x ≠ 0), dot a x) =
      ∑ x ∈ X.filter (fun x => dot a x ≠ 0), (1 : F) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact tally_bit_eq_one _ (Finset.mem_filter.mp hx).2
  rw [← hs, tally_dot_sum]
  calc
    (∑ x ∈ X, dot a x) =
        (∑ x ∈ X.filter (fun x => dot a x = 0), dot a x) +
          (∑ x ∈ X.filter (fun x => dot a x ≠ 0), dot a x) :=
      (Finset.sum_filter_add_sum_filter_not X (fun x => dot a x = 0) (dot a)).symm
    _ = _ := by rw [hzero, hone, zero_add, Finset.sum_const, nsmul_one, hcard]

private theorem tally_constant_iff {r : ℕ} {X : Finset (V r)} {s : V r}
    (hX : triple X) (hs : X.sum id = s) (a : V r) :
    constantMask s X a ↔ price X a = 0 ∨ price X a = 3 := by
  have h0 : price X a = 0 ↔ ∀ x ∈ X, dot a x ≠ 0 := Finset.card_filter_eq_zero_iff
  have h3 : price X a = 3 ↔ ∀ x ∈ X, dot a x = 0 := by
    rw [← hX.2]
    exact Finset.card_filter_eq_iff
  change (∀ x ∈ X, dot a x = dot a s) ↔ price X a = 0 ∨ price X a = 3
  constructor
  · intro hc
    by_cases hb : dot a s = 0
    · exact Or.inr (h3.mpr fun x hx => (hc x hx).trans hb)
    · exact Or.inl (h0.mpr fun x hx => by simpa only [hc x hx] using hb)
  · rintro (hp | hp) x hx
    · have hh := tally_price_parity hX hs a
      rw [hp] at hh
      have hb : dot a s = 1 := hh.trans (by decide)
      exact (tally_bit_eq_one _ (h0.mp hp x hx)).trans hb.symm
    · have hh := tally_price_parity hX hs a
      rw [hp] at hh
      have hb : dot a s = 0 := hh.trans (by decide)
      exact (h3.mp hp x hx).trans hb.symm

private theorem tally_price_unique {u v : ℕ} (hu : u ≤ 3) (hv : v ≤ 3)
    (hp : ((3 - u : ℕ) : F) = ((3 - v : ℕ) : F))
    (he : (u = 0 ∨ u = 3) ↔ (v = 0 ∨ v = 3)) : u = v := by
  have hm := (ZMod.natCast_eq_natCast_iff' (3 - u) (3 - v) 2).mp hp
  omega

private theorem tally_subset_card {α : Type*} {p q : α → Prop} (S : Finset {x // p x})
    (hp : ∀ x, q x → p x) (hS : ∀ x : {x // p x}, x ∈ S ↔ q x.val) :
    Nat.card {x // q x} = S.card := by
  refine (Nat.card_congr (β := {x : {x // p x} // q x.val}) ?_).trans
    (Nat.subtype_card S hS)
  exact
    { toFun := fun x => ⟨⟨x.val, hp x.val x.prop⟩, x.prop⟩
      invFun := fun x => ⟨x.val.val, x.prop⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

private theorem tally {r : ℕ} (G : Finset (V r)) (obs : V r → ℕ) (s : V r) :
    let ok := ∀ a ∈ G, obs a ≤ 3 ∧ dot a s = ((3 - obs a : ℕ) : F)
    let A := G.filter (fun a => obs a = 0 ∨ obs a = 3)
    let B := G \ A
    let L := Nat.card {X : Finset (V r) // triple X ∧ X.sum id = s ∧
      ∀ a ∈ G, price X a = obs a}
    (¬ok → L = 0) ∧
      (ok → (L : ℤ) = ∑ J ∈ B.powerset, (-1 : ℤ)^J.card *
        (Nat.card (MaskedTriples s (A ∪ J)) : ℤ)) := by
  classical
  dsimp only
  constructor
  · intro hn
    letI : IsEmpty {X : Finset (V r) // triple X ∧ X.sum id = s ∧
      ∀ a ∈ G, price X a = obs a} := ⟨fun X => hn (by
        intro a ha
        rw [← X.prop.2.2 a ha]
        exact ⟨tally_price_le X.prop.1 a, tally_price_parity X.prop.1 X.prop.2.1 a⟩)⟩
    exact Nat.card_of_isEmpty
  · intro hok
    let A := G.filter (fun a => obs a = 0 ∨ obs a = 3)
    let B := G \ A
    letI : Fintype (MaskedTriples s A) := Fintype.ofFinite _
    let bad := fun a : V r =>
      (Finset.univ : Finset (MaskedTriples s A)).filter (fun X => constantMask s X.val a)
    have hbad (a : V r) (X : MaskedTriples s A) :
        X ∈ bad a ↔ constantMask s X.val a := by simp [bad]
    have hspec (X : Finset (V r)) (hX : triple X) (hs : X.sum id = s) (a : V r) (ha : a ∈ G) :
        price X a = obs a ↔ (constantMask s X a ↔ obs a = 0 ∨ obs a = 3) := by
      rw [tally_constant_iff hX hs a]
      constructor
      · intro h
        rw [h]
      · intro h
        exact tally_price_unique (tally_price_le hX a) (hok a ha).1
          ((tally_price_parity hX hs a).symm.trans (hok a ha).2) h
    have hgood : Nat.card {X : Finset (V r) // triple X ∧ X.sum id = s ∧
        ∀ a ∈ G, price X a = obs a} = (B.inf fun a => (bad a)ᶜ).card := by
      refine tally_subset_card (p := fun X : Finset (V r) =>
        triple X ∧ X.sum id = s ∧ ∀ a ∈ A, constantMask s X a) _ ?_ ?_
      · intro X hX
        refine ⟨hX.1, hX.2.1, ?_⟩
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        exact ((hspec X hX.1 hX.2.1 a ha'.1).mp (hX.2.2 a ha'.1)).mpr ha'.2
      · intro X
        change X ∈ (B.inf fun a => (bad a)ᶜ) ↔
          triple X.val ∧ X.val.sum id = s ∧ ∀ a ∈ G, price X.val a = obs a
        simp only [Finset.mem_inf, Finset.mem_compl, hbad]
        constructor
        · intro hc
          refine ⟨X.prop.1, X.prop.2.1, ?_⟩
          intro a ha
          apply (hspec X.val X.prop.1 X.prop.2.1 a ha).mpr
          constructor
          · intro hm
            by_contra he
            have hB : a ∈ B := Finset.mem_sdiff.mpr ⟨ha, fun hA => he (Finset.mem_filter.mp hA).2⟩
            exact hc a hB hm
          · intro he
            exact X.prop.2.2 a (Finset.mem_filter.mpr ⟨ha, he⟩)
        · intro hX a ha hm
          have ha' := Finset.mem_sdiff.mp ha
          have he := ((hspec X.val hX.1 hX.2.1 a ha'.1).mp (hX.2.2 a ha'.1)).mp hm
          exact ha'.2 (Finset.mem_filter.mpr ⟨ha'.1, he⟩)
    have hmask (J : Finset (V r)) : Nat.card (MaskedTriples s (A ∪ J)) = (J.inf bad).card := by
      change Nat.card {X : Finset (V r) // triple X ∧ X.sum id = s ∧
        ∀ a ∈ A ∪ J, constantMask s X a} = _
      refine tally_subset_card (p := fun X : Finset (V r) =>
        triple X ∧ X.sum id = s ∧ ∀ a ∈ A, constantMask s X a) _ ?_ ?_
      · intro X hX
        exact ⟨hX.1, hX.2.1, fun a ha => hX.2.2 a (Finset.mem_union.mpr (Or.inl ha))⟩
      · intro X
        change X ∈ J.inf bad ↔ triple X.val ∧ X.val.sum id = s ∧
          ∀ a ∈ A ∪ J, constantMask s X.val a
        simp only [Finset.mem_inf, hbad]
        constructor
        · intro hJ
          refine ⟨X.prop.1, X.prop.2.1, ?_⟩
          intro a ha
          rcases Finset.mem_union.mp ha with hA | hJ'
          · exact X.prop.2.2 a hA
          · exact hJ a hJ'
        · intro hX a ha
          exact hX.2.2 a (Finset.mem_union.mpr (Or.inr ha))
    change (_ : ℤ) = ∑ J ∈ B.powerset, (-1 : ℤ)^J.card *
      (Nat.card (MaskedTriples s (A ∪ J)) : ℤ)
    simpa only [hgood, hmask] using
      (Finset.inclusion_exclusion_card_inf_compl B bad)


open scoped BigOperators

private theorem cp_add_self {r : ℕ} (x : V r) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

private theorem cp_shift_twice {r : ℕ} (x s : V r) : x + s + s = x := by
  rw [add_assoc, cp_add_self, add_zero]

private theorem cp_dot_add {r : ℕ} (a x y : V r) :
    dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private def cpDotEval {r : ℕ} (x : V r) : Module.Dual F (V r) where
  toFun a := dot a x
  map_add' a b := by simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

private def cpDotDual {r : ℕ} : V r →ₗ[F] Module.Dual F (V r) where
  toFun := cpDotEval
  map_add' x y := by
    apply LinearMap.ext
    intro a
    exact cp_dot_add a x y
  map_smul' c x := by
    apply LinearMap.ext
    intro a
    change dot a (c • x) = c * dot a x
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm _ _ _

private theorem cp_dot_dual_injective {r : ℕ} : Function.Injective (@cpDotDual r) := by
  intro x y h
  funext i
  have hi (z : V r) : cpDotDual z (Pi.single i 1) = z i := by
    change (∑ j, (Pi.single i (1 : F) : V r) j * z j) = z i
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj
      simp [Pi.single_apply, hj, Ne.symm hj]
  simpa only [hi] using congrArg (fun f : Module.Dual F (V r) => f (Pi.single i 1)) h

private noncomputable def cpDotEquiv (r : ℕ) : V r ≃ₗ[F] Module.Dual F (V r) :=
  cpDotDual.linearEquivOfInjective cp_dot_dual_injective Subspace.dual_finrank_eq.symm

private noncomputable def cpGround {r : ℕ} (S : Finset (V r)) : Finset (V r) := by
  classical
  exact Finset.univ.filter (fun x => ∀ a ∈ S, dot a x = 0)

private theorem cp_mem_ground {r : ℕ} {S : Finset (V r)} {x : V r} :
    x ∈ cpGround S ↔ ∀ a ∈ S, dot a x = 0 := by
  classical
  simp [cpGround]

private theorem cp_card_ground {r : ℕ} (S : Finset (V r)) :
    (cpGround S).card = 2 ^ (r - Module.finrank F (Submodule.span F (S : Set (V r)))) := by
  classical
  let W := Submodule.span F (S : Set (V r))
  have hmem (x : V r) : x ∈ cpGround S ↔ cpDotEquiv r x ∈ W.dualAnnihilator := by
    rw [cp_mem_ground]
    change (∀ a ∈ S, dot a x = 0) ↔ cpDotEval x ∈ W.dualAnnihilator
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h
      have hker : W ≤ LinearMap.ker (cpDotEval x) := Submodule.span_le.mpr fun a ha =>
        LinearMap.mem_ker.mpr (h a ha)
      intro a ha
      exact LinearMap.mem_ker.mp (hker ha)
    · intro h a ha
      exact h a (Submodule.subset_span ha)
  let e : (cpGround S : Type) ≃ W.dualAnnihilator :=
    (cpDotEquiv r).toEquiv.subtypeEquiv hmem
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at hdim
  have hrank : Module.finrank F W.dualAnnihilator = r - Module.finrank F W := by omega
  calc
    (cpGround S).card = Nat.card (cpGround S : Type) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card W.dualAnnihilator := Nat.card_congr e
    _ = 2 ^ (r - Module.finrank F W) := by
      rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod, hrank]

private def cpLine {r : ℕ} (p : V r × V r) : Finset (V r) :=
  {p.1, p.2, p.1 + p.2}

private theorem cp_line_valid {r : ℕ} {u v : V r} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huv : u ≠ v) : triple (cpLine (u, v)) ∧ (cpLine (u, v)).sum id = 0 := by
  classical
  have huv0 : u + v ≠ 0 := by
    intro h
    apply huv
    calc
      u = (u + v) + v := (cp_shift_twice u v).symm
      _ = v := by rw [h, zero_add]
  have hus : u ≠ u + v := fun h => hv0 (add_left_cancel (h.symm.trans (add_zero u).symm))
  have hvs : v ≠ u + v := fun h => hu0 (add_right_cancel (h.symm.trans (zero_add v).symm))
  refine ⟨⟨?_, Finset.card_eq_three.mpr ⟨u, v, u + v, huv, hus, hvs, rfl⟩⟩, ?_⟩
  · simp [cpLine, Ne.symm hu0, Ne.symm hv0, Ne.symm huv0]
  · simpa [cpLine, Finset.sum_insert, huv, hus, hvs, ← add_assoc] using cp_add_self (u + v)

private theorem cp_line_eq {r : ℕ} {X : Finset (V r)} {u v : V r}
    (hcard : X.card = 3) (hsum : X.sum id = 0) (hu : u ∈ X) (hv : v ∈ X)
    (huv : u ≠ v) : cpLine (u, v) = X := by
  classical
  have hv' : v ∈ X.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩
  have hc : ((X.erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc
  have hwm : w ∈ (X.erase u).erase v := by simp [hw]
  have huw := Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hwm).2).1
  have hvw := Ne.symm (Finset.mem_erase.mp hwm).1
  have hX : X = {u, v, w} := by
    calc
      X = insert u (X.erase u) := (Finset.insert_erase hu).symm
      _ = insert u (insert v ((X.erase u).erase v)) := by rw [Finset.insert_erase hv']
      _ = {u, v, w} := by rw [hw]
  have hh : u + (v + w) = 0 := by
    simpa [hX, Finset.sum_insert, huv, huw, hvw] using hsum
  have hw' : w = u + v := by
    calc
      w = (u + v) + ((u + v) + w) := by rw [← add_assoc, cp_add_self, zero_add]
      _ = u + v := by rw [add_assoc u v w, hh, add_zero]
  rw [hX, hw'] <;> rfl

private noncomputable def cpPairs {r : ℕ} (N : Finset (V r)) : Finset (V r × V r) := by
  classical
  exact (N.product N).filter (fun p => p.1 ≠ p.2)

private theorem cp_mem_pairs {r : ℕ} {N : Finset (V r)} {p : V r × V r} :
    p ∈ cpPairs N ↔ p.1 ∈ N ∧ p.2 ∈ N ∧ p.1 ≠ p.2 := by
  classical
  simp [cpPairs, and_assoc]

private theorem cp_card_pairs {r : ℕ} (N : Finset (V r)) :
    (cpPairs N).card = N.card * (N.card - 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := N)
    (fun _ hp => (cp_mem_pairs.mp hp).1)]
  apply Finset.sum_const_nat
  intro u hu
  have hf : (cpPairs N).filter (fun p => p.1 = u) =
      ({u} : Finset (V r)) ×ˢ N.erase u := by
    apply Finset.ext
    rintro ⟨a, b⟩
    by_cases ha : a = u
    · subst a
      simp [cp_mem_pairs, hu, Finset.mem_erase, ne_comm, and_comm]
    · simp [ha, Ne.symm ha]
  rw [hf, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_erase_of_mem hu]

private noncomputable def cpLines {r : ℕ} (T : Finset (V r)) : Finset (Finset (V r)) := by
  classical
  exact T.powerset.filter (fun X => triple X ∧ X.sum id = 0)

private theorem cp_mem_lines {r : ℕ} {T X : Finset (V r)} :
    X ∈ cpLines T ↔ X ⊆ T ∧ triple X ∧ X.sum id = 0 := by
  classical
  simp [cpLines, Finset.mem_powerset]

private theorem cp_pairs_map_lines {r : ℕ} {T : Finset (V r)}
    (hadd : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T) {p : V r × V r}
    (hp : p ∈ cpPairs (T.erase 0)) : cpLine p ∈ cpLines T := by
  classical
  rcases p with ⟨u, v⟩
  obtain ⟨hu, hv, huv⟩ := cp_mem_pairs.mp hp
  obtain ⟨hu0, huT⟩ := Finset.mem_erase.mp hu
  obtain ⟨hv0, hvT⟩ := Finset.mem_erase.mp hv
  refine cp_mem_lines.mpr ⟨?_, cp_line_valid hu0 hv0 huv⟩
  intro x hx
  simp only [cpLine, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact huT
  · exact hvT
  · exact hadd u huT v hvT

private theorem cp_card_lines {r : ℕ} (T : Finset (V r)) (h0 : 0 ∈ T)
    (hadd : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T) :
    (cpLines T).card = (T.card - 1) * (T.card - 2) / 6 := by
  classical
  have htotal := Finset.card_eq_sum_card_fiberwise (f := cpLine)
    (s := cpPairs (T.erase 0)) (t := cpLines T) (fun _ hp => cp_pairs_map_lines hadd hp)
  have hfiber (X : Finset (V r)) (hX : X ∈ cpLines T) :
      ((cpPairs (T.erase 0)).filter (fun p => cpLine p = X)).card = 6 := by
    obtain ⟨hsub, ⟨hX0, hcard⟩, hsum⟩ := cp_mem_lines.mp hX
    have hf : (cpPairs (T.erase 0)).filter (fun p => cpLine p = X) = cpPairs X := by
      apply Finset.ext
      rintro ⟨u, v⟩
      constructor
      · intro hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        refine cp_mem_pairs.mpr ⟨?_, ?_, (cp_mem_pairs.mp hp).2.2⟩
        · rw [← he]; simp [cpLine]
        · rw [← he]; simp [cpLine]
      · intro hp
        obtain ⟨hu, hv, huv⟩ := cp_mem_pairs.mp hp
        have hu0 : u ≠ 0 := fun h => hX0 (h ▸ hu)
        have hv0 : v ≠ 0 := fun h => hX0 (h ▸ hv)
        exact Finset.mem_filter.mpr ⟨cp_mem_pairs.mpr
          ⟨Finset.mem_erase.mpr ⟨hu0, hsub hu⟩, Finset.mem_erase.mpr ⟨hv0, hsub hv⟩, huv⟩,
          cp_line_eq hcard hsum hu hv huv⟩
    rw [hf, cp_card_pairs, hcard]
  rw [Finset.sum_const_nat hfiber, cp_card_pairs, Finset.card_erase_of_mem h0] at htotal
  have hsub : T.card - 1 - 1 = T.card - 2 := by omega
  rw [hsub] at htotal
  rw [htotal]
  omega

private noncomputable def cpThroughPairs {r : ℕ} (s : V r) (N : Finset (V r)) :
    Finset (V r × V r) := by
  classical
  exact ({s} : Finset (V r)) ×ˢ N.erase s

private theorem cp_mem_through_pairs {r : ℕ} {s : V r} {N : Finset (V r)} {p : V r × V r} :
    p ∈ cpThroughPairs s N ↔ p.1 = s ∧ p.2 ≠ s ∧ p.2 ∈ N := by
  classical
  unfold cpThroughPairs
  rw [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase]

private theorem cp_card_through_pairs {r : ℕ} {s : V r} {N : Finset (V r)} (hs : s ∈ N) :
    (cpThroughPairs s N).card = N.card - 1 := by
  classical
  rw [cpThroughPairs, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_erase_of_mem hs]

private theorem cp_card_lines_through {r : ℕ} (s : V r) (T : Finset (V r)) (h0 : 0 ∈ T)
    (hadd : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T) :
    ((cpLines T).filter (fun X => s ∈ X)).card =
      if s ≠ 0 ∧ s ∈ T then (T.card - 2) / 2 else 0 := by
  classical
  by_cases hs : s ≠ 0 ∧ s ∈ T
  · rw [if_pos hs]
    have hs' : s ∈ T.erase 0 := Finset.mem_erase.mpr hs
    have hmaps : (↑(cpThroughPairs s (T.erase 0)) : Set (V r × V r)).MapsTo cpLine
        (↑((cpLines T).filter (fun X => s ∈ X)) : Set (Finset (V r))) := by
      rintro ⟨u, v⟩ hp
      obtain ⟨rfl, hvs, hv⟩ := cp_mem_through_pairs.mp hp
      exact Finset.mem_filter.mpr ⟨cp_pairs_map_lines hadd
        (cp_mem_pairs.mpr ⟨hs', hv, Ne.symm hvs⟩), by simp [cpLine]⟩
    have htotal := Finset.card_eq_sum_card_fiberwise hmaps
    have hfiber (X : Finset (V r)) (hX : X ∈ (cpLines T).filter (fun X => s ∈ X)) :
        ((cpThroughPairs s (T.erase 0)).filter (fun p => cpLine p = X)).card = 2 := by
      obtain ⟨hX, hsX⟩ := Finset.mem_filter.mp hX
      obtain ⟨hsub, ⟨hX0, hcard⟩, hsum⟩ := cp_mem_lines.mp hX
      have hf : (cpThroughPairs s (T.erase 0)).filter (fun p => cpLine p = X) =
          cpThroughPairs s X := by
        apply Finset.ext
        rintro ⟨u, v⟩
        constructor
        · intro hp
          obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
          obtain ⟨hu, hv, _⟩ := cp_mem_through_pairs.mp hp
          exact cp_mem_through_pairs.mpr ⟨hu, hv, by rw [← he]; simp [cpLine]⟩
        · intro hp
          obtain ⟨rfl, hvs, hv⟩ := cp_mem_through_pairs.mp hp
          refine Finset.mem_filter.mpr ⟨cp_mem_through_pairs.mpr ⟨rfl, hvs, ?_⟩,
            cp_line_eq hcard hsum hsX hv (Ne.symm hvs)⟩
          exact Finset.mem_erase.mpr ⟨fun h => hX0 (h ▸ hv), hsub hv⟩
      rw [hf, cp_card_through_pairs hsX, hcard]
    rw [Finset.sum_const_nat hfiber, cp_card_through_pairs hs', Finset.card_erase_of_mem h0] at htotal
    have hsub : T.card - 1 - 1 = T.card - 2 := by omega
    rw [hsub] at htotal
    rw [htotal]
    omega
  · rw [if_neg hs, Finset.card_filter_eq_zero_iff]
    intro X hX hsX
    obtain ⟨hsub, ⟨hX0, _⟩, _⟩ := cp_mem_lines.mp hX
    exact hs ⟨fun h => hX0 (h ▸ hsX), hsub hsX⟩

private def cpShiftEmb {r : ℕ} (s : V r) : V r ↪ V r where
  toFun x := x + s
  inj' := fun _ _ h => add_right_cancel h

private def cpShift {r : ℕ} (s : V r) (X : Finset (V r)) : Finset (V r) :=
  X.map (cpShiftEmb s)

private theorem cp_mem_shift {r : ℕ} {s y : V r} {X : Finset (V r)} :
    y ∈ cpShift s X ↔ y + s ∈ X := by
  rw [cpShift, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x + s + s ∈ X
    rwa [cp_shift_twice]
  · intro h
    exact ⟨y + s, h, cp_shift_twice y s⟩

private theorem cp_card_shift {r : ℕ} (s : V r) (X : Finset (V r)) :
    (cpShift s X).card = X.card := Finset.card_map _

private theorem cp_sum_shift {r : ℕ} (s : V r) (X : Finset (V r)) (hcard : X.card = 3) :
    (cpShift s X).sum id = X.sum id + s := by
  rw [cpShift, Finset.sum_map]
  change (∑ x ∈ X, (x + s)) = X.sum id + s
  rw [Finset.sum_add_distrib, Finset.sum_const, hcard,
    show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, cp_add_self, one_nsmul, zero_add] <;> rfl

private theorem cp_sum_not_mem {r : ℕ} (X : Finset (V r)) (hcard : X.card = 3) :
    X.sum id ∉ X := by
  classical
  intro hs
  let s := X.sum id
  change s ∈ X at hs
  have hc : (X.erase s).card = 2 := by rw [Finset.card_erase_of_mem hs, hcard]
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp hc
  have hsum : s = s + (u + v) := by
    calc
      s = (insert s (X.erase s)).sum id := by rw [Finset.insert_erase hs]
      _ = s + (u + v) := by
        rw [Finset.sum_insert (Finset.notMem_erase _ _), he]
        simp [Finset.sum_insert, huv]
  have huv0 : u + v = 0 := add_left_cancel (hsum.symm.trans (add_zero s).symm)
  apply huv
  funext i
  exact CharTwo.add_eq_zero.mp (congrFun huv0 i)

private def cpShiftEquiv {r : ℕ} (s : V r) : Finset (V r) ≃ Finset (V r) where
  toFun := cpShift s
  invFun := cpShift s
  left_inv X := Finset.ext fun _ => by simp only [cp_mem_shift, cp_shift_twice]
  right_inv X := Finset.ext fun _ => by simp only [cp_mem_shift, cp_shift_twice]

private theorem cp_card_masked_eq {r : ℕ} (s : V r) (S : Finset (V r)) :
    Nat.card (MaskedTriples s S) = ((cpLines (cpGround S)).filter (fun X => s ∉ X)).card := by
  classical
  let G := (cpLines (cpGround S)).filter (fun X => s ∉ X)
  have hpred (X : Finset (V r)) :
      (triple X ∧ X.sum id = s ∧ ∀ a ∈ S, constantMask s X a) ↔ cpShift s X ∈ G := by
    change _ ↔ cpShift s X ∈ (cpLines (cpGround S)).filter (fun X => s ∉ X)
    rw [Finset.mem_filter, cp_mem_lines]
    constructor
    · rintro ⟨⟨h0, hcard⟩, hsum, hmask⟩
      refine ⟨⟨?_, ⟨?_, (cp_card_shift s X).trans hcard⟩, ?_⟩, ?_⟩
      · intro y hy
        have hx := cp_mem_shift.mp hy
        apply cp_mem_ground.mpr
        intro a ha
        have hh := hmask a ha (y + s) hx
        rw [cp_dot_add] at hh
        exact add_right_cancel (hh.trans (zero_add _).symm)
      · intro hz
        apply cp_sum_not_mem X hcard
        rw [hsum]
        simpa only [cp_mem_shift, zero_add] using hz
      · rw [cp_sum_shift s X hcard, hsum, cp_add_self]
      · simpa only [cp_mem_shift, cp_add_self] using h0
    · rintro ⟨⟨hsub, ⟨_, hcard⟩, hsum⟩, hns⟩
      have hcard' : X.card = 3 := (cp_card_shift s X).symm.trans hcard
      refine ⟨⟨?_, hcard'⟩, ?_, ?_⟩
      · simpa only [cp_mem_shift, cp_add_self] using hns
      · rw [cp_sum_shift s X hcard'] at hsum
        calc
          X.sum id = (X.sum id + s) + s := (cp_shift_twice _ _).symm
          _ = s := by rw [hsum, zero_add]
      · intro a ha x hx
        have hy : x + s ∈ cpShift s X := cp_mem_shift.mpr (by rwa [cp_shift_twice])
        have hh := cp_mem_ground.mp (hsub hy) a ha
        rw [cp_dot_add, CharTwo.add_eq_zero] at hh
        exact hh
  let e : MaskedTriples s S ≃ (G : Type) := (cpShiftEquiv s).subtypeEquiv hpred
  change Nat.card (MaskedTriples s S) = G.card
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem count_masked {r : ℕ} (s : V r) (S : Finset (V r)) :
    let t := r - Module.finrank F (Submodule.span F (S : Set (V r)))
    let q : ℤ := 2 ^ t
    (Nat.card (MaskedTriples s S) : ℤ) = (q - 1) * (q - 2) / 6 -
      (if s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0 then (q - 2) / 2 else 0) := by
  classical
  dsimp only
  let T := cpGround S
  have h0 : (0 : V r) ∈ T := cp_mem_ground.mpr (by simp [dot])
  have hadd (u : V r) (hu : u ∈ T) (v : V r) (hv : v ∈ T) : u + v ∈ T := by
    apply cp_mem_ground.mpr
    intro a ha
    rw [cp_dot_add, cp_mem_ground.mp hu a ha, cp_mem_ground.mp hv a ha, zero_add]
  have hpartition := Finset.card_filter_add_card_filter_not (s := cpLines T) (fun X => s ∈ X)
  rw [cp_card_lines T h0 hadd, cp_card_lines_through s T h0 hadd] at hpartition
  have hs : s ∈ T ↔ (S.filter (fun a => dot a s ≠ 0)).card = 0 := by
    rw [Finset.card_filter_eq_zero_iff, cp_mem_ground]
    simp only [not_not]
  have hpow : (T.card : ℤ) =
      (2 : ℤ) ^ (r - Module.finrank F (Submodule.span F (S : Set (V r)))) := by
    exact_mod_cast cp_card_ground S
  rw [cp_card_masked_eq, ← hpow]
  change (((cpLines T).filter (fun X => s ∉ X)).card : ℤ) = _
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hcond : (s ≠ 0 ∧ s ∈ T) ↔
      (s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0) := and_congr_right (fun _ => hs)
  by_cases hb : 2 ≤ T.card
  · have ha : (((T.card - 1) * (T.card - 2) / 6 : ℕ) : ℤ) =
        ((T.card : ℤ) - 1) * ((T.card : ℤ) - 2) / 6 := by
      simp only [Int.natCast_ediv, Int.natCast_mul, Int.natCast_sub hpos, Int.natCast_sub hb] <;> rfl
    have hr : ((if s ≠ 0 ∧ s ∈ T then (T.card - 2) / 2 else 0 : ℕ) : ℤ) =
        (if s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0 then
          ((T.card : ℤ) - 2) / 2 else 0) := by
      by_cases h : s ≠ 0 ∧ s ∈ T
      · rw [if_pos h, if_pos (hcond.mp h)]
        simp only [Int.natCast_ediv, Int.natCast_sub hb] <;> rfl
      · have h' : ¬(s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0) :=
          fun h' => h (hcond.mpr h')
        rw [if_neg h, if_neg h'] <;> rfl
    have he := congrArg (fun m : ℕ => (m : ℤ)) hpartition
    simp only [Int.natCast_add, ha, hr] at he
    omega
  · have hc : T.card = 1 := by omega
    have h : ¬(s ≠ 0 ∧ s ∈ T) := by
      rintro ⟨hs0, hsT⟩
      have hc' := Finset.one_lt_card.mpr ⟨s, hsT, 0, h0, hs0⟩
      omega
    have h' : ¬(s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0) :=
      fun h' => h (hcond.mpr h')
    have hz : ((cpLines T).filter (fun X => s ∉ X)).card = 0 := by
      simpa [hc, h] using hpartition
    rw [if_neg h', hz, hc] <;> norm_num

end PEqualNP.Outside.L_meta_60487

open PEqualNP.Outside.L_meta_60487

theorem PEqualNP.Outside.L_meta_60487 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ r : ℕ, 2 ≤ r → 2*(r+4) ≤ k →
    let V := Fin r → F
    ∀ ι : V →ₗ[F] K, Function.Injective ι →
      ∃ (C : Finset K) (pin : Fin r × Bool → K),
        C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
        Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          let ask := fun (X : Finset V) (a : V) (d : ℕ) =>
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
            ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
          let dot := fun (a x : V) => ∑ i, a i * x i
          let price := fun (X : Finset V) (a : V) => (X.filter (fun x => dot a x = 0)).card
          let triple := fun (X : Finset V) => (0 : V) ∉ X ∧ X.card = 3
          (∀ (X : Finset V), triple X → ∀ (a : V) (d : ℕ), (ask X a d ↔ price X a ≤ d)) ∧
            ∀ (G : Finset V) (obs : V → ℕ) (s : V),
              let ok := ∀ a ∈ G, obs a ≤ 3 ∧ dot a s = ((3-obs a : ℕ) : F)
              let A := G.filter (fun a => obs a = 0 ∨ obs a = 3)
              let B := G \ A
              let planes := fun (S : Finset V) =>
                let t := r - Module.finrank F (Submodule.span F (S : Set V))
                let q := 2^t
                (q-1)*(q-2)/6 -
                  (if s ≠ 0 ∧ (S.filter (fun a => dot a s ≠ 0)).card = 0 then (q-2)/2 else 0)
              let L := Nat.card {X : Finset V // triple X ∧ X.sum id = s ∧
                ∀ a ∈ G, price X a = obs a}
              (¬ok → L = 0) ∧
                (ok → (L : ℤ) = ∑ J ∈ B.powerset, (-1 : ℤ)^J.card * (planes (A ∪ J) : ℤ))
) := by
  classical
  intro nonlinear depths fits F K _ _ _ _ k serves hk r _ hdim Vr ι hι
  obtain ⟨C, pin, hC, hCout, hpin, hpinout, hdel⟩ := deletion_gadget hk hdim ι hι
  refine ⟨C, pin, hC, hCout, hpin, hpinout, ?_⟩
  intro basis bit hbit ask dot price triple
  have hSrv (Y : Finset K) (hY : (0 : K) ∉ Y) :
      serves basis bit Y ↔ PEqualNP.Outside.L_meta_60487.RawServed Y := by
    refine (PEqualNP.Outside.L_meta_29768 K k basis bit hbit hk 1 Y hY).trans ?_
    constructor
    · rintro ⟨u, f, h⟩
      exact ⟨u, f, fun z hz => (crit (fun i j => f i (z⁻¹ * u j))).mp (h z hz)⟩
    · rintro ⟨u, f, h⟩
      exact ⟨u, f, fun z hz => (crit (fun i j => f i (z⁻¹ * u j))).mpr (h z hz)⟩
  refine ⟨fun X hX a d => hdel (serves basis bit) hSrv X hX.1 a d, ?_⟩
  intro G obs s
  obtain ⟨hn, hy⟩ := PEqualNP.Outside.L_meta_60487.tally G obs s
  refine ⟨hn, ?_⟩
  intro ho
  refine (hy ho).trans ?_
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  convert PEqualNP.Outside.L_meta_60487.count_masked s
    ((G.filter fun a => obs a = 0 ∨ obs a = 3) ∪ J) using 1
  all_goals
    dsimp only [dot, F, Vr, PEqualNP.Outside.L_meta_60487.dot, PEqualNP.Outside.L_meta_60487.F]
    first
    | with_unfolding_all rfl
    | split_ifs <;> first | with_unfolding_all rfl | contradiction
