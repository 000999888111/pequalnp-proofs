import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_59377

open Module

private abbrev F := ZMod 2
private abbrev V := F × F × F × F

private def q (v : V) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

private def G1 : V := (1,1,0,1)
private def G2 : V := (1,1,1,0)
private def G3 : V := (0,1,0,0)
private def G4 : V := (1,0,0,0)
private def GA : V := (1,1,1,1)
private def GB : V := (0,1,1,1)

private def z10 : Fin 10 → V := ![G1, G2, G3, G4, G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
private def pa : Fin 6 → V := ![G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
private def pb : Fin 6 → V := ![G1+G2, G1+G3, G2+G3, G1, G2, G3]

private theorem z10_inj : Function.Injective z10 := by decide +kernel
private theorem pa_inj : Function.Injective pa := by decide +kernel
private theorem pb_inj : Function.Injective pb := by decide +kernel
private theorem z10_ne : ∀ m, z10 m ≠ 0 := by decide +kernel
private theorem pa_ne : ∀ m, pa m ≠ 0 := by decide +kernel
private theorem pb_ne : ∀ m, pb m ≠ 0 := by decide +kernel
private theorem e_ne : G1 + G2 ≠ 0 := by decide +kernel
private theorem q_zero : q 0 ≠ 0 := by decide +kernel
private theorem vv (v : V) : v + v = 0 := by revert v; decide +kernel
private theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel

private theorem fz1 : ∀ m, q (z10 m + ((0:F) • GA + (0:F) • GB)) = 0 := by decide +kernel
private theorem fz2 : ∀ m (ρ : F), q (pa m + (ρ • GA + (0:F) • GB)) = 0 := by decide +kernel
private theorem fz3 : ∀ m (l : F), q (pb m + ((0:F) • GA + l • GB)) = 0 := by decide +kernel
private theorem fz4 : ∀ ρ l : F, (ρ = 1 → l = 0) → q (G1 + G2 + (ρ • GA + l • GB)) = 0 := by decide +kernel
private theorem fz5 : q (0 + ((1:F) • GA + (1:F) • GB)) = 0 := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
private theorem pin : ∀ g1 : V, q g1 = 0 → ∀ g2 : V, q g2 = 0 → q (g1 + g2) = 0 →
    ∀ g3 : V, q g3 = 0 → q (g1 + g3) = 0 → q (g2 + g3) = 0 →
    ∀ g4 : V, q g4 = 0 → q (g1 + g4) = 0 → q (g2 + g4) = 0 → q (g3 + g4) = 0 →
    (q (g1 + g2 + g3 + g4) ≠ 0 ∧ q (g1 + g2 + g3) ≠ 0 ∧
      q ((g1 + g2) + (g1 + g2 + g3 + g4) + (g1 + g2 + g3)) ≠ 0 ∧
      (∀ t : V, q (t + (g1 + g2)) = 0 → q (t + (g1 + g3)) = 0 → q (t + (g1 + g4)) = 0 →
        q (t + (g2 + g3)) = 0 → q (t + (g2 + g4)) = 0 → q (t + (g3 + g4)) = 0 →
        t = 0 ∨ t = g1 + g2 + g3 + g4) ∧
      (∀ D : V, q (D + (g1 + g2)) = 0 → q (D + (g1 + g3)) = 0 → q (D + (g2 + g3)) = 0 →
        q (D + g1) = 0 → q (D + g2) = 0 → q (D + g3) = 0 → D = 0 ∨ D = g1 + g2 + g3)) := by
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
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] V) :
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

private def ptN {r d : ℕ} {Wt : Type} [Zero Wt] (wb : Fin d → Wt) :
    Fin 10 ⊕ (Fin 6 × Fin r) ⊕ (Fin 6 × Fin d) → V × (Fin r → F) × Wt
  | .inl m => (z10 m, 0, 0)
  | .inr (.inl (m, i)) => (pa m, Pi.single i 1, 0)
  | .inr (.inr (m, j)) => (pb m, 0, wb j)

private theorem single_ne {r : ℕ} (i : Fin r) : (Pi.single i 1 : Fin r → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private theorem single_inj {r : ℕ} {i i' : Fin r}
    (h : (Pi.single i 1 : Fin r → F) = Pi.single i' 1) : i = i' := by
  have := congrFun h i
  by_contra hne
  simp [Pi.single_apply, hne] at this

private theorem ptN_inj {r d : ℕ} {Wt : Type} [Zero Wt] (wb : Fin d → Wt)
    (hwb : Function.Injective wb) (hne : ∀ j, wb j ≠ 0) :
    Function.Injective (ptN (r := r) wb) := by
  rintro (m | ⟨m, i⟩ | ⟨m, j⟩) (m' | ⟨m', i'⟩ | ⟨m', j'⟩) h <;>
    simp only [ptN, Prod.mk.injEq] at h
  · rw [z10_inj h.1]
  · exact absurd h.2.1.symm (single_ne i')
  · exact absurd h.2.2.symm (hne j')
  · exact absurd h.2.1 (single_ne i)
  · rw [pa_inj h.1, single_inj h.2.1]
  · exact absurd h.2.1 (single_ne i)
  · exact absurd h.2.2 (hne j)
  · exact absurd h.2.1.symm (single_ne i')
  · rw [pb_inj h.1, hwb h.2.2]

private theorem ptN_fst {r d : ℕ} {Wt : Type} [Zero Wt] (wb : Fin d → Wt) :
    ∀ idx, (ptN (r := r) wb idx).1 ≠ 0 := by
  rintro (m | ⟨m, i⟩ | ⟨m, j⟩)
  · exact z10_ne m
  · exact pa_ne m
  · exact pb_ne m

private theorem ptN_shape {r d : ℕ} {Wt : Type} [Zero Wt] (wb : Fin d → Wt)
    (idx : Fin 10 ⊕ (Fin 6 × Fin r) ⊕ (Fin 6 × Fin d)) (x : V) (i : Fin r) (u : Wt)
    (h : ptN wb idx = (x, Pi.single i 1, u)) : u = 0 := by
  rcases idx with (m | ⟨m, i'⟩ | ⟨m, j⟩) <;> simp only [ptN, Prod.mk.injEq] at h
  · exact absurd h.2.1.symm (single_ne i)
  · exact h.2.2.symm
  · exact absurd h.2.1.symm (single_ne i)

private theorem conv {r d : ℕ} {Wt : Type} [AddCommGroup Wt] [Module F Wt]
    (wb : Basis (Fin d) F Wt) (Φ : V × (Fin r → F) × Wt →ₗ[F] V)
    (hpt : ∀ idx, q (Φ (ptN wb idx)) = 0) (i : Fin r) (S : Set Wt)
    (hS : ∀ u ∈ S, q (Φ (G1 + G2, Pi.single i 1, u)) = 0) (w : Wt)
    (hw : q (Φ (0, Pi.single i 1, w)) = 0) : w ∉ Submodule.span F S := by
  have hadd : ∀ x y : V, Φ (x + y, 0, 0) = Φ (x, 0, 0) + Φ (y, 0, 0) := by
    intro x y; rw [← map_add]; simp
  have htag : ∀ x y : V, Φ (x + y, Pi.single i 1, 0) =
      Φ (0, Pi.single i 1, 0) + (Φ (x, 0, 0) + Φ (y, 0, 0)) := by
    intro x y; rw [← map_add, ← map_add]; simp
  have hdat : ∀ (x : V) (u : Wt), Φ (x, 0, u) = Φ (0, 0, u) + Φ (x, 0, 0) := by
    intro x u; rw [← map_add]; simp
  have hdat2 : ∀ (x y : V) (u : Wt), Φ (x + y, 0, u) =
      Φ (0, 0, u) + (Φ (x, 0, 0) + Φ (y, 0, 0)) := by
    intro x y u; rw [← map_add, ← map_add]; simp
  have hsh : ∀ u : Wt, Φ (G1 + G2, Pi.single i 1, u) =
      (Φ (G1, 0, 0) + Φ (G2, 0, 0)) + Φ (0, Pi.single i 1, 0) + Φ (0, 0, u) := by
    intro u; rw [← map_add, ← map_add, ← map_add]; simp
  have hqu : ∀ u : Wt, Φ (0, Pi.single i 1, u) = Φ (0, Pi.single i 1, 0) + Φ (0, 0, u) := by
    intro u; rw [← map_add]; simp
  have p1 : q (Φ (G1, 0, 0)) = 0 := hpt (Sum.inl 0)
  have p2 : q (Φ (G2, 0, 0)) = 0 := hpt (Sum.inl 1)
  have p3 : q (Φ (G3, 0, 0)) = 0 := hpt (Sum.inl 2)
  have p4 : q (Φ (G4, 0, 0)) = 0 := hpt (Sum.inl 3)
  have p12 : q (Φ (G1, 0, 0) + Φ (G2, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 4)
  have p13 : q (Φ (G1, 0, 0) + Φ (G3, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 5)
  have p14 : q (Φ (G1, 0, 0) + Φ (G4, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 6)
  have p23 : q (Φ (G2, 0, 0) + Φ (G3, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 7)
  have p24 : q (Φ (G2, 0, 0) + Φ (G4, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 8)
  have p34 : q (Φ (G3, 0, 0) + Φ (G4, 0, 0)) = 0 := by rw [← hadd]; exact hpt (Sum.inl 9)
  obtain ⟨hA, hB, hC, hT, hD⟩ := pin _ p1 _ p2 p12 _ p3 p13 p23 _ p4 p14 p24 p34
  have hTi := hT (Φ (0, Pi.single i 1, 0))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (0, i))))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (1, i))))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (2, i))))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (3, i))))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (4, i))))
    (by rw [← htag]; exact hpt (Sum.inr (Sum.inl (5, i))))
  have hDj : ∀ j, Φ (0, 0, wb j) = 0 ∨
      Φ (0, 0, wb j) = Φ (G1, 0, 0) + Φ (G2, 0, 0) + Φ (G3, 0, 0) := fun j =>
    hD _ (by rw [← hdat2]; exact hpt (Sum.inr (Sum.inr (0, j))))
      (by rw [← hdat2]; exact hpt (Sum.inr (Sum.inr (1, j))))
      (by rw [← hdat2]; exact hpt (Sum.inr (Sum.inr (2, j))))
      (by rw [← hdat]; exact hpt (Sum.inr (Sum.inr (3, j))))
      (by rw [← hdat]; exact hpt (Sum.inr (Sum.inr (4, j))))
      (by rw [← hdat]; exact hpt (Sum.inr (Sum.inr (5, j))))
  have hDu : ∀ u : Wt, Φ (0, 0, u) = 0 ∨
      Φ (0, 0, u) = Φ (G1, 0, 0) + Φ (G2, 0, 0) + Φ (G3, 0, 0) := by
    intro u
    have hu : u ∈ Submodule.span F (Set.range wb) := by rw [wb.span_eq]; trivial
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hDj j
    | zero => left; exact map_zero Φ
    | add x y _ _ hx hy =>
      have hxy : Φ (0, 0, x + y) = Φ (0, 0, x) + Φ (0, 0, y) := by rw [← map_add]; simp
      rw [hxy]
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · left; simp
      · right; simp
      · right; simp
      · left; exact vv _
    | smul a x _ hx =>
      rcases zmod2_cases a with rfl | rfl
      · left; rw [zero_smul]; exact map_zero Φ
      · rw [one_smul]; exact hx
  intro hwS
  rcases hTi with hT0 | hTA
  · rw [hqu, hT0, zero_add] at hw
    rcases hDu w with h | h
    · rw [h] at hw; exact q_zero hw
    · rw [h] at hw; exact hB hw
  · have hker : ∀ u ∈ S, Φ (0, 0, u) = 0 := by
      intro u hu
      rcases hDu u with h | h
      · exact h
      · exfalso
        have := hS u hu
        rw [hsh, hTA, h] at this
        exact hC this
    have hle : Submodule.span F S ≤ LinearMap.ker (Φ ∘ₗ LinearMap.inr F V ((Fin r → F) × Wt) ∘ₗ
        LinearMap.inr F (Fin r → F) Wt) :=
      Submodule.span_le.mpr (fun u hu => hker u hu)
    have hw0 : Φ (0, 0, w) = 0 := hle hwS
    rw [hqu, hTA, hw0, add_zero] at hw
    exact hA hw

private theorem core {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (odd : finrank F K % 2 = 1) (r : ℕ) (W : Submodule F K) (R : Fin r → K)
    (hk : 2 * (4 + r + finrank F W) ≤ finrank F K)
    (hR : ∀ c : Fin r → F, (∑ i, c i • R i) ∈ W → c = 0) :
    ∃ (e : K) (P : Finset K), e ≠ 0 ∧ P.card = 10 + 6 * (r + finrank F W) ∧
      ∀ J : Fin r → Finset W, (∀ i, (0 : W) ∉ J i) →
        let Z := P ∪ (Finset.univ.biUnion (fun i : Fin r =>
          (J i).image (fun u : W => (e + R i + (u : K))⁻¹)))
        (0 : K) ∉ Z ∧ Z.card = P.card + ∑ i, (J i).card ∧
          (∀ (i : Fin r) (w : W), (R i + (w : K))⁻¹ ∉ Z) ∧
          ∀ Srv : Finset K → Prop,
            (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
              ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
                ∃ U : Finset (Fin 1), U.Nonempty ∧
                  minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0)) →
            Srv Z ∧ ∀ (i : Fin r) (w : W),
              (Srv (insert ((R i + (w : K))⁻¹) Z) ↔
                w ∉ Submodule.span F (↑(J i) : Set W)) := by
  let wb : Basis (Fin (finrank F W)) F W := finBasis F W
  let M : Submodule F K := Submodule.span F (Set.range R) ⊔ W
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl M
  have hMC := Submodule.finrank_add_eq_of_isCompl hC
  have hM : finrank F M ≤ r + finrank F W := by
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have h1 : finrank F (Submodule.span F (Set.range R)) ≤ r := by
      have h0 := finrank_range_le_card (R := F) R
      rw [Fintype.card_fin] at h0
      exact h0
    omega
  have hV4 : finrank F V = 4 := by simp [Module.finrank_prod]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F V ≤ finrank F C by omega)
  let ι : V × (Fin r → F) × W →ₗ[F] K :=
    (C.subtype ∘ₗ j).coprod ((Fintype.linearCombination F R).coprod W.subtype)
  have ι_apply : ∀ (x : V) (c : Fin r → F) (w : W),
      ι (x, c, w) = (j x : K) + (∑ i, c i • R i + (w : K)) := by
    intro x c w
    simp [ι, LinearMap.coprod_apply, Fintype.linearCombination_apply]
  have hι0 : ∀ n, ι n = 0 → n = 0 := by
    rintro ⟨x, c, w⟩ h
    rw [ι_apply] at h
    have h1 : (j x : K) ∈ M := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact M.neg_mem (M.add_mem (Submodule.mem_sup_left (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))) (Submodule.mem_sup_right w.2))
    have h2 : (j x : K) = 0 := by
      have h3 : (j x : K) ∈ M ⊓ C := Submodule.mem_inf.mpr ⟨h1, (j x).2⟩
      rw [hC.inf_eq_bot] at h3
      exact (Submodule.mem_bot F).mp h3
    have hx : x = 0 := hj (Subtype.ext (by rw [h2, map_zero]; rfl))
    rw [h2, zero_add] at h
    have hc : c = 0 := hR c (by rw [eq_neg_of_add_eq_zero_left h]; exact W.neg_mem w.2)
    have hw : w = 0 := by
      subst hc
      simpa using h
    rw [hx, hc, hw]; rfl
  have hι : Function.Injective ι := (injective_iff_map_eq_zero ι).mpr hι0
  have hιR : ∀ (x : V) (i : Fin r) (w : W),
      ι (x, Pi.single i 1, w) = (j x : K) + (R i + (w : K)) := by
    intro x i w
    rw [ι_apply]
    congr 2
    simp [Pi.single_apply]
  have hshift : ∀ (i : Fin r) (u : W),
      ι (G1 + G2, 0, 0) + R i + (u : K) = ι (G1 + G2, Pi.single i 1, u) := by
    intro i u
    rw [hιR, ι_apply]
    simp [add_assoc]
  have hquery : ∀ (i : Fin r) (w : W), R i + (w : K) = ι (0, Pi.single i 1, w) := by
    intro i w
    rw [hιR, map_zero]
    simp
  have hdim : 2 * finrank F (V × (Fin r → F) × W) < finrank F K := by
    have : finrank F (V × (Fin r → F) × W) = 4 + (r + finrank F W) := by
      rw [Module.finrank_prod (M := V), Module.finrank_prod (M := Fin r → F), hV4,
        Module.finrank_fin_fun]
    omega
  refine ⟨ι (G1 + G2, 0, 0), Finset.univ.image (fun idx => (ι (ptN wb idx))⁻¹), ?_, ?_, ?_⟩
  · intro h0
    exact e_ne (congrArg Prod.fst (hι0 _ h0))
  · have hinj : Function.Injective (fun idx => (ι (ptN (r := r) wb idx))⁻¹) := fun a b h =>
      ptN_inj wb wb.injective (fun j => wb.ne_zero j) (hι (inv_injective h))
    rw [Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  intro J hJ Z
  have hZdef : Z = Finset.univ.image (fun idx => (ι (ptN wb idx))⁻¹) ∪
      (Finset.univ.biUnion (fun i : Fin r =>
        (J i).image (fun u : W => (ι (G1 + G2, 0, 0) + R i + (u : K))⁻¹))) := rfl
  clear_value Z
  have hZmem : ∀ z, z ∈ Z ↔ ∃ n : V × (Fin r → F) × W,
      ((∃ idx, n = ptN wb idx) ∨ ∃ i, ∃ u ∈ J i, n = (G1 + G2, Pi.single i 1, u)) ∧
        z = (ι n)⁻¹ := by
    intro z
    rw [hZdef]
    constructor
    · intro hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp h
        exact ⟨_, Or.inl ⟨idx, rfl⟩, rfl⟩
      · obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp h
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        exact ⟨(G1 + G2, Pi.single i 1, u), Or.inr ⟨i, u, hu, rfl⟩, by rw [hshift]⟩
    · rintro ⟨n, (⟨idx, rfl⟩ | ⟨i, u, hu, rfl⟩), rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨u, hu, by rw [hshift]⟩⟩)
  have hfst : ∀ n : V × (Fin r → F) × W,
      ((∃ idx, n = ptN wb idx) ∨ ∃ i, ∃ u ∈ J i, n = (G1 + G2, Pi.single i 1, u)) →
        n.1 ≠ 0 := by
    rintro n (⟨idx, rfl⟩ | ⟨i, u, hu, rfl⟩)
    · exact ptN_fst wb idx
    · exact e_ne
  have hιne : ∀ n : V × (Fin r → F) × W, n.1 ≠ 0 → ι n ≠ 0 :=
    fun n hn h => hn (by rw [hι0 n h]; rfl)
  have hZ0 : (0 : K) ∉ Z := by
    intro h
    obtain ⟨n, hn, h0⟩ := (hZmem 0).mp h
    exact hιne n (hfst n hn) (inv_eq_zero.mp h0.symm)
  have hq0 : ∀ (i : Fin r) (w : W), (R i + (w : K))⁻¹ ∉ Z := by
    intro i w h
    obtain ⟨n, hn, h0⟩ := (hZmem _).mp h
    have h1 := inv_injective h0
    rw [hquery] at h1
    have h2 := hι h1
    exact hfst n hn (by rw [← h2])
  refine ⟨hZ0, ?_, hq0, ?_⟩
  · have hdisj : Disjoint (Finset.univ.image (fun idx => (ι (ptN wb idx))⁻¹))
        (Finset.univ.biUnion (fun i : Fin r =>
          (J i).image (fun u : W => (ι (G1 + G2, 0, 0) + R i + (u : K))⁻¹))) := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i, -, h⟩ := Finset.mem_biUnion.mp hz'
      obtain ⟨u, hu, hEq⟩ := Finset.mem_image.mp h
      rw [hshift] at hEq
      have h2 := hι (inv_injective hEq)
      have h3 := ptN_shape wb idx _ i u h2.symm
      exact hJ i (h3 ▸ hu)
    have hpair : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
        (fun i : Fin r => (J i).image (fun u : W => (ι (G1 + G2, 0, 0) + R i + (u : K))⁻¹)) := by
      intro i _ i' _ hne
      show Disjoint ((J i).image _) ((J i').image _)
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨u', hu', hEq⟩ := Finset.mem_image.mp hz'
      rw [hshift, hshift] at hEq
      have h2 := hι (inv_injective hEq)
      exact hne (single_inj (congrArg (fun n => n.2.1) h2)).symm
    rw [hZdef, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_image_of_injective _
      (fun u u' h => Subtype.ext (add_left_cancel (inv_injective h)))
  intro Srv hS
  have hfwd : ∀ (ρf : (Fin r → F) →ₗ[F] F) (lam : W →ₗ[F] F),
      (∀ i, ρf (Pi.single i 1) = 1 → ∀ u ∈ J i, lam u = 0) →
      ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
        (∀ n : V × (Fin r → F) × W,
          ((∃ idx, n = ptN wb idx) ∨ ∃ i, ∃ u ∈ J i, n = (G1 + G2, Pi.single i 1, u)) →
          q (f (0,0) (ι n * u (0,0)), f (0,1) (ι n * u (0,1)), f (0,0) (ι n * u (0,1)),
            f (0,1) (ι n * u (0,0))) = 0) ∧
        (∀ (i : Fin r) (w : W), ρf (Pi.single i 1) = 1 → lam w = 1 →
          q (f (0,0) (ι (0, Pi.single i 1, w) * u (0,0)),
            f (0,1) (ι (0, Pi.single i 1, w) * u (0,1)),
            f (0,0) (ι (0, Pi.single i 1, w) * u (0,1)),
            f (0,1) (ι (0, Pi.single i 1, w) * u (0,0))) = 0) := by
    intro ρf lam hρ
    let Ψ : V × (Fin r → F) × W →ₗ[F] V := LinearMap.id.coprod
      (((LinearMap.toSpanSingleton F V GA) ∘ₗ ρf).coprod ((LinearMap.toSpanSingleton F V GB) ∘ₗ lam))
    have hΨ : ∀ x c w, Ψ (x, c, w) = x + (ρf c • GA + lam w • GB) := by
      intro x c w
      simp [Ψ, LinearMap.coprod_apply]
    obtain ⟨t, f0, f1, hreal⟩ := realize ι hι hdim Ψ
    refine ⟨fun p => if p.2 = 0 then 1 else t, fun p => if p.2 = 0 then f0 else f1, ?_, ?_⟩
    · intro n hn
      show q (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = 0
      rw [hreal n]
      rcases hn with ⟨idx, rfl⟩ | ⟨i, u, hu, rfl⟩
      · rcases idx with (m | ⟨m, i⟩ | ⟨m, j⟩)
        · show q (Ψ (z10 m, 0, 0)) = 0
          rw [hΨ, map_zero, map_zero]; exact fz1 m
        · show q (Ψ (pa m, Pi.single i 1, 0)) = 0
          rw [hΨ, map_zero]; exact fz2 m _
        · show q (Ψ (pb m, 0, wb j)) = 0
          rw [hΨ, map_zero]; exact fz3 m _
      · rw [hΨ]; exact fz4 _ _ (fun h => hρ i h u hu)
    · intro i w h1 h2
      show q (f0 (ι (0, Pi.single i 1, w) * 1), f1 (ι (0, Pi.single i 1, w) * t),
        f0 (ι (0, Pi.single i 1, w) * t), f1 (ι (0, Pi.single i 1, w) * 1)) = 0
      rw [hreal, hΨ, h1, h2]; exact fz5
  have hsrvZ : ∀ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)),
      (∀ n : V × (Fin r → F) × W,
          ((∃ idx, n = ptN wb idx) ∨ ∃ i, ∃ u ∈ J i, n = (G1 + G2, Pi.single i 1, u)) →
          q (f (0,0) (ι n * u (0,0)), f (0,1) (ι n * u (0,1)), f (0,0) (ι n * u (0,1)),
            f (0,1) (ι n * u (0,0))) = 0) →
      ∀ z ∈ Z, ∃ U : Finset (Fin 1), U.Nonempty ∧
        minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0 := by
    intro u f h z hz
    obtain ⟨n, hn, rfl⟩ := (hZmem z).mp hz
    refine (crit _).mpr ?_
    have := h n hn
    simpa only [inv_inv] using this
  refine ⟨?_, ?_⟩
  · obtain ⟨u, f, h1, -⟩ := hfwd 0 0 (fun _ _ _ _ => rfl)
    exact (hS Z hZ0).mpr ⟨u, f, hsrvZ u f h1⟩
  · intro i w
    have hRw : R i + (w : K) ≠ 0 := by
      rw [hquery]
      intro h
      exact single_ne i (congrArg (fun n => n.2.1) (hι0 _ h))
    have hins0 : (0 : K) ∉ insert ((R i + (w : K))⁻¹) Z := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hRw (inv_eq_zero.mp h.symm)
      · exact hZ0 h
    rw [hS _ hins0]
    constructor
    · rintro ⟨u, f, hcr⟩
      let φ : K →ₗ[F] V := ((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,0))).prod
        (((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
          (((f (0,0)) ∘ₗ LinearMap.mulRight F (u (0,1))).prod
            ((f (0,1)) ∘ₗ LinearMap.mulRight F (u (0,0)))))
      have hφ : ∀ x, φ x = (f (0,0) (x * u (0,0)), f (0,1) (x * u (0,1)),
          f (0,0) (x * u (0,1)), f (0,1) (x * u (0,0))) := fun x => rfl
      have hall : ∀ z ∈ insert ((R i + (w : K))⁻¹) Z, q (φ z⁻¹) = 0 := by
        intro z hz
        have hz2 := (crit (fun i j => f i (z⁻¹ * u j))).mp (hcr z hz)
        rw [hφ]
        exact hz2
      refine conv wb (φ ∘ₗ ι) ?_ i (↑(J i)) ?_ w ?_
      · intro idx
        have := hall _ (Finset.mem_insert_of_mem
          ((hZmem _).mpr ⟨_, Or.inl ⟨idx, rfl⟩, rfl⟩))
        rwa [inv_inv] at this
      · intro u' hu'
        have := hall _ (Finset.mem_insert_of_mem
          ((hZmem _).mpr ⟨_, Or.inr ⟨i, u', Finset.mem_coe.mp hu', rfl⟩, rfl⟩))
        rwa [inv_inv] at this
      · have := hall _ (Finset.mem_insert_self _ _)
        rwa [inv_inv, hquery] at this
    · intro hw
      obtain ⟨lam, hlw, hle⟩ := Submodule.exists_le_ker_of_notMem hw
      have hlw1 : lam w = 1 := (zmod2_cases (lam w)).resolve_left hlw
      obtain ⟨u, f, h1, h2⟩ := hfwd (LinearMap.proj i) lam (by
        intro i' hi' u' hu'
        have hii : i' = i := by
          by_contra hne
          simp [Pi.single_apply, Ne.symm hne] at hi'
        subst hii
        exact hle (Submodule.subset_span (Finset.mem_coe.mpr hu')))
      refine ⟨u, f, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hz
      · refine (crit _).mpr ?_
        have := h2 i w (by simp) hlw1
        rw [← hquery] at this
        simpa only [inv_inv] using this
      · exact hsrvZ u f h1 z hz

end PEqualNP.Outside.L_meta_59377

theorem PEqualNP.Outside.L_meta_59377 : (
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
  k % 2 = 1 → ∀ (r : ℕ) (W : Submodule F K) (R : Fin r → K),
    let d := Module.finrank F W
    2*(4+r+d) ≤ k →
    (∀ c : Fin r → F, (∑ i, c i • R i) ∈ W → c = 0) →
    ∃ (e : K) (P : Finset K), e ≠ 0 ∧ P.card = 10+6*(r+d) ∧
      ∀ J : Fin r → Finset W, (∀ i, (0 : W) ∉ J i) →
        let Z := P ∪ (Finset.univ.biUnion (fun i : Fin r =>
          (J i).image (fun u : W => (e + R i + (u : K))⁻¹)))
        (0 : K) ∉ Z ∧ Z.card = P.card + ∑ i, (J i).card ∧
          (∀ (i : Fin r) (w : W), (R i + (w : K))⁻¹ ∉ Z) ∧
          ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
            serves basis bit Z ∧ ∀ (i : Fin r) (w : W),
              (serves basis bit (insert ((R i + (w : K))⁻¹) Z) ↔
                w ∉ Submodule.span F (↑(J i) : Set W))
) := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd r W R d hk hR
  obtain ⟨e, P, he, hP, h⟩ := PEqualNP.Outside.L_meta_59377.core odd r W R hk hR
  refine ⟨e, P, he, hP, fun J hJ => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h J hJ
  refine ⟨h1, h2, h3, fun basis bit hbit => ?_⟩
  exact h4 (serves basis bit)
    (fun Y hY => PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Y hY)
