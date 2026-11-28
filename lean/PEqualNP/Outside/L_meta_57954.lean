import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_29768

namespace PEqualNP.Outside.L_meta_57954

private def quad (a b c d : ZMod 2) : ZMod 2 := a + d + a * d + b * c

private def word (a b c d : ZMod 2) : Fin 5 → ZMod 2 :=
  ![c, b, b + c + d, a + b + c, a + b + c + d]

private def mat (x : Fin 5 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![x 2 + x 4, x 0 + x 2 + x 3 + x 4, x 1 + x 2 + x 3 + x 4, x 3 + x 4]

private theorem word_even : ∀ a b c d : ZMod 2, ∑ h, word a b c d h = 0 := by
  decide +kernel

private theorem word_dist : ∀ a b c d a' b' c' d' : ZMod 2,
    ((Finset.univ : Finset (Fin 5)).filter
      (fun h => word a b c d h ≠ word a' b' c' d' h)).card = 2 ↔
    quad (a + a') (b + b') (c + c') (d + d') = 1 := by
  decide +kernel

private theorem mat_dist : ∀ x y : Fin 5 → ZMod 2, ∑ h, x h = 0 → ∑ h, y h = 0 →
    ((Finset.univ : Finset (Fin 5)).filter (fun h => x h ≠ y h)).card = 2 →
    quad (mat x 0 + mat y 0) (mat x 1 + mat y 1) (mat x 2 + mat y 2) (mat x 3 + mat y 3) = 1 := by
  decide +kernel

private def sq (a b c d : ZMod 2) : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2) :=
  Matrix.of fun i j => if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d)

private theorem sq_sum : ∀ a b c d : ZMod 2,
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = (Finset.univ : Finset (Fin 1)))),
      Matrix.det (Matrix.submatrix (sq a b c d) (fun i : ↥J => i.val) (fun j : ↥J => j.val)))
      = quad a b c d := by
  decide +kernel

private theorem test_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    quad (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1)) = 1 := by
  have hH : H = sq (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1)) := by
    ext ⟨i, p⟩ ⟨j, q⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases p <;> fin_cases q <;> rfl
  have hs := sq_sum (H (0,0) (0,0)) (H (0,0) (0,1)) (H (0,1) (0,0)) (H (0,1) (0,1))
  rw [← hH] at hs
  have h01 : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide
  have hU : ∀ U : Finset (Fin 1), U.Nonempty → U = Finset.univ := by decide
  constructor
  · rintro ⟨U, hne, h⟩
    rw [hU U hne, hs] at h
    exact (h01 _).mp h
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    rw [hs]
    exact (h01 _).mpr h

private theorem add_self_K {K : Type} [Field K] [Algebra (ZMod 2) K] (a : K) : a + a = 0 := by
  rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 by decide, zero_smul]

private theorem theta {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k t : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (odd : k % 2 = 1) (ht : 2 * t ≤ k)
    (e : (Fin t → ZMod 2) →ₗ[ZMod 2] K) (he : Function.Injective e) :
    ∃ θ : K, ∀ x y : Fin t → ZMod 2, e x + θ * e y = 0 → x = 0 ∧ y = 0 := by
  classical
  have : Finite K := Module.finite_of_finite (ZMod 2)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      Module.finrank_eq_card_basis basis, Fintype.card_fin]
  let N : Finset (Fin t → ZMod 2) := Finset.univ.erase 0
  let B : Finset K := insert 0 ((N ×ˢ N).image fun p => e p.1 / e p.2)
  have hN : N.card = 2 ^ t - 1 := by
    simp [N, ZMod.card]
  have hB : B.card < Fintype.card K := by
    have h1 : B.card ≤ (2 ^ t - 1) * (2 ^ t - 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, hN]
    rw [hK]
    refine lt_of_le_of_lt h1 ?_
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp
      omega
    · have h2 : 2 ^ (2 * t) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) ht
      have h3 : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, pow_add]
      have h4 : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) h0
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ t = m + 2 := ⟨2 ^ t - 2, by omega⟩
      rw [h3, hm] at h2
      rw [hm, show m + 2 - 1 = m + 1 by omega]
      nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ : K, θ ∉ B := by
    by_contra h
    push Not at h
    have : B = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ] at hB
    exact lt_irrefl _ hB
  have hθ0 : θ ≠ 0 := fun h => hθ (h ▸ Finset.mem_insert_self _ _)
  refine ⟨θ, fun x y h => ?_⟩
  have hxy : e x = θ * e y := by
    calc e x = e x + (θ * e y + θ * e y) := by rw [add_self_K, add_zero]
      _ = (e x + θ * e y) + θ * e y := by rw [add_assoc]
      _ = θ * e y := by rw [h, zero_add]
  have hy : y = 0 := by
    by_contra hy
    have hey : e y ≠ 0 := fun h0 => hy (he (by rw [h0, map_zero]))
    have hx : x ≠ 0 := by
      intro hx
      rw [hx, map_zero] at hxy
      exact mul_ne_zero hθ0 hey hxy.symm
    apply hθ
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y), ?_, ?_⟩)
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩
    · rw [hxy, mul_div_cancel_right₀ _ hey]
  refine ⟨he ?_, hy⟩
  rw [hxy, hy, map_zero, mul_zero]

private theorem core {K : Type} [Field K] [Algebra (ZMod 2) K] [FiniteDimensional (ZMod 2) K]
    {k t : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K) (odd : k % 2 = 1) (ht : 2 * t ≤ k)
    (v : Fin t → K) (hv : LinearIndependent (ZMod 2) v)
    (label : Fin (t+1) → K) (h0 : label 0 = 0) (hs : ∀ i : Fin t, label i.succ = v i)
    (G : SimpleGraph (Fin (t+1))) :
    (∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ i j, G.Adj i j →
        quad (f (0,0) ((label i + label j) * u (0,0))) (f (0,0) ((label i + label j) * u (0,1)))
          (f (0,1) ((label i + label j) * u (0,0)))
          (f (0,1) ((label i + label j) * u (0,1))) = 1) ↔
    ∃ c : Fin (t+1) → Fin 5 → ZMod 2,
      (∀ i, ∑ h, c i h = 0) ∧ ∀ i j, G.Adj i j →
        ((Finset.univ : Finset (Fin 5)).filter (fun h => c i h ≠ c j h)).card = 2 := by
  constructor
  · rintro ⟨u, f, h⟩
    refine ⟨fun i => word (f (0,0) (label i * u (0,0))) (f (0,0) (label i * u (0,1)))
      (f (0,1) (label i * u (0,0))) (f (0,1) (label i * u (0,1))),
      fun i => word_even _ _ _ _, fun i j hij => ?_⟩
    rw [word_dist]
    simpa only [add_mul, map_add] using h i j hij
  · rintro ⟨c, heven, hdist⟩
    let e : (Fin t → ZMod 2) →ₗ[ZMod 2] K := Fintype.linearCombination (ZMod 2) v
    have he : Function.Injective e := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [Fintype.linearCombination_apply] at hx
      funext i
      exact Fintype.linearIndependent_iff.mp hv x hx i
    obtain ⟨θ, hθ⟩ := theta basis odd ht e he
    let T : ((Fin t → ZMod 2) × (Fin t → ZMod 2)) →ₗ[ZMod 2] K :=
      e.coprod ((LinearMap.mulLeft (ZMod 2) θ) ∘ₗ e)
    have hT : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := hθ x y (by simpa [T] using hxy)
      rw [hx, hy]
      rfl
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective T hT
    have hrT : ∀ p, r (T p) = p := fun p => LinearMap.congr_fun hr p
    let α : Fin 4 → ((Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun m =>
      Fintype.linearCombination (ZMod 2) (fun i : Fin t => mat (c i.succ) m + mat (c 0) m)
    let f0 : K →ₗ[ZMod 2] ZMod 2 := ((α 0).coprod (α 1)) ∘ₗ r
    let f1 : K →ₗ[ZMod 2] ZMod 2 := ((α 2).coprod (α 3)) ∘ₗ r
    have hr0 : ∀ x, r (e x) = (x, 0) := by
      intro x
      have : T (x, 0) = e x := by simp [T]
      rw [← this, hrT]
    have hr1 : ∀ x, r (e x * θ) = (0, x) := by
      intro x
      have : T (0, x) = e x * θ := by simp [T, mul_comm]
      rw [← this, hrT]
    have hlab : ∀ i : Fin (t+1), ∃ x : Fin t → ZMod 2, label i = e x ∧
        ∀ m, α m x = mat (c i) m + mat (c 0) m := by
      intro i
      refine Fin.cases ?_ ?_ i
      · refine ⟨0, by rw [h0, map_zero], fun m => ?_⟩
        have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
        rw [map_zero, h2]
      · intro j
        refine ⟨Pi.single j 1, ?_, fun m => ?_⟩
        · rw [hs]
          simp [e, Fintype.linearCombination_apply_single]
        · simp [α, Fintype.linearCombination_apply_single]
    refine ⟨fun p => if p.2 = 0 then 1 else θ, fun p => if p.2 = 0 then f0 else f1,
      fun i j hij => ?_⟩
    obtain ⟨x, hx, hαx⟩ := hlab i
    obtain ⟨y, hy, hαy⟩ := hlab j
    have hsum : label i + label j = e (x + y) := by rw [map_add, hx, hy]
    have hα : ∀ m, α m (x + y) = mat (c i) m + mat (c j) m := by
      intro m
      have h2 : ∀ a b d : ZMod 2, (a + d) + (b + d) = a + b := by decide
      rw [map_add, hαx, hαy, h2]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [if_true, if_neg h10, mul_one, hsum, f0, f1, LinearMap.comp_apply, hr0, hr1,
      LinearMap.coprod_apply, map_zero, add_zero, zero_add, hα]
    exact mat_dist _ _ (heven i) (heven j) (hdist i j hij)

private theorem label_sum_ne {K : Type} [Field K] [Algebra (ZMod 2) K]
    {t : ℕ} (v : Fin t → K) (hv : LinearIndependent (ZMod 2) v)
    (label : Fin (t+1) → K) (h0 : label 0 = 0) (hs : ∀ i : Fin t, label i.succ = v i)
    (i j : Fin (t+1)) (hij : i ≠ j) : label i + label j ≠ 0 := by
  intro h
  have heq : label i = label j := by
    calc label i = label i + (label j + label j) := by rw [add_self_K, add_zero]
      _ = (label i + label j) + label j := by rw [add_assoc]
      _ = label j := by rw [h, zero_add]
  apply hij
  revert heq
  refine Fin.cases ?_ ?_ i
  · refine Fin.cases ?_ ?_ j
    · intro _
      rfl
    · intro b heq
      rw [h0, hs] at heq
      exact absurd heq.symm (hv.ne_zero b)
  · intro a
    refine Fin.cases ?_ ?_ j
    · intro heq
      rw [h0, hs] at heq
      exact absurd heq (hv.ne_zero a)
    · intro b heq
      rw [hs, hs] at heq
      rw [hv.injective heq]

end PEqualNP.Outside.L_meta_57954

theorem PEqualNP.Outside.L_meta_57954 : (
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
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  let serves := fun (s : ℕ) (Z : Finset K) =>
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)

  k % 2 = 1 → ∀ (t : ℕ) (v : Fin t → K), 2*t ≤ k → LinearIndependent F v →
    let label : Fin (t+1) → K := Fin.cases 0 v
    ∀ G : SimpleGraph (Fin (t+1)),
      (∃ Z : Finset K, serves 1 Z ∧ ∀ i j, G.Adj i j → (label i + label j)⁻¹ ∈ Z) ↔
      ∃ c : Fin (t+1) → Fin 5 → F,
        (∀ i, ∑ h, c i h = 0) ∧ ∀ i j, G.Adj i j →
          ((Finset.univ : Finset (Fin 5)).filter (fun h => c i h ≠ c j h)).card = 2
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual serves odd t v ht hv label G
  classical
  have h0 : label 0 = 0 := rfl
  have hs : ∀ i : Fin t, label i.succ = v i := fun i => rfl
  refine Iff.trans ?_ (PEqualNP.Outside.L_meta_57954.core basis odd ht v hv label h0 hs G)
  let Z0 : Finset K := ((Finset.univ : Finset (Fin (t+1) × Fin (t+1))).filter
    (fun p => G.Adj p.1 p.2)).image (fun p => (label p.1 + label p.2)⁻¹)
  have hZ0 : (0 : K) ∉ Z0 := by
    intro h
    obtain ⟨p, hp, h⟩ := Finset.mem_image.mp h
    exact PEqualNP.Outside.L_meta_57954.label_sum_ne v hv label h0 hs p.1 p.2
      (Finset.mem_filter.mp hp).2.ne (inv_eq_zero.mp h)
  have hmem : ∀ i j, G.Adj i j → (label i + label j)⁻¹ ∈ Z0 := fun i j hij =>
    Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
  have crit := PEqualNP.Outside.L_meta_29768 K k basis bit hbit odd 1 Z0 hZ0
  constructor
  · rintro ⟨Z, ⟨p, T, hfit, hZ⟩, hedge⟩
    have hserve : serves 1 Z0 := by
      refine ⟨p, T, hfit, fun z hz => hZ z ?_⟩
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      exact hedge _ _ (Finset.mem_filter.mp hq).2
    obtain ⟨u, f, hcrit⟩ := crit.mp hserve
    refine ⟨u, f, fun i j hij => ?_⟩
    have h := (PEqualNP.Outside.L_meta_57954.test_iff _).mp (hcrit _ (hmem i j hij))
    simpa only [Matrix.of_apply, inv_inv] using h
  · rintro ⟨u, f, h⟩
    refine ⟨Z0, crit.mpr ⟨u, f, fun z hz => ?_⟩, hmem⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    refine (PEqualNP.Outside.L_meta_57954.test_iff _).mpr ?_
    simpa only [Matrix.of_apply, inv_inv] using h _ _ (Finset.mem_filter.mp hq).2
