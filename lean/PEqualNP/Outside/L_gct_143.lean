import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_143_aux

open Finset Module

def Bf {q : ℕ} (y : Fin q → ℂ) : LinearMap.BilinForm ℂ (Fin 2 × Fin q → ℂ) :=
  LinearMap.mk₂ ℂ (fun w w' => ∑ j, y j * (w (0, j) * w' (1, j) + w' (0, j) * w (1, j)))
    (by intros; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)

theorem Bf_apply {q : ℕ} (y : Fin q → ℂ) (w w' : Fin 2 × Fin q → ℂ) :
    Bf y w w' = ∑ j, y j * (w (0, j) * w' (1, j) + w' (0, j) * w (1, j)) := rfl

theorem Bf_comm {q : ℕ} (y : Fin q → ℂ) (w w' : Fin 2 × Fin q → ℂ) :
    Bf y w w' = Bf y w' w := by
  rw [Bf_apply, Bf_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

def resS {q : ℕ} (S : Finset (Fin q)) : (Fin 2 × Fin q → ℂ) →ₗ[ℂ] (Fin 2 × S → ℂ) :=
  LinearMap.funLeft ℂ ℂ (fun p : Fin 2 × S => (p.1, p.2.1))

theorem mem_ker_resS {q : ℕ} (S : Finset (Fin q)) (w : Fin 2 × Fin q → ℂ) :
    w ∈ LinearMap.ker (resS S) ↔ ∀ i j, j ∈ S → w (i, j) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i j hj
    have := congrFun h (i, ⟨j, hj⟩)
    simpa [resS, LinearMap.funLeft_apply] using this
  · intro h
    funext p
    simp [resS, LinearMap.funLeft_apply, h p.1 p.2.1 p.2.2]

theorem iso_step {q : ℕ} (R : Submodule ℂ (Fin 2 × Fin q → ℂ)) (y : Fin q → ℂ)
    (S : Finset (Fin q)) (hS : ∀ j, j ∈ S ↔ y j ≠ 0) (hsum : ∑ j, y j ≠ 0)
    (h1 : ∀ w ∈ R, ∑ j, y j * (w (0, j) + w (1, j)) = 0)
    (h2 : ∀ w ∈ R, ∑ j, y j * (w (0, j) * w (1, j)) = 0) :
    2 * finrank ℂ R + 1 ≤ 2 * S.card + 2 * finrank ℂ ↥(R ⊓ LinearMap.ker (resS S)) := by
  set B := Bf y with hB
  set v : Fin 2 × Fin q → ℂ := fun _ => 1 with hv
  set E := LinearMap.ker (resS S) with hE
  have hBv : ∀ w ∈ R, B w v = 0 := by
    intro w hw
    rw [hB, Bf_apply, ← h1 w hw]
    exact Finset.sum_congr rfl fun _ _ => by simp only [hv]; ring
  have hvv : B v v = 2 * ∑ j, y j := by
    rw [hB, Bf_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [hv]; ring
  have hRR : ∀ w ∈ R, ∀ w' ∈ R, B w w' = 0 := by
    intro w hw w' hw'
    have e := h2 (w + w') (R.add_mem hw hw')
    have e1 := h2 w hw
    have e2 := h2 w' hw'
    rw [hB, Bf_apply]
    have : ∑ j, y j * (w (0, j) * w' (1, j) + w' (0, j) * w (1, j)) =
        (∑ j, y j * ((w + w') (0, j) * (w + w') (1, j))) - (∑ j, y j * (w (0, j) * w (1, j)))
          - ∑ j, y j * (w' (0, j) * w' (1, j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
    rw [this, e, e1, e2]; ring
  set W := R ⊔ Submodule.span ℂ {v} with hW
  have key := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) W
  have hdimV : finrank ℂ (Fin 2 × Fin q → ℂ) = 2 * q := by simp

  have hrn := LinearMap.finrank_range_add_finrank_ker (resS S)
  have hrange : finrank ℂ (LinearMap.range (resS S)) ≤ 2 * S.card := by
    have := Submodule.finrank_le (LinearMap.range (resS S))
    simpa using this

  have hRo : R ≤ B.orthogonal W := by
    intro r hr
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n hn
    obtain ⟨r', hr', z, hz, rfl⟩ := Submodule.mem_sup.mp hn
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, hRR r' hr' r hr, Bf_comm, hBv r hr]
    simp
  have hEo : E ≤ B.orthogonal W := by
    intro e he
    rw [hE, mem_ker_resS] at he
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro n _
    rw [hB, Bf_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S
    · rw [he 0 j hj, he 1 j hj]; ring
    · rw [(not_congr (hS j)).mp hj |> not_not.mp]; ring
  have hsup : finrank ℂ ↥(R ⊔ E) ≤ finrank ℂ ↥(B.orthogonal W) :=
    Submodule.finrank_mono (sup_le hRo hEo)
  have hsi := Submodule.finrank_sup_add_finrank_inf_eq R E

  have hker : W ⊓ LinearMap.ker B ≤ R ⊓ E := by
    intro u hu
    obtain ⟨huW, huk⟩ := Submodule.mem_inf.mp hu
    rw [LinearMap.mem_ker] at huk
    obtain ⟨r, hr, z, hz, rfl⟩ := Submodule.mem_sup.mp huW
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have h0 : B (r + c • v) v = 0 := by rw [huk]; rfl
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hBv r hr, hvv] at h0
    have hc : c = 0 := by
      have : c * (2 * ∑ j, y j) = 0 := by simpa using h0
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hsum
    subst hc
    rw [zero_smul, add_zero] at huk ⊢
    refine Submodule.mem_inf.mpr ⟨hr, ?_⟩
    rw [hE, mem_ker_resS]
    intro i j hj
    have hyj : y j ≠ 0 := (hS j).mp hj
    have t0 := congrArg (fun f => f (fun p : Fin 2 × Fin q => if p = (1 - i, j) then (1 : ℂ) else 0)) huk
    simp only [LinearMap.zero_apply, hB, Bf_apply] at t0
    fin_cases i
    · simp [Prod.ext_iff] at t0
      simpa [hyj] using t0
    · simp [Prod.ext_iff] at t0
      simpa [hyj] using t0
  have hker' := Submodule.finrank_mono hker

  have hvne : v ≠ 0 := by
    intro h0
    have : B v v = 0 := by rw [h0]; simp
    rw [hvv] at this
    exact hsum ((mul_eq_zero.mp this).resolve_left two_ne_zero)
  have hspan : finrank ℂ ↥(Submodule.span ℂ {v}) = 1 := finrank_span_singleton hvne
  have hinf : R ⊓ Submodule.span ℂ {v} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨hzR, hzs⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzs
    have h0 := hBv _ hzR
    rw [map_smul, LinearMap.smul_apply, hvv, smul_eq_mul] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · simp [h]
    · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hsum
  have hWd := Submodule.finrank_sup_add_finrank_inf_eq R (Submodule.span ℂ {v})
  rw [hinf, finrank_bot, hspan] at hWd
  rw [hdimV] at key
  have hEd : finrank ℂ ↥E = finrank ℂ ↥(LinearMap.ker (resS S)) := rfl
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hrn
  rw [← hW] at hWd
  omega

noncomputable def supp {q : ℕ} (z : Fin q → ℂ) : Finset (Fin q) := Finset.univ.filter (fun j => z j ≠ 0)

theorem circuit {q : ℕ} (Z : Submodule ℂ (Fin q → ℂ)) (h : ∃ z ∈ Z, ∑ j, z j ≠ 0) :
    ∃ y ∈ Z, ∑ j, y j ≠ 0 ∧ ∀ x ∈ Z, (∀ j, y j = 0 → x j = 0) → ∃ c : ℂ, x = c • y := by
  classical
  have hex : ∃ n, ∃ z ∈ Z, ∑ j, z j ≠ 0 ∧ (supp z).card = n := by
    obtain ⟨z, hz, hs⟩ := h
    exact ⟨_, z, hz, hs, rfl⟩
  obtain ⟨y, hy, hys, hyc⟩ := Nat.find_spec hex
  refine ⟨y, hy, hys, ?_⟩

  have small : ∀ z ∈ Z, ∑ j, z j ≠ 0 → (∀ j, y j = 0 → z j = 0) → ∀ k, y k ≠ 0 → z k = 0 →
      False := by
    intro z hz hzs hsub k hk hzk
    have hlt : (supp z).card < (supp y).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨k, by simp [supp, hk], by simp [supp, hzk]⟩
      · intro j hj
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact fun h0 => hj (hsub j h0)
    have := Nat.find_min' hex ⟨z, hz, hzs, rfl⟩
    omega
  intro x hx hsub
  obtain ⟨j0, hj0⟩ : ∃ j0, y j0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hys (by simp [hc])
  set x' := x - (x j0 / y j0) • y with hx'
  have hx'Z : x' ∈ Z := Z.sub_mem hx (Z.smul_mem _ hy)
  have hx'sub : ∀ j, y j = 0 → x' j = 0 := by
    intro j hj; simp [hx', hj, hsub j hj]
  have hx'0 : x' j0 = 0 := by
    simp [hx']; field_simp; ring
  have hx'z : x' = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, x' k ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hyk : y k ≠ 0 := fun h0 => hk (hx'sub k h0)
    by_cases hs : ∑ j, x' j = 0
    · set y'' := y - (y k / x' k) • x' with hy''
      have hZ : y'' ∈ Z := Z.sub_mem hy (Z.smul_mem _ hx'Z)
      have hs'' : ∑ j, y'' j ≠ 0 := by
        simp only [hy'', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hs, mul_zero, sub_zero]
        exact hys
      refine small y'' hZ hs'' ?_ k hyk ?_
      · intro j hj; simp [hy'', hj, hx'sub j hj]
      · simp [hy'']; field_simp; ring
    · exact small x' hx'Z hs hx'sub j0 hj0 hx'0
  exact ⟨x j0 / y j0, sub_eq_zero.mp (hx' ▸ hx'z)⟩

def cut {q : ℕ} (S : Finset (Fin q)) : (Fin q → ℂ) →ₗ[ℂ] (Fin q → ℂ) where
  toFun x j := if j ∈ S then 0 else x j
  map_add' x x' := by funext j; by_cases hj : j ∈ S <;> simp [hj]
  map_smul' c x := by funext j; by_cases hj : j ∈ S <;> simp [hj]

theorem cut_apply {q : ℕ} (S : Finset (Fin q)) (x : Fin q → ℂ) (j : Fin q) :
    cut S x j = if j ∈ S then 0 else x j := rfl

theorem empty_case {q : ℕ} (R : Submodule ℂ (Fin 2 × Fin q → ℂ)) (Z : Submodule ℂ (Fin q → ℂ))
    (hR : ∀ w ∈ R, ∀ i j, j ∉ (∅ : Finset (Fin q)) → w (i, j) = 0)
    (hZ : ∀ x ∈ Z, ∀ j, j ∉ (∅ : Finset (Fin q)) → x j = 0) :
    finrank ℂ R + finrank ℂ Z ≤ (∅ : Finset (Fin q)).card := by
  have hRb : R = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; funext p; exact hR w hw p.1 p.2 (by simp)
  have hZb : Z = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; funext j; exact hZ x hx j (by simp)
  rw [hRb, hZb]; simp

theorem claim (q : ℕ) : ∀ (n : ℕ) (N : Finset (Fin q)), N.card ≤ n →
    ∀ (R : Submodule ℂ (Fin 2 × Fin q → ℂ)) (Z : Submodule ℂ (Fin q → ℂ)),
    (∀ w ∈ R, ∀ i j, j ∉ N → w (i, j) = 0) → (∀ x ∈ Z, ∀ j, j ∉ N → x j = 0) →
    (fun j => if j ∈ N then (1 : ℂ) else 0) ∈ Z →
    (∀ x ∈ Z, ∀ w ∈ R, ∑ j, x j * (w (0, j) + w (1, j)) = 0 ∧
      ∑ j, x j * (w (0, j) * w (1, j)) = 0) →
    finrank ℂ R + finrank ℂ Z ≤ N.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro N hN R Z hR hZ _ _
    have hN0 : N = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hN)
    subst hN0
    exact empty_case R Z hR hZ
  | succ n ih =>
    intro N hN R Z hR hZ h1 hc
    rcases N.eq_empty_or_nonempty with hN0 | hN0
    · subst hN0; exact empty_case R Z hR hZ
    have hNs : ∃ z ∈ Z, ∑ j, z j ≠ 0 := by
      refine ⟨_, h1, ?_⟩
      rw [Finset.sum_boole]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, ne_eq, Nat.cast_eq_zero,
        Finset.card_eq_zero]
      exact hN0.ne_empty
    obtain ⟨y, hyZ, hys, hyc⟩ := circuit Z hNs
    set S := supp y with hSdef
    have hS : ∀ j, j ∈ S ↔ y j ≠ 0 := by intro j; simp [hSdef, supp]
    have hSN : S ⊆ N := by
      intro j hj
      by_contra hjN
      exact (hS j).mp hj (hZ y hyZ j hjN)
    have hSne : S.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      apply hys
      refine Finset.sum_eq_zero fun j _ => ?_
      by_contra hj
      have := (hS j).mpr hj
      rw [hne] at this
      simp at this
    have hiso := iso_step R y S hS hys (fun w hw => (hc y hyZ w hw).1)
      (fun w hw => (hc y hyZ w hw).2)
    set E := LinearMap.ker (resS S) with hE
    have hcard := Finset.card_sdiff_add_card_eq_card hSN
    have hScard := hSne.card_pos
    have hIH := ih (N \ S) (by omega) (R ⊓ E) (Z.map (cut S))
      (by
        intro w hw i j hj
        obtain ⟨hwR, hwE⟩ := Submodule.mem_inf.mp hw
        by_cases hjN : j ∈ N
        · have hjS : j ∈ S := by
            by_contra hjS; exact hj (Finset.mem_sdiff.mpr ⟨hjN, hjS⟩)
          exact (mem_ker_resS S w).mp hwE i j hjS
        · exact hR w hwR i j hjN)
      (by
        intro x' hx' j hj
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
        rw [cut_apply]
        by_cases hjS : j ∈ S
        · simp [hjS]
        · have hjN : j ∉ N := fun hjN => hj (Finset.mem_sdiff.mpr ⟨hjN, hjS⟩)
          simp [hjS, hZ x hx j hjN])
      (by
        refine Submodule.mem_map.mpr ⟨_, h1, ?_⟩
        funext j
        rw [cut_apply]
        by_cases hjS : j ∈ S <;> by_cases hjN : j ∈ N <;> simp [hjS, hjN])
      (by
        intro x' hx' w hw
        obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hx'
        obtain ⟨hwR, hwE⟩ := Submodule.mem_inf.mp hw
        have hwS := (mem_ker_resS S w).mp hwE
        obtain ⟨c1, c2⟩ := hc x hx w hwR
        constructor
        · rw [← c1]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cut_apply]
          by_cases hjS : j ∈ S
          · simp [hjS, hwS 0 j hjS, hwS 1 j hjS]
          · simp [hjS]
        · rw [← c2]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [cut_apply]
          by_cases hjS : j ∈ S
          · simp [hjS, hwS 0 j hjS, hwS 1 j hjS]
          · simp [hjS])

    have hrnZ := LinearMap.finrank_range_add_finrank_ker ((cut S).domRestrict Z)
    rw [LinearMap.range_domRestrict] at hrnZ
    have hK : finrank ℂ (LinearMap.ker ((cut S).domRestrict Z)) ≤ 1 := by
      set K := LinearMap.ker ((cut S).domRestrict Z)
      have e := (Submodule.equivMapOfInjective Z.subtype Z.injective_subtype K).finrank_eq
      rw [e]
      have hle : K.map Z.subtype ≤ Submodule.span ℂ {y} := by
        intro z hz
        obtain ⟨⟨z, hzZ⟩, hk, rfl⟩ := Submodule.mem_map.mp hz
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hk
        have hz0 : ∀ j, y j = 0 → z j = 0 := by
          intro j hj
          have hjS : j ∉ S := fun h => (hS j).mp h hj
          have := congrFun hk j
          rw [cut_apply] at this
          simpa [hjS] using this
        obtain ⟨c, hc'⟩ := hyc z hzZ hz0
        exact Submodule.mem_span_singleton.mpr ⟨c, hc'.symm⟩
      exact (Submodule.finrank_mono hle).trans
        ((finrank_span_le_card ({y} : Set (Fin q → ℂ))).trans (by simp))
    omega

theorem offdiag {q : ℕ} (f g : Fin q → ℂ) :
    (∑ j, ∑ l, if j = l then 0 else f j * g l) = (∑ j, f j) * (∑ j, g j) - ∑ j, f j * g j := by
  rw [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ l, (if j = l then 0 else f j * g l) = f j * g l - if j = l then f j * g l else 0 := by
    intro l; split_ifs <;> simp
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem cubic {q : ℕ} (a b x : Fin q → ℂ) (ha : ∑ j, a j = 0) (hb : ∑ j, b j = 0)
    (hx : ∑ j, x j = 0) :
    (∑ j, ∑ l, ∑ m, if j = l ∨ j = m ∨ l = m then 0 else a j * b l * x m)
      = 2 * ∑ j, a j * b j * x j := by
  have split : ∀ j l m, (if j = l ∨ j = m ∨ l = m then 0 else a j * b l * x m)
      = a j * b l * x m - (if j = l then a j * b l * x m else 0)
        - (if j = m then a j * b l * x m else 0) - (if l = m then a j * b l * x m else 0)
        + 2 * (if j = l ∧ l = m then a j * b l * x m else 0) := by
    intro j l m
    by_cases h1 : j = l <;> by_cases h2 : j = m <;> by_cases h3 : l = m <;> simp_all <;> ring
  simp only [split, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have u1 : (∑ j, ∑ l, ∑ m, a j * b l * x m) = 0 := by
    simp [← Finset.mul_sum, ← Finset.sum_mul, ha]
  have u2 : (∑ j, ∑ l, ∑ m, if j = l then a j * b l * x m else 0) = 0 := by
    simp [Finset.sum_ite_irrel, ← Finset.mul_sum, hx]
  have u3 : (∑ j, ∑ l, ∑ m, if j = m then a j * b l * x m else 0) = 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [← Finset.mul_sum, ← Finset.sum_mul, hb, mul_comm, mul_left_comm]
  have u4 : (∑ j, ∑ l, ∑ m, if l = m then a j * b l * x m else 0) = 0 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [← Finset.mul_sum, ← Finset.sum_mul, ha, mul_assoc]
  have u5 : (∑ j, ∑ l, ∑ m, 2 * if j = l ∧ l = m then a j * b l * x m else 0)
      = 2 * ∑ j, a j * b j * x j := by
    simp only [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ite_and, Finset.sum_ite_eq]
  rw [u1, u2, u3, u4, u5]; ring

def row0 (q : ℕ) : (Fin 2 × Fin q → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ j, t (0, j)
  map_add' s t := by simp [Finset.sum_add_distrib]
  map_smul' c t := by simp [Finset.mul_sum]

end PEqualNP.Outside.L_gct_143_aux

open PEqualNP.Outside.L_gct_143_aux in
theorem PEqualNP.Outside.L_gct_143 : (∀ (q : ℕ) (L : Submodule ℂ (Fin 2 × Fin q → ℂ)) (X : Submodule ℂ (Fin q → ℂ)) (Y : Submodule ℂ (Fin 2 → ℂ)), 1 ≤ q → (∀ t ∈ L, (∑ j, (t (0, j) + t (1, j))) = 0 ∧ (∑ j, ∑ l, if j = l then 0 else t (0, j) * t (1, l)) = 0) → (∀ t ∈ L, ∀ x ∈ X, (∑ j, (t (0, j) + t (1, j) + x j)) = 0 ∧ (∑ j, ∑ l, if j = l then 0 else t (0, j) * t (1, l) + t (0, j) * x l + t (1, j) * x l) = 0 ∧ (∑ j, ∑ l, ∑ m, if j = l ∨ j = m ∨ l = m then 0 else t (0, j) * t (1, l) * x m) = 0) → (∀ t ∈ L, ∀ y ∈ Y, (∑ j, (t (0, j) + t (1, j))) + y 0 + y 1 = 0 ∧ (∑ j, ∑ l, if j = l then 0 else t (0, j) * t (1, l)) + (∑ j, t (0, j)) * y 1 + y 0 * (∑ j, t (1, j)) = 0) → Module.finrank ℂ L + Module.finrank ℂ X + Module.finrank ℂ Y ≤ q) := by
  intro q L X Y hq hL hX hY
  have hL1 : ∀ t ∈ L, ∑ j, t (1, j) = - ∑ j, t (0, j) := by
    intro t ht
    have h := (hL t ht).1
    rw [Finset.sum_add_distrib] at h
    linear_combination h
  have hL2 : ∀ t ∈ L, (∑ j, t (0, j)) * (∑ j, t (1, j)) - ∑ j, t (0, j) * t (1, j) = 0 := by
    intro t ht
    rw [← offdiag]
    exact (hL t ht).2
  have hx0 : ∀ x ∈ X, ∑ j, x j = 0 := by
    intro x hx
    simpa using (hX 0 L.zero_mem x hx).1
  have hxab : ∀ t ∈ L, ∀ x ∈ X, ∑ j, x j * (t (0, j) + t (1, j)) = 0 := by
    intro t ht x hx
    have h := (hX t ht x hx).2.1
    have sp : ∀ j l, (if j = l then (0 : ℂ) else t (0, j) * t (1, l) + t (0, j) * x l
        + t (1, j) * x l) = (if j = l then 0 else t (0, j) * t (1, l))
        + (if j = l then 0 else t (0, j) * x l) + (if j = l then 0 else t (1, j) * x l) := by
      intro j l; split_ifs <;> simp
    simp only [sp, Finset.sum_add_distrib] at h
    rw [offdiag (fun j => t (0, j)) (fun l => t (1, l)), offdiag (fun j => t (0, j)) x,
      offdiag (fun j => t (1, j)) x] at h
    have e : ∑ j, x j * (t (0, j) + t (1, j)) = ∑ j, t (0, j) * x j + ∑ j, t (1, j) * x j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    linear_combination -h + hL2 t ht + ((∑ j, t (0, j)) + ∑ j, t (1, j)) * hx0 x hx
  set LA := L ⊓ LinearMap.ker (row0 q) with hLA
  have hLA0 : ∀ t ∈ LA, ∑ j, t (0, j) = 0 := fun t ht =>
    LinearMap.mem_ker.mp (Submodule.mem_inf.mp ht).2
  have hLAL : ∀ t ∈ LA, t ∈ L := fun t ht => (Submodule.mem_inf.mp ht).1
  have hLA1 : ∀ t ∈ LA, ∑ j, t (1, j) = 0 := by
    intro t ht; rw [hL1 t (hLAL t ht), hLA0 t ht, neg_zero]
  have hLA2 : ∀ t ∈ LA, ∑ j, t (0, j) * t (1, j) = 0 := by
    intro t ht
    have h := hL2 t (hLAL t ht)
    rw [hLA0 t ht, zero_mul, zero_sub, neg_eq_zero] at h
    exact h
  have hxabc : ∀ t ∈ LA, ∀ x ∈ X, ∑ j, x j * (t (0, j) * t (1, j)) = 0 := by
    intro t ht x hx
    have h := (hX t (hLAL t ht) x hx).2.2
    rw [cubic (fun j => t (0, j)) (fun l => t (1, l)) x (hLA0 t ht) (hLA1 t ht) (hx0 x hx)] at h
    have e : ∑ j, x j * (t (0, j) * t (1, j)) = ∑ j, t (0, j) * t (1, j) * x j :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    linear_combination h / 2

  set one : Fin q → ℂ := fun _ => 1 with hone
  have hone0 : one ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hq⟩
    simp [hone] at this
  have hXo : X ⊓ Submodule.span ℂ {one} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨hzX, hzs⟩ := Submodule.mem_inf.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzs
    have h := hx0 _ hzX
    simp only [Pi.smul_apply, smul_eq_mul, hone, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hc : c = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hqc
      · exact h'
    simp [hc]
  have hXd := Submodule.finrank_sup_add_finrank_inf_eq X (Submodule.span ℂ {one})
  rw [hXo, finrank_bot, finrank_span_singleton hone0] at hXd
  have hmain := claim q q Finset.univ (by simp) LA (X ⊔ Submodule.span ℂ {one})
    (by intro w _ i j hj; exact absurd (Finset.mem_univ j) hj)
    (by intro x _ j hj; exact absurd (Finset.mem_univ j) hj)
    (by
      have : (fun j => if j ∈ (Finset.univ : Finset (Fin q)) then (1 : ℂ) else 0) = one := by
        funext j; simp [hone]
      rw [this]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self one))
    (by
      intro x hx w hw
      obtain ⟨x0, hx0X, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      constructor
      · have e : ∑ j, (x0 + c • one) j * (w (0, j) + w (1, j)) =
            ∑ j, x0 j * (w (0, j) + w (1, j)) + c * (∑ j, w (0, j) + ∑ j, w (1, j)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by simp [hone]; ring
        rw [e, hxab w (hLAL w hw) x0 hx0X, hLA0 w hw, hLA1 w hw]; ring
      · have e : ∑ j, (x0 + c • one) j * (w (0, j) * w (1, j)) =
            ∑ j, x0 j * (w (0, j) * w (1, j)) + c * ∑ j, w (0, j) * w (1, j) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by simp [hone]; ring
        rw [e, hxabc w hw x0 hx0X, hLA2 w hw]; ring)
  simp only [Finset.card_univ, Fintype.card_fin] at hmain

  have hy0 : ∀ y ∈ Y, y 0 + y 1 = 0 := by
    intro y hy
    simpa using (hY 0 L.zero_mem y hy).1
  have hy1 : ∀ t ∈ L, ∀ y ∈ Y, (∑ j, t (0, j)) * (y 1 - y 0) = 0 := by
    intro t ht y hy
    have h := (hY t ht y hy).2
    rw [offdiag (fun j => t (0, j)) (fun l => t (1, l))] at h
    linear_combination h - hL2 t ht - y 0 * hL1 t ht
  have hU : Module.finrank ℂ L ≤ Module.finrank ℂ LA + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq L (LinearMap.ker (row0 q))
    have h2 := LinearMap.finrank_range_add_finrank_ker (row0 q)
    have h3 : Module.finrank ℂ (LinearMap.range (row0 q)) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range (row0 q))
      simpa using this
    have h4 := Submodule.finrank_le (L ⊔ LinearMap.ker (row0 q))
    rw [← hLA] at h1
    omega
  by_cases hcase : ∃ t ∈ L, row0 q t ≠ 0
  · obtain ⟨t0, ht0, hA0⟩ := hcase
    have hYb : Y = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      have h1 := hy1 t0 ht0 y hy
      have h0 := hy0 y hy
      have h2 : y 1 - y 0 = 0 := (mul_eq_zero.mp h1).resolve_left hA0
      have hy00 : y 0 = 0 := by linear_combination (h0 - h2) / 2
      have hy11 : y 1 = 0 := by linear_combination (h0 + h2) / 2
      funext i; fin_cases i
      · exact hy00
      · exact hy11
    rw [hYb, finrank_bot]
    omega
  · push Not at hcase
    have hLAeq : LA = L := inf_eq_left.mpr fun t ht => LinearMap.mem_ker.mpr (hcase t ht)
    have hYle : Y ≤ Submodule.span ℂ {(![1, -1] : Fin 2 → ℂ)} := by
      intro y hy
      rw [Submodule.mem_span_singleton]
      refine ⟨y 0, ?_⟩
      have h0 := hy0 y hy
      funext i; fin_cases i
      · simp
      · simp; linear_combination -h0
    have hY1 : Module.finrank ℂ Y ≤ 1 :=
      (Submodule.finrank_mono hYle).trans ((finrank_span_le_card _).trans (by simp))
    rw [hLAeq] at hmain
    omega
