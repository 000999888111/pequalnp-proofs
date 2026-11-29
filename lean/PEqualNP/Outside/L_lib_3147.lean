import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3147

noncomputable def chi (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

lemma zcases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma chi_add (a b : ZMod 2) : chi (a + b) = chi a * chi b := by
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zcases a with rfl | rfl <;> rcases zcases b with rfl | rfl <;> simp [chi, h2]

lemma chi_sq (a : ZMod 2) : chi a * chi a = 1 := by
  unfold chi; split <;> norm_num

section abstract
variable {V W C : Type} [Fintype V] [Fintype W] [Fintype C] [DecidableEq C]
  (χ : V → W → ℝ) (cls : V → C) (m b : ℕ)

lemma lower (hsq : ∀ v w, χ v w * χ v w = 1)
    (hfib : ∀ c, (Finset.univ.filter (fun v => cls v = c)).card = m)
    (hV : Fintype.card V = Fintype.card C * m)
    (horth : ∀ v v', ∑ w, χ v w * χ v' w = if cls v = cls v' then (Fintype.card W : ℝ) else 0)
    (f : Fin b → V → ℝ) (k : Fin b → W → ℝ) :
    (Fintype.card W : ℝ) * m * ((Fintype.card C - b : ℕ) : ℝ)
      ≤ ∑ v, ∑ w, (χ v w - ∑ j, f j v * k j w)^2 := by
  by_cases hb : Fintype.card C ≤ b
  · rw [Nat.sub_eq_zero_of_le hb]
    simp only [Nat.cast_zero, mul_zero]
    positivity
  let fv : Fin b → EuclideanSpace ℝ V := fun j => WithLp.toLp 2 (f j)
  let E := Submodule.span ℝ (Set.range fv)
  let d := Module.finrank ℝ E
  have hd : d ≤ b := by
    have := finrank_range_le_card (R := ℝ) fv
    simpa [Set.finrank, d, E] using this
  let e := stdOrthonormalBasis ℝ E
  let ev : Fin d → V → ℝ := fun i v => ((e i : E) : EuclideanSpace ℝ V) v
  have hnorm : ∀ i, ∑ v, ev i v ^ 2 = 1 := by
    intro i
    have h1 : ‖((e i : E) : EuclideanSpace ℝ V)‖ = 1 := by
      exact e.orthonormal.1 i
    have h2 := EuclideanSpace.real_norm_sq_eq ((e i : E) : EuclideanSpace ℝ V)
    rw [h1] at h2
    simpa [ev] using h2.symm
  have horthe : ∀ i i', ∑ v, ev i v * ev i' v = if i = i' then 1 else 0 := by
    intro i i'
    have h1 := orthonormal_iff_ite.1 e.orthonormal i i'
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    simp [ev, mul_comm]
  have hmem : ∀ w, ∃ α : Fin d → ℝ, ∀ v, ∑ j, f j v * k j w = ∑ i, α i * ev i v := by
    intro w
    have hm : (∑ j, k j w • fv j) ∈ E :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    let x : E := ⟨_, hm⟩
    refine ⟨fun i => e.repr x i, fun v => ?_⟩
    have h1 := e.sum_repr x
    have h2 : ((∑ i, e.repr x i • e i : E) : EuclideanSpace ℝ V) v
        = (∑ j, k j w • fv j : EuclideanSpace ℝ V) v := by rw [h1]
    rw [Submodule.coe_sum] at h2
    simp only [Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at h2
    change ∑ i, e.repr x i * ev i v = ∑ j, k j w * f j v at h2
    simp only [ev]
    rw [h2]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hcol : ∀ w, (∑ v, χ v w ^ 2) - ∑ i, (∑ v, ev i v * χ v w)^2
      ≤ ∑ v, (χ v w - ∑ j, f j v * k j w)^2 := by
    intro w
    obtain ⟨α, hα⟩ := hmem w
    simp only [hα]
    set β : Fin d → ℝ := fun i => ∑ v, ev i v * χ v w with hβ
    have h1 : ∑ v, χ v w * (∑ i, α i * ev i v) = ∑ i, α i * β i := by
      simp only [hβ, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => by ring))
    have h2 : ∑ v, (∑ i, α i * ev i v)^2 = ∑ i, α i ^ 2 := by
      have : ∀ v, (∑ i, α i * ev i v)^2 = ∑ i, ∑ i', α i * α i' * (ev i v * ev i' v) := by
        intro v
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => by ring))
      simp only [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, horthe]
      simp [sq]
    have h3 : ∑ v, (χ v w - ∑ i, α i * ev i v)^2
        = (∑ v, χ v w ^ 2) - 2 * (∑ i, α i * β i) + ∑ i, α i ^ 2 := by
      rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    have h4 : 0 ≤ ∑ i, (α i - β i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h5 : ∑ i, (α i - β i)^2 = ∑ i, α i ^ 2 - 2 * (∑ i, α i * β i) + ∑ i, β i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun v _ => by ring)
    show (∑ v, χ v w ^ 2) - ∑ i, β i ^ 2 ≤ _
    rw [h3]; linarith
  have hbessel : ∀ i, ∑ w, (∑ v, ev i v * χ v w)^2 ≤ (Fintype.card W : ℝ) * m := by
    intro i
    have h1 : ∑ w, (∑ v, ev i v * χ v w)^2
        = (Fintype.card W : ℝ) * ∑ c, (∑ v ∈ Finset.univ.filter (fun v => cls v = c), ev i v)^2 := by
      have a1 : ∑ w, (∑ v, ev i v * χ v w)^2
          = ∑ v, ∑ v', ev i v * ev i v' * ∑ w, χ v w * χ v' w := by
        have : ∀ w, (∑ v, ev i v * χ v w)^2
            = ∑ v, ∑ v', ev i v * ev i v' * (χ v w * χ v' w) := by
          intro w
          rw [sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
        simp only [this]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
      rw [a1]
      rw [← Finset.sum_fiberwise Finset.univ cls, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun v' _ => ?_)
      have hv' : cls v = c := (Finset.mem_filter.1 hv).2
      rw [horth, hv']
      by_cases h : cls v' = c
      · rw [if_pos h, if_pos h.symm]; ring
      · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ c, (∑ v ∈ Finset.univ.filter (fun v => cls v = c), ev i v)^2
        ≤ ∑ c, (m : ℝ) * ∑ v ∈ Finset.univ.filter (fun v => cls v = c), ev i v ^ 2 := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ.filter (fun v => cls v = c))
            (f := ev i)
          rwa [hfib] at this
      _ = (m : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise Finset.univ cls (fun v => ev i v ^ 2),
            hnorm, mul_one]
  have htot : ∑ w, ∑ v, χ v w ^ 2 = (Fintype.card W : ℝ) * (Fintype.card C * m) := by
    simp only [sq, hsq]
    simp [hV]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun w _ => hcol w)
  rw [Finset.sum_sub_distrib, htot, Finset.sum_comm (f := fun w i => (∑ v, ev i v * χ v w)^2)] at hsum
  have hB := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbessel i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hB
  rw [Finset.sum_comm (f := fun v w => (χ v w - ∑ j, f j v * k j w)^2)]
  refine le_trans ?_ hsum
  have hdb : (d : ℝ) ≤ b := by exact_mod_cast hd
  rw [Nat.cast_sub (by omega)]
  have h0 : (0:ℝ) ≤ (Fintype.card W : ℝ) * m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hdb h0]

lemma upper (hsq : ∀ v w, χ v w * χ v w = 1)
    (hfib : ∀ c, (Finset.univ.filter (fun v => cls v = c)).card = m)
    (hsurj : Function.Surjective cls)
    (hsame : ∀ v v', cls v = cls v' → χ v = χ v') :
    ∃ (f : Fin b → V → ℝ) (k : Fin b → W → ℝ),
      ∑ v, ∑ w, (χ v w - ∑ j, f j v * k j w)^2
        = (Fintype.card W : ℝ) * m * ((Fintype.card C - b : ℕ) : ℝ) := by
  let e := Fintype.equivFin C
  choose rep hrep using hsurj
  refine ⟨fun j v => if (e (cls v)).val = j.val then 1 else 0,
    fun j w => if h : j.val < Fintype.card C then χ (rep (e.symm ⟨j.val, h⟩)) w else 0, ?_⟩
  have hM : ∀ v w, (∑ j : Fin b, (if (e (cls v)).val = j.val then (1:ℝ) else 0) *
      (if h : j.val < Fintype.card C then χ (rep (e.symm ⟨j.val, h⟩)) w else 0))
      = if (e (cls v)).val < b then χ v w else 0 := by
    intro v w
    split
    · rename_i h
      rw [Finset.sum_eq_single (⟨_, h⟩ : Fin b)]
      · simp only [if_true, one_mul]
        rw [dif_pos (e (cls v)).isLt]
        have : cls (rep (e.symm ⟨(e (cls v)).val, (e (cls v)).isLt⟩)) = cls v := by
          rw [hrep]; simp
        rw [hsame _ _ this]
      · intro j _ hj
        rw [if_neg, zero_mul]
        intro hc; exact hj (Fin.ext hc.symm)
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rename_i h
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg, zero_mul]
      intro hc; exact h (hc ▸ j.isLt)
  simp only [hM]
  have hv : ∀ v, ∑ w, (χ v w - if (e (cls v)).val < b then χ v w else 0)^2
      = if (e (cls v)).val < b then 0 else (Fintype.card W : ℝ) := by
    intro v
    split
    · simp
    · simp [sq, hsq]
  simp only [hv]
  rw [← Finset.sum_fiberwise Finset.univ cls]
  have hc : ∀ c, ∑ v ∈ Finset.univ.filter (fun v => cls v = c),
      (if (e (cls v)).val < b then 0 else (Fintype.card W : ℝ))
      = (m:ℝ) * (if (e c).val < b then 0 else (Fintype.card W : ℝ)) := by
    intro c
    rw [Finset.sum_congr rfl (g := fun _ => if (e c).val < b then 0 else (Fintype.card W : ℝ))
      (fun v hv => by rw [(Finset.mem_filter.1 hv).2]), Finset.sum_const, hfib, nsmul_eq_mul]
  simp only [hc]
  rw [← Finset.mul_sum, Equiv.sum_comp e (fun i => if i.val < b then 0 else (Fintype.card W : ℝ))]
  have hcount : ∀ n : ℕ, ∑ i : Fin n, (if i.val < b then 0 else (Fintype.card W : ℝ))
      = ((n - b : ℕ) : ℝ) * Fintype.card W := by
    intro n
    rw [Fin.sum_univ_eq_sum_range (fun i => if i < b then 0 else (Fintype.card W : ℝ))]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      split
      · rw [show n + 1 - b = 0 by omega, show n - b = 0 by omega]; simp
      · rw [show n + 1 - b = (n - b) + 1 by omega]; push_cast; ring
  rw [hcount]; ring

end abstract

lemma fib {X Y T : Type} [AddCommGroup X] [Module (ZMod 2) X] [Fintype X]
    [AddCommGroup Y] [Module (ZMod 2) Y] [Fintype Y] [AddCommGroup T] [Module (ZMod 2) T] [Fintype T]
    (B : X →ₗ[ZMod 2] (Y →ₗ[ZMod 2] ZMod 2)) (L : X →ₗ[ZMod 2] T) (R : Y →ₗ[ZMod 2] T) (z : T)
    (b : ℕ) (S : Finset (X × Y)) (hS : ∀ p, p ∈ S ↔ L p.1 + R p.2 = z)
    [Fintype (LinearMap.ker L)] [Fintype (LinearMap.ker R)]
    [DecidableEq (LinearMap.ker R → ZMod 2)] (h : ℕ)
    (hh : h = ((Finset.univ : Finset (LinearMap.ker L)).image
      (fun v => fun w : LinearMap.ker R => B v.val w.val)).card) :
    (∀ (G : Fin b → X → ℝ) (H : Fin b → Y → ℝ),
      (S.card : ℝ) * ((h - b : ℕ) : ℝ) / (h : ℝ)
        ≤ ∑ p ∈ S, (chi (B p.1 p.2) - ∑ j, G j p.1 * H j p.2)^2) ∧
    ∃ (G : Fin b → X → ℝ) (H : Fin b → Y → ℝ),
      ∑ p ∈ S, (chi (B p.1 p.2) - ∑ j, G j p.1 * H j p.2)^2
        = (S.card : ℝ) * ((h - b : ℕ) : ℝ) / (h : ℝ) := by
  classical
  let φ : LinearMap.ker L → (LinearMap.ker R → ZMod 2) := fun v w => B v.val w.val
  let I := (Finset.univ : Finset (LinearMap.ker L)).image φ
  let cls : LinearMap.ker L → I := fun v => ⟨φ v, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hI : Fintype.card I = h := by
    rw [Fintype.card_coe, hh]
  have hsurj : Function.Surjective cls := by
    rintro ⟨c, hc⟩
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 hc
    exact ⟨v, Subtype.ext hv⟩
  have hpos : 0 < h := by
    rw [← hI]; exact Fintype.card_pos_iff.2 ⟨cls 0⟩
  let m := (Finset.univ.filter (fun v => cls v = cls 0)).card
  have hφ : ∀ v v', φ (v + v') = φ v + φ v' := by
    intro v v'; funext w; simp [φ]
  have hcls : ∀ v v', cls v = cls v' ↔ φ v = φ v' := fun v v' => Subtype.ext_iff
  have hfib : ∀ c, (Finset.univ.filter (fun v => cls v = c)).card = m := by
    intro c
    obtain ⟨v0, rfl⟩ := hsurj c
    symm
    refine Finset.card_equiv (Equiv.addRight v0) (fun v => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_addRight, hcls, hφ]
    have h0 : φ 0 = 0 := by funext w; simp [φ]
    rw [h0]
    constructor
    · intro hv; rw [hv, zero_add]
    · intro hv; exact add_right_cancel (hv.trans (zero_add _).symm)
  have hV : Fintype.card (LinearMap.ker L) = Fintype.card I * m := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  let χ : LinearMap.ker L → LinearMap.ker R → ℝ := fun v w => chi (B v.val w.val)
  have hsq : ∀ v w, χ v w * χ v w = 1 := fun v w => chi_sq _
  have hsame : ∀ v v', cls v = cls v' → χ v = χ v' := by
    intro v v' hvv
    funext w
    exact congrArg chi (congrFun ((hcls _ _).1 hvv) w)
  have horth : ∀ v v', ∑ w, χ v w * χ v' w
      = if cls v = cls v' then (Fintype.card (LinearMap.ker R) : ℝ) else 0 := by
    intro v v'
    split
    · rename_i hvv
      rw [← hsame _ _ hvv]
      simp [hsq]
    · rename_i hvv
      have : ∃ w0 : LinearMap.ker R, B v.val w0.val + B v'.val w0.val = 1 := by
        by_contra hc
        apply hvv
        rw [hcls]
        funext w
        have : ∀ a c : ZMod 2, a + c ≠ 1 → a = c := by decide
        exact this _ _ (fun h1 => hc ⟨w, h1⟩)
      obtain ⟨w0, hw0⟩ := this
      have hflip : ∀ w, χ v (w + w0) * χ v' (w + w0) = -(χ v w * χ v' w) := by
        intro w
        have h1 : chi (B v.val w0.val) * chi (B v'.val w0.val) = -1 := by
          rw [← chi_add, hw0]; simp [chi]
        simp only [χ, Submodule.coe_add, map_add, chi_add]
        linear_combination (chi (B v.val w.val) * chi (B v'.val w.val)) * h1
      have h2 := Equiv.sum_comp (Equiv.addRight w0) (fun w => χ v w * χ v' w)
      simp only [Equiv.coe_addRight, hflip, Finset.sum_neg_distrib] at h2
      linarith
  let xr : T → X := fun a => if h : ∃ x, L x = a then h.choose else 0
  let yr : T → Y := fun a => if h : ∃ y, R y = a then h.choose else 0
  have hxr : ∀ a, (∃ x, L x = a) → L (xr a) = a := by
    intro a ha; simp only [xr, dif_pos ha]; exact ha.choose_spec
  have hyr : ∀ a, (∃ y, R y = a) → R (yr a) = a := by
    intro a ha; simp only [yr, dif_pos ha]; exact ha.choose_spec
  let A := {a : T // (∃ x, L x = a) ∧ ∃ y, R y = z - a}
  let pt : A × LinearMap.ker L × LinearMap.ker R → X × Y := fun t =>
    (xr t.1.1 + t.2.1.1, yr (z - t.1.1) + t.2.2.1)
  have hL : ∀ (a : A) (v : LinearMap.ker L), L (xr a.1 + v.1) = a.1 := by
    intro a v; rw [map_add, hxr _ a.2.1, LinearMap.mem_ker.1 v.2, add_zero]
  have hR : ∀ (a : A) (w : LinearMap.ker R), R (yr (z - a.1) + w.1) = z - a.1 := by
    intro a w; rw [map_add, hyr _ a.2.2, LinearMap.mem_ker.1 w.2, add_zero]
  have hblock : ∀ F : X × Y → ℝ, ∑ p ∈ S, F p = ∑ a : A, ∑ v, ∑ w, F (pt (a, v, w)) := by
    intro F
    have h1 : ∑ t, F (pt t) = ∑ p ∈ S, F p := by
      refine Finset.sum_bij (fun t _ => pt t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t _
        rw [hS]
        simp only [pt, hL, hR]
        abel
      · rintro ⟨a, v, w⟩ _ ⟨a', v', w'⟩ _ he
        have e1 := congrArg Prod.fst he
        have e2 := congrArg Prod.snd he
        simp only [pt] at e1 e2
        have ha : a = a' := by
          apply Subtype.ext
          rw [← hL a v, ← hL a' v', e1]
        subst ha
        have hv : v = v' := Subtype.ext (add_left_cancel e1)
        have hw : w = w' := Subtype.ext (add_left_cancel e2)
        rw [hv, hw]
      · intro p hp
        rw [hS] at hp
        have hc : R p.2 = z - L p.1 := by rw [← hp]; abel
        let a : A := ⟨L p.1, ⟨p.1, rfl⟩, ⟨p.2, hc⟩⟩
        have hv : p.1 - xr a.1 ∈ LinearMap.ker L := by
          rw [LinearMap.mem_ker, map_sub, hxr _ a.2.1]; exact sub_self _
        have hw : p.2 - yr (z - a.1) ∈ LinearMap.ker R := by
          rw [LinearMap.mem_ker, map_sub, hyr _ a.2.2, hc]; exact sub_self _
        refine ⟨(a, ⟨_, hv⟩, ⟨_, hw⟩), Finset.mem_univ _, ?_⟩
        simp [pt]
    rw [← h1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun a _ => Fintype.sum_prod_type _)
  have hcard : (S.card : ℝ) = Fintype.card A *
      (Fintype.card (LinearMap.ker L) * Fintype.card (LinearMap.ker R)) := by
    have := hblock (fun _ => 1)
    simpa [Finset.sum_const, Finset.card_univ] using this
  have hopt : (S.card : ℝ) * ((h - b : ℕ) : ℝ) / (h : ℝ) = ∑ _a : A,
      (Fintype.card (LinearMap.ker R) : ℝ) * m * ((Fintype.card I - b : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hV, hI]
    have : (h:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp
  have hsplit : ∀ x y v w, B (x + v) (y + w) = B v y + (B x y + B x w) + B v w := by
    intro x y v w
    simp only [map_add, LinearMap.add_apply]
    abel
  refine ⟨fun G H => ?_, ?_⟩
  · rw [hopt, hblock]
    refine Finset.sum_le_sum (fun a _ => ?_)
    let x0 := xr a.1
    let y0 := yr (z - a.1)
    have := lower χ cls m b hsq hfib hV horth
      (fun j v => chi (B v.val y0) * G j (x0 + v.val))
      (fun j w => (chi (B x0 y0) * chi (B x0 w.val)) * H j (y0 + w.val))
    refine this.trans_eq ?_
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    set ε := chi (B v.val y0) * (chi (B x0 y0) * chi (B x0 w.val)) with hε
    have hε2 : ε * ε = 1 := by
      rw [hε]
      have a1 := chi_sq (B v.val y0)
      have a2 := chi_sq (B x0 y0)
      have a3 := chi_sq (B x0 w.val)
      calc _ = (chi (B v.val y0) * chi (B v.val y0)) * (chi (B x0 y0) * chi (B x0 y0))
              * (chi (B x0 w.val) * chi (B x0 w.val)) := by ring
        _ = 1 := by rw [a1, a2, a3]; ring
    have hs : chi (B (pt (a, v, w)).1 (pt (a, v, w)).2) = ε * χ v w := by
      simp only [pt, hsplit, chi_add, hε, χ, x0, y0]
    have hsum : (∑ j, (chi (B v.val y0) * G j (x0 + v.val)) *
        ((chi (B x0 y0) * chi (B x0 w.val)) * H j (y0 + w.val)))
        = ε * ∑ j, G j (pt (a, v, w)).1 * H j (pt (a, v, w)).2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hε, pt, x0, y0]; ring
    rw [hsum, hs]
    set Q := ∑ j, G j (pt (a, v, w)).1 * H j (pt (a, v, w)).2
    linear_combination (Q^2 - (χ v w)^2) * hε2
  · obtain ⟨f, k, hfk⟩ := upper χ cls m b hsq hfib hsurj hsame
    have hpl : ∀ x, x - xr (L x) ∈ LinearMap.ker L := by
      intro x; rw [LinearMap.mem_ker, map_sub, hxr _ ⟨x, rfl⟩, sub_self]
    have hpr : ∀ y, y - yr (R y) ∈ LinearMap.ker R := by
      intro y; rw [LinearMap.mem_ker, map_sub, hyr _ ⟨y, rfl⟩, sub_self]
    refine ⟨fun j x => chi (B (x - xr (L x)) (yr (z - L x))) * f j ⟨_, hpl x⟩,
      fun j y => (chi (B (xr (z - R y)) (yr (R y))) * chi (B (xr (z - R y)) (y - yr (R y))))
        * k j ⟨_, hpr y⟩, ?_⟩
    rw [hopt, hblock]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← hfk]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    have e1 : L (pt (a, v, w)).1 = a.1 := hL a v
    have e2 : R (pt (a, v, w)).2 = z - a.1 := hR a w
    have e3 : z - (z - a.1) = a.1 := sub_sub_cancel _ _
    have e4 : (pt (a, v, w)).1 - xr a.1 = v.1 := by simp [pt]
    have e5 : (pt (a, v, w)).2 - yr (z - a.1) = w.1 := by simp [pt]
    have ev : (⟨_, hpl (pt (a, v, w)).1⟩ : LinearMap.ker L) = v := by
      apply Subtype.ext; show _ - xr (L _) = _; rw [e1, e4]
    have ew : (⟨_, hpr (pt (a, v, w)).2⟩ : LinearMap.ker R) = w := by
      apply Subtype.ext; show _ - yr (R _) = _; rw [e2, e5]
    simp only [ev, ew]
    simp only [e1, e2, e3, e4, e5]
    set ε := chi (B v.val (yr (z - a.1))) *
      (chi (B (xr a.1) (yr (z - a.1))) * chi (B (xr a.1) w.val)) with hε
    have hε2 : ε * ε = 1 := by
      rw [hε]
      have a1 := chi_sq (B v.val (yr (z - a.1)))
      have a2 := chi_sq (B (xr a.1) (yr (z - a.1)))
      have a3 := chi_sq (B (xr a.1) w.val)
      calc _ = (chi (B v.val (yr (z - a.1))) * chi (B v.val (yr (z - a.1))))
              * (chi (B (xr a.1) (yr (z - a.1))) * chi (B (xr a.1) (yr (z - a.1))))
              * (chi (B (xr a.1) w.val) * chi (B (xr a.1) w.val)) := by ring
        _ = 1 := by rw [a1, a2, a3]; ring
    have hs : chi (B (pt (a, v, w)).1 (pt (a, v, w)).2) = ε * χ v w := by
      simp only [pt, hsplit, chi_add, hε, χ]
    have hsum : (∑ j, (chi (B v.val (yr (z - a.1))) * f j v) *
        ((chi (B (xr a.1) (yr (z - a.1))) * chi (B (xr a.1) w.val)) * k j w))
        = ε * ∑ j, f j v * k j w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [hε]; ring
    rw [hsum, hs]
    set Q := ∑ j, f j v * k j w
    linear_combination (χ v w - Q)^2 * hε2

end PEqualNP.Outside.L_lib_3147

theorem PEqualNP.Outside.L_lib_3147 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ nx ny nz cells : ℕ,
  let F := ZMod 2
  let X := Fin nx → F
  let Y := Fin ny → F
  let T := Fin nz → F
  let U := Fin cells
  ∀ (pairing : X →ₗ[F] (Y →ₗ[F] F)) (label : X → Y → U)
    (left : U → X →ₗ[F] T) (right : U → Y →ₗ[F] T) (z : U → T)
    (budget : U → ℕ),
    (∀ x y u, label x y = u ↔ left u x + right u y = z u) →
    let words := Finset.univ (α := X × Y)
    let sign := fun x y => if pairing x y = 0 then (1:ℝ) else -1
    let width := fun u : U => ((Finset.univ : Finset ↥(left u).ker).image
      (fun v => fun w : ↥(right u).ker => pairing v.val w.val)).card
    let optimum := ∑ u : U, (((words.filter (fun xy => label xy.1 xy.2 = u)).card : ℝ) *
      ((width u - budget u : ℕ) : ℝ) / (width u : ℝ))
    let L := (u : U) → Fin (budget u) → X → ℝ
    let R := (u : U) → Fin (budget u) → Y → ℝ
    let loss := fun (g : L) (h : R) => ∑ xy ∈ words,
      let u := label xy.1 xy.2
      (sign xy.1 xy.2 - ∑ j : Fin (budget u), g u j xy.1 * h u j xy.2)^2
    (∀ g h, optimum ≤ loss g h) ∧ ∃ g h, loss g h = optimum) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro nx ny nz cells F X Y T U pairing label left right z budget hlab words sign width optimum L R loss
  let Φ : (u : U) → (Fin (budget u) → X → ℝ) → (Fin (budget u) → Y → ℝ) → ℝ := fun u G H =>
    ∑ p ∈ words.filter (fun xy => label xy.1 xy.2 = u),
      (PEqualNP.Outside.L_lib_3147.chi (pairing p.1 p.2) - ∑ j, G j p.1 * H j p.2)^2
  have hsign : ∀ x y, sign x y = PEqualNP.Outside.L_lib_3147.chi (pairing x y) := by
    intro x y
    simp only [sign, PEqualNP.Outside.L_lib_3147.chi]
    split_ifs <;> rfl
  have hloss : ∀ g h, loss g h = ∑ u, Φ u (g u) (h u) := by
    intro g h
    simp only [loss]
    rw [← Finset.sum_fiberwise words (fun xy : X × Y => label xy.1 xy.2)]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr (by congr) (fun p hp => ?_)
    simp only [Finset.mem_filter] at hp
    have hu : label p.1 p.2 = u := hp.2
    subst hu
    rw [hsign]
  have key : ∀ u : U,
      (∀ G H, (((words.filter (fun xy => label xy.1 xy.2 = u)).card : ℝ) *
        ((width u - budget u : ℕ) : ℝ) / (width u : ℝ)) ≤ Φ u G H) ∧
      ∃ G H, Φ u G H = (((words.filter (fun xy => label xy.1 xy.2 = u)).card : ℝ) *
        ((width u - budget u : ℕ) : ℝ) / (width u : ℝ)) := by
    intro u
    exact PEqualNP.Outside.L_lib_3147.fib pairing (left u) (right u) (z u) (budget u)
      (words.filter (fun xy => label xy.1 xy.2 = u))
      (fun p => by
        rw [Finset.mem_filter]
        exact ⟨fun hp => (hlab _ _ _).1 hp.2, fun hp => ⟨Finset.mem_univ _, (hlab _ _ _).2 hp⟩⟩)
      (width u) rfl
  refine ⟨fun g h => ?_, ?_⟩
  · rw [hloss]
    exact Finset.sum_le_sum (fun u _ => (key u).1 (g u) (h u))
  · choose G H hGH using fun u => (key u).2
    refine ⟨G, H, ?_⟩
    rw [hloss]
    exact Finset.sum_congr rfl (fun u _ => hGH u)
