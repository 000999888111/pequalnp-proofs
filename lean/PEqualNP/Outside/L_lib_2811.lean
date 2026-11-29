import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2811

lemma sel (c : ℕ) (hc : 0 < c) (E : Type) (a b : E → Fin c) (r : E → ZMod 2) (P : E → Prop) :
    ∃ J : Finset E, (∀ e ∈ J, P e) ∧ J.card ≤ c ∧
      ((∃ x : Fin c → ZMod 2, ∀ e, P e → x (a e) + x (b e) = r e) → J.card < c) ∧
      ∀ x : Fin c → ZMod 2, (∀ e ∈ J, x (a e) + x (b e) = r e) →
        ∀ e, P e → x (a e) + x (b e) = r e := by
  classical
  let w : E → (Fin c → ZMod 2) × ZMod 2 := fun e =>
    (Pi.single (a e) 1 + Pi.single (b e) 1, r e)
  let ψ : (Fin c → ZMod 2) → ZMod 2 → ((Fin c → ZMod 2) × ZMod 2 →ₗ[ZMod 2] ZMod 2) :=
    fun x s => (∑ i, x i • (LinearMap.proj i ∘ₗ LinearMap.fst (ZMod 2) (Fin c → ZMod 2) (ZMod 2)))
      + s • LinearMap.snd (ZMod 2) (Fin c → ZMod 2) (ZMod 2)
  have happ : ∀ x s z, ψ x s z = (∑ i, x i * z.1 i) + s * z.2 := by
    intro x s z
    simp [ψ, LinearMap.sum_apply]
  have hw : ∀ x s e, ψ x s (w e) = x (a e) + x (b e) + s * r e := by
    intro x s e
    rw [happ]
    simp [w, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  have hsol : ∀ x e, ψ x (-1) (w e) = 0 ↔ x (a e) + x (b e) = r e := by
    intro x e
    rw [hw, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (w '' {e | P e})
  haveI : Fintype t := Fintype.ofFinite t
  have hch : ∀ z : t, ∃ e, P e ∧ w e = z.1 := fun z => hts z.2
  choose pick hP hpick using hch
  have hcard : (Finset.univ.image pick).card ≤
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (w '' {e | P e})) := by
    refine Finset.card_image_le.trans ?_
    have h := finrank_span_eq_card hli
    rw [Subtype.range_coe] at h
    rw [← hspan, h]
    exact le_of_eq Finset.card_univ
  have hle : ∀ (N : Type) [AddCommGroup N] [Module (ZMod 2) N]
      (f : (Fin c → ZMod 2) × ZMod 2 →ₗ[ZMod 2] N), Function.Surjective f →
      (∀ e, P e → f (w e) = 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (w '' {e | P e}))
        + Module.finrank (ZMod 2) N ≤ c + 1 := by
    intro N _ _ f hs h0
    have h1 : Submodule.span (ZMod 2) (w '' {e | P e}) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      exact h0 e he
    have h2 := Submodule.finrank_mono h1
    have h3 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod,
      Module.finrank_fin_fun, Module.finrank_self] at h3
    omega
  let i0 : Fin c := ⟨0, hc⟩
  have two : (1 : ZMod 2) + 1 = 0 := by rfl
  have hσw : ∀ e, ψ (fun _ => 1) 0 (w e) = 0 := by
    intro e
    rw [hw, zero_mul, add_zero]
    exact two
  have hσu : ψ (fun _ => 1) 0 (Pi.single i0 1, 0) = 1 := by
    rw [happ]
    simp [Pi.single_apply]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
    exact hP z
  · have hs : Function.Surjective (ψ (fun _ => 1) 0) := by
      intro y
      refine ⟨y • (Pi.single i0 1, 0), ?_⟩
      rw [map_smul, hσu, smul_eq_mul, mul_one]
    have h := hle (ZMod 2) _ hs (fun e _ => hσw e)
    rw [Module.finrank_self] at h
    omega
  · rintro ⟨x0, hx0⟩
    let Φ := (ψ (fun _ => 1) 0).prod (ψ x0 (-1))
    have h1 : Φ (Pi.single i0 1, x0 i0) = (1, 0) := by
      refine Prod.ext ?_ ?_
      · show ψ (fun _ => 1) 0 (Pi.single i0 1, x0 i0) = 1
        rw [happ]
        simp [Pi.single_apply]
      · show ψ x0 (-1) (Pi.single i0 1, x0 i0) = 0
        rw [happ]
        simp [Pi.single_apply]
        exact (by decide : ∀ p : ZMod 2, p + p = 0) _
    have h2 : Φ (0, -1) = (0, 1) := by
      refine Prod.ext ?_ ?_
      · show ψ (fun _ => 1) 0 (0, -1) = 0
        rw [happ]
        simp
      · show ψ x0 (-1) (0, -1) = 1
        rw [happ]
        simp
    have hs : Function.Surjective Φ := by
      rintro ⟨y, z⟩
      refine ⟨y • (Pi.single i0 1, x0 i0) + z • (0, -1), ?_⟩
      rw [map_add, map_smul, map_smul, h1, h2]
      ext <;> simp
    have h := hle (ZMod 2 × ZMod 2) Φ hs (fun e he => Prod.ext (hσw e) ((hsol x0 e).mpr (hx0 e he)))
    rw [Module.finrank_prod, Module.finrank_self] at h
    omega
  · intro x H e he
    rw [← hsol]
    have hk : Submodule.span (ZMod 2) (w '' {e | P e}) ≤ LinearMap.ker (ψ x (-1)) := by
      rw [← hspan, Submodule.span_le]
      intro z hz
      have h := (hsol x (pick ⟨z, hz⟩)).mpr
        (H _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rw [hpick] at h
      exact h
    exact hk (Submodule.subset_span ⟨e, he, rfl⟩)

lemma enc (c : ℕ) : ∃ code : ((Fin c → ZMod 2) → Prop) → (Fin c → Fin c × ZMod 2),
    ∀ Z Z' : (Fin c → ZMod 2) → Prop, (∃ z, Z' z) → code Z = code Z' →
      ∀ (x : Fin c → ZMod 2) (a b : Fin c) (r : ZMod 2), Z x →
        (∀ y, Z' y → y a + y b = r) → x a + x b = r := by
  classical
  have self : ∀ p : ZMod 2, p + p = 0 := by decide
  have mem : ∀ (Z : (Fin c → ZMod 2) → Prop) (i : Fin c),
      (Finset.univ.filter (fun j => ∃ t, ∀ x : Fin c → ZMod 2, Z x → x i + x j = t)).Nonempty :=
    fun Z i => ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, fun x _ => self _⟩⟩
  let R : ((Fin c → ZMod 2) → Prop) → Fin c → Fin c := fun Z i => Finset.min' _ (mem Z i)
  have hR : ∀ Z i, ∃ t, ∀ x : Fin c → ZMod 2, Z x → x i + x (R Z i) = t :=
    fun Z i => (Finset.mem_filter.mp (Finset.min'_mem _ (mem Z i))).2
  choose t ht using hR
  refine ⟨fun Z i => (R Z i, t Z i), ?_⟩
  intro Z Z' hz' h x a b r hx heq
  have s1 : ∀ p q m s : ZMod 2, p + q = s → q + m = p + m + s := by decide
  have s2 : ∀ p q m s : ZMod 2, p + q = s → p + m = q + m + s := by decide
  have hRab : R Z' a = R Z' b := by
    have hs : (Finset.univ.filter (fun j => ∃ s, ∀ y : Fin c → ZMod 2, Z' y → y a + y j = s))
        = (Finset.univ.filter (fun j => ∃ s, ∀ y : Fin c → ZMod 2, Z' y → y b + y j = s)) := by
      apply Finset.filter_congr
      intro j _
      constructor
      · rintro ⟨s, hs⟩
        refine ⟨s + r, fun y hy => ?_⟩
        rw [← hs y hy]
        exact s1 _ _ _ _ (heq y hy)
      · rintro ⟨s, hs⟩
        refine ⟨s + r, fun y hy => ?_⟩
        rw [← hs y hy]
        exact s2 _ _ _ _ (heq y hy)
    simp only [R, hs]
  have ra : R Z a = R Z' a := congrArg Prod.fst (congrFun h a)
  have rb : R Z b = R Z' b := congrArg Prod.fst (congrFun h b)
  have ta : t Z a = t Z' a := congrArg Prod.snd (congrFun h a)
  have tb : t Z b = t Z' b := congrArg Prod.snd (congrFun h b)
  obtain ⟨y, hy⟩ := hz'
  have e1 := ht Z a x hx
  have e2 := ht Z b x hx
  have f1 := ht Z' a y hy
  have f2 := ht Z' b y hy
  rw [ra, ta] at e1
  rw [rb, tb, ← hRab] at e2
  rw [← hRab] at f2
  rw [← heq y hy]
  have two : (2 : ZMod 2) = 0 := by rfl
  linear_combination e1 + e2 - f1 - f2 + (y (R Z' a) - x (R Z' a)) * two

lemma odd_iff (d : ℤ) (hd : |d| ≤ 1) : d ≠ 0 ↔ (d : ZMod 2) = 1 := by
  have := abs_le.mp hd
  have m : (-1 : ZMod 2) = 1 := by rfl
  obtain rfl | rfl | rfl : d = -1 ∨ d = 0 ∨ d = 1 := by omega
  all_goals simp [m]

end PEqualNP.Outside.L_lib_2811

theorem PEqualNP.Outside.L_lib_2811 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ c p q k : ℕ, 0 < c →
  ∀ (F : (Fin p → ℤ) → Prop) (g : Fin p → Fin c)
    (u v : Fin q → Fin p) (tag : Fin q → Fin k),
    (∀ h, F h → ∀ e, |h (v e) - h (u e)| ≤ 1) →
    (∀ h h', F h → F h' → ∀ i j, g i = g j →
      (h j - h i) % 2 = (h' j - h' i) % 2) →
    let yes := fun D : Finset (Fin k) =>
      ∃ h, F h ∧ ∀ e, tag e ∈ D → h (v e) ≠ h (u e)
    (∀ D, ∃ B : Finset (Fin k), B ⊆ D ∧ B.card ≤ c ∧ (yes D → B.card < c) ∧
      ∀ T : Finset (Fin k), yes (D ∪ T) ↔ yes (B ∪ T)) ∧
    ∀ A : Finset (Fin k),
      (A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => yes (X ∪ Y)))).card ≤ 1+(2*c)^c) := by
  intro c p q k hc F g u v tag hstep hpar yes
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  by_cases hF : ∃ h, F h
  swap
  · have no : ∀ D, ¬ yes D := fun D ⟨h, hh, _⟩ => hF ⟨h, hh⟩
    constructor
    · intro D
      refine ⟨∅, Finset.empty_subset _, by simp, fun _ => by simpa using hc, fun T => ?_⟩
      exact ⟨fun h => absurd h (no _), fun h => absurd h (no _)⟩
    · intro A
      have sub : A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => yes (X ∪ Y)))
          ⊆ {∅} := by
        intro S hS
        obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_singleton.mpr (Finset.filter_eq_empty_iff.mpr (fun Y _ => no _))
      refine (Finset.card_le_card sub).trans ?_
      rw [Finset.card_singleton]
      exact Nat.le_add_right _ _
  obtain ⟨h0, h0F⟩ := hF
  let r : Fin q → ZMod 2 := fun e => 1 + ((h0 (v e) - h0 (u e) : ℤ) : ZMod 2)
  have hx : ∀ h, F h → ∃ x : Fin c → ZMod 2, ∀ i, x (g i) = ((h i - h0 i : ℤ) : ZMod 2) := by
    intro h hh
    refine ⟨fun z => if hz : ∃ i, g i = z then ((h hz.choose - h0 hz.choose : ℤ) : ZMod 2) else 0,
      fun i => ?_⟩
    have hz : ∃ j, g j = g i := ⟨i, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos hz]
    have hm := hpar h h0 hh h0F hz.choose i hz.choose_spec
    have e := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (by exact_mod_cast hm)
    push_cast at e ⊢
    linear_combination -e
  choose x hx using hx
  have heq : ∀ h (hh : F h) e,
      h (v e) ≠ h (u e) ↔ x h hh (g (u e)) + x h hh (g (v e)) = r e := by
    intro h hh e
    have two : (2 : ZMod 2) = 0 := by rfl
    have key : ((h (u e) - h0 (u e) : ℤ) : ZMod 2) + ((h (v e) - h0 (v e) : ℤ) : ZMod 2)
        = ((h (v e) - h (u e) : ℤ) : ZMod 2) + ((h0 (v e) - h0 (u e) : ℤ) : ZMod 2) := by
      push_cast
      linear_combination ((h (u e) : ZMod 2) - (h0 (v e) : ZMod 2)) * two
    rw [hx, hx, key]
    show _ ↔ _ = 1 + ((h0 (v e) - h0 (u e) : ℤ) : ZMod 2)
    rw [add_left_inj, ← PEqualNP.Outside.L_lib_2811.odd_iff _ (hstep h hh e), sub_ne_zero]
  let Sol : Finset (Fin k) → (Fin c → ZMod 2) → Prop := fun D z =>
    ∀ e, tag e ∈ D → z (g (u e)) + z (g (v e)) = r e
  have hyes : ∀ D, yes D ↔ ∃ h, ∃ hh : F h, Sol D (x h hh) := by
    intro D
    constructor
    · rintro ⟨h, hh, H⟩
      exact ⟨h, hh, fun e he => (heq h hh e).mp (H e he)⟩
    · rintro ⟨h, hh, H⟩
      exact ⟨h, hh, fun e he => (heq h hh e).mpr (H e he)⟩
  have hun : ∀ D T z, Sol (D ∪ T) z ↔ Sol D z ∧ Sol T z := by
    intro D T z
    simp only [Sol, Finset.mem_union, or_imp, forall_and]
  have congr : ∀ D D', (∀ z, Sol D z ↔ Sol D' z) → ∀ T, yes (D ∪ T) ↔ yes (D' ∪ T) := by
    intro D D' h T
    rw [hyes, hyes]
    refine exists_congr (fun f => exists_congr (fun hf => ?_))
    rw [hun, hun, h]
  constructor
  · intro D
    obtain ⟨J, hJP, hJc, hJl, hJs⟩ := PEqualNP.Outside.L_lib_2811.sel c hc (Fin q)
      (fun e => g (u e)) (fun e => g (v e)) r (fun e => tag e ∈ D)
    have hsub : J.image tag ⊆ D := by
      intro y hy
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      exact hJP e he
    refine ⟨J.image tag, hsub, Finset.card_image_le.trans hJc, ?_, ?_⟩
    · intro hy
      obtain ⟨h, hh, H⟩ := (hyes D).mp hy
      exact lt_of_le_of_lt Finset.card_image_le (hJl ⟨_, H⟩)
    · refine congr D (J.image tag) (fun z => ⟨fun H e he => H e (hsub he), fun H => ?_⟩)
      exact hJs z (fun e he => H e (Finset.mem_image_of_mem tag he))
  · intro A
    obtain ⟨code, hcode⟩ := PEqualNP.Outside.L_lib_2811.enc c
    let f : (Fin c → Fin c × ZMod 2) → Finset (Finset (Fin k)) := fun κ =>
      if H : ∃ X : Finset (Fin k), (∃ z, Sol X z) ∧ code (Sol X) = κ then
        Aᶜ.powerset.filter (fun Y => yes (H.choose ∪ Y)) else ∅
    have sub : A.powerset.image (fun X => Aᶜ.powerset.filter (fun Y => yes (X ∪ Y)))
        ⊆ insert ∅ (Finset.univ.image f) := by
      intro S hS
      obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hS
      by_cases hz : ∃ z, Sol X z
      · have H : ∃ X' : Finset (Fin k), (∃ z, Sol X' z) ∧ code (Sol X') = code (Sol X) :=
          ⟨X, hz, rfl⟩
        refine Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨code (Sol X), Finset.mem_univ _, ?_⟩)
        simp only [f, dif_pos H]
        obtain ⟨hz', hc'⟩ := H.choose_spec
        have same : ∀ z, Sol H.choose z ↔ Sol X z := by
          intro z
          constructor
          · intro Hz e he
            exact hcode _ _ hz hc' z _ _ _ Hz (fun y hy => hy e he)
          · intro Hz e he
            exact hcode _ _ hz' hc'.symm z _ _ _ Hz (fun y hy => hy e he)
        apply Finset.filter_congr
        intro Y _
        exact congr _ _ same Y
      · refine Finset.mem_insert.mpr (Or.inl (Finset.filter_eq_empty_iff.mpr (fun Y _ hy => ?_)))
        obtain ⟨h, hh, Hs⟩ := (hyes _).mp hy
        exact hz ⟨_, ((hun _ _ _).mp Hs).1⟩
    refine (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans ?_)
    have hb : (Finset.univ.image f).card ≤ (2 * c) ^ c := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card,
        Nat.mul_comm]
    exact (Nat.add_le_add_right hb 1).trans (le_of_eq (Nat.add_comm _ _))
