import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1830

open Matrix

theorem k01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
theorem k11 : (1 : ZMod 2) + 1 = 0 := by decide
theorem k10 : (1 : ZMod 2) ≠ 0 := by decide
theorem c0 (n : ℕ) : ((n : ℕ) : ZMod 2) = 0 ↔ n % 2 = 0 := by
  have := ZMod.natCast_eq_natCast_iff' n 0 2; simpa using this
theorem c1 (n : ℕ) : ((n : ℕ) : ZMod 2) = 1 ↔ n % 2 = 1 := by
  have := ZMod.natCast_eq_natCast_iff' n 1 2; simpa using this
theorem ceq (a b : ℕ) : ((a : ℕ) : ZMod 2) = b ↔ a % 2 = b % 2 :=
  ZMod.natCast_eq_natCast_iff' a b 2

theorem ar_two (A B C : ℕ) (h : A + C = B + C) : A + B = 2 * A := by omega
theorem ar_sub (r k n m h : ℕ) (h4 : r + k = n) (h2 : k ≤ m) (h3 : r ≤ h) : n - m ≤ h := by omega
theorem ar_02 (c : ℕ) (h2 : c ≤ 2) (h0 : c % 2 = 0) : c = 0 ∨ c = 2 := by omega
theorem ar_bwd (ci cy cb rk h : ℕ) (h1 : ci - rk ≤ h) (h2 : cb + rk ≤ cy) (h3 : cy ≤ ci) :
    (ci - cy) + cb ≤ h := by omega
theorem ar_w (cb rk cy wide : ℕ) (h2 : cb + rk ≤ cy) (h3 : cy - rk ≤ wide) : cb ≤ wide := by omega
theorem ar_2t (t : ℕ) (ht : 0 < t) : 2 ≤ 2 * t := by omega
theorem ar_b (cb fk fr rk cy : ℕ) (hcb : cb ≤ fk) (hrk : fr + fk = cy) (hrt : fr = rk) :
    cb + rk ≤ cy := by omega

theorem cycle_bdry {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (q : Fin n → ZMod 2) (hq : ∑ x, q x = 0) :
    ∃ p : Fin n → ZMod 2, ∀ x, p x + p (σ x) = q x := by
  let D : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun p x => p x + p (σ x)
      map_add' := by intro a b; funext x; simp only [Pi.add_apply]; ring
      map_smul' := by
        intro c a; funext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let S : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun p => ∑ x, p x
      map_add' := by intro a b; simp [Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [Finset.mul_sum] }
  have hDS : LinearMap.range D ≤ LinearMap.ker S := by
    rintro _ ⟨p, rfl⟩
    show ∑ x, (p x + p (σ x)) = 0
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ p]
    exact CharTwo.add_self_eq_zero _
  have hne : (fun _ : Fin n => (1 : ZMod 2)) ≠ 0 := by
    intro h; exact k10 (congrFun h ⟨0, hn⟩)
  have hker : LinearMap.ker D ≤ Submodule.span (ZMod 2) {fun _ : Fin n => (1 : ZMod 2)} := by
    intro p hp
    have hp' : D p = 0 := LinearMap.mem_ker.mp hp
    have h1 : ∀ x, p (σ x) = p x := by
      intro x
      have h2 : p x + p (σ x) = 0 := congrFun hp' x
      exact (CharTwo.add_eq_zero.mp h2).symm
    have h2 : ∀ j x, p (σ^[j] x) = p x := by
      intro j
      induction j with
      | zero => intro x; rfl
      | succ k ih => intro x; rw [Function.iterate_succ_apply, ih, h1]
    rw [Submodule.mem_span_singleton]
    refine ⟨p ⟨0, hn⟩, ?_⟩
    funext y
    obtain ⟨j, hj⟩ := htr ⟨0, hn⟩ y
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    rw [← hj, h2]
  have hkd : Module.finrank (ZMod 2) (LinearMap.ker D) ≤ 1 := by
    refine (Submodule.finrank_mono hker).trans ?_
    rw [finrank_span_singleton hne]
  have hSsurj : Function.Surjective S := by
    intro z
    refine ⟨Pi.single ⟨0, hn⟩ z, ?_⟩
    show ∑ x, (Pi.single (⟨0, hn⟩ : Fin n) z : Fin n → ZMod 2) x = z
    simp
  have hrn := LinearMap.finrank_range_add_finrank_ker D
  have hrs := LinearMap.finrank_range_add_finrank_ker S
  have hSr : Module.finrank (ZMod 2) (LinearMap.range S) = 1 := by
    rw [LinearMap.range_eq_top.mpr hSsurj]; simp
  have heq : LinearMap.range D = LinearMap.ker S := by
    apply Submodule.eq_of_le_of_finrank_le hDS
    omega
  have hqk : q ∈ LinearMap.ker S := hq
  rw [← heq] at hqk
  obtain ⟨p, hp⟩ := hqk
  exact ⟨p, fun x => congrFun hp x⟩

theorem bdry_card {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (σ : Equiv.Perm ι)
    (P : Finset ι) :
    (Finset.univ.filter (fun x =>
      (if x ∈ P then (1 : ZMod 2) else 0) + (if σ x ∈ P then 1 else 0) ≠ 0)).card
    = 2 * (Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P)).card := by
  have e1 : ∀ x, (if (x ∉ P ∧ σ x ∈ P) then 1 else 0) + (if x ∈ P then 1 else 0)
      = (if (x ∈ P ∧ σ x ∉ P) then 1 else 0) + (if σ x ∈ P then (1 : ℕ) else 0) := by
    intro x; by_cases h1 : x ∈ P <;> by_cases h2 : σ x ∈ P <;> simp [h1, h2]
  have e2 : ∑ x, (if σ x ∈ P then (1 : ℕ) else 0) = ∑ x, (if x ∈ P then (1 : ℕ) else 0) :=
    Equiv.sum_comp σ (fun x => if x ∈ P then (1 : ℕ) else 0)
  have e3 : ∑ x, ((if (x ∉ P ∧ σ x ∈ P) then 1 else 0) + (if x ∈ P then 1 else 0))
      = ∑ x, ((if (x ∈ P ∧ σ x ∉ P) then 1 else 0) + (if σ x ∈ P then (1 : ℕ) else 0)) :=
    Finset.sum_congr rfl (fun x _ => e1 x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e3
  have e4 : ∀ x, (if ((if x ∈ P then (1 : ZMod 2) else 0) + (if σ x ∈ P then 1 else 0) ≠ 0)
      then 1 else 0)
      = (if (x ∉ P ∧ σ x ∈ P) then 1 else 0) + (if (x ∈ P ∧ σ x ∉ P) then (1 : ℕ) else 0) := by
    intro x; by_cases h1 : x ∈ P <;> by_cases h2 : σ x ∈ P <;> simp [h1, h2, k11]
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_congr rfl (fun x _ => e4 x),
    Finset.sum_add_distrib]
  rw [e2] at e3
  exact ar_two _ _ _ e3

def supp {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (q : ι → ZMod 2) : Finset ι :=
  Finset.univ.filter (fun x => q x ≠ 0)

theorem mem_supp {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (q : ι → ZMod 2) (x : ι) :
    x ∈ supp q ↔ q x ≠ 0 := by simp [supp]

theorem dot_supp {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (U q : ι → ZMod 2) :
    U ⬝ᵥ q = ∑ x ∈ supp q, U x := by
  unfold supp dotProduct
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rcases k01 (q x) with h | h <;> simp [h]

theorem sum_supp {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (q : ι → ZMod 2) :
    ∑ x, q x = ((supp q).card : ZMod 2) := by
  have := dot_supp (fun _ => (1 : ZMod 2)) q
  simp only [dotProduct, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

theorem adj {ι Y : Type} [Fintype ι] [Fintype Y] [dec : ∀ p : Prop, Decidable p] (φ : ι → Y)
    (g : Y → ZMod 2) (q : ι → ZMod 2) :
    (g ∘ φ) ⬝ᵥ q = (fun v => ∑ x, if φ x = v then q x else 0) ⬝ᵥ g := by
  simp only [dotProduct, Function.comp_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [mul_comm]

theorem vm_iff {Y J : Type} [Fintype Y] [Fintype J] [dec : ∀ p : Prop, Decidable p]
    (M : Matrix Y J (ZMod 2)) (A : Y → ZMod 2) :
    A ᵥ* M = 0 ↔ ∀ c, A ⬝ᵥ (M *ᵥ c) = 0 := by
  constructor
  · intro h c; rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  · intro h; funext k
    have := h (Pi.single k 1)
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    exact this

theorem core_fwd {ι Y J : Type} [Fintype ι] [Fintype Y] [Fintype J]
    [dec : ∀ p : Prop, Decidable p] (φ : ι → Y) (hφ : Function.Surjective φ)
    (M : Matrix Y J (ZMod 2)) (h1 : ∃ c, M *ᵥ c = fun _ => 1)
    (hsep : ∀ v w, (∀ c, (M *ᵥ c) v = (M *ᵥ c) w) → v = w) (t h : ℕ)
    (Q : Fin h → ι → ZMod 2) (W : Finset (Fin h))
    (hQt : ∀ j, (supp (Q j)).card ≤ 2 * t) (hW : ∀ j, j ∉ W → (supp (Q j)).card ≤ 2)
    (H : ∀ U : ι → ZMod 2, (∀ j, U ⬝ᵥ Q j = 0) ↔ ∃ c, U = (M *ᵥ c) ∘ φ) :
    Fintype.card ι - M.rank ≤ h ∧ Fintype.card Y - M.rank ≤ W.card ∧
      ∀ B : Y → ZMod 2, (∀ A : Y → ZMod 2, A ᵥ* M = 0 → (supp A).card ≤ 2 * t → A ⬝ᵥ B = 0) →
        ∃ c, B = M *ᵥ c := by
  have horth : ∀ j c, ((M *ᵥ c) ∘ φ) ⬝ᵥ Q j = 0 := fun j c => (H _).mpr ⟨c, rfl⟩ j
  have hsum : ∀ j, ((supp (Q j)).card : ZMod 2) = 0 := by
    intro j
    obtain ⟨c, hc⟩ := h1
    have := horth j c
    rw [hc] at this
    rw [← sum_supp]
    simpa [dotProduct] using this
  have hfac : ∀ g : Y → ZMod 2, (∃ c, g ∘ φ = (M *ᵥ c) ∘ φ) → ∃ c, g = M *ᵥ c := by
    rintro g ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext v
    obtain ⟨x, rfl⟩ := hφ v
    exact congrFun hc x
  refine ⟨?_, ?_, ?_⟩
  · let T : (ι → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2) :=
      { toFun := fun U j => U ⬝ᵥ Q j
        map_add' := by intro a b; funext j; simp [add_dotProduct]
        map_smul' := by intro c a; funext j; simp [smul_dotProduct] }
    have hk : LinearMap.ker T ≤
        (LinearMap.range M.mulVecLin).map (LinearMap.funLeft (ZMod 2) (ZMod 2) φ) := by
      intro U hU
      have hU' : T U = 0 := LinearMap.mem_ker.mp hU
      obtain ⟨c, rfl⟩ := (H U).mp (fun j => congrFun hU' j)
      exact ⟨M *ᵥ c, ⟨c, rfl⟩, rfl⟩
    have h2 : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ M.rank :=
      (Submodule.finrank_mono hk).trans (Submodule.finrank_map_le _ _)
    have h3 : Module.finrank (ZMod 2) (LinearMap.range T) ≤ h :=
      (Submodule.finrank_le _).trans (by simp)
    have h4 := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fintype_fun_eq_card] at h4
    exact ar_sub _ _ _ _ _ h4 h2 h3
  · let T : (Y → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
      { toFun := fun g j => (g ∘ φ) ⬝ᵥ Q j.1
        map_add' := by intro a b; funext j; simp [dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := by intro c a; funext j; simp [dotProduct, Finset.mul_sum, mul_assoc] }
    have hk : LinearMap.ker T ≤ LinearMap.range M.mulVecLin := by
      intro g hg
      have hg' : T g = 0 := LinearMap.mem_ker.mp hg
      have hall : ∀ j, (g ∘ φ) ⬝ᵥ Q j = 0 := by
        intro j
        by_cases hj : j ∈ W
        · exact congrFun hg' ⟨j, hj⟩
        · have hc2 := hW j hj
          have hc0 := (c0 _).mp (hsum j)
          rw [dot_supp]
          have hcases : (supp (Q j)).card = 0 ∨ (supp (Q j)).card = 2 := ar_02 _ hc2 hc0
          rcases hcases with h0 | h2
          · rw [Finset.card_eq_zero.mp h0]; simp
          · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
            rw [hs, Finset.sum_pair hxy]
            have hφxy : φ x = φ y := by
              apply hsep
              intro c
              have := horth j c
              rw [dot_supp, hs, Finset.sum_pair hxy] at this
              exact CharTwo.add_eq_zero.mp this
            simp only [Function.comp_apply, hφxy]
            exact CharTwo.add_self_eq_zero _
      obtain ⟨c, hc⟩ := hfac g ((H _).mp hall)
      exact ⟨c, hc.symm⟩
    have h2 : Module.finrank (ZMod 2) (LinearMap.ker T) ≤ M.rank := Submodule.finrank_mono hk
    have h3 : Module.finrank (ZMod 2) (LinearMap.range T) ≤ W.card :=
      (Submodule.finrank_le _).trans (by simp)
    have h4 := LinearMap.finrank_range_add_finrank_ker T
    rw [Module.finrank_fintype_fun_eq_card] at h4
    exact ar_sub _ _ _ _ _ h4 h2 h3
  · intro B hB
    apply hfac
    apply (H _).mp
    intro j
    rw [adj]
    apply hB
    · rw [vm_iff]
      intro c
      rw [← adj]
      exact horth j c
    · refine le_trans (Finset.card_le_card (t := (supp (Q j)).image φ) ?_)
        (le_trans Finset.card_image_le (hQt j))
      intro v hv
      rw [mem_supp] at hv
      rw [Finset.mem_image]
      by_contra hne
      apply hv
      apply Finset.sum_eq_zero
      intro x _
      split_ifs with hx
      · by_contra hq
        exact hne ⟨x, (mem_supp _ _).mpr hq, hx⟩
      · rfl

theorem core_bwd {ι Y J : Type} [Fintype ι] [Fintype Y] [Fintype J]
    [dec : ∀ p : Prop, Decidable p] (φ : ι → Y) (hφ : Function.Surjective φ)
    (M : Matrix Y J (ZMod 2)) (t h wide : ℕ) (ht : 0 < t)
    (hh : Fintype.card ι - M.rank ≤ h) (hw : Fintype.card Y - M.rank ≤ wide)
    (H3 : ∀ B : Y → ZMod 2,
      (∀ A : Y → ZMod 2, A ᵥ* M = 0 → (supp A).card ≤ 2 * t → A ⬝ᵥ B = 0) → ∃ c, B = M *ᵥ c) :
    ∃ (Q : Fin h → ι → ZMod 2) (W : Finset (Fin h)), W.card ≤ wide ∧
      (∀ j, (supp (Q j)).card ≤ 2 * t) ∧ (∀ j, j ∉ W → (supp (Q j)).card ≤ 2) ∧
      ∀ U : ι → ZMod 2, (∀ j, U ⬝ᵥ Q j = 0) ↔ ∃ c, U = (M *ᵥ c) ∘ φ := by
  let r : Y → ι := Function.surjInv hφ
  have hr : ∀ v, φ (r v) = v := Function.surjInv_eq hφ
  let small : Set (Y → ZMod 2) := {A | A ᵥ* M = 0 ∧ (supp A).card ≤ 2 * t}
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (ZMod 2) small
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) b) := by
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe] at this
    exact this.symm
  have hle : Submodule.span (ZMod 2) b ≤ LinearMap.ker Mᵀ.mulVecLin := by
    rw [Submodule.span_le]
    intro A hA
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact (hbs hA).1
  have hrk := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrk
  have hrt : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [← Matrix.rank_transpose M]; rfl
  have hb1 : Fintype.card b + M.rank ≤ Fintype.card Y :=
    ar_b _ _ _ _ _ (hcb ▸ Submodule.finrank_mono hle) hrk hrt
  have hYι : Fintype.card Y ≤ Fintype.card ι := Fintype.card_le_of_surjective φ hφ
  let I := {x : ι // ¬ r (φ x) = x} ⊕ b
  have hfix : Fintype.card {x : ι // r (φ x) = x} = Fintype.card Y :=
    Fintype.card_congr
      { toFun := fun x => φ x.1
        invFun := fun v => ⟨r v, by rw [hr]⟩
        left_inv := fun x => Subtype.ext x.2
        right_inv := hr }
  have hcI : Fintype.card I ≤ Fintype.card (Fin h) := by
    rw [Fintype.card_sum, Fintype.card_subtype_compl, hfix, Fintype.card_fin]
    exact ar_bwd _ _ _ _ _ hh hb1 hYι
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcI
  let q : I → ι → ZMod 2 := Sum.elim
    (fun x => Pi.single x.1 1 + Pi.single (r (φ x.1)) 1)
    (fun g => fun x => if r (φ x) = x then g.1 (φ x) else 0)
  let Q : Fin h → ι → ZMod 2 := Function.extend emb q 0
  have hQ1 : ∀ i, Q (emb i) = q i := fun i => emb.injective.extend_apply q _ i
  have hQ0 : ∀ j, (∃ i, emb i = j) ∨ Q j = 0 := by
    intro j
    by_cases hj : ∃ i, emb i = j
    · exact Or.inl hj
    · exact Or.inr (Function.extend_apply' q _ j hj)
  have hpair : ∀ x y : ι, (supp (Pi.single x 1 + Pi.single y 1 : ι → ZMod 2)).card ≤ 2 := by
    intro x y
    refine le_trans (Finset.card_le_card ?_) (Finset.card_le_two (a := x) (b := y))
    intro z hz
    rw [mem_supp] at hz
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    rw [not_or] at hne
    apply hz
    simp [hne.1, hne.2]
  have hlift : ∀ g : Y → ZMod 2,
      (supp (fun x => if r (φ x) = x then g (φ x) else 0)).card ≤ (supp g).card := by
    intro g
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := r))
    intro x hx
    rw [mem_supp] at hx
    rw [Finset.mem_image]
    by_cases hx2 : r (φ x) = x
    · refine ⟨φ x, ?_, hx2⟩
      rw [mem_supp]; simpa [hx2] using hx
    · exact absurd (by simp [hx2]) hx
  have hzero : (supp (0 : ι → ZMod 2)).card = 0 := by simp [supp]
  have hlift_dot : ∀ (U : ι → ZMod 2) (g : Y → ZMod 2),
      U ⬝ᵥ (fun x => if r (φ x) = x then g (φ x) else 0) = (fun v => U (r v)) ⬝ᵥ g := by
    intro U g
    simp only [dotProduct]
    have hsub : ∑ x, U x * (if r (φ x) = x then g (φ x) else 0) =
        ∑ x ∈ Finset.univ.image r, U x * (if r (φ x) = x then g (φ x) else 0) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      have : ¬ r (φ x) = x := fun h => hx (Finset.mem_image.mpr ⟨φ x, Finset.mem_univ _, h⟩)
      simp [this]
    rw [hsub, Finset.sum_image]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      simp [hr]
    · intro a _ b _ hab
      have := congrArg φ hab
      rwa [hr, hr] at this
  refine ⟨Q, Finset.univ.image (fun g : b => emb (Sum.inr g)), ?_, ?_, ?_, ?_⟩
  · refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ]
    exact ar_w _ _ _ _ hb1 hw
  · intro j
    rcases hQ0 j with ⟨i, rfl⟩ | h0
    · rw [hQ1]
      rcases i with x | g
      · exact le_trans (hpair _ _) (ar_2t t ht)
      · exact le_trans (hlift g.1) (hbs g.2).2
    · rw [h0, hzero]; exact Nat.zero_le _
  · intro j hj
    rcases hQ0 j with ⟨i, rfl⟩ | h0
    · rw [hQ1]
      rcases i with x | g
      · exact hpair _ _
      · exact absurd (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩) hj
    · rw [h0, hzero]; exact Nat.zero_le _
  · intro U
    constructor
    · intro hU
      have hUq : ∀ i, U ⬝ᵥ q i = 0 := fun i => by rw [← hQ1]; exact hU _
      have hUr : ∀ x, U x = U (r (φ x)) := by
        intro x
        by_cases hx : r (φ x) = x
        · rw [hx]
        · have := hUq (Sum.inl ⟨x, hx⟩)
          simp only [q, Sum.elim_inl, dotProduct_add, dotProduct_single, mul_one] at this
          exact CharTwo.add_eq_zero.mp this
      obtain ⟨c, hc⟩ := H3 (fun v => U (r v)) (by
        intro A hA1 hA2
        let ℓ : (Y → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun A => A ⬝ᵥ (fun v => U (r v))
            map_add' := by intro a b; simp [add_dotProduct]
            map_smul' := by intro c a; simp [smul_dotProduct] }
        have hsp : Submodule.span (ZMod 2) b ≤ LinearMap.ker ℓ := by
          rw [Submodule.span_le]
          intro g hg
          rw [SetLike.mem_coe, LinearMap.mem_ker]
          show g ⬝ᵥ (fun v => U (r v)) = 0
          rw [dotProduct_comm, ← hlift_dot]
          exact hUq (Sum.inr ⟨g, hg⟩)
        have hA : A ∈ Submodule.span (ZMod 2) b := by
          rw [hspan]; exact Submodule.subset_span ⟨hA1, hA2⟩
        exact LinearMap.mem_ker.mp (hsp hA))
      refine ⟨c, ?_⟩
      funext x
      rw [hUr x]
      exact congrFun hc (φ x)
    · rintro ⟨c, rfl⟩ j
      rcases hQ0 j with ⟨i, rfl⟩ | h0
      · rw [hQ1]
        rcases i with x | g
        · simp only [q, Sum.elim_inl, dotProduct_add, dotProduct_single, mul_one,
            Function.comp_apply, hr]
          exact CharTwo.add_self_eq_zero _
        · show ((M *ᵥ c) ∘ φ) ⬝ᵥ (fun x => if r (φ x) = x then g.1 (φ x) else 0) = 0
          rw [hlift_dot]
          have : (fun v => ((M *ᵥ c) ∘ φ) (r v)) = M *ᵥ c := by funext v; simp [hr]
          rw [this, dotProduct_comm]
          exact (vm_iff M g.1).mp (hbs g.2).1 c
      · rw [h0]; exact dotProduct_zero _
theorem ar_m (n : ℕ) : n % 2 = 0 ↔ ¬ n % 2 = 1 := by omega
theorem kb : ∀ z : ZMod 2, ∃ b : Fin 2, ((b.val : ℕ) : ZMod 2) = z := by decide

def val {s : ℕ} [dec : ∀ p : Prop, Decidable p] (c : Fin s ⊕ Unit → ZMod 2)
    (v : Finset (Fin s)) : ZMod 2 :=
  (∑ i, if i ∈ v then c (Sum.inl i) else 0) + c (Sum.inr ())

def mat {s : ℕ} [dec : ∀ p : Prop, Decidable p] (X : Finset (Finset (Fin s))) :
    Matrix X (Fin s ⊕ Unit) (ZMod 2) :=
  fun v k => Sum.elim (fun i => if i ∈ v.1 then 1 else 0) (fun _ => 1) k

theorem mat_mulVec {s : ℕ} [dec : ∀ p : Prop, Decidable p] (X : Finset (Finset (Fin s)))
    (c : Fin s ⊕ Unit → ZMod 2) (v : X) : (mat X *ᵥ c) v = val c v.1 := by
  simp [Matrix.mulVec, dotProduct, mat, val, Fintype.sum_sum_type, ite_mul]

theorem aff_iff {s : ℕ} {α : Type} [dec : ∀ p : Prop, Decidable p] (w : α → Finset (Fin s))
    (S : α → Prop) :
    (∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x, S x ↔ ((w x ∩ a).card + b.val) % 2 = 1) ↔
      ∃ c : Fin s ⊕ Unit → ZMod 2, ∀ x, (if S x then (1 : ZMod 2) else 0) = val c (w x) := by
  have key1 : ∀ (a : Finset (Fin s)) (b : Fin 2) (v : Finset (Fin s)),
      val (Sum.elim (fun i => if i ∈ a then 1 else 0) (fun _ => ((b.val : ℕ) : ZMod 2))) v
        = (((v ∩ a).card + b.val : ℕ) : ZMod 2) := by
    intro a b v
    have e : v ∩ a = Finset.univ.filter (fun i => i ∈ v ∧ i ∈ a) := by ext i; simp
    simp only [val, Sum.elim_inl, Sum.elim_inr]
    rw [Nat.cast_add, e, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h1 : i ∈ v <;> by_cases h2 : i ∈ a <;> simp [h1, h2]
  have key2 : ∀ c : Fin s ⊕ Unit → ZMod 2, ∃ (a : Finset (Fin s)) (b : Fin 2),
      c = Sum.elim (fun i => if i ∈ a then 1 else 0) (fun _ => ((b.val : ℕ) : ZMod 2)) := by
    intro c
    obtain ⟨b, hb⟩ := kb (c (Sum.inr ()))
    refine ⟨Finset.univ.filter (fun i => c (Sum.inl i) ≠ 0), b, ?_⟩
    funext k
    rcases k with i | u
    · rcases k01 (c (Sum.inl i)) with h | h <;> simp [h]
    · simp [hb]
  have key3 : ∀ (n : ℕ) (p : Prop),
      ((if p then (1 : ZMod 2) else 0) = (n : ZMod 2)) ↔ (p ↔ n % 2 = 1) := by
    intro n p
    by_cases hp : p
    · rw [if_pos hp, eq_comm, c1]; exact ⟨fun h => ⟨fun _ => h, fun _ => hp⟩, fun h => h.mp hp⟩
    · rw [if_neg hp, eq_comm, c0, ar_m]
      exact ⟨fun h => ⟨fun h' => absurd h' hp, fun h' => absurd h' h⟩, fun h h' => hp (h.mpr h')⟩
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨Sum.elim (fun i => if i ∈ a then 1 else 0) (fun _ => ((b.val : ℕ) : ZMod 2)),
      fun x => ?_⟩
    rw [key1 a b, key3]; exact hab x
  · rintro ⟨c, hc⟩
    obtain ⟨a, b, rfl⟩ := key2 c
    refine ⟨a, b, fun x => ?_⟩
    have := hc x
    rw [key1 a b, key3] at this
    exact this

theorem ind_supp {α : Type} [Fintype α] [dec : ∀ p : Prop, Decidable p] (u : α → ZMod 2) :
    (fun x => if x ∈ supp u then (1 : ZMod 2) else 0) = u := by
  funext x
  rcases k01 (u x) with h | h <;> simp [mem_supp, h]

theorem supp_ind {α : Type} [Fintype α] [dec : ∀ p : Prop, Decidable p] (S : Finset α) :
    supp (fun x => if x ∈ S then (1 : ZMod 2) else 0) = S := by
  ext x; simp [mem_supp]

theorem dot_ind {α : Type} [Fintype α] [dec : ∀ p : Prop, Decidable p] (u : α → ZMod 2)
    (S : Finset α) : u ⬝ᵥ (fun x => if x ∈ S then (1 : ZMod 2) else 0) = ∑ x ∈ S, u x := by
  rw [dot_supp, supp_ind]

theorem par_iff {ι : Type} [Fintype ι] [dec : ∀ p : Prop, Decidable p] (σ : Equiv.Perm ι)
    (U P : Finset ι) :
    (fun x => if x ∈ U then (1 : ZMod 2) else 0) ⬝ᵥ
        (fun x => (if x ∈ P then (1 : ZMod 2) else 0) + (if σ x ∈ P then 1 else 0)) = 0 ↔
      (U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2 := by
  rw [dotProduct_comm, dot_ind, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole,
    CharTwo.add_eq_zero, ceq]
  have e1 : U.filter (fun x => x ∈ P) = U ∩ P := Finset.filter_mem_eq_inter
  have e2 : (U.filter (fun x => σ x ∈ P)).card = ((U.image (fun x => σ x)) ∩ P).card := by
    have : (U.image (fun x => σ x)) ∩ P = (U.filter (fun x => σ x ∈ P)).image (fun x => σ x) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
    rw [this, Finset.card_image_of_injective _ σ.injective]
  rw [e1, e2]

theorem tr_sum {W : Type} [dec : ∀ p : Prop, Decidable p] (X A : Finset W) (hA : A ⊆ X)
    (f : W → ZMod 2) : ∑ v : X, (if v.1 ∈ A then f v.1 else 0) = ∑ w ∈ A, f w := by
  rw [Finset.sum_coe_sort X (fun w => if w ∈ A then f w else 0), ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA]

theorem relY {s : ℕ} [dec : ∀ p : Prop, Decidable p] (X A : Finset (Finset (Fin s)))
    (hA : A ⊆ X) :
    (fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0) ᵥ* mat X = 0 ↔
      (A.card % 2 = 0 ∧ ∀ i : Fin s, (A.filter (fun v => i ∈ v)).card % 2 = 0) := by
  have hr : ∀ i : Fin s, ((fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0) ᵥ* mat X) (Sum.inl i)
      = ((A.filter (fun v => i ∈ v)).card : ZMod 2) := by
    intro i
    rw [← Finset.sum_boole, ← tr_sum X A hA]
    simp only [Matrix.vecMul, dotProduct, mat, Sum.elim_inl]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : v.1 ∈ A <;> simp [h]
  have hu : ((fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0) ᵥ* mat X) (Sum.inr ())
      = (A.card : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← tr_sum X A hA]
    simp only [Matrix.vecMul, dotProduct, mat, Sum.elim_inr]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases h : v.1 ∈ A <;> simp [h]
  constructor
  · intro h
    exact ⟨(c0 _).mp (by rw [← hu, h]; rfl), fun i => (c0 _).mp (by rw [← hr i, h]; rfl)⟩
  · rintro ⟨h1, h2⟩
    funext k
    rcases k with i | u
    · rw [hr i]; exact (c0 _).mpr (h2 i)
    · exact hu.trans ((c0 _).mpr h1)

theorem cardY {W : Type} [dec : ∀ p : Prop, Decidable p] (X A : Finset W) (hA : A ⊆ X) :
    (supp (fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0)).card = A.card := by
  have : (supp (fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0)).map
      (Function.Embedding.subtype _) = A := by
    ext w
    rw [Finset.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_supp] at hv
      by_contra h
      exact hv (if_neg h)
    · intro hw
      exact ⟨⟨w, hA hw⟩, (mem_supp _ _).mpr (by simp [hw]), rfl⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card this)

theorem dotY {W : Type} [dec : ∀ p : Prop, Decidable p] (X A B : Finset W) (hA : A ⊆ X) :
    (fun v : X => if v.1 ∈ A then (1 : ZMod 2) else 0) ⬝ᵥ
        (fun v : X => if v.1 ∈ B then (1 : ZMod 2) else 0) = ((A ∩ B).card : ZMod 2) := by
  rw [← Finset.filter_mem_eq_inter, ← Finset.sum_boole, ← tr_sum X A hA]
  simp only [dotProduct]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases h : v.1 ∈ A <;> simp [h]

theorem upY {W : Type} [dec : ∀ p : Prop, Decidable p] (X : Finset W) (g : X → ZMod 2) :
    ∃ B : Finset W, B ⊆ X ∧ (fun v : X => if v.1 ∈ B then (1 : ZMod 2) else 0) = g ∧
      B.card = (supp g).card := by
  refine ⟨(supp g).map (Function.Embedding.subtype _), ?_, ?_, Finset.card_map _⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hw
    exact v.2
  · funext v
    have hm : (v.1 ∈ (supp g).map (Function.Embedding.subtype _)) ↔ g v ≠ 0 := by
      rw [Finset.mem_map]
      constructor
      · rintro ⟨v', hv', he⟩
        have : v' = v := Subtype.ext he
        subst this
        exact (mem_supp _ _).mp hv'
      · intro h
        exact ⟨v, (mem_supp _ _).mpr h, rfl⟩
    rcases k01 (g v) with h | h
    · rw [if_neg (by rw [hm, h]; exact fun h' => h' rfl), h]
    · rw [if_pos (by rw [hm, h]; exact k10), h]

theorem affY {s : ℕ} [dec : ∀ p : Prop, Decidable p] (X B : Finset (Finset (Fin s))) :
    (∃ (a : Finset (Fin s)) (b : Fin 2), ∀ v ∈ X, v ∈ B ↔ ((v ∩ a).card + b.val) % 2 = 1) ↔
      ∃ c, (fun v : X => if v.1 ∈ B then (1 : ZMod 2) else 0) = mat X *ᵥ c := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨c, hc⟩ := (aff_iff (fun v : X => v.1) (fun v : X => v.1 ∈ B)).mp
      ⟨a, b, fun v => h v.1 v.2⟩
    exact ⟨c, funext fun v => by rw [mat_mulVec]; exact hc v⟩
  · rintro ⟨c, hc⟩
    obtain ⟨a, b, h⟩ := (aff_iff (fun v : X => v.1) (fun v : X => v.1 ∈ B)).mpr
      ⟨c, fun v => by have := congrFun hc v; rw [mat_mulVec] at this; exact this⟩
    exact ⟨a, b, fun v hv => h ⟨v, hv⟩⟩

theorem sep_val {s : ℕ} [dec : ∀ p : Prop, Decidable p] (v : Finset (Fin s)) (i : Fin s) :
    ∑ i', (if i' ∈ v then (if i' = i then (1 : ZMod 2) else 0) else 0) = if i ∈ v then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem main' [dec : ∀ p : Prop, Decidable p] :
∀ (n s t h wide : Nat) (σ : Equiv.Perm (Fin n)), 0 < n → 0 < t →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let Word := Finset (Fin s)
  ∀ F : Fin n → Word,
    let X := Finset.univ.image F
    let affine := fun B : Finset Word => ∃ (a : Word) (b : Fin 2), ∀ v ∈ X,
      v ∈ B ↔ ((v ∩ a).card + b.val) % 2 = 1
    let d := Nat.log2 ((X.powerset.filter affine).card)
    let relation := fun A : Finset Word => A.card % 2 = 0 ∧
      ∀ i : Fin s, (A.filter (fun v => i ∈ v)).card % 2 = 0
    let runs := fun p : Col => if p = Finset.univ then 1 else
      (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
    (∃ P : Fin h → Col, (∀ j, runs (P j) ≤ t) ∧
      (Finset.univ.filter (fun j => 1 < runs (P j))).card ≤ wide ∧
      ∀ U : Col, (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
    n - d ≤ h ∧ X.card - d ≤ wide ∧
      ∀ B ∈ X.powerset,
        (∀ A ∈ X.powerset, relation A → A.card ≤ 2*t → (A ∩ B).card % 2 = 0) → affine B := by
  intro n s t h wide σ hn ht htr Col Word F X affine d relation runs
  let φ : Fin n → X := fun x => ⟨F x, Finset.mem_image_of_mem F (Finset.mem_univ x)⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨v, hv⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, rfl⟩
  have h1 : ∃ c, mat X *ᵥ c = fun _ => 1 := by
    refine ⟨Sum.elim (fun _ => 0) (fun _ => 1), ?_⟩
    funext v
    rw [mat_mulVec]
    simp [val]
  have hsep : ∀ v w : X, (∀ c, (mat X *ᵥ c) v = (mat X *ᵥ c) w) → v = w := by
    intro v w hvw
    apply Subtype.ext
    ext i
    have := hvw (Sum.elim (fun i' => if i' = i then 1 else 0) (fun _ => 0))
    rw [mat_mulVec, mat_mulVec] at this
    simp only [val, Sum.elim_inl, Sum.elim_inr, add_zero, sep_val] at this
    constructor
    · intro h1
      by_contra h2
      rw [if_pos h1, if_neg h2] at this
      exact k10 this
    · intro h2
      by_contra h1
      rw [if_neg h1, if_pos h2] at this
      exact k10 this.symm
  have haffY : ∀ B : Finset Word, affine B ↔
      ∃ c, (fun v : X => if v.1 ∈ B then (1 : ZMod 2) else 0) = mat X *ᵥ c := fun B => affY X B
  have hcount : (X.powerset.filter affine).card = 2 ^ (mat X).rank := by
    have e1 : (X.powerset.filter affine).card =
        (Finset.univ.filter (fun g : X → ZMod 2 => ∃ c, g = mat X *ᵥ c)).card := by
      apply Finset.card_bij (fun B _ => (fun v : X => if v.1 ∈ B then (1 : ZMod 2) else 0))
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        exact ⟨Finset.mem_univ _, (haffY B).mp hB.2⟩
      · intro B1 hB1 B2 hB2 he
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hB1).1
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hB2).1
        ext w
        by_cases hw : w ∈ X
        · have this : (if w ∈ B1 then (1 : ZMod 2) else 0) = (if w ∈ B2 then 1 else 0) :=
            congrFun he ⟨w, hw⟩
          constructor
          · intro h
            by_contra h'
            rw [if_pos h, if_neg h'] at this
            exact k10 this
          · intro h
            by_contra h'
            rw [if_neg h', if_pos h] at this
            exact k10 this.symm
        · exact ⟨fun h => absurd (h1 h) hw, fun h => absurd (h2 h) hw⟩
      · intro g hg
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hg).2
        obtain ⟨B, hBX, hBe, _⟩ := upY X g
        exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBX,
          (haffY B).mpr ⟨c, by rw [hBe]; exact hc⟩⟩, hBe⟩
    have e2 : (Finset.univ.filter (fun g : X → ZMod 2 => ∃ c, g = mat X *ᵥ c)).card =
        Fintype.card (LinearMap.range (mat X).mulVecLin) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight
        (fun g => ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩))
    rw [e1, e2, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rfl
  have hd : d = (mat X).rank := by
    show Nat.log2 _ = _
    rw [hcount, Nat.log2_two_pow]
  have hcardY : Fintype.card X = X.card := Fintype.card_coe X
  let aP : Finset (Fin n) → ℕ := fun P => (Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P)).card
  have hrun : ∀ P : Finset (Fin n), aP P ≤ runs P := by
    intro P
    show aP P ≤ (if P = Finset.univ then 1 else aP P)
    by_cases hP : P = Finset.univ
    · rw [if_pos hP]; subst hP; simp [aP]
    · rw [if_neg hP]
  have hrun2 : ∀ (P : Finset (Fin n)) (m : ℕ), 1 ≤ m → aP P ≤ m → runs P ≤ m := by
    intro P m hm hP'
    show (if P = Finset.univ then 1 else aP P) ≤ m
    by_cases hP : P = Finset.univ
    · rw [if_pos hP]; exact hm
    · rw [if_neg hP]; exact hP'
  have hsc : ∀ P : Finset (Fin n),
      (supp (fun x => (if x ∈ P then (1 : ZMod 2) else 0) + (if σ x ∈ P then 1 else 0))).card
        = 2 * aP P := fun P => bdry_card σ P
  have key : ∀ U' P : Finset (Fin n),
      ((fun x => if x ∈ U' then (1 : ZMod 2) else 0) ⬝ᵥ
        (fun x => (if x ∈ P then (1 : ZMod 2) else 0) + (if σ x ∈ P then 1 else 0)) = 0) ↔
      ((U' ∩ P).card % 2 = ((U'.image (fun x => σ x)) ∩ P).card % 2) := fun U' P => par_iff σ U' P
  have keyA : ∀ U' : Finset (Fin n),
      (∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U' ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
      ∃ c, (fun x => if x ∈ U' then (1 : ZMod 2) else 0) = (mat X *ᵥ c) ∘ φ := by
    intro U'
    rw [aff_iff F (fun x => x ∈ U')]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, funext fun x => by rw [Function.comp_apply, mat_mulVec]; exact hc x⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, fun x => by
        have := congrFun hc x
        rw [Function.comp_apply, mat_mulVec] at this
        exact this⟩
  have hLHS : (∃ P : Fin h → Col, (∀ j, runs (P j) ≤ t) ∧
      (Finset.univ.filter (fun j => 1 < runs (P j))).card ≤ wide ∧
      ∀ U : Col, (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
      ∃ (Q : Fin h → Fin n → ZMod 2) (W : Finset (Fin h)), W.card ≤ wide ∧
        (∀ j, (supp (Q j)).card ≤ 2 * t) ∧ (∀ j, j ∉ W → (supp (Q j)).card ≤ 2) ∧
        ∀ U : Fin n → ZMod 2, (∀ j, U ⬝ᵥ Q j = 0) ↔ ∃ c, U = (mat X *ᵥ c) ∘ φ := by
    constructor
    · rintro ⟨P, hP1, hP2, hP3⟩
      refine ⟨fun j x => (if x ∈ P j then (1 : ZMod 2) else 0) + (if σ x ∈ P j then 1 else 0),
        Finset.univ.filter (fun j => 1 < runs (P j)), hP2, ?_, ?_, ?_⟩
      · intro j
        rw [hsc]
        exact Nat.mul_le_mul_left 2 (le_trans (hrun _) (hP1 j))
      · intro j hj
        have hj' : runs (P j) ≤ 1 :=
          not_lt.mp (fun hlt => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
        rw [hsc]
        exact Nat.mul_le_mul_left 2 (le_trans (hrun _) hj')
      · intro U
        rw [← ind_supp U, ← keyA (supp U), ← hP3 (supp U)]
        exact forall_congr' (fun j => key (supp U) (P j))
    · rintro ⟨Q, W, hWc, hQt, hW, H⟩
      have hsumQ : ∀ j, ∑ x, Q j x = 0 := by
        intro j
        obtain ⟨c, hc⟩ := h1
        have := (H ((mat X *ᵥ c) ∘ φ)).mpr ⟨c, rfl⟩ j
        rw [hc] at this
        simpa [dotProduct] using this
      choose p hp using fun j => cycle_bdry hn σ htr (Q j) (hsumQ j)
      have hQP : ∀ j, (fun x => (if x ∈ supp (p j) then (1 : ZMod 2) else 0) +
          (if σ x ∈ supp (p j) then 1 else 0)) = Q j := by
        intro j
        funext x
        have e1 : (if x ∈ supp (p j) then (1 : ZMod 2) else 0) = p j x :=
          congrFun (ind_supp (p j)) x
        have e2 : (if σ x ∈ supp (p j) then (1 : ZMod 2) else 0) = p j (σ x) :=
          congrFun (ind_supp (p j)) (σ x)
        rw [e1, e2]
        exact hp j x
      have hsc' : ∀ j, (supp (Q j)).card = 2 * aP (supp (p j)) := fun j => by
        rw [← hQP j]; exact hsc _
      refine ⟨fun j => supp (p j), ?_, ?_, ?_⟩
      · intro j
        apply hrun2 _ t ht
        have := hQt j
        rw [hsc'] at this
        exact Nat.le_of_mul_le_mul_left this Nat.zero_lt_two
      · refine le_trans (Finset.card_le_card ?_) hWc
        intro j hj
        by_contra hjW
        have h2 := hW j hjW
        rw [hsc'] at h2
        have h3 : aP (supp (p j)) ≤ 1 :=
          Nat.le_of_mul_le_mul_left (show 2 * aP (supp (p j)) ≤ 2 * 1 from h2) Nat.zero_lt_two
        have h4 := hrun2 _ 1 (le_refl 1) h3
        exact absurd (Finset.mem_filter.mp hj).2 (not_lt.mpr h4)
      · intro U'
        rw [keyA U', ← H]
        exact forall_congr' (fun j => by rw [← hQP j]; exact (key U' (supp (p j))).symm)
  have hRHS3 : (∀ B ∈ X.powerset,
      (∀ A ∈ X.powerset, relation A → A.card ≤ 2*t → (A ∩ B).card % 2 = 0) → affine B) ↔
      ∀ B : X → ZMod 2,
        (∀ A : X → ZMod 2, A ᵥ* mat X = 0 → (supp A).card ≤ 2 * t → A ⬝ᵥ B = 0) →
          ∃ c, B = mat X *ᵥ c := by
    constructor
    · intro horig B hB
      obtain ⟨B', hB'X, hB'e, _⟩ := upY X B
      have haf : affine B' := by
        apply horig B' (Finset.mem_powerset.mpr hB'X)
        intro A' hA' hrel hcard
        have hA'X := Finset.mem_powerset.mp hA'
        have h0 := hB (fun v : X => if v.1 ∈ A' then (1 : ZMod 2) else 0)
          ((relY X A' hA'X).mpr hrel) (by rw [cardY X A' hA'X]; exact hcard)
        rw [← hB'e, dotY X A' B' hA'X] at h0
        exact (c0 _).mp h0
      obtain ⟨c, hc⟩ := (haffY B').mp haf
      exact ⟨c, by rw [← hB'e]; exact hc⟩
    · intro habs B' hB' hB
      apply (haffY B').mpr
      apply habs
      intro A hA1 hA2
      obtain ⟨A', hA'X, hA'e, hA'c⟩ := upY X A
      have h0 := hB A' (Finset.mem_powerset.mpr hA'X)
        ((relY X A' hA'X).mp (by rw [hA'e]; exact hA1)) (by rw [hA'c]; exact hA2)
      rw [← hA'e, dotY X A' B' hA'X]
      exact (c0 _).mpr h0
  refine hLHS.trans ?_
  constructor
  · rintro ⟨Q, W, hWc, hQt, hW, H⟩
    obtain ⟨a1, a2, a3⟩ := core_fwd φ hφ (mat X) h1 hsep t h Q W hQt hW H
    refine ⟨?_, ?_, hRHS3.mpr a3⟩
    · rw [hd]; rw [Fintype.card_fin] at a1; exact a1
    · rw [hd, ← hcardY]; exact le_trans a2 hWc
  · rintro ⟨b1, b2, b3⟩
    rw [hd] at b1 b2
    exact core_bwd φ hφ (mat X) t h wide ht (by rw [Fintype.card_fin]; exact b1)
      (by rw [hcardY]; exact b2) (hRHS3.mp b3)

end PEqualNP.Outside.L_lib_1830

theorem PEqualNP.Outside.L_lib_1830 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n s t h wide : Nat) (σ : Equiv.Perm (Fin n)), 0 < n → 0 < t →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let Word := Finset (Fin s)
  ∀ F : Fin n → Word,
    let X := Finset.univ.image F
    let affine := fun B : Finset Word => ∃ (a : Word) (b : Fin 2), ∀ v ∈ X,
      v ∈ B ↔ ((v ∩ a).card + b.val) % 2 = 1
    let d := Nat.log2 ((X.powerset.filter affine).card)
    let relation := fun A : Finset Word => A.card % 2 = 0 ∧
      ∀ i : Fin s, (A.filter (fun v => i ∈ v)).card % 2 = 0
    let runs := fun p : Col => if p = Finset.univ then 1 else
      (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
    (∃ P : Fin h → Col, (∀ j, runs (P j) ≤ t) ∧
      (Finset.univ.filter (fun j => 1 < runs (P j))).card ≤ wide ∧
      ∀ U : Col, (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ↔
    n - d ≤ h ∧ X.card - d ≤ wide ∧
      ∀ B ∈ X.powerset,
        (∀ A ∈ X.powerset, relation A → A.card ≤ 2*t → (A ∩ B).card % 2 = 0) → affine B) :=
  @PEqualNP.Outside.L_lib_1830.main' Classical.propDecidable
