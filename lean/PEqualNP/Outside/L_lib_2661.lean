import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2661

private theorem dir {K : Type} [Field K] [Fintype K] {ι : Type} (F : Finset ι) (p q : ι → K)
    (hc : F.card ≤ Fintype.card K) (hpq : ∀ i ∈ F, p i ≠ 0 ∨ q i ≠ 0) :
    ∃ α β : K, ∀ i ∈ F, α * p i + β * q i ≠ 0 := by
  classical
  obtain ⟨bad, hbad⟩ : ∃ bad : ι → Option K,
      ∀ i, bad i = if q i = 0 then none else some (-p i / q i) := ⟨_, fun _ => rfl⟩
  have h1 : (F.image bad).card < Fintype.card (Option K) := by
    rw [Fintype.card_option]
    exact Nat.lt_succ_of_le (le_trans Finset.card_image_le hc)
  obtain ⟨d, hd⟩ : ∃ d, d ∉ F.image bad := by
    by_contra hcon
    have hall : ∀ d, d ∈ F.image bad := by
      intro d
      by_contra hd
      exact hcon ⟨d, hd⟩
    have hu : F.image bad = Finset.univ := Finset.eq_univ_iff_forall.2 hall
    rw [hu, Finset.card_univ] at h1
    exact lt_irrefl _ h1
  rcases d with _ | t
  · refine ⟨0, 1, fun i hi => ?_⟩
    intro h0
    apply hd
    refine Finset.mem_image.2 ⟨i, hi, ?_⟩
    have hq : q i = 0 := by simpa using h0
    rw [hbad, if_pos hq]
  · refine ⟨1, t, fun i hi => ?_⟩
    intro h0
    by_cases hq : q i = 0
    · rcases hpq i hi with hp | hq'
      · apply hp
        simpa [hq] using h0
      · exact hq' hq
    · apply hd
      refine Finset.mem_image.2 ⟨i, hi, ?_⟩
      rw [hbad, if_neg hq]
      congr 1
      rw [div_eq_iff hq]
      linear_combination -h0

private def sel {K : Type} {V : Type} (A : Bool → Matrix V V K) (w : V → Bool) : Matrix V V K :=
  fun i j => A (w i) i j

private def mrg {K : Type} [Field K] {V : Type} [DecidableEq V] (A : Bool → Matrix V V K)
    (v : V) (α β : K) : Bool → Matrix V V K :=
  fun c i j => if i = v then α * A false v j + β * A true v j else A c i j

private theorem det_mrg {K : Type} [Field K] {V : Type} [DecidableEq V] [Fintype V]
    (A : Bool → Matrix V V K) (v : V) (α β : K) (w : V → Bool) :
    (sel (mrg A v α β) w).det =
      α * (sel A (Function.update w v false)).det + β * (sel A (Function.update w v true)).det := by
  have e1 : sel (mrg A v α β) w
      = Matrix.updateRow (sel A w) v (α • A false v + β • A true v) := by
    ext i j
    by_cases hi : i = v
    · subst hi
      simp [sel, mrg, Matrix.updateRow_self]
    · simp [sel, mrg, hi, Matrix.updateRow_ne hi]
  have e2 : ∀ c, sel A (Function.update w v c) = Matrix.updateRow (sel A w) v (A c v) := by
    intro c
    ext i j
    by_cases hi : i = v
    · subst hi
      simp [sel]
    · simp [sel, hi, Matrix.updateRow_ne hi]
  rw [e1, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul, e2, e2]

private def ext {K : Type} [Field K] {h k : ℕ}
    (A : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K) (x : Fin h → Bool) : Prop :=
  ∃ y : Fin k → Bool, (sel A (Sum.elim x y)).det ≠ 0

private theorem update_elim {h k : ℕ} (x : Fin h → Bool) (y : Fin k → Bool) (j : Fin k) (c : Bool) :
    Function.update (Sum.elim x y) (Sum.inr j) c = Sum.elim x (Function.update y j c) := by
  funext i
  rcases i with i | i
  · simp
  · by_cases e : i = j
    · subst e
      simp
    · simp [e]

private theorem merge_one {K : Type} [Field K] [Fintype K] {h k : ℕ}
    (A : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K) (j : Fin k)
    (F : Finset (Fin h → Bool)) (hF : ∀ x, x ∈ F ↔ ext A x) (hc : F.card ≤ Fintype.card K) :
    ∃ α β : K, ∀ x, ext (mrg A (Sum.inr j) α β) x ↔ ext A x := by
  classical
  have hch : ∀ x : Fin h → Bool, ∃ y : Fin k → Bool,
      x ∈ F → (sel A (Sum.elim x y)).det ≠ 0 := by
    intro x
    by_cases hx : x ∈ F
    · obtain ⟨y, hy⟩ := (hF x).1 hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨fun _ => false, fun h' => absurd h' hx⟩
  choose Y hY using hch
  obtain ⟨α, β, hαβ⟩ := dir F
    (fun x => (sel A (Sum.elim x (Function.update (Y x) j false))).det)
    (fun x => (sel A (Sum.elim x (Function.update (Y x) j true))).det) hc (by
      intro x hx
      by_contra hcon
      have hc1 : (sel A (Sum.elim x (Function.update (Y x) j false))).det = 0 := by
        by_contra h'
        exact hcon (Or.inl h')
      have hc2 : (sel A (Sum.elim x (Function.update (Y x) j true))).det = 0 := by
        by_contra h'
        exact hcon (Or.inr h')
      apply hY x hx
      have e : ∀ c, Y x j = c → (sel A (Sum.elim x (Y x))).det
          = (sel A (Sum.elim x (Function.update (Y x) j c))).det := by
        intro c hcc
        rw [← hcc, Function.update_eq_self]
      cases hcj : Y x j
      · rw [e false hcj]
        exact hc1
      · rw [e true hcj]
        exact hc2)
  refine ⟨α, β, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    rw [det_mrg, update_elim, update_elim] at hy
    by_contra hx
    apply hy
    have h0 : ∀ y', (sel A (Sum.elim x y')).det = 0 := by
      intro y'
      by_contra h'
      exact hx ⟨y', h'⟩
    rw [h0, h0]
    simp
  · intro hx
    have hxF := (hF x).2 hx
    refine ⟨Y x, ?_⟩
    rw [det_mrg, update_elim, update_elim]
    exact hαβ x hxF

private theorem merge_all {K : Type} [Field K] [Fintype K] {h k : ℕ}
    (A₀ : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K)
    (F : Finset (Fin h → Bool)) (hF : ∀ x, x ∈ F ↔ ext A₀ x) (hc : F.card ≤ Fintype.card K)
    (S : Finset (Fin k)) :
    ∃ A : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K,
      (∀ j ∈ S, ∀ c, A c (Sum.inr j) = A false (Sum.inr j)) ∧ ∀ x, ext A x ↔ ext A₀ x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨A₀, by simp, fun x => Iff.rfl⟩
  | insert j S hj ih =>
    obtain ⟨A, hA, hAx⟩ := ih
    obtain ⟨α, β, hm⟩ := merge_one A j F (fun x => (hF x).trans (hAx x).symm) hc
    refine ⟨mrg A (Sum.inr j) α β, ?_, fun x => (hm x).trans (hAx x)⟩
    intro j' hj' c
    by_cases e : j' = j
    · subst e
      funext l
      simp [mrg]
    · have hS : j' ∈ S := by
        rcases Finset.mem_insert.1 hj' with h' | h'
        · exact absurd h' e
        · exact h'
      have hne : (Sum.inr j' : Fin h ⊕ Fin k) ≠ Sum.inr j := by
        intro h'
        exact e (Sum.inr.inj h')
      funext l
      simp only [mrg, if_neg hne]
      exact congrFun (hA j' hS c) l

private theorem block_det {K : Type} [Field K] {h k : ℕ} (X : Matrix (Fin h) (Fin h) K)
    (G : Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K)
    (h1 : ∀ i j, G (Sum.inl i) (Sum.inl j) = X i j)
    (h2 : ∀ i j, G (Sum.inr i) j = (1 : Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K) (Sum.inr i) j) :
    G.det = X.det := by
  have e : G = Matrix.fromBlocks X (Matrix.of fun i j => G (Sum.inl i) (Sum.inr j)) 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [Matrix.fromBlocks_apply₁₁, h1]
    · rw [Matrix.fromBlocks_apply₁₂]
      rfl
    · rw [Matrix.fromBlocks_apply₂₁, h2]
      simp
    · rw [Matrix.fromBlocks_apply₂₂, h2]
      simp [Matrix.one_apply]
  rw [e, Matrix.det_fromBlocks_zero₂₁]
  simp

private theorem core {K : Type} [Field K] [Fintype K] {h k : ℕ}
    (A₀ : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K) (b : Fin h → Bool)
    (hb : ext A₀ b)
    (F : Finset (Fin h → Bool)) (hF : ∀ x, x ∈ F ↔ ext A₀ x) (hc : F.card ≤ Fintype.card K) :
    ∃ D : Matrix (Fin h) (Fin h) K, ∀ x : Fin h → Bool,
      Matrix.det (fun i j : Fin h =>
        if x i = b i then (if i = j then (1 : K) else 0) else D i j) ≠ 0 ↔ ext A₀ x := by
  obtain ⟨A, hA, hAx⟩ := merge_all A₀ F hF hc Finset.univ
  obtain ⟨N, hNd⟩ : ∃ N : (Fin h → Bool) → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K,
      (∀ x i l, N x (Sum.inl i) l = A (x i) (Sum.inl i) l) ∧
      (∀ x i l, N x (Sum.inr i) l = A false (Sum.inr i) l) ∧
      (∀ x, N x = sel A (Sum.elim x (fun _ => false))) :=
    ⟨fun x => sel A (Sum.elim x (fun _ => false)), fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ => rfl⟩
  obtain ⟨hNl, hNr, hNs⟩ := hNd
  have hN : ∀ x, ext A x ↔ (N x).det ≠ 0 := by
    intro x
    have hy : ∀ y, sel A (Sum.elim x y) = N x := by
      intro y
      ext i l
      rcases i with i | i
      · rw [hNl]
        rfl
      · rw [hNr]
        show A (y i) (Sum.inr i) l = A false (Sum.inr i) l
        rw [hA i (Finset.mem_univ _)]
    constructor
    · rintro ⟨y, hy'⟩
      rwa [hy] at hy'
    · intro h'
      refine ⟨fun _ => false, ?_⟩
      rwa [hy]
  have hB : (N b).det ≠ 0 := (hN b).1 ((hAx b).2 hb)
  have hBu : IsUnit (N b).det := isUnit_iff_ne_zero.2 hB
  have hBi : ((N b)⁻¹).det ≠ 0 := by
    have h' := congrArg Matrix.det (Matrix.mul_nonsing_inv (N b) hBu)
    rw [Matrix.det_mul, Matrix.det_one] at h'
    exact right_ne_zero_of_mul_eq_one h'
  refine ⟨fun i j => (N (fun i' => !b i') * (N b)⁻¹) (Sum.inl i) (Sum.inl j), fun x => ?_⟩
  rw [← hAx x, hN x]
  have key : (N x * (N b)⁻¹).det = Matrix.det (fun i j : Fin h =>
      if x i = b i then (if i = j then (1 : K) else 0)
      else (N (fun i' => !b i') * (N b)⁻¹) (Sum.inl i) (Sum.inl j)) := by
    apply block_det
    · intro i j
      by_cases hx : x i = b i
      · rw [if_pos hx]
        have h' : (N x * (N b)⁻¹) (Sum.inl i) (Sum.inl j)
            = (N b * (N b)⁻¹) (Sum.inl i) (Sum.inl j) := by
          simp only [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hNl, hNl, hx]
        rw [h', Matrix.mul_nonsing_inv _ hBu, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · have hne : (Sum.inl i : Fin h ⊕ Fin k) ≠ Sum.inl j := fun h'' => hij (Sum.inl.inj h'')
          rw [if_neg hne, if_neg hij]
      · rw [if_neg hx]
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hxb : x i = !b i := by
          cases hxi : x i <;> cases hbi : b i <;> simp_all
        rw [hNl, hNl, hxb]
    · intro i j
      have h' : (N x * (N b)⁻¹) (Sum.inr i) j = (N b * (N b)⁻¹) (Sum.inr i) j := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hNr, hNr]
      rw [h', Matrix.mul_nonsing_inv _ hBu]
  rw [← key, Matrix.det_mul]
  constructor
  · intro h'
    exact left_ne_zero_of_mul h'
  · intro h'
    exact mul_ne_zero h' hBi

theorem main (K : Type) [Field K] [Fintype K] (h k : ℕ)
    (fV : Fintype (Fin h ⊕ Fin k)) (fh : Fintype (Fin h))
    (dV : DecidableEq (Fin h ⊕ Fin k)) (dh : DecidableEq (Fin h))
    (dB : ∀ a c : Bool, Decidable (a = c)) (dh' : ∀ i j : Fin h, Decidable (i = j))
    (A : Bool → Matrix (Fin h ⊕ Fin k) (Fin h ⊕ Fin k) K) (b : Fin h → Bool)
    (hb : ∃ y : Fin k → Bool,
      @Matrix.det (Fin h ⊕ Fin k) dV fV K _ (fun i j => A (Sum.elim b y i) i j) ≠ 0)
    (F : Finset (Fin h → Bool))
    (hF : ∀ x, x ∈ F ↔ ∃ y : Fin k → Bool,
      @Matrix.det (Fin h ⊕ Fin k) dV fV K _ (fun i j => A (Sum.elim x y i) i j) ≠ 0)
    (hc : F.card ≤ Fintype.card K) :
    ∃ D : Matrix (Fin h) (Fin h) K, ∀ x : Fin h → Bool,
      @Matrix.det (Fin h) dh fh K _ (fun i j : Fin h =>
        @ite K (x i = b i) (dB _ _) (@ite K (i = j) (dh' i j) 1 0) (D i j)) ≠ 0 ↔
      ∃ y : Fin k → Bool,
        @Matrix.det (Fin h ⊕ Fin k) dV fV K _ (fun i j => A (Sum.elim x y i) i j) ≠ 0 := by
  obtain rfl : fV = instFintypeSum (Fin h) (Fin k) := Subsingleton.elim _ _
  obtain rfl : fh = Fin.fintype h := Subsingleton.elim _ _
  obtain rfl : dV = instDecidableEqSum := Subsingleton.elim _ _
  obtain rfl : dh = instDecidableEqFin h := Subsingleton.elim _ _
  obtain rfl : dB = fun a c => instDecidableEqBool a c := Subsingleton.elim _ _
  obtain rfl : dh' = fun i j => instDecidableEqFin h i j := Subsingleton.elim _ _
  exact core A b hb F hF hc

theorem mem_filter_univ_g {α : Type} {f : Fintype α} {p : α → Prop} {d : DecidablePred p}
    {x : α} : x ∈ @Finset.filter α p d (@Finset.univ α f) ↔ p x := by
  simp

end PEqualNP.Outside.L_lib_2661

theorem PEqualNP.Outside.L_lib_2661 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] [Fintype K] (h k : Nat),
  let V := Sum (Fin h) (Fin k)
  ∀ (A : Bool → Matrix V V K),
    let extendsWord := fun (x : Fin h → Bool) =>
      ∃ y : Fin k → Bool, Matrix.det (fun i j : V => A (Sum.elim x y i) i j) ≠ 0
    ∀ b : Fin h → Bool, extendsWord b →
      (Finset.univ.filter extendsWord).card ≤ Fintype.card K →
      ∃ D : Matrix (Fin h) (Fin h) K, ∀ x : Fin h → Bool,
        Matrix.det (fun i j : Fin h =>
          if x i = b i then (if i = j then 1 else 0) else D i j) ≠ 0 ↔ extendsWord x) := by
  intro K _ _ h k
  dsimp only
  intro A b hb hc
  refine PEqualNP.Outside.L_lib_2661.main K h k _ _ _ _
    (fun a c => Classical.propDecidable (a = c)) (fun i j => Classical.propDecidable (i = j))
    A b hb _ ?_ hc
  intro x
  exact PEqualNP.Outside.L_lib_2661.mem_filter_univ_g
