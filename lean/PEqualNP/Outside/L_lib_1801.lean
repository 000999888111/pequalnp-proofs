import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1801

open Finset

theorem z2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem z2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide
theorem z2_eq_iff (a b : ZMod 2) : a = b ↔ a + b = 0 := by revert a b; decide

def ind {α : Type} [DecidableEq α] (A : Finset α) : α → ZMod 2 :=
  fun x => if x ∈ A then 1 else 0

def supp {α : Type} [Fintype α] (p : α → ZMod 2) : Finset α :=
  Finset.univ.filter (fun x => p x = 1)

theorem mem_supp {α : Type} [Fintype α] (p : α → ZMod 2) (x : α) : x ∈ supp p ↔ p x = 1 := by
  simp [supp]

theorem ind_supp {α : Type} [DecidableEq α] [Fintype α] (p : α → ZMod 2) : ind (supp p) = p := by
  funext x
  rcases z2_cases (p x) with h | h <;> simp [ind, supp, h]

theorem ind_empty {α : Type} [DecidableEq α] : ind (∅ : Finset α) = 0 := by
  funext x; simp [ind]

theorem card_cast {α : Type} [DecidableEq α] [Fintype α] (A : Finset α) :
    ((A.card : ℕ) : ZMod 2) = ∑ x, ind A x := by
  have : ∑ x, ind A x = ∑ x ∈ A, (1 : ZMod 2) := by
    unfold ind
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp
  rw [this]; simp

theorem ind_inter {α : Type} [DecidableEq α] (A B : Finset α) (x : α) :
    ind (A ∩ B) x = ind A x * ind B x := by
  unfold ind; by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

theorem ind_eq_iff {α : Type} [DecidableEq α] (A : Finset α) (x : α) (z : ZMod 2) :
    ind A x = z ↔ (x ∈ A ↔ z = 1) := by
  unfold ind; by_cases hA : x ∈ A <;> rcases z2_cases z with h | h <;> simp [hA, h]

theorem nat_mod_two (m : ℕ) : m % 2 = 1 ↔ ((m : ℕ) : ZMod 2) = 1 := by
  have := ZMod.natCast_eq_natCast_iff' m 1 2
  simpa using this.symm

def T {n s : ℕ} (c : Fin n → Fin s → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun p := fun l => ∑ x, p x * c x l
  map_add' p q := by funext l; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a p := by funext l; simp [Finset.mul_sum, mul_assoc]

def Tt {n s : ℕ} (c : Fin n → Fin s → ZMod 2) :
    (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w := fun x => ∑ l, c x l * w l
  map_add' p q := by funext l; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a p := by funext l; simp [Finset.mul_sum, mul_left_comm]

def Dl {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun q := fun x => q x + q (σ x)
  map_add' p q := by funext x; simp only [Pi.add_apply]; ring
  map_smul' a p := by funext x; simp [mul_add]

def dotL {n : ℕ} (u : Fin n → ZMod 2) : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun q := ∑ x, u x * q x
  map_add' p q := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a p := by simp [Finset.mul_sum, mul_left_comm]

theorem T_apply {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (p : Fin n → ZMod 2) (l : Fin s) :
    T c p l = ∑ x, p x * c x l := rfl

theorem mem_K {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (p : Fin n → ZMod 2) :
    p ∈ LinearMap.ker (T c) ↔ ∀ l, ∑ x, p x * c x l = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h l
    have := congrFun h l
    rwa [T_apply] at this
  · intro h; funext l; rw [T_apply]; exact h l

theorem sep {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (p : Fin n → ZMod 2) (hp : p ∉ W) :
    ∃ a : Fin n → ZMod 2, (∀ q ∈ W, ∑ x, a x * q x = 0) ∧ ∑ x, a x * p x ≠ 0 := by
  obtain ⟨f, hf, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have key : ∀ q : Fin n → ZMod 2,
      f q = ∑ x, f (fun j => if x = j then 1 else 0) * q x := by
    intro q
    rw [LinearMap.pi_apply_eq_sum_univ f q]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [smul_eq_mul, mul_comm]
  refine ⟨fun x => f (fun j => if x = j then 1 else 0), ?_, ?_⟩
  · intro q hq
    have h0 : f q ∈ W.map f := Submodule.mem_map_of_mem hq
    rw [hW, Submodule.mem_bot] at h0
    rw [← key q]; exact h0
  · rw [← key p]; exact hf

theorem finrank_K {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hsurj : LinearMap.range (T c) = ⊤) :
    Module.finrank (ZMod 2) (LinearMap.ker (T c)) + s = n := by
  have h := LinearMap.finrank_range_add_finrank_ker (T c)
  rw [hsurj] at h
  simp at h
  omega

def Feas {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (h a budget : ℕ) : Prop :=
  ∃ P : Fin h → Finset (Fin n), (∀ j, (P j).card ≤ a) ∧ (∑ j, (P j).card) ≤ budget ∧
    (∀ j, ind (P j) ∈ LinearMap.ker (T c)) ∧
    LinearMap.ker (T c) ≤ Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1})

theorem Feas_mono {n s : ℕ} {c : Fin n → Fin s → ZMod 2} {R a a' b b' h : ℕ}
    (hF : Feas c R a b) (hh : R ≤ h) (ha : a ≤ a') (hb : b ≤ b') : Feas c h a' b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨P, h1, h2, h3, h4⟩ := hF
  refine ⟨Fin.addCases P (fun _ => ∅), ?_, ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left]; exact (h1 i).trans ha
    · simp only [Fin.addCases_right, Finset.card_empty]; exact Nat.zero_le _
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Finset.card_empty, add_zero,
      Finset.sum_const_zero]
    omega
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [Fin.addCases_left]; exact h3 i
    · simp only [Fin.addCases_right, ind_empty]; exact Submodule.zero_mem _
  · refine h4.trans (Submodule.span_mono ?_)
    rintro x (⟨j, rfl⟩ | hx)
    · exact Or.inl ⟨Fin.castAdd d j, by simp only [Fin.addCases_left]⟩
    · exact Or.inr hx

theorem feas_of_Q {n s : ℕ} (c : Fin n → Fin s → ZMod 2) {R : ℕ} (Q : Fin R → (Fin n → ZMod 2))
    (a b : ℕ) (hQK : ∀ j, Q j ∈ LinearMap.ker (T c)) (ha : ∀ j, (supp (Q j)).card ≤ a)
    (hb : ∑ j, (supp (Q j)).card ≤ b)
    (hK : LinearMap.ker (T c) ≤ Submodule.span (ZMod 2) (Set.range Q ∪ {1})) : Feas c R a b := by
  refine ⟨fun j => supp (Q j), ha, hb, fun j => ?_, ?_⟩
  · rw [ind_supp]; exact hQK j
  · simp only [ind_supp]; exact hK

theorem extract {n s : ℕ} (K : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) K + s = n)
    (h1 : (1 : Fin n → ZMod 2) ∈ K) (hn : 0 < n) (S : Set (Fin n → ZMod 2))
    (hS : S ⊆ K) (hK : K ≤ Submodule.span (ZMod 2) S) :
    ∃ Q : Fin (n - s - 1) → (Fin n → ZMod 2), Function.Injective Q ∧ (∀ j, Q j ∈ S) ∧
      K ≤ Submodule.span (ZMod 2) (Set.range Q ∪ {1}) := by
  classical
  have h1ne : (1 : Fin n → ZMod 2) ≠ 0 := by
    intro h; have := congrFun h ⟨0, hn⟩; simp at this
  have hs : LinearIndepOn (ZMod 2) id ({1} : Set (Fin n → ZMod 2)) := by
    rw [linearIndepOn_singleton_iff]; exact h1ne
  obtain ⟨b, hbt, hsb, htb, hb⟩ :=
    exists_linearIndepOn_id_extension hs (Set.subset_union_right (s := S))
  have hspan : Submodule.span (ZMod 2) b = K := by
    apply le_antisymm
    · rw [Submodule.span_le]; intro x hx
      rcases hbt hx with h | h
      · exact hS h
      · rw [Set.mem_singleton_iff] at h; rw [h]; exact h1
    · exact hK.trans (Submodule.span_le.2 (fun x hx => htb (Or.inl hx)))
  have hfin : b.Finite := Set.toFinite b
  have hcard : hfin.toFinset.card = n - s := by
    have h2 := finrank_span_set_eq_ncard hb
    rw [hspan, Set.ncard_eq_toFinset_card b hfin] at h2
    omega
  have h1b : (1 : Fin n → ZMod 2) ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]; exact hsb rfl
  have hcard' : (hfin.toFinset.erase 1).card = n - s - 1 := by
    rw [Finset.card_erase_of_mem h1b, hcard]
  let e := Finset.equivFinOfCardEq hcard'
  refine ⟨fun j => ((e.symm j : {x // x ∈ hfin.toFinset.erase 1}) : Fin n → ZMod 2), ?_, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro j
    have hm := (e.symm j).2
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hm
    rcases hbt hm.2 with h | h
    · exact h
    · exact absurd h hm.1
  · rw [← hspan, Submodule.span_le]
    intro x hx
    apply Submodule.subset_span
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · left
      have hm : x ∈ hfin.toFinset.erase 1 := by
        rw [Finset.mem_erase, Set.Finite.mem_toFinset]; exact ⟨hx1, hx⟩
      exact ⟨e ⟨x, hm⟩, by simp⟩

theorem lb {n s : ℕ} (c : Fin n → Fin s → ZMod 2)
    (hdim : Module.finrank (ZMod 2) (LinearMap.ker (T c)) + s = n) {h : ℕ}
    (P : Fin h → Finset (Fin n))
    (hK : LinearMap.ker (T c) ≤
      Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1})) :
    n - s ≤ (Finset.univ.filter (fun j => P j ≠ ∅)).card + 1 := by
  classical
  let Sf : Finset (Fin n → ZMod 2) :=
    insert 1 ((Finset.univ.filter (fun j => P j ≠ ∅)).image (fun j => ind (P j)))
  have hsub : Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1}) ≤
      Submodule.span (ZMod 2) (Sf : Set (Fin n → ZMod 2)) := by
    rw [Submodule.span_le]
    rintro x (⟨j, rfl⟩ | hx)
    · by_cases hj : P j = ∅
      · simp only [hj, ind_empty]; exact Submodule.zero_mem _
      · apply Submodule.subset_span
        simp only [Sf, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨j, hj, rfl⟩
    · apply Submodule.subset_span
      rw [Set.mem_singleton_iff] at hx
      simp [Sf, hx]
  have h1 := Submodule.finrank_mono (hK.trans hsub)
  have h2 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Sf : Set (Fin n → ZMod 2))) ≤
      Sf.card := finrank_span_finset_le_card Sf
  have h3 : Sf.card ≤ (Finset.univ.filter (fun j => P j ≠ ∅)).card + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := Finset.univ.filter (fun j => P j ≠ ∅))
      (f := fun j => ind (P j))
    omega
  omega

theorem swapB {n : ℕ} (σ : Equiv.Perm (Fin n)) (u p : Fin n → ZMod 2) :
    ∑ x, u x * (p x + p (σ x)) = ∑ x, (u x + u (σ.symm x)) * p x := by
  have h := Equiv.sum_comp σ (fun x => u (σ.symm x) * p x)
  simp only [Equiv.symm_apply_apply] at h
  simp only [mul_add, add_mul, Finset.sum_add_distrib, h]

def cOf {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    Fin n → Fin s → ZMod 2 :=
  fun x l => ind (F x) l + ind (F (σ.symm x)) l

theorem key_id {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s))
    (u p : Fin n → ZMod 2) (w : Fin s → ZMod 2) (β : ZMod 2)
    (hu : ∀ x, u x = ∑ l, ind (F x) l * w l + β) :
    ∑ x, u x * (p x + p (σ x)) = ∑ l, T (cOf σ F) p l * w l := by
  rw [swapB]
  have h1 : ∀ x, u x + u (σ.symm x) = ∑ l, cOf σ F x l * w l := by
    intro x
    rw [hu x, hu (σ.symm x)]
    have : (∑ l, ind (F x) l * w l + β) + (∑ l, ind (F (σ.symm x)) l * w l + β)
        = (∑ l, ind (F x) l * w l + ∑ l, ind (F (σ.symm x)) l * w l) + (β + β) := by ring
    rw [this, z2_add_self, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [cOf]; ring
  simp only [h1]
  show _ = ∑ l, (∑ x, p x * cOf σ F x l) * w l
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun x _ => by ring))

theorem test_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (U P : Finset (Fin n)) :
    ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2) ↔
      ∑ x, ind U x * (ind P x + ind P (σ x)) = 0 := by
  rw [← ZMod.natCast_eq_natCast_iff', card_cast, card_cast, z2_eq_iff, swapB]
  have h2 : ∀ x, ind (U.image (fun x => σ x) ∩ P) x = ind U (σ.symm x) * ind P x := by
    intro x
    rw [ind_inter]
    congr 1
    unfold ind
    have : x ∈ U.image (fun x => σ x) ↔ σ.symm x ∈ U := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro h; exact ⟨σ.symm x, h, by simp⟩
    simp only [this]
  simp only [h2, ind_inter, ← Finset.sum_add_distrib, add_mul]

theorem aff_iff {n s : ℕ} (F : Fin n → Finset (Fin s)) (U : Finset (Fin n))
    (v : Finset (Fin s)) (b : Fin 2) :
    (∀ x : Fin n, x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔
      ∀ x, ind U x = ∑ l, ind (F x) l * ind v l + ((b.val : ℕ) : ZMod 2) := by
  refine forall_congr' (fun x => ?_)
  rw [ind_eq_iff, nat_mod_two, Nat.cast_add, card_cast]
  simp only [ind_inter]

theorem aff_iff' {n s : ℕ} (F : Fin n → Finset (Fin s)) (U : Finset (Fin n)) :
    (∃ (v : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
        x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔
      ∃ (w : Fin s → ZMod 2) (β : ZMod 2), ∀ x, ind U x = ∑ l, ind (F x) l * w l + β := by
  constructor
  · rintro ⟨v, b, h⟩
    exact ⟨ind v, ((b.val : ℕ) : ZMod 2), (aff_iff F U v b).1 h⟩
  · rintro ⟨w, β, h⟩
    refine ⟨supp w, ⟨ZMod.val β, ZMod.val_lt β⟩, (aff_iff F U _ _).2 ?_⟩
    simpa [ind_supp, ZMod.natCast_zmod_val] using h

theorem const_of_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (u : Fin n → ZMod 2) (hu : ∀ x, u (σ x) = u x) (x y : Fin n) : u x = u y := by
  obtain ⟨j, rfl⟩ := hσ x y
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hu]; exact ih

theorem bridge {n s : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hn : 0 < n)
    (F : Fin n → Finset (Fin s)) {h : ℕ} (P : Fin h → Finset (Fin n)) :
    (∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (v : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔
    ((∀ j, ind (P j) ∈ LinearMap.ker (T (cOf σ F))) ∧
      LinearMap.ker (T (cOf σ F)) ≤
        Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1})) := by
  have hU : (∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (v : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔
      (∀ u : Fin n → ZMod 2, (∀ j, ∑ x, u x * (ind (P j) x + ind (P j) (σ x)) = 0) ↔
        ∃ (w : Fin s → ZMod 2) (β : ZMod 2), ∀ x, u x = ∑ l, ind (F x) l * w l + β) := by
    constructor
    · intro H u
      have := H (supp u)
      simp only [test_iff, aff_iff', ind_supp] at this
      exact this
    · intro H U
      simp only [test_iff, aff_iff']
      exact H (ind U)
  rw [hU]
  constructor
  · intro H
    refine ⟨fun j => ?_, ?_⟩
    · rw [LinearMap.mem_ker]; funext l
      have hw := (H (fun x => ∑ l', ind (F x) l' * (Pi.single l 1 : Fin s → ZMod 2) l' + 0)).2
        ⟨Pi.single l 1, 0, fun x => rfl⟩ j
      rw [key_id σ F _ _ (Pi.single l 1) 0 (fun x => rfl)] at hw
      simpa [Pi.single_apply] using hw
    · intro p hp
      have hmem : Dl σ p ∈
          Submodule.span (ZMod 2) (Set.range (fun j => Dl σ (ind (P j)))) := by
        by_contra hnot
        obtain ⟨a, ha1, ha2⟩ := sep _ _ hnot
        have hall : ∀ j, ∑ x, a x * (ind (P j) x + ind (P j) (σ x)) = 0 := fun j =>
          ha1 _ (Submodule.subset_span ⟨j, rfl⟩)
        obtain ⟨w, β, hwβ⟩ := (H a).1 hall
        apply ha2
        have h5 := key_id σ F a p w β hwβ
        rw [LinearMap.mem_ker] at hp
        rw [hp] at h5
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h5
        exact h5
      have hrange : Set.range (fun j => Dl σ (ind (P j))) =
          (Dl σ) '' Set.range (fun j => ind (P j)) := by
        rw [← Set.range_comp]; rfl
      rw [hrange, ← Submodule.map_span] at hmem
      obtain ⟨q, hq, hqp⟩ := hmem
      have hinv : ∀ x, (p + q) (σ x) = (p + q) x := by
        intro x
        have h6 : q x + q (σ x) = p x + p (σ x) := congrFun hqp x
        simp only [Pi.add_apply]
        revert h6
        generalize p x = a1; generalize p (σ x) = a2
        generalize q x = a3; generalize q (σ x) = a4
        revert a1 a2 a3 a4; decide
      have hconst := const_of_inv σ hσ (p + q) hinv
      have hq' : q ∈ Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1}) :=
        Submodule.span_mono Set.subset_union_left hq
      rcases z2_cases ((p + q) ⟨0, hn⟩) with h0 | h0
      · have hpq : p = q := by
          funext x
          have h7 := hconst x ⟨0, hn⟩
          rw [h0] at h7
          exact (z2_eq_iff _ _).2 h7
        rw [hpq]; exact hq'
      · have hpq : p = q + 1 := by
          funext x
          have h7 := hconst x ⟨0, hn⟩
          rw [h0] at h7
          simp only [Pi.add_apply, Pi.one_apply] at h7 ⊢
          revert h7
          generalize p x = a1; generalize q x = a3
          revert a1 a3; decide
        rw [hpq]
        exact Submodule.add_mem _ hq' (Submodule.subset_span (Or.inr rfl))
  · rintro ⟨h1, h2⟩ u
    constructor
    · intro hall
      have hK : ∀ p ∈ LinearMap.ker (T (cOf σ F)),
          ∑ x, (u x + u (σ.symm x)) * p x = 0 := by
        intro p hp
        have hle : Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1}) ≤
            LinearMap.ker ((dotL u).comp (Dl σ)) := by
          rw [Submodule.span_le]
          rintro q (⟨j, rfl⟩ | hq)
          · exact hall j
          · rw [Set.mem_singleton_iff] at hq; subst hq
            show ∑ x, u x * ((1 : ZMod 2) + 1) = 0
            simp [z2_add_self]
        have h8 : ∑ x, u x * (p x + p (σ x)) = 0 := hle (h2 hp)
        rw [← swapB]; exact h8
      have hmem : (fun x => u x + u (σ.symm x)) ∈ LinearMap.range (Tt (cOf σ F)) := by
        by_contra hnot
        obtain ⟨a, ha1, ha2⟩ := sep _ _ hnot
        have haK : a ∈ LinearMap.ker (T (cOf σ F)) := by
          rw [mem_K]; intro l
          have h9 := ha1 _ (LinearMap.mem_range_self (Tt (cOf σ F)) (Pi.single l 1))
          simpa [Tt, Pi.single_apply] using h9
        apply ha2
        have h10 := hK a haK
        rw [← h10]
        exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)
      obtain ⟨w, hw⟩ := hmem
      have hw' : ∀ x, ∑ l, cOf σ F x l * w l = u x + u (σ.symm x) := fun x => congrFun hw x
      have hinv : ∀ x, (fun x => u x + ∑ l, ind (F x) l * w l) (σ x)
          = (fun x => u x + ∑ l, ind (F x) l * w l) x := by
        intro x
        have h3 := hw' (σ x)
        simp only [cOf, Equiv.symm_apply_apply, add_mul, Finset.sum_add_distrib] at h3
        show u (σ x) + ∑ l, ind (F (σ x)) l * w l = u x + ∑ l, ind (F x) l * w l
        revert h3
        generalize u (σ x) = a1; generalize u x = a2
        generalize ∑ l, ind (F (σ x)) l * w l = a3
        generalize ∑ l, ind (F x) l * w l = a4
        revert a1 a2 a3 a4; decide
      have hconst := const_of_inv σ hσ (fun x => u x + ∑ l, ind (F x) l * w l) hinv
      refine ⟨w, u ⟨0, hn⟩ + ∑ l, ind (F ⟨0, hn⟩) l * w l, fun x => ?_⟩
      have h11 : u x + ∑ l, ind (F x) l * w l
          = u ⟨0, hn⟩ + ∑ l, ind (F ⟨0, hn⟩) l * w l := hconst x ⟨0, hn⟩
      revert h11
      generalize u x = a1; generalize ∑ l, ind (F x) l * w l = a2
      generalize u ⟨0, hn⟩ + ∑ l, ind (F ⟨0, hn⟩) l * w l = a3
      revert a1 a2 a3; decide
    · rintro ⟨w, β, hwβ⟩ j
      rw [key_id σ F u _ w β hwβ]
      have h12 := h1 j
      rw [LinearMap.mem_ker] at h12
      rw [h12]; simp

def ev {α : Type} [DecidableEq α] (k : α) : α → ZMod 2 := fun l => if l = k then 1 else 0

theorem ev_self {α : Type} [DecidableEq α] (k : α) : ev k k = 1 := by simp [ev]

theorem ev_ne {α : Type} [DecidableEq α] {k l : α} (h : l ≠ k) : ev k l = 0 := by simp [ev, h]

theorem supp_ind {α : Type} [DecidableEq α] [Fintype α] (A : Finset α) : supp (ind A) = A := by
  ext x; simp [mem_supp, ind]

def pairS {n s : ℕ} (c : Fin n → Fin s → ZMod 2) : Set (Fin n → ZMod 2) :=
  {p | ∃ x y, x ≠ y ∧ c x = c y ∧ p = ev x + ev y}

theorem sum_ev_mul {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (x : Fin n) (l : Fin s) :
    ∑ z, ev x z * c z l = c x l := by simp [ev]

theorem pair_mem_K {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (x y : Fin n)
    (h : c x = c y) : ev x + ev y ∈ LinearMap.ker (T c) := by
  rw [mem_K]; intro l
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, sum_ev_mul, h]
  exact z2_add_self _

theorem supp_pair_card {n : ℕ} (x y : Fin n) (hxy : x ≠ y) :
    (supp (ev x + ev y)).card = 2 := by
  have : supp (ev x + ev y) = {x, y} := by
    ext z
    rw [mem_supp, Finset.mem_insert, Finset.mem_singleton, Pi.add_apply]
    by_cases h1 : z = x
    · subst h1
      rw [ev_self, ev_ne hxy]; simp
    · by_cases h2 : z = y
      · subst h2
        rw [ev_self, ev_ne h1]; simp [h1]
      · rw [ev_ne h1, ev_ne h2]; simp [h1, h2]
  rw [this, Finset.card_pair hxy]

theorem exists_other {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (p : Fin n → ZMod 2)
    (hp : p ∈ LinearMap.ker (T c)) (x : Fin n) (hx : p x = 1) (k : Fin s) (hk : c x k = 1) :
    ∃ y, y ≠ x ∧ p y = 1 ∧ c y k = 1 := by
  by_contra hno
  have hpk := (mem_K c p).1 hp k
  have h1 : ∑ z, p z * c z k = 1 := by
    rw [Finset.sum_eq_single x]
    · rw [hx, hk, mul_one]
    · intro z _ hzx
      rcases z2_cases (p z) with h | h
      · rw [h, zero_mul]
      · rcases z2_cases (c z k) with h' | h'
        · rw [h', mul_zero]
        · exact absurd ⟨z, hzx, h, h'⟩ hno
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [h1] at hpk; exact one_ne_zero hpk

theorem add_cancel2 {n : ℕ} (p q : Fin n → ZMod 2) : p = (p + q) + q := by
  funext z
  simp only [Pi.add_apply]
  generalize p z = a; generalize q z = b
  revert a b; decide

theorem pair_span {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (Q : Finset (Fin n))
    (hunit : ∀ x, x ∉ Q → ∃ k, c x = ev k) :
    ∀ m : ℕ, ∀ p : Fin n → ZMod 2, p ∈ LinearMap.ker (T c) → (∀ x ∈ Q, p x = 0) →
      (supp p).card ≤ m → p ∈ Submodule.span (ZMod 2) (pairS c) := by
  intro m
  induction m with
  | zero =>
    intro p _ _ hm
    have hp0 : p = 0 := by
      funext x
      rcases z2_cases (p x) with h | h
      · exact h
      · have := Finset.card_pos.2 ⟨x, (mem_supp p x).2 h⟩
        omega
    rw [hp0]; exact Submodule.zero_mem _
  | succ m ih =>
    intro p hp hQ hm
    by_cases h0 : ∃ x, p x = 1
    swap
    · have hp0 : p = 0 := by
        funext x
        rcases z2_cases (p x) with h | h
        · exact h
        · exact absurd ⟨x, h⟩ h0
      rw [hp0]; exact Submodule.zero_mem _
    obtain ⟨x, hx⟩ := h0
    have hxQ : x ∉ Q := fun h => by
      have h5 := hQ x h; rw [hx] at h5; exact one_ne_zero h5
    obtain ⟨k, hk⟩ := hunit x hxQ
    obtain ⟨y, hyx, hpy, hcy⟩ := exists_other c p hp x hx k (by rw [hk]; exact ev_self k)
    have hyQ : y ∉ Q := fun h => by
      have h5 := hQ y h; rw [hpy] at h5; exact one_ne_zero h5
    obtain ⟨k', hk'⟩ := hunit y hyQ
    have hkk : k = k' := by
      rw [hk'] at hcy
      simpa [ev] using hcy
    have hcxy : c x = c y := by rw [hk, hk', hkk]
    have hpair : (ev x + ev y : Fin n → ZMod 2) ∈ pairS c := ⟨x, y, hyx.symm, hcxy, rfl⟩
    have hp' : p + (ev x + ev y) ∈ Submodule.span (ZMod 2) (pairS c) := by
      apply ih
      · exact Submodule.add_mem _ hp (pair_mem_K c x y hcxy)
      · intro z hz
        have hzx : z ≠ x := fun h => hxQ (h ▸ hz)
        have hzy : z ≠ y := fun h => hyQ (h ▸ hz)
        rw [Pi.add_apply, Pi.add_apply, ev_ne hzx, ev_ne hzy, hQ z hz]; decide
      · have hsub : supp (p + (ev x + ev y)) ⊆ (supp p).erase x := by
          intro z hz
          rw [mem_supp, Pi.add_apply, Pi.add_apply] at hz
          rw [Finset.mem_erase, mem_supp]
          by_cases hzx : z = x
          · subst hzx
            rw [hx, ev_self, ev_ne hyx.symm] at hz
            exact absurd hz (by decide)
          · by_cases hzy : z = y
            · subst hzy
              rw [hpy, ev_self, ev_ne hzx] at hz
              exact absurd hz (by decide)
            · rw [ev_ne hzx, ev_ne hzy, add_zero, add_zero] at hz
              exact ⟨hzx, hz⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ((mem_supp p x).2 hx)] at hcard
        omega
    rw [add_cancel2 p (ev x + ev y)]
    exact Submodule.add_mem _ hp' (Submodule.subset_span hpair)

theorem two_le_card {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hc : ∀ x, c x ≠ 0)
    (A : Finset (Fin n)) (hA : ind A ∈ LinearMap.ker (T c)) (hne : A ≠ ∅) : 2 ≤ A.card := by
  by_contra hlt
  have h1 : A.card = 1 := by
    have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne); omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h1
  apply hc x
  funext l
  have := (mem_K c _).1 hA l
  simpa [ind] using this

theorem lower_common {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hc : ∀ x, c x ≠ 0)
    (hdim : Module.finrank (ZMod 2) (LinearMap.ker (T c)) + s = n) {h : ℕ}
    (P : Fin h → Finset (Fin n))
    (h3 : ∀ j, ind (P j) ∈ LinearMap.ker (T c))
    (h4 : LinearMap.ker (T c) ≤
      Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1})) :
    n - s - 1 ≤ (Finset.univ.filter (fun j => P j ≠ ∅)).card ∧
    (Finset.univ.filter (fun j => P j ≠ ∅)).card ≤ h ∧
    (∀ j ∈ Finset.univ.filter (fun j => P j ≠ ∅), 2 ≤ (P j).card) := by
  refine ⟨?_, ?_, ?_⟩
  · have := lb c hdim P h4; omega
  · have := Finset.card_filter_le (Finset.univ : Finset (Fin h)) (fun j => P j ≠ ∅)
    simpa using this
  · intro j hj; rw [Finset.mem_filter] at hj; exact two_le_card c hc _ (h3 j) hj.2

theorem thmB {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hn : 0 < n) (hR : 1 ≤ n - s - 1)
    (hsurj : LinearMap.range (T c) = ⊤) (h1 : (1 : Fin n → ZMod 2) ∈ LinearMap.ker (T c))
    (hunit : ∀ x, ∃ k, c x = ev k) (h a budget : ℕ) :
    Feas c h a budget ↔ n - s - 1 ≤ h ∧ 2 ≤ a ∧ 2 * (n - s - 1) ≤ budget := by
  have hdim := finrank_K c hsurj
  have hc : ∀ x, c x ≠ 0 := by
    intro x hx; obtain ⟨k, hk⟩ := hunit x
    have h5 := congrFun (hk.symm.trans hx) k
    rw [ev_self] at h5; exact one_ne_zero h5
  constructor
  · rintro ⟨P, hP1, hP2, hP3, hP4⟩
    obtain ⟨hJ1, hJ2, hJ3⟩ := lower_common c hc hdim P hP3 hP4
    have hsum : (Finset.univ.filter (fun j => P j ≠ ∅)).card * 2 ≤ ∑ j, (P j).card := by
      calc (Finset.univ.filter (fun j => P j ≠ ∅)).card * 2
          = (Finset.univ.filter (fun j => P j ≠ ∅)).card • 2 := by rw [smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter (fun j => P j ≠ ∅), (P j).card :=
            Finset.card_nsmul_le_sum _ _ _ hJ3
        _ ≤ ∑ j, (P j).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    refine ⟨by omega, ?_, by omega⟩
    have hpos : 0 < (Finset.univ.filter (fun j => P j ≠ ∅)).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
    exact (hJ3 j hj).trans (hP1 j)
  · rintro ⟨hh, ha, hb⟩
    obtain ⟨Q, -, hQS, hQK⟩ := extract (LinearMap.ker (T c)) hdim h1 hn (pairS c)
      (fun p hp => by obtain ⟨x, y, hxy, hcxy, rfl⟩ := hp; exact pair_mem_K c x y hcxy)
      (fun p hp => pair_span c ∅ (fun x _ => hunit x) _ p hp
        (fun x hx => by simp at hx) le_rfl)
    have hcard : ∀ j, (supp (Q j)).card = 2 := by
      intro j; obtain ⟨x, y, hxy, -, hq⟩ := hQS j; rw [hq]; exact supp_pair_card x y hxy
    have hF : Feas c (n - s - 1) 2 (2 * (n - s - 1)) := by
      refine feas_of_Q c Q _ _ (fun j => ?_) (fun j => (hcard j).le) ?_ hQK
      · obtain ⟨x, y, hxy, hcxy, hq⟩ := hQS j; rw [hq]; exact pair_mem_K c x y hcxy
      · have h5 : ∑ j, (supp (Q j)).card = ∑ _j : Fin (n - s - 1), 2 :=
          Finset.sum_congr rfl (fun j _ => hcard j)
        rw [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
    exact Feas_mono hF hh ha hb

theorem big_card {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (A : Finset (Fin n))
    (hA : ind A ∈ LinearMap.ker (T c))
    (q : Fin n) (hqA : q ∈ A) (hcq : c q = 1)
    (hunit : ∀ x ∈ A, x ≠ q → ∃ k, c x = ev k) : s + 1 ≤ A.card := by
  have hex : ∀ k : Fin s, ∃ y, y ≠ q ∧ y ∈ A ∧ c y = ev k := by
    intro k
    obtain ⟨y, hyq, hy1, hyk⟩ := exists_other c (ind A) hA q (by simp [ind, hqA]) k
      (by rw [hcq]; rfl)
    have hyA : y ∈ A := by
      by_contra hnot; simp [ind, hnot] at hy1
    obtain ⟨k', hk'⟩ := hunit y hyA hyq
    rw [hk'] at hyk
    have hkk : k = k' := by simpa [ev] using hyk
    exact ⟨y, hyq, hyA, by rw [hk', hkk]⟩
  choose z hz1 hz2 hz3 using hex
  have hzinj : Function.Injective z := by
    intro k k' hkk
    have h5 : (ev k : Fin s → ZMod 2) = ev k' := by rw [← hz3 k, ← hz3 k', hkk]
    have h6 := congrFun h5 k
    simpa [ev] using h6
  have hsub : Finset.univ.image z ⊆ A.erase q := by
    intro x hx; obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_erase.2 ⟨hz1 k, hz2 k⟩
  have h7 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hzinj, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem hqA] at h7
  have := Finset.card_pos.2 ⟨q, hqA⟩
  omega

theorem thmC {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hn : 0 < n) (hs : 0 < s)
    (hR : 1 ≤ n - s - 1)
    (hsurj : LinearMap.range (T c) = ⊤) (h1 : (1 : Fin n → ZMod 2) ∈ LinearMap.ker (T c))
    (q1 q2 : Fin n) (hq : q1 ≠ q2) (hc1 : c q1 = 1) (hc2 : c q2 = 1)
    (hunit : ∀ x, x ≠ q1 → x ≠ q2 → ∃ k, c x = ev k)
    (hpos : ∀ k, ∃ x, x ≠ q1 ∧ x ≠ q2 ∧ c x = ev k) (h a budget : ℕ) :
    Feas c h a budget ↔ n - s - 1 ≤ h ∧ s + 1 ≤ a ∧ 2 * (n - s - 1) + s - 1 ≤ budget := by
  have hdim := finrank_K c hsurj
  have hone : (1 : Fin s → ZMod 2) ≠ 0 := by
    intro h0; have h5 := congrFun h0 ⟨0, hs⟩
    exact one_ne_zero h5
  have hc : ∀ x, c x ≠ 0 := by
    intro x hx
    by_cases hx1 : x = q1
    · rw [hx1, hc1] at hx; exact hone hx
    · by_cases hx2 : x = q2
      · rw [hx2, hc2] at hx; exact hone hx
      · obtain ⟨k, hk⟩ := hunit x hx1 hx2
        have h5 := congrFun (hk.symm.trans hx) k
        rw [ev_self] at h5; exact one_ne_zero h5
  choose z hz1 hz2 hz3 using hpos
  have hzinj : Function.Injective z := by
    intro k k' hkk
    have h5 : (ev k : Fin s → ZMod 2) = ev k' := by rw [← hz3 k, ← hz3 k', hkk]
    have h6 := congrFun h5 k
    simpa [ev] using h6
  obtain ⟨Ps, hPsdef⟩ : ∃ Ps : Finset (Fin n), Ps = insert q1 (Finset.univ.image z) := ⟨_, rfl⟩
  have hq1z : q1 ∉ Finset.univ.image z := by
    intro hmem; obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hmem; exact hz1 k hk
  have hq1Ps : q1 ∈ Ps := by rw [hPsdef]; exact Finset.mem_insert_self _ _
  have hq2Ps : q2 ∉ Ps := by
    intro hmem
    rw [hPsdef] at hmem
    rcases Finset.mem_insert.1 hmem with h5 | h5
    · exact hq h5.symm
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h5; exact hz2 k hk
  have hPscard : Ps.card = s + 1 := by
    rw [hPsdef, Finset.card_insert_of_notMem hq1z, Finset.card_image_of_injective _ hzinj,
      Finset.card_univ, Fintype.card_fin]
  have hPsK : ind Ps ∈ LinearMap.ker (T c) := by
    rw [mem_K]; intro l
    have h5 : ∑ x, ind Ps x * c x l = ∑ x ∈ Ps, c x l := by
      unfold ind
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h5, hPsdef, Finset.sum_insert hq1z, Finset.sum_image (fun a _ b _ hab => hzinj hab), hc1]
    simp only [hz3, Pi.one_apply]
    have h6 : ∑ k, ev k l = 1 := by simp [ev]
    rw [h6]; decide
  have hPs1 : ind Ps q1 = 1 := by unfold ind; rw [if_pos hq1Ps]
  have hPs2 : ind Ps q2 = 0 := by unfold ind; rw [if_neg hq2Ps]
  have hc12 : c q1 = c q2 := hc1.trans hc2.symm
  have hSK : ∀ p ∈ pairS c ∪ {ind Ps}, p ∈ LinearMap.ker (T c) := by
    rintro p (hp | hp)
    · obtain ⟨x, y, hxy, hcxy, rfl⟩ := hp; exact pair_mem_K c x y hcxy
    · rw [Set.mem_singleton_iff] at hp; rw [hp]; exact hPsK
  have hunitQ : ∀ x, x ∉ ({q1, q2} : Finset (Fin n)) → ∃ k, c x = ev k := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact hunit x hx.1 hx.2
  have claim1 : ∀ p ∈ LinearMap.ker (T c), p q1 = 0 → p q2 = 0 →
      p ∈ Submodule.span (ZMod 2) (pairS c ∪ {ind Ps}) := by
    intro p hp h5 h6
    refine Submodule.span_mono Set.subset_union_left
      (pair_span c {q1, q2} hunitQ _ p hp ?_ le_rfl)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h5
    · exact h6
  have hpvK : ev q1 + ev q2 ∈ LinearMap.ker (T c) := pair_mem_K c q1 q2 hc12
  have claim2 : ∀ p ∈ LinearMap.ker (T c), p q1 = p q2 →
      p ∈ Submodule.span (ZMod 2) (pairS c ∪ {ind Ps}) := by
    intro p hp h5
    rcases z2_cases (p q1) with h6 | h6
    · exact claim1 p hp h6 (h5 ▸ h6)
    · have h7 : p + (ev q1 + ev q2) ∈ Submodule.span (ZMod 2) (pairS c ∪ {ind Ps}) := by
        apply claim1 _ (Submodule.add_mem _ hp hpvK)
        · show p q1 + (ev q1 q1 + ev q2 q1) = 0
          rw [h6, ev_self, ev_ne hq]; decide
        · show p q2 + (ev q1 q2 + ev q2 q2) = 0
          rw [← h5, h6, ev_self, ev_ne hq.symm]; decide
      rw [add_cancel2 p (ev q1 + ev q2)]
      exact Submodule.add_mem _ h7 (Submodule.subset_span (Or.inl ⟨q1, q2, hq, hc12, rfl⟩))
  have claim3 : ∀ p ∈ LinearMap.ker (T c),
      p ∈ Submodule.span (ZMod 2) (pairS c ∪ {ind Ps}) := by
    intro p hp
    by_cases h5 : p q1 = p q2
    · exact claim2 p hp h5
    · have h7 : p + ind Ps ∈ Submodule.span (ZMod 2) (pairS c ∪ {ind Ps}) := by
        apply claim2 _ (Submodule.add_mem _ hp hPsK)
        show p q1 + ind Ps q1 = p q2 + ind Ps q2
        rw [hPs1, hPs2]
        revert h5; generalize p q1 = a; generalize p q2 = b; revert a b; decide
      rw [add_cancel2 p (ind Ps)]
      exact Submodule.add_mem _ h7 (Submodule.subset_span (Or.inr rfl))
  constructor
  · rintro ⟨P, hP1, hP2, hP3, hP4⟩
    obtain ⟨hJ1, hJ2, hJ3⟩ := lower_common c hc hdim P hP3 hP4
    have hj0 : ∃ j0, ind (P j0) q1 + ind (P j0) q2 = 1 := by
      by_contra hno
      have hle : Submodule.span (ZMod 2) (Set.range (fun j => ind (P j)) ∪ {1}) ≤
          LinearMap.ker ((LinearMap.proj q1 : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
            + LinearMap.proj q2) := by
        rw [Submodule.span_le]
        rintro p (⟨j, rfl⟩ | hp)
        · show ind (P j) q1 + ind (P j) q2 = 0
          rcases z2_cases (ind (P j) q1 + ind (P j) q2) with h5 | h5
          · exact h5
          · exact absurd ⟨j, h5⟩ hno
        · rw [Set.mem_singleton_iff] at hp; rw [hp]
          show (1 : ZMod 2) + 1 = 0
          decide
      have h5 : ind Ps q1 + ind Ps q2 = 0 := hle (hP4 hPsK)
      rw [hPs1, hPs2] at h5; exact absurd h5 (by decide)
    obtain ⟨j0, hj0⟩ := hj0
    have hbig : s + 1 ≤ (P j0).card := by
      by_cases hm1 : q1 ∈ P j0 <;> by_cases hm2 : q2 ∈ P j0
      · unfold ind at hj0; rw [if_pos hm1, if_pos hm2] at hj0; exact absurd hj0 (by decide)
      · apply big_card c (P j0) (hP3 j0) q1 hm1 hc1
        intro x hx hxq
        exact hunit x hxq (fun h => hm2 (h ▸ hx))
      · apply big_card c (P j0) (hP3 j0) q2 hm2 hc2
        intro x hx hxq
        exact hunit x (fun h => hm1 (h ▸ hx)) hxq
      · unfold ind at hj0; rw [if_neg hm1, if_neg hm2] at hj0; exact absurd hj0 (by decide)
    have hj0J : j0 ∈ Finset.univ.filter (fun j => P j ≠ ∅) := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      intro h5; rw [h5] at hbig; simp at hbig
    have hsum : (s + 1) + ((Finset.univ.filter (fun j => P j ≠ ∅)).card - 1) * 2
        ≤ ∑ j, (P j).card := by
      have h6 : ((Finset.univ.filter (fun j => P j ≠ ∅)).erase j0).card • 2 ≤
          ∑ j ∈ (Finset.univ.filter (fun j => P j ≠ ∅)).erase j0, (P j).card :=
        Finset.card_nsmul_le_sum _ _ _ (fun j hj => hJ3 j (Finset.mem_of_mem_erase hj))
      rw [Finset.card_erase_of_mem hj0J, smul_eq_mul] at h6
      have h7 := Finset.add_sum_erase (Finset.univ.filter (fun j => P j ≠ ∅))
        (fun j => (P j).card) hj0J
      have h8 : ∑ j ∈ Finset.univ.filter (fun j => P j ≠ ∅), (P j).card ≤ ∑ j, (P j).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    refine ⟨by omega, hbig.trans (hP1 j0), by omega⟩
  · rintro ⟨hh, ha, hb⟩
    obtain ⟨Q, hQinj, hQS, hQK⟩ := extract (LinearMap.ker (T c)) hdim h1 hn
      (pairS c ∪ {ind Ps}) hSK claim3
    have hcard : ∀ j, (supp (Q j)).card ≤ 2 + (if Q j = ind Ps then s - 1 else 0) := by
      intro j
      rcases hQS j with hp | hp
      · obtain ⟨x, y, hxy, -, hq'⟩ := hp; rw [hq', supp_pair_card x y hxy]; omega
      · rw [Set.mem_singleton_iff] at hp; rw [if_pos hp, hp, supp_ind, hPscard]; omega
    have hfilt : (Finset.univ.filter (fun j => Q j = ind Ps)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      exact hQinj (hi.2.trans hj.2.symm)
    have hsum : ∑ j, (supp (Q j)).card ≤ 2 * (n - s - 1) + s - 1 := by
      calc ∑ j, (supp (Q j)).card
          ≤ ∑ j : Fin (n - s - 1), (2 + (if Q j = ind Ps then s - 1 else 0)) :=
            Finset.sum_le_sum (fun j _ => hcard j)
        _ = (n - s - 1) * 2 + (Finset.univ.filter (fun j => Q j = ind Ps)).card * (s - 1) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, Finset.sum_ite, mul_zero, add_zero]
        _ ≤ (n - s - 1) * 2 + 1 * (s - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hfilt) _
        _ = 2 * (n - s - 1) + s - 1 := by omega
    have hF : Feas c (n - s - 1) (s + 1) (2 * (n - s - 1) + s - 1) := by
      refine feas_of_Q c Q _ _ (fun j => hSK _ (hQS j)) (fun j => ?_) hsum hQK
      have h5 := hcard j
      split_ifs at h5 <;> omega
    exact Feas_mono hF hh ha hb

theorem small_span {n s : ℕ} (c : Fin n → Fin s → ZMod 2) :
    ∀ m : ℕ, ∀ p : Fin n → ZMod 2, p ∈ LinearMap.ker (T c) → (supp p).card ≤ m →
      p ∈ Submodule.span (ZMod 2)
        {p | p ∈ LinearMap.ker (T c) ∧ (supp p).card ≤ s + 1} := by
  intro m
  induction m with
  | zero => intro p hp hm; exact Submodule.subset_span ⟨hp, by omega⟩
  | succ m ih =>
    intro p hp hm
    by_cases hsmall : (supp p).card ≤ s + 1
    · exact Submodule.subset_span ⟨hp, hsmall⟩
    · obtain ⟨x0, hx0⟩ : (supp p).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨D, hD⟩ : ∃ D : Finset (Fin n), D = (supp p).erase x0 := ⟨_, rfl⟩
      have hDsub : ∀ x ∈ D, p x = 1 := by
        intro x hx; rw [hD] at hx; exact (mem_supp p x).1 (Finset.mem_of_mem_erase hx)
      have hDcard : s < D.card := by rw [hD, Finset.card_erase_of_mem hx0]; omega
      have hDm : D.card ≤ m := by rw [hD, Finset.card_erase_of_mem hx0]; omega
      have hdep : ¬ LinearIndependent (ZMod 2) (fun i : {x // x ∈ D} => c i.1) := by
        intro hli
        have h5 := hli.fintype_card_le_finrank
        simp at h5
        omega
      rw [Fintype.not_linearIndependent_iff] at hdep
      obtain ⟨g, hg0, i0, hi0⟩ := hdep
      obtain ⟨q, hqdef⟩ : ∃ q : Fin n → ZMod 2,
          q = fun x => if hx : x ∈ D then g ⟨x, hx⟩ else 0 := ⟨_, rfl⟩
      have hq_in : ∀ i : {x // x ∈ D}, q i.1 = g i := by
        intro i; rw [hqdef]; simp only [i.2, dif_pos]
      have hq_out : ∀ x, x ∉ D → q x = 0 := by
        intro x hx; rw [hqdef]; simp only [hx, dif_neg, not_false_iff]
      have hqK : q ∈ LinearMap.ker (T c) := by
        rw [mem_K]; intro l
        have h5 : ∑ x, q x * c x l = ∑ x ∈ D, q x * c x l := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro x _ hx; rw [hq_out x hx, zero_mul]
        rw [h5, ← Finset.sum_coe_sort D (fun x => q x * c x l)]
        have h6 := congrFun hg0 l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h6
        rw [← h6]
        exact Finset.sum_congr rfl (fun i _ => by rw [hq_in i])
      have hq_sub : ∀ x, q x = 1 → x ∈ D := by
        intro x hx; by_contra hnot; rw [hq_out x hnot] at hx; exact zero_ne_one hx
      obtain ⟨y, hy⟩ : ∃ x, q x = 1 := by
        refine ⟨i0.1, ?_⟩
        rw [hq_in i0]
        rcases z2_cases (g i0) with h | h
        · exact absurd h hi0
        · exact h
      have hq_card : (supp q).card ≤ m := by
        have h5 : supp q ⊆ D := fun x hx => hq_sub x ((mem_supp q x).1 hx)
        exact (Finset.card_le_card h5).trans hDm
      have hpq_card : (supp (p + q)).card ≤ m := by
        have hsub : supp (p + q) ⊆ (supp p).erase y := by
          intro x hx
          rw [mem_supp, Pi.add_apply] at hx
          rw [Finset.mem_erase, mem_supp]
          constructor
          · rintro rfl
            rw [hDsub x (hq_sub x hy), hy] at hx; exact absurd hx (by decide)
          · rcases z2_cases (p x) with h | h
            · rw [h, zero_add] at hx
              have h5 := hDsub x (hq_sub x hx)
              rw [h] at h5; exact absurd h5 (by decide)
            · exact h
        have h5 := Finset.card_le_card hsub
        have hyp : y ∈ supp p := (mem_supp p y).2 (hDsub y (hq_sub y hy))
        rw [Finset.card_erase_of_mem hyp] at h5
        omega
      have h1 := ih q hqK hq_card
      have h2 := ih (p + q) (Submodule.add_mem _ hp hqK) hpq_card
      rw [add_cancel2 p q]; exact Submodule.add_mem _ h2 h1

theorem partA {n s : ℕ} (c : Fin n → Fin s → ZMod 2) (hn : 0 < n)
    (hsurj : LinearMap.range (T c) = ⊤)
    (h1 : (1 : Fin n → ZMod 2) ∈ LinearMap.ker (T c)) :
    Feas c (n - s - 1) (s + 1) ((n - s - 1) * (s + 1)) := by
  obtain ⟨Q, -, hQS, hQK⟩ := extract (LinearMap.ker (T c)) (finrank_K c hsurj) h1 hn
    {p | p ∈ LinearMap.ker (T c) ∧ (supp p).card ≤ s + 1} (fun p hp => hp.1)
    (fun p hp => small_span c _ p hp le_rfl)
  refine feas_of_Q c Q _ _ (fun j => (hQS j).1) (fun j => (hQS j).2) ?_ hQK
  calc ∑ j, (supp (Q j)).card ≤ ∑ _j : Fin (n - s - 1), (s + 1) :=
        Finset.sum_le_sum (fun j _ => (hQS j).2)
    _ = (n - s - 1) * (s + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem one_mem_K {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) :
    (1 : Fin n → ZMod 2) ∈ LinearMap.ker (T (cOf σ F)) := by
  rw [mem_K]; intro l
  simp only [Pi.one_apply, one_mul, cOf, Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ.symm (fun x => ind (F x) l)]
  exact z2_add_self _

theorem T_surj {n s : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (F : Fin n → Finset (Fin s)) (hF : Function.Surjective F) :
    LinearMap.range (T (cOf σ F)) = ⊤ := by
  have hc : ∀ x, cOf σ F x ∈ LinearMap.range (T (cOf σ F)) := by
    intro x
    refine ⟨ev x, ?_⟩
    funext l; rw [T_apply]; exact sum_ev_mul _ x l
  have hstep : ∀ (j : ℕ) (x : Fin n),
      (fun l => ind (F (σ^[j] x)) l + ind (F x) l) ∈ LinearMap.range (T (cOf σ F)) := by
    intro j
    induction j with
    | zero =>
      intro x
      have h5 : (fun l => ind (F (σ^[0] x)) l + ind (F x) l) = 0 := by
        funext l; exact z2_add_self _
      rw [h5]; exact Submodule.zero_mem _
    | succ j ih =>
      intro x
      have h5 : (fun l => ind (F (σ^[j+1] x)) l + ind (F x) l)
          = (fun l => ind (F (σ^[j] x)) l + ind (F x) l) + cOf σ F (σ^[j+1] x) := by
        funext l
        simp only [Pi.add_apply, cOf, Function.iterate_succ_apply', Equiv.symm_apply_apply]
        generalize ind (F (σ (σ^[j] x))) l = a
        generalize ind (F (σ^[j] x)) l = b
        generalize ind (F x) l = d
        revert a b d; decide
      rw [h5]; exact Submodule.add_mem _ (ih x) (hc _)
  have hdiff : ∀ x y : Fin n,
      (fun l => ind (F y) l + ind (F x) l) ∈ LinearMap.range (T (cOf σ F)) := by
    intro x y; obtain ⟨j, rfl⟩ := hσ x y; exact hstep j x
  rw [eq_top_iff]
  intro w _
  obtain ⟨x0, hx0⟩ := hF ∅
  have hev : ∀ k : Fin s, (ev k : Fin s → ZMod 2) ∈ LinearMap.range (T (cOf σ F)) := by
    intro k
    obtain ⟨xk, hxk⟩ := hF {k}
    have h5 := hdiff x0 xk
    simp only [hxk, hx0] at h5
    convert h5 using 1
    funext l; simp [ind, ev]
  have hw : w = ∑ k, w k • (ev k : Fin s → ZMod 2) := by
    funext l; simp [Finset.sum_apply, ev]
  rw [hw]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hev k))

def gb (i l : ℕ) : Prop := ((i + 2^l) / 2^(l+1)) % 2 = 1

theorem gb_iff (i l : ℕ) : gb i l ↔ ((i / 2^l + 1) / 2) % 2 = 1 := by
  unfold gb
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (Nat.two_pow_pos l)]

theorem gb_inj (s i j : ℕ) (hi : i < 2^s) (hj : j < 2^s)
    (h : ∀ l, l < s → (gb i l ↔ gb j l)) : i = j := by
  have key : ∀ t, t ≤ s → i / 2^(s - t) = j / 2^(s - t) := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.sub_zero, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 := h (s - (t+1)) (by omega)
      rw [gb_iff, gb_iff] at h2
      have e : s - t = (s - (t+1)) + 1 := by omega
      rw [e, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h1
      generalize i / 2^(s-(t+1)) = a at h1 h2 ⊢
      generalize j / 2^(s-(t+1)) = b at h1 h2 ⊢
      omega
  have h0 := key s le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.div_one] at h0
  exact h0

theorem gb_step (i l : ℕ) : (gb (i+1) l ↔ gb i l) ↔ ¬ (2^(l+1) ∣ i + 2^l + 1) := by
  unfold gb
  have e : i + 1 + 2^l = (i + 2^l) + 1 := by ring
  rw [e, Nat.succ_div]
  generalize (i + 2^l) / 2^(l+1) = a
  by_cases hd : 2^(l+1) ∣ i + 2^l + 1
  · rw [if_pos hd]
    constructor
    · intro h; exfalso; omega
    · intro h; exact absurd hd h
  · rw [if_neg hd]
    constructor
    · intro _; exact hd
    · intro _; rw [Nat.add_zero]

theorem dvd_char (k j l : ℕ) : 2^(l+1) ∣ 2^k * (2*j+1) + 2^l ↔ l = k := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy l k with hlt | heq | hgt
    · exfalso
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have e : 2^(l + t + 1) * (2*j+1) = 2^(l+1) * (2^t * (2*j+1)) := by ring
      rw [e, Nat.dvd_add_right (Dvd.intro _ rfl)] at h
      have h1 := Nat.le_of_dvd (Nat.two_pow_pos l) h
      have h2 : 2^(l+1) = 2 * 2^l := by ring
      have h3 := Nat.two_pow_pos l
      omega
    · exact heq
    · exfalso
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hgt
      have e1 : 2^k * (2*j+1) + 2^(k+t+1) = 2^k * (2*j + 1 + 2 * 2^t) := by ring
      have e2 : 2^(k+t+1+1) = 2^k * (2 * (2 * 2^t)) := by ring
      rw [e1, e2] at h
      have h' := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) h
      have h2 : 2 ∣ 2*j + 1 + 2 * 2^t := (Dvd.intro _ rfl).trans h'
      generalize 2^t = X at h2
      omega
  · rintro rfl; exact ⟨j + 1, by ring⟩

theorem gb_change (i k j l : ℕ) (h : i + 1 = 2^k * (2*j+1)) :
    (gb (i+1) l ↔ gb i l) ↔ l ≠ k := by
  have e : i + 2^l + 1 = 2^k * (2*j+1) + 2^l := by rw [← h]; ring
  rw [gb_step, e, dvd_char]

theorem gb_zero (l : ℕ) : ¬ gb 0 l := by
  unfold gb
  have h1 : 2^l < 2^(l+1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self l)
  rw [Nat.zero_add, Nat.div_eq_of_lt h1]
  decide

theorem gb_one (l : ℕ) : gb 1 l ↔ l = 0 := by
  have h := gb_change 0 0 0 l (by norm_num)
  have h0 := gb_zero l
  rw [Nat.zero_add] at h
  constructor
  · intro h1
    by_contra hne
    exact h0 ((h.2 hne).1 h1)
  · intro hl
    by_contra h1
    exact (h.1 ⟨fun h2 => absurd h2 h1, fun h2 => absurd h2 h0⟩) hl

theorem gb_last (s l : ℕ) (hl : l < s) : gb (2^s - 1) l ↔ l + 1 = s := by
  unfold gb
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hl
  have e : 2^(l+t+1) - 1 + 2^l = 2^(l+1) * 2^t + (2^l - 1) := by
    have h1 : 2^(l+t+1) = 2^(l+1) * 2^t := by ring
    have h2 := Nat.two_pow_pos l
    have h3 := Nat.two_pow_pos (l+t+1)
    omega
  have h4 : (2^l - 1) / 2^(l+1) = 0 := by
    apply Nat.div_eq_of_lt
    have h2 := Nat.two_pow_pos l
    have h5 : 2^(l+1) = 2 * 2^l := by ring
    omega
  rw [e, Nat.mul_add_div (Nat.two_pow_pos _), h4, add_zero]
  cases t with
  | zero => simp
  | succ t =>
    have h6 : 2^(t+1) % 2 = 0 := by rw [Nat.pow_succ]; omega
    rw [h6]; omega

theorem ones_bits (s m : ℕ) (hm : m < 2^s) (h : ∀ l, l < s → gb m l) :
    ∀ t, t ≤ s → (m / 2^(s-t)) % 2 = t % 2 := by
  intro t
  induction t with
  | zero => intro _; rw [Nat.sub_zero, Nat.div_eq_of_lt hm]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := h (s - (t+1)) (by omega)
    rw [gb_iff] at h2
    have e : s - t = (s - (t+1)) + 1 := by omega
    rw [e, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at h1
    generalize m / 2^(s-(t+1)) = a at h1 h2 ⊢
    omega

def tau (m p : ℕ) : ℕ := if p = 0 then 0 else if p ≤ m then m + 1 - p else p

def pred (n p : ℕ) : ℕ := if p = 0 then n - 1 else p - 1

theorem tau_zero (m : ℕ) : tau m 0 = 0 := by unfold tau; rw [if_pos rfl]

theorem tau_mid (m p : ℕ) (h1 : 1 ≤ p) (h2 : p ≤ m) : tau m p = m + 1 - p := by
  unfold tau; rw [if_neg (by omega), if_pos h2]

theorem tau_big (m p : ℕ) (h : m < p) : tau m p = p := by
  unfold tau; rw [if_neg (by omega), if_neg (by omega)]

theorem pred_zero (n : ℕ) : pred n 0 = n - 1 := by unfold pred; rw [if_pos rfl]

theorem pred_pos (n p : ℕ) (h : p ≠ 0) : pred n p = p - 1 := by unfold pred; rw [if_neg h]

theorem tau_lt (m N p : ℕ) (hm : m < N) (hp : p < N) : tau m p < N := by
  unfold tau; split_ifs <;> omega

theorem tau_inj (m N p p' : ℕ) (hm : m < N) (hp : p < N) (hp' : p' < N)
    (h : tau m p = tau m p') : p = p' := by
  unfold tau at h; split_ifs at h <;> omega

theorem unit_step (s i : ℕ) (hi : i + 1 < 2^s) :
    ∃ k, k < s ∧ ∀ l, ((gb (i+1) l ↔ gb i l) ↔ l ≠ k) := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero i)
  obtain ⟨j, rfl⟩ := hm
  refine ⟨k, ?_, fun l => gb_change i k j l hkm⟩
  have h1 : 2^k ≤ i + 1 := by
    have h2 : i + 1 = 2^k * (2*j+1) := hkm
    rw [h2]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h1 hi)

theorem profF (s p : ℕ) (hs : 0 < s) (hp : p < 2^s) :
    ∃ k, k < s ∧ ∀ l, l < s → ((gb p l ↔ gb (pred (2^s) p) l) ↔ l ≠ k) := by
  by_cases h0 : p = 0
  · subst h0
    rw [pred_zero]
    refine ⟨s - 1, by omega, fun l hl => ?_⟩
    have h1 := gb_zero l
    have h2 := gb_last s l hl
    constructor
    · intro h3 h4
      exact h1 (h3.2 (h2.2 (by omega)))
    · intro h3
      constructor
      · intro h4; exact absurd h4 h1
      · intro h4; exfalso; have := h2.1 h4; omega
  · rw [pred_pos (2^s) p h0]
    obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
    obtain ⟨k, hk, hkl⟩ := unit_step s i hp
    exact ⟨k, hk, fun l _ => by rw [Nat.add_sub_cancel]; exact hkl l⟩

theorem m_facts (s m : ℕ) (hs4 : 4 ≤ s) (hs2 : s % 2 = 0) (hm : m < 2^s)
    (h : ∀ l, l < s → gb m l) :
    m % 2 = 0 ∧ 2^(s-1) ≤ m ∧ 8 ≤ 2^(s-1) ∧ 2^s = 2 * 2^(s-1) := by
  have hb := ones_bits s m hm h
  have h1 := hb s le_rfl
  rw [Nat.sub_self, pow_zero, Nat.div_one] at h1
  have h2 := hb 1 (by omega)
  have h3 : 2^(s-1) ≤ m := by
    by_contra hlt
    have h6 : m < 2^(s-1) := by omega
    rw [Nat.div_eq_of_lt h6] at h2
    omega
  have h4 : 2^3 ≤ 2^(s-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2^s = 2 * 2^(s-1) := by
    have e : 2^s = 2^((s-1)+1) := by congr 1; omega
    rw [e, Nat.pow_succ, Nat.mul_comm]
  exact ⟨by omega, h3, by omega, h5⟩

theorem profG_unit (s m p : ℕ) (hs : 0 < s) (hm : m + 1 < 2^s) (hm1 : 1 ≤ m) (hp : p < 2^s)
    (hp1 : p ≠ 1) (hp2 : p ≠ m + 1) :
    ∃ k, k < s ∧ ∀ l, l < s →
      ((gb (tau m p) l ↔ gb (tau m (pred (2^s) p)) l) ↔ l ≠ k) := by
  by_cases h0 : p = 0
  · subst h0
    have h1 := profF s 0 hs hp
    rw [tau_zero, pred_zero, tau_big m (2^s - 1) (by omega)]
    rw [pred_zero] at h1
    exact h1
  · rw [pred_pos (2^s) p h0]
    by_cases hpm : p ≤ m
    · rw [tau_mid m p (by omega) hpm, tau_mid m (p - 1) (by omega) (by omega)]
      obtain ⟨k, hk, hkl⟩ := unit_step s (m + 1 - p) (by omega)
      refine ⟨k, hk, fun l _ => ?_⟩
      have e : m + 1 - (p - 1) = m + 1 - p + 1 := by omega
      rw [e]
      exact iff_comm.trans (hkl l)
    · rw [tau_big m p (by omega), tau_big m (p - 1) (by omega)]
      obtain ⟨i, rfl⟩ : ∃ i, p = i + 1 := ⟨p - 1, by omega⟩
      obtain ⟨k, hk, hkl⟩ := unit_step s i hp
      exact ⟨k, hk, fun l _ => by rw [Nat.add_sub_cancel]; exact hkl l⟩

theorem profG_one (s m : ℕ) (hm1 : 1 ≤ m) (h : ∀ l, l < s → gb m l) :
    ∀ l, l < s → ¬ (gb (tau m 1) l ↔ gb (tau m (pred (2^s) 1)) l) := by
  intro l hl
  rw [tau_mid m 1 le_rfl hm1, pred_pos _ 1 (by norm_num), tau_zero, Nat.add_sub_cancel]
  intro h1
  exact gb_zero l (h1.1 (h l hl))

theorem profG_two (s m : ℕ) (hm1 : 1 ≤ m) (hm2 : m % 2 = 0) (h : ∀ l, l < s → gb m l) :
    ∀ l, l < s → ¬ (gb (tau m (m + 1)) l ↔ gb (tau m (pred (2^s) (m + 1))) l) := by
  intro l hl
  rw [tau_big m (m + 1) (by omega), pred_pos _ (m + 1) (by omega), Nat.add_sub_cancel,
    tau_mid m m hm1 le_rfl]
  have e : m + 1 - m = 1 := by omega
  rw [e, gb_one]
  have h1 := gb_change m 0 (m / 2) l (by rw [pow_zero]; omega)
  have h2 := h l hl
  intro h3
  by_cases hl0 : l = 0
  · have h4 := h3.2 hl0
    exact (h1.1 ⟨fun _ => h2, fun _ => h4⟩) hl0
  · have h4 := (h1.2 hl0).2 h2
    exact hl0 (h3.1 h4)

theorem profG_pos (s m k : ℕ) (hk : k < s) (hm : m + 1 < 2^s) (hm8 : 8 ≤ m)
    (hmbig : 2^(s-1) ≤ m) :
    ∃ p, p < 2^s ∧ p ≠ 1 ∧ p ≠ m + 1 ∧ ∀ l, l < s →
      ((gb (tau m p) l ↔ gb (tau m (pred (2^s) p)) l) ↔ l ≠ k) := by
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨m - 1, by omega, by omega, by omega, fun l _ => ?_⟩
    rw [pred_pos (2^s) (m - 1) (by omega), tau_mid m (m - 1) (by omega) (by omega),
      tau_mid m (m - 1 - 1) (by omega) (by omega)]
    have e1 : m + 1 - (m - 1) = 2 := by omega
    have e2 : m + 1 - (m - 1 - 1) = 2 + 1 := by omega
    rw [e1, e2]
    exact iff_comm.trans (gb_change 2 0 1 l (by norm_num))
  · have hk1 : 2 ≤ 2^k := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ k by omega)
      simpa using this
    have hk2 : 2^k ≤ 2^(s-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine ⟨m + 2 - 2^k, by omega, by omega, by omega, fun l _ => ?_⟩
    rw [pred_pos (2^s) (m + 2 - 2^k) (by omega), tau_mid m (m + 2 - 2^k) (by omega) (by omega),
      tau_mid m (m + 2 - 2^k - 1) (by omega) (by omega)]
    have e1 : m + 1 - (m + 2 - 2^k) = 2^k - 1 := by omega
    have e2 : m + 1 - (m + 2 - 2^k - 1) = 2^k - 1 + 1 := by omega
    rw [e1, e2]
    exact iff_comm.trans (gb_change (2^k - 1) k 0 l (by omega))

theorem cOf_unit {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n)
    (k : Fin s) (h : ∀ l : Fin s, ((l ∈ F x ↔ l ∈ F (σ.symm x)) ↔ l ≠ k)) :
    cOf σ F x = ev k := by
  funext l
  have hl := h l
  unfold cOf ind ev
  by_cases h3 : l = k
  · have hne : ¬ (l ∈ F x ↔ l ∈ F (σ.symm x)) := fun hh => (hl.1 hh) h3
    rw [if_pos h3]
    by_cases h1 : l ∈ F x <;> by_cases h2 : l ∈ F (σ.symm x)
    · exact absurd (iff_of_true h1 h2) hne
    · rw [if_pos h1, if_neg h2]; decide
    · rw [if_neg h1, if_pos h2]; decide
    · exact absurd (iff_of_false h1 h2) hne
  · have heq : (l ∈ F x ↔ l ∈ F (σ.symm x)) := hl.2 h3
    rw [if_neg h3]
    by_cases h1 : l ∈ F x
    · rw [if_pos h1, if_pos (heq.1 h1)]; decide
    · rw [if_neg h1, if_neg (fun h2 => h1 (heq.2 h2))]; decide

theorem cOf_ones {n s : ℕ} (σ : Equiv.Perm (Fin n)) (F : Fin n → Finset (Fin s)) (x : Fin n)
    (h : ∀ l : Fin s, ¬ (l ∈ F x ↔ l ∈ F (σ.symm x))) :
    cOf σ F x = 1 := by
  funext l
  have hne := h l
  show ind (F x) l + ind (F (σ.symm x)) l = 1
  unfold ind
  by_cases h1 : l ∈ F x <;> by_cases h2 : l ∈ F (σ.symm x)
  · exact absurd (iff_of_true h1 h2) hne
  · rw [if_pos h1, if_neg h2]; decide
  · rw [if_neg h1, if_pos h2]; decide
  · exact absurd (iff_of_false h1 h2) hne

theorem cycle_pos {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hn : 0 < n) :
    ∃ pos : Fin n → ℕ, (∀ x, pos x < n) ∧ (∀ i, i < n → ∃ x, pos x = i) ∧
      Function.Injective pos ∧ (∀ x, pos (σ.symm x) = pred n (pos x)) := by
  have hcyc : σ.IsCycleOn ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    refine ⟨?_, fun x _ y _ => ?_⟩
    · rw [Finset.coe_univ]; exact Set.bijOn_univ.2 σ.bijective
    · obtain ⟨j, hj⟩ := hσ x y
      refine ⟨(j : ℤ), ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hj
  have hmod : ∀ a b : ℕ, (σ ^ a) ⟨0, hn⟩ = (σ ^ b) ⟨0, hn⟩ ↔ a ≡ b [MOD n] := by
    intro a b
    have h5 := hcyc.pow_apply_eq_pow_apply (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (m := a) (n := b)
    rw [Finset.card_univ, Fintype.card_fin] at h5
    exact h5
  have hinj : Function.Injective (fun i : Fin n => (σ ^ i.val) ⟨0, hn⟩) := by
    intro i j hij
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((hmod _ _).1 hij) i.2 j.2)
  have hbij : Function.Bijective (fun i : Fin n => (σ ^ i.val) ⟨0, hn⟩) :=
    Finite.injective_iff_bijective.1 hinj
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, e i = (σ ^ i.val) ⟨0, hn⟩ :=
    ⟨Equiv.ofBijective _ hbij, fun i => rfl⟩
  have hpredlt : ∀ p, p < n → pred n p < n := by
    intro p hp; unfold pred; split_ifs <;> omega
  refine ⟨fun x => (e.symm x).val, fun x => (e.symm x).2,
    fun i hi => ⟨e ⟨i, hi⟩, by
      show (e.symm (e ⟨i, hi⟩)).val = i
      rw [Equiv.symm_apply_apply]⟩, ?_, ?_⟩
  · intro x y hxy; exact e.symm.injective (Fin.ext hxy)
  · intro x
    show (e.symm (σ.symm x)).val = pred n (e.symm x).val
    have hxp : (σ ^ (e.symm x).val) ⟨0, hn⟩ = x := by
      rw [← he]; exact e.apply_symm_apply x
    have hmodp : pred n (e.symm x).val + 1 ≡ (e.symm x).val [MOD n] := by
      unfold pred
      split_ifs with h0
      · rw [h0]
        have h6 : n - 1 + 1 = n := by omega
        rw [h6]; exact Nat.modEq_zero_iff_dvd.2 (dvd_refl n)
      · have h6 : (e.symm x).val - 1 + 1 = (e.symm x).val := by omega
        rw [h6]
    have key : σ (e ⟨pred n (e.symm x).val, hpredlt _ (e.symm x).2⟩) = x := by
      rw [he]
      show σ ((σ ^ (pred n (e.symm x).val)) ⟨0, hn⟩) = x
      rw [← Equiv.Perm.mul_apply, ← pow_succ', (hmod _ _).2 hmodp, hxp]
    have key2 : e ⟨pred n (e.symm x).val, hpredlt _ (e.symm x).2⟩ = σ.symm x :=
      (Equiv.eq_symm_apply σ).2 key
    rw [← key2, Equiv.symm_apply_apply]

noncomputable def Fof {n s : ℕ} (pos : Fin n → ℕ) (g : ℕ → ℕ → Prop) : Fin n → Finset (Fin s) :=
  fun x => @Finset.filter _ (fun l : Fin s => g (pos x) l.val) (Classical.decPred _) Finset.univ

theorem mem_Fof {n s : ℕ} (pos : Fin n → ℕ) (g : ℕ → ℕ → Prop) (x : Fin n) (l : Fin s) :
    l ∈ Fof pos g x ↔ g (pos x) l.val := by
  unfold Fof
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem Fof_bij {n s : ℕ} (pos : Fin n → ℕ) (g : ℕ → ℕ → Prop) (hn2 : n = 2^s)
    (hposlt : ∀ x, pos x < n) (hposinj : Function.Injective pos)
    (ginj : ∀ p p', p < n → p' < n → (∀ l, l < s → (g p l ↔ g p' l)) → p = p') :
    Function.Bijective (Fof (s := s) pos g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply hposinj
    apply ginj _ _ (hposlt x) (hposlt y)
    intro l hl
    rw [← mem_Fof pos g x ⟨l, hl⟩, ← mem_Fof pos g y ⟨l, hl⟩, hxy]
  · rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin, hn2]

theorem unit_lift {n s : ℕ} (σ : Equiv.Perm (Fin n)) (pos : Fin n → ℕ)
    (hpred : ∀ x, pos (σ.symm x) = pred n (pos x)) (g : ℕ → ℕ → Prop) (x : Fin n)
    (h : ∃ k, k < s ∧ ∀ l, l < s → ((g (pos x) l ↔ g (pred n (pos x)) l) ↔ l ≠ k)) :
    ∃ k : Fin s, cOf σ (Fof pos g) x = ev k := by
  obtain ⟨k, hk, hkl⟩ := h
  refine ⟨⟨k, hk⟩, cOf_unit σ _ x ⟨k, hk⟩ (fun l => ?_)⟩
  rw [mem_Fof, mem_Fof, hpred x, hkl l.val l.2]
  exact ⟨fun h1 h2 => h1 (congrArg Fin.val h2), fun h1 h2 => h1 (Fin.ext h2)⟩

theorem ones_lift {n s : ℕ} (σ : Equiv.Perm (Fin n)) (pos : Fin n → ℕ)
    (hpred : ∀ x, pos (σ.symm x) = pred n (pos x)) (g : ℕ → ℕ → Prop) (x : Fin n)
    (h : ∀ l, l < s → ¬ (g (pos x) l ↔ g (pred n (pos x)) l)) :
    cOf σ (Fof (s := s) pos g) x = 1 := by
  refine cOf_ones σ _ x (fun l => ?_)
  rw [mem_Fof, mem_Fof, hpred x]
  exact h l.val l.2

theorem core (n s : ℕ) (σ : Equiv.Perm (Fin n)) (hs : 0 < s) (hn : 0 < n)
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) :
    (∀ F : Fin n → Finset (Fin s), Function.Surjective F →
      Feas (cOf σ F) (n - s - 1) (s+1) ((n - s - 1)*(s+1))) ∧
    (n = 2^s → 4 ≤ s → s % 2 = 0 →
      ∃ F G : Fin n → Finset (Fin s), Function.Bijective F ∧ Function.Bijective G ∧
        ∀ h a budget : ℕ,
          (Feas (cOf σ F) h a budget ↔ n - s - 1 ≤ h ∧ 2 ≤ a ∧ 2*(n - s - 1) ≤ budget) ∧
          (Feas (cOf σ G) h a budget ↔
            n - s - 1 ≤ h ∧ s+1 ≤ a ∧ 2*(n - s - 1)+s-1 ≤ budget)) := by
  refine ⟨fun F hF => partA (cOf σ F) hn (T_surj σ hσ F hF) (one_mem_K σ F),
    fun hn2 hs4 hs2 => ?_⟩
  obtain ⟨pos, hposlt, hpossurj, hposinj, hpospred⟩ := cycle_pos σ hσ hn
  have hFbij : Function.Bijective (Fof (s := s) pos gb) :=
    Fof_bij pos gb hn2 hposlt hposinj
      (fun p p' hp hp' h => gb_inj s p p' (hn2 ▸ hp) (hn2 ▸ hp') h)
  obtain ⟨xm, hxm⟩ := hFbij.2 Finset.univ
  obtain ⟨m, hmdef⟩ : ∃ m, m = pos xm := ⟨_, rfl⟩
  have hm_lt : m < 2^s := by rw [hmdef, ← hn2]; exact hposlt xm
  have hones : ∀ l, l < s → gb m l := by
    intro l hl
    have h5 : (⟨l, hl⟩ : Fin s) ∈ Fof (s := s) pos gb xm := by
      rw [hxm]; exact Finset.mem_univ _
    rw [hmdef]
    exact (mem_Fof pos gb xm ⟨l, hl⟩).1 h5
  obtain ⟨hm2, hmbig, h8, h2s⟩ := m_facts s m hs4 hs2 hm_lt hones
  have hm1 : m + 1 < 2^s := by omega
  have hGbij : Function.Bijective (Fof (s := s) pos (fun p l => gb (tau m p) l)) :=
    Fof_bij pos _ hn2 hposlt hposinj
      (fun p p' hp hp' h => tau_inj m (2^s) p p' hm_lt (hn2 ▸ hp) (hn2 ▸ hp')
        (gb_inj s _ _ (tau_lt m (2^s) p hm_lt (hn2 ▸ hp)) (tau_lt m (2^s) p' hm_lt (hn2 ▸ hp')) h))
  have hR : 1 ≤ n - s - 1 := by
    have h5 := Nat.lt_two_pow_self (n := s - 1)
    omega
  refine ⟨Fof pos gb, Fof pos (fun p l => gb (tau m p) l), hFbij, hGbij, fun h a budget => ⟨?_, ?_⟩⟩
  · refine thmB _ hn hR (T_surj σ hσ _ hFbij.2) (one_mem_K σ _) (fun x => ?_) h a budget
    apply unit_lift σ pos hpospred gb x
    rw [hn2]
    exact profF s (pos x) hs (hn2 ▸ hposlt x)
  · obtain ⟨q1, hq1⟩ := hpossurj 1 (by omega)
    obtain ⟨q2, hq2⟩ := hpossurj (m + 1) (by omega)
    have hq : q1 ≠ q2 := by
      intro h5; rw [h5, hq2] at hq1; omega
    refine thmC _ hn hs hR (T_surj σ hσ _ hGbij.2) (one_mem_K σ _) q1 q2 hq ?_ ?_ ?_ ?_ h a budget
    · apply ones_lift σ pos hpospred
      rw [hq1, hn2]
      exact profG_one s m (by omega) hones
    · apply ones_lift σ pos hpospred
      rw [hq2, hn2]
      exact profG_two s m (by omega) hm2 hones
    · intro x hx1 hx2
      apply unit_lift σ pos hpospred (fun p l => gb (tau m p) l) x
      rw [hn2]
      refine profG_unit s m (pos x) hs hm1 (by omega) (hn2 ▸ hposlt x) ?_ ?_
      · intro h5; exact hx1 (hposinj (h5.trans hq1.symm))
      · intro h5; exact hx2 (hposinj (h5.trans hq2.symm))
    · intro k
      obtain ⟨p, hp, hp1, hp2, hpl⟩ := profG_pos s m k.val k.2 hm1 (by omega) hmbig
      obtain ⟨x, hx⟩ := hpossurj p (by omega)
      refine ⟨x, ?_, ?_, ?_⟩
      · intro h5; rw [h5, hq1] at hx; exact hp1 hx.symm
      · intro h5; rw [h5, hq2] at hx; exact hp2 hx.symm
      · apply cOf_unit σ _ x k
        intro l
        rw [mem_Fof, mem_Fof, hpospred x, hx, hn2, hpl l.val l.2]
        exact ⟨fun h1 h2 => h1 (congrArg Fin.val h2), fun h1 h2 => h1 (Fin.ext h2)⟩

theorem feas_iff {n s : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hn : 0 < n)
    (F : Fin n → Finset (Fin s)) (h a budget : ℕ) :
    (∃ P : Fin h → Finset (Fin n), (∀ j, (P j).card ≤ a) ∧ (∑ j, (P j).card) ≤ budget ∧
      ∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (v : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔ Feas (cOf σ F) h a budget := by
  unfold Feas
  exact exists_congr (fun P => and_congr Iff.rfl (and_congr Iff.rfl (bridge σ hσ hn F P)))

theorem feas_iff_gen {n s : ℕ} [dn : DecidableEq (Fin n)] [ds : DecidableEq (Fin s)]
    (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (hn : 0 < n)
    (F : Fin n → Finset (Fin s)) (h a budget : ℕ) :
    (∃ P : Fin h → Finset (Fin n), (∀ j, (P j).card ≤ a) ∧ (∑ j, (P j).card) ≤ budget ∧
      ∀ U : Finset (Fin n),
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (v : Finset (Fin s)) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1) ↔ Feas (cOf σ F) h a budget := by
  obtain rfl : dn = instDecidableEqFin n := Subsingleton.elim _ _
  obtain rfl : ds = instDecidableEqFin s := Subsingleton.elim _ _
  exact feas_iff σ hσ hn F h a budget

end PEqualNP.Outside.L_lib_1801

theorem PEqualNP.Outside.L_lib_1801 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n s : Nat) (σ : Equiv.Perm (Fin n)), 0 < s → 0 < n →
  (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
  let Col := Finset (Fin n)
  let Word := Finset (Fin s)
  let R := n - s - 1
  let feasible := fun (F : Fin n → Word) (h a budget : Nat) =>
    ∃ P : Fin h → Col, (∀ j, (P j).card ≤ a) ∧ (∑ j, (P j).card) ≤ budget ∧
      ∀ U : Col,
        (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (v : Word) (b : Fin 2), ∀ x : Fin n,
          x ∈ U ↔ ((F x ∩ v).card + b.val) % 2 = 1
  (∀ F, Function.Surjective F → feasible F R (s+1) (R*(s+1))) ∧
  (n = 2^s → 4 ≤ s → s % 2 = 0 →
    ∃ F G : Fin n → Word, Function.Bijective F ∧ Function.Bijective G ∧
      ∀ h a budget : Nat,
        (feasible F h a budget ↔ R ≤ h ∧ 2 ≤ a ∧ 2*R ≤ budget) ∧
        (feasible G h a budget ↔ R ≤ h ∧ s+1 ≤ a ∧ 2*R+s-1 ≤ budget))) := by
  intro n s σ hs hn hσ
  intro Col Word R feasible
  have hfe : ∀ (F : Fin n → Finset (Fin s)) (h a budget : ℕ),
      feasible F h a budget ↔
        PEqualNP.Outside.L_lib_1801.Feas (PEqualNP.Outside.L_lib_1801.cOf σ F) h a budget :=
    fun F h a budget =>
      @PEqualNP.Outside.L_lib_1801.feas_iff_gen n s
        (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
        σ hσ hn F h a budget
  obtain ⟨hA, hB⟩ := PEqualNP.Outside.L_lib_1801.core n s σ hs hn hσ
  refine ⟨fun F hF => (hfe _ _ _ _).2 (hA F hF), fun hn2 hs4 hs2 => ?_⟩
  obtain ⟨F, G, hF, hG, hFG⟩ := hB hn2 hs4 hs2
  exact ⟨F, G, hF, hG, fun h a budget =>
    ⟨(hfe F h a budget).trans (hFG h a budget).1, (hfe G h a budget).trans (hFG h a budget).2⟩⟩
