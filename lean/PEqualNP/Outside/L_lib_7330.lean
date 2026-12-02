import PEqualNP.Defs
import Mathlib.LinearAlgebra.Lagrange

namespace PEqualNP.Outside.L_lib_7330

open Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def evalPt {n k : ℕ} (pts : Fin n → F) (i : Fin n) (w : Fin k → F) : F :=
  (Finset.univ : Finset (Fin k)).sum (fun j : Fin k => w j * (pts i) ^ j.val)

def proj {n k : ℕ} (pts : Fin n → F) (S : Finset (Fin n)) (w : Fin k → F) : Fin n → F :=
  fun i => if i ∈ S then evalPt pts i w else (0 : F)

theorem proj_sub {n k : ℕ} (pts : Fin n → F) (S : Finset (Fin n)) (w w' : Fin k → F) :
    proj pts S (w - w') = proj pts S w - proj pts S w' := by
  funext i
  simp only [proj, evalPt, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  split_ifs <;> simp

theorem interp {n k : ℕ} (pts : Fin n → F) (hp : Function.Injective pts) (S : Finset (Fin n))
    (hS : S.card ≤ k) (v : Fin n → F) (hv : ∀ i, i ∉ S → v i = 0) :
    ∃ w : Fin k → F, proj pts S w = v := by
  classical
  have hinj : Set.InjOn pts S := hp.injOn
  have hdeg : (Lagrange.interpolate S pts v).degree < S.card :=
    Lagrange.degree_interpolate_lt v hinj
  refine ⟨fun j => (Lagrange.interpolate S pts v).coeff j.val, ?_⟩
  funext i
  simp only [proj, evalPt]
  split_ifs with hi
  · rw [← Lagrange.eval_interpolate_at_node v hinj hi]
    rw [Fin.sum_univ_eq_sum_range (fun j => (Lagrange.interpolate S pts v).coeff j * pts i ^ j) k]
    rcases eq_or_ne (Lagrange.interpolate S pts v) 0 with h0 | h0
    · simp [h0]
    · rw [eval_eq_sum_range' (n := k)]
      rw [natDegree_lt_iff_degree_lt h0]
      exact lt_of_lt_of_le hdeg (by exact_mod_cast hS)
  · exact (hv i hi).symm

theorem card_supd {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun v : Fin n → F => ∀ i, i ∉ S → v i = 0)).card =
      Fintype.card F ^ S.card := by
  classical
  let g : (S → F) → (Fin n → F) := fun u i => if h : i ∈ S then u ⟨i, h⟩ else 0
  have hg : Function.Injective g := by
    intro u u' huu
    funext x
    have := congrFun huu x.1
    simpa [g, x.2] using this
  have himg : Finset.univ.filter (fun v : Fin n → F => ∀ i, i ∉ S → v i = 0) =
      Finset.univ.image g := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨fun i => v i, ?_⟩
      funext i
      by_cases hi : i ∈ S
      · simp [g, hi]
      · simp [g, hi, hv i hi]
    · rintro ⟨u, rfl⟩ i hi
      simp [g, hi]
  rw [himg, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fun,
    Fintype.card_coe]

theorem fiber_eq {n k : ℕ} (pts : Fin n → F) (S : Finset (Fin n)) (w0 : Fin k → F) :
    (Finset.univ.filter (fun w : Fin k → F => proj pts S w = proj pts S w0)).card =
      (Finset.univ.filter (fun w : Fin k → F => proj pts S w = 0)).card := by
  apply Finset.card_bij' (fun w _ => w - w0) (fun w _ => w + w0)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [proj_sub, hw, sub_self]
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have h := proj_sub pts S (w + w0) w0
    rw [add_sub_cancel_right, hw] at h
    exact sub_eq_zero.mp h.symm
  · intro w _
    simp
  · intro w _
    simp

theorem supp_mul_ker {n k : ℕ} (pts : Fin n → F) (S : Finset (Fin n)) :
    (Finset.univ.image (proj (k := k) pts S)).card *
      (Finset.univ.filter (fun w : Fin k → F => proj pts S w = 0)).card =
      Fintype.card F ^ k := by
  have h := Finset.card_eq_sum_card_image (proj pts S) (Finset.univ : Finset (Fin k → F))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [h]
  refine (Finset.sum_const_nat fun v hv => ?_).symm
  obtain ⟨w0, -, rfl⟩ := Finset.mem_image.mp hv
  exact fiber_eq pts S w0

theorem card_supp_le {n k : ℕ} (pts : Fin n → F) (hp : Function.Injective pts)
    (S : Finset (Fin n)) (hS : S.card ≤ k) :
    (Finset.univ.image (proj (k := k) pts S)).card = Fintype.card F ^ S.card := by
  rw [← card_supd S]
  congr 1
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨w, rfl⟩ i hi
    simp [proj, hi]
  · intro hv
    exact interp pts hp S hS v hv

theorem card_supp {n k : ℕ} (pts : Fin n → F) (hp : Function.Injective pts)
    (S : Finset (Fin n)) :
    (Finset.univ.image (proj (k := k) pts S)).card = Fintype.card F ^ min S.card k := by
  rcases le_total S.card k with hS | hS
  · rw [min_eq_left hS]
    exact card_supp_le pts hp S hS
  · rw [min_eq_right hS]
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
    have hTc := card_supp_le (k := k) pts hp T hT.le
    rw [hT] at hTc
    have hTinj : Function.Injective (proj (k := k) pts T) := by
      have hc : (Finset.univ.image (proj (k := k) pts T)).card =
          (Finset.univ : Finset (Fin k → F)).card := by
        rw [hTc, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      intro a b hab
      exact Finset.card_image_iff.mp hc (Finset.mem_coe.2 (Finset.mem_univ a))
        (Finset.mem_coe.2 (Finset.mem_univ b)) hab
    have hSinj : Function.Injective (proj (k := k) pts S) := by
      intro a b hab
      apply hTinj
      funext i
      by_cases hi : i ∈ T
      · have := congrFun hab i
        simpa [proj, hi, hTS hi] using this
      · simp [proj, hi]
    rw [Finset.card_image_of_injective _ hSinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]

theorem fiber_card {n k : ℕ} (pts : Fin n → F) (hp : Function.Injective pts)
    (S : Finset (Fin n)) (v : Fin n → F) (hv : v ∈ Finset.univ.image (proj (k := k) pts S)) :
    (Finset.univ.filter (fun w : Fin k → F => proj pts S w = v)).card =
      Fintype.card F ^ (k - min S.card k) := by
  obtain ⟨w0, -, rfl⟩ := Finset.mem_image.mp hv
  rw [fiber_eq]
  have h1 := supp_mul_ker (k := k) pts S
  rw [card_supp pts hp S] at h1
  have hm : min S.card k ≤ k := min_le_right _ _
  have hpos : 0 < Fintype.card F ^ min S.card k := pow_pos Fintype.card_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← pow_add, Nat.add_sub_cancel' hm]

end PEqualNP.Outside.L_lib_7330

theorem PEqualNP.Outside.L_lib_7330 : ∀ (n k : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (pts : Fin n → F),
  Function.Injective pts →
  let evalPt (i : Fin n) (w : Fin k → F) : F :=
    (Finset.univ : Finset (Fin k)).sum (fun j : Fin k => w j * (pts i) ^ j.val)
  let proj (S : Finset (Fin n)) (w : Fin k → F) : Fin n → F :=
    fun i => if i ∈ S then evalPt i w else (0 : F)
  let supp (S : Finset (Fin n)) : Finset (Fin n → F) :=
    Finset.image (proj S) (Finset.univ : Finset (Fin k → F))
  let h (S : Finset (Fin n)) : ℕ := min S.card k
  (∀ S : Finset (Fin n),
    (supp S).card = (Fintype.card F) ^ (h S) ∧
    (∀ v ∈ supp S,
      ((Finset.univ : Finset (Fin k → F)).filter (fun w : Fin k → F => proj S w = v)).card =
      (Fintype.card F) ^ (k - h S))) ∧
  (∀ S : Finset (Fin n), S.card ≤ k →
    ∀ v : Fin n → F, (∀ i : Fin n, i ∉ S → v i = (0 : F)) → v ∈ supp S) ∧
  (h (∅ : Finset (Fin n)) = 0 ∧
    (∀ S T : Finset (Fin n), S ⊆ T → h S ≤ h T) ∧
    (∀ S T : Finset (Fin n), h (S ∪ T) + h (S ∩ T) ≤ h S + h T)) := by
  intro n k F _ _ _ pts hp evalPt proj supp h
  refine ⟨fun S => ⟨?_, fun v hv => ?_⟩, fun S hS v hv => ?_, ?_, fun S T hST => ?_,
    fun S T => ?_⟩
  · exact PEqualNP.Outside.L_lib_7330.card_supp pts hp S
  · exact PEqualNP.Outside.L_lib_7330.fiber_card pts hp S v hv
  · obtain ⟨w, hw⟩ := PEqualNP.Outside.L_lib_7330.interp (k := k) pts hp S hS v hv
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
  · simp [h]
  · exact min_le_min_right k (Finset.card_le_card hST)
  · have h1 := Finset.card_union_add_card_inter S T
    have h2 := Finset.card_le_card (Finset.inter_subset_left : S ∩ T ⊆ S)
    have h3 := Finset.card_le_card (Finset.inter_subset_right : S ∩ T ⊆ T)
    have h4 := Finset.card_le_card (Finset.subset_union_left : S ⊆ S ∪ T)
    have h5 := Finset.card_le_card (Finset.subset_union_right : T ⊆ S ∪ T)
    show min (S ∪ T).card k + min (S ∩ T).card k ≤ min S.card k + min T.card k
    omega
