import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace PEqualNP.Outside.L_pcx_513_aux

def HasLeftLim (f : ℝ → ℤ) (t : ℝ) (L : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, t - δ < s → s < t → f s = L

lemma hasLeftLim_unique {f : ℝ → ℤ} {t : ℝ} {L₁ L₂ : ℤ}
    (h₁ : HasLeftLim f t L₁) (h₂ : HasLeftLim f t L₂) : L₁ = L₂ := by
  obtain ⟨δ₁, hδ₁, hf₁⟩ := h₁
  obtain ⟨δ₂, hδ₂, hf₂⟩ := h₂
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hs₁ : t - δ₁ < t - min δ₁ δ₂ / 2 := by
    have : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
    linarith
  have hs₂ : t - δ₂ < t - min δ₁ δ₂ / 2 := by
    have : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
    linarith
  have hst : t - min δ₁ δ₂ / 2 < t := by linarith
  rw [← hf₁ _ hs₁ hst, hf₂ _ hs₂ hst]

noncomputable def leftLim (f : ℝ → ℤ) (t : ℝ) : ℤ := by
  classical
  exact if h : ∃ L : ℤ, HasLeftLim f t L then Classical.choose h else 0

lemma leftLim_eq {f : ℝ → ℤ} {t : ℝ} {L : ℤ} (h : HasLeftLim f t L) :
    leftLim f t = L := by
  classical
  have hex : ∃ L' : ℤ, HasLeftLim f t L' := ⟨L, h⟩
  simp only [leftLim, dif_pos hex]
  exact hasLeftLim_unique (Classical.choose_spec hex) h

def IsStep1 (f : ℝ → ℤ) : Prop :=
  (∀ t : ℝ, ∃ L : ℤ, HasLeftLim f t L) ∧ Set.Finite {t : ℝ | f t ≠ leftLim f t}

noncomputable def I1 (f : ℝ → ℤ) : ℤ := by
  classical
  exact if h : IsStep1 f then ∑ t ∈ h.2.toFinset, (f t - leftLim f t) else 0

lemma I1_eq_sum {f : ℝ → ℤ} {S : Finset ℝ} (hf : IsStep1 f)
    (hS : ∀ t : ℝ, f t ≠ leftLim f t → t ∈ S) :
    I1 f = ∑ t ∈ S, (f t - leftLim f t) := by
  classical
  simp only [I1, dif_pos hf]
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    rw [Set.Finite.mem_toFinset] at ht
    exact hS t ht
  · intro t _ hnt
    rw [Set.Finite.mem_toFinset] at hnt
    simp only [Set.mem_setOf_eq, not_not] at hnt
    omega

lemma isStep1_zero : IsStep1 (fun _ : ℝ => (0 : ℤ)) := by
  refine ⟨fun t => ⟨0, 1, by norm_num, fun _ _ _ => rfl⟩, ?_⟩
  have heq : {t : ℝ | (0 : ℤ) ≠ leftLim (fun _ => (0 : ℤ)) t} = ∅ := by
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    symm
    exact leftLim_eq ⟨1, by norm_num, fun _ _ _ => rfl⟩
  rw [heq]
  exact Set.finite_empty

lemma I1_zero : I1 (fun _ : ℝ => (0 : ℤ)) = 0 := by
  rw [I1_eq_sum (S := ∅) isStep1_zero]
  · simp
  · intro t ht
    exfalso
    exact ht (leftLim_eq ⟨1, by norm_num, fun _ _ _ => rfl⟩).symm

lemma isStep1_add {f g : ℝ → ℤ} (hf : IsStep1 f) (hg : IsStep1 g) :
    IsStep1 (fun t => f t + g t) := by
  classical
  have hlim : ∀ t : ℝ, HasLeftLim (fun s => f s + g s) t (leftLim f t + leftLim g t) := by
    intro t
    obtain ⟨Lf, hLf⟩ := hf.1 t
    obtain ⟨Lg, hLg⟩ := hg.1 t
    rw [leftLim_eq hLf, leftLim_eq hLg]
    obtain ⟨δ₁, hδ₁, hf₁⟩ := hLf
    obtain ⟨δ₂, hδ₂, hg₂⟩ := hLg
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs1 hs2 => ?_⟩
    dsimp only
    rw [hf₁ s (by linarith [min_le_left δ₁ δ₂]) hs2,
      hg₂ s (by linarith [min_le_right δ₁ δ₂]) hs2]
  refine ⟨fun t => ⟨leftLim f t + leftLim g t, hlim t⟩, ?_⟩
  refine (hf.2.union hg.2).subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht
  rw [leftLim_eq (hlim t)] at ht
  by_contra hnot
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
  exact ht (by rw [hnot.1, hnot.2])

lemma I1_add {f g : ℝ → ℤ} (hf : IsStep1 f) (hg : IsStep1 g) :
    I1 (fun t => f t + g t) = I1 f + I1 g := by
  classical
  have hfg := isStep1_add hf hg
  have hlim : ∀ t : ℝ, leftLim (fun s => f s + g s) t = leftLim f t + leftLim g t := by
    intro t
    obtain ⟨Lf, hLf⟩ := hf.1 t
    obtain ⟨Lg, hLg⟩ := hg.1 t
    rw [leftLim_eq hLf, leftLim_eq hLg]
    obtain ⟨δ₁, hδ₁, hf₁⟩ := hLf
    obtain ⟨δ₂, hδ₂, hg₂⟩ := hLg
    exact leftLim_eq ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs1 hs2 => by
      dsimp only
      rw [hf₁ s (by linarith [min_le_left δ₁ δ₂]) hs2,
        hg₂ s (by linarith [min_le_right δ₁ δ₂]) hs2]⟩
  let S := hf.2.toFinset ∪ hg.2.toFinset
  rw [I1_eq_sum (S := S) hfg, I1_eq_sum (S := S) hf, I1_eq_sum (S := S) hg, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hlim t]
    ring
  · intro t ht
    exact Finset.mem_union_right _ (hg.2.mem_toFinset.mpr ht)
  · intro t ht
    exact Finset.mem_union_left _ (hf.2.mem_toFinset.mpr ht)
  · intro t ht
    rw [hlim t] at ht
    by_contra hnot
    simp only [S, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or, not_not] at hnot
    exact ht (by rw [hnot.1, hnot.2])

lemma isStep1_mul_const (c : ℤ) {f : ℝ → ℤ} (hf : IsStep1 f) :
    IsStep1 (fun t => c * f t) := by
  have hlim : ∀ t : ℝ, HasLeftLim (fun s => c * f s) t (c * leftLim f t) := by
    intro t
    obtain ⟨L, hL⟩ := hf.1 t
    rw [leftLim_eq hL]
    obtain ⟨δ, hδ, h⟩ := hL
    exact ⟨δ, hδ, fun s hs1 hs2 => by dsimp only; rw [h s hs1 hs2]⟩
  refine ⟨fun t => ⟨c * leftLim f t, hlim t⟩, ?_⟩
  refine hf.2.subset ?_
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [leftLim_eq (hlim t)] at ht
  intro heq
  exact ht (by rw [heq])

lemma I1_mul_const (c : ℤ) {f : ℝ → ℤ} (hf : IsStep1 f) :
    I1 (fun t => c * f t) = c * I1 f := by
  classical
  have hcf := isStep1_mul_const c hf
  have hlim : ∀ t : ℝ, leftLim (fun s => c * f s) t = c * leftLim f t := by
    intro t
    obtain ⟨L, hL⟩ := hf.1 t
    rw [leftLim_eq hL]
    obtain ⟨δ, hδ, h⟩ := hL
    exact leftLim_eq ⟨δ, hδ, fun s hs1 hs2 => by dsimp only; rw [h s hs1 hs2]⟩
  let S := hf.2.toFinset
  rw [I1_eq_sum (S := S) hcf, I1_eq_sum (S := S) hf, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hlim t]
    ring
  · intro t ht
    exact hf.2.mem_toFinset.mpr ht
  · intro t ht
    rw [hlim t] at ht
    rw [Set.Finite.mem_toFinset]
    intro heq
    exact ht (by rw [heq])

lemma I1_Icc (a b : ℝ) (hab : a ≤ b) :
    IsStep1 (fun t => if a ≤ t ∧ t ≤ b then (1 : ℤ) else 0) ∧
    I1 (fun t => if a ≤ t ∧ t ≤ b then (1 : ℤ) else 0) = 1 := by
  classical
  let f : ℝ → ℤ := fun t => if a ≤ t ∧ t ≤ b then 1 else 0
  have hlim : ∀ t : ℝ, HasLeftLim f t (if a < t ∧ t ≤ b then 1 else 0) := by
    intro t
    by_cases h1 : t ≤ a
    · have hcond : ¬ (a < t ∧ t ≤ b) := by intro h; linarith
      rw [if_neg hcond]
      refine ⟨1, by norm_num, fun s _ hst => ?_⟩
      simp only [f]
      rw [if_neg]; intro h; linarith
    · by_cases h2 : t ≤ b
      · have hcond : a < t ∧ t ≤ b := ⟨by linarith, h2⟩
        rw [if_pos hcond]
        refine ⟨t - a, by linarith, fun s hs1 hs2 => ?_⟩
        simp only [f]
        rw [if_pos ⟨by linarith, by linarith⟩]
      · have hcond : ¬ (a < t ∧ t ≤ b) := by intro h; exact h2 h.2
        rw [if_neg hcond]
        refine ⟨t - b, by linarith, fun s hs1 _ => ?_⟩
        simp only [f]
        rw [if_neg]; intro h; linarith
  have hdiff : ∀ t : ℝ, f t ≠ leftLim f t → t = a := by
    intro t ht
    rw [leftLim_eq (hlim t)] at ht
    by_contra hne
    apply ht
    simp only [f]
    have hiff : (a ≤ t ∧ t ≤ b) ↔ (a < t ∧ t ≤ b) := by
      constructor
      · intro ⟨h1, h2⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
      · intro ⟨h1, h2⟩; exact ⟨le_of_lt h1, h2⟩
    simp only [hiff]
  have hstep : IsStep1 f := by
    refine ⟨fun t => ⟨_, hlim t⟩, ?_⟩
    exact (Set.finite_singleton a).subset fun t ht => hdiff t ht
  refine ⟨hstep, ?_⟩
  rw [I1_eq_sum (S := {a}) hstep (fun t ht => Finset.mem_singleton.mpr (hdiff t ht))]
  rw [Finset.sum_singleton, leftLim_eq (hlim a)]
  simp only [f, le_refl, hab, and_self, ↓reduceIte, lt_self_iff_false, false_and, sub_zero]

lemma I1_Ioo (a b : ℝ) (hab : a < b) :
    IsStep1 (fun t => if a < t ∧ t < b then (1 : ℤ) else 0) ∧
    I1 (fun t => if a < t ∧ t < b then (1 : ℤ) else 0) = -1 := by
  classical
  let f : ℝ → ℤ := fun t => if a < t ∧ t < b then 1 else 0
  have hlim : ∀ t : ℝ, HasLeftLim f t (if a < t ∧ t ≤ b then 1 else 0) := by
    intro t
    by_cases h1 : t ≤ a
    · have hcond : ¬ (a < t ∧ t ≤ b) := by intro h; linarith
      rw [if_neg hcond]
      refine ⟨1, by norm_num, fun s _ hst => ?_⟩
      simp only [f]
      rw [if_neg]; intro h; linarith
    · by_cases h2 : t ≤ b
      · have hcond : a < t ∧ t ≤ b := ⟨by linarith, h2⟩
        rw [if_pos hcond]
        refine ⟨t - a, by linarith, fun s hs1 hs2 => ?_⟩
        simp only [f]
        rw [if_pos ⟨by linarith, by linarith⟩]
      · have hcond : ¬ (a < t ∧ t ≤ b) := by intro h; exact h2 h.2
        rw [if_neg hcond]
        refine ⟨t - b, by linarith, fun s hs1 _ => ?_⟩
        simp only [f]
        rw [if_neg]; intro h; linarith
  have hdiff : ∀ t : ℝ, f t ≠ leftLim f t → t = b := by
    intro t ht
    rw [leftLim_eq (hlim t)] at ht
    by_contra hne
    apply ht
    simp only [f]
    have hiff : (a < t ∧ t < b) ↔ (a < t ∧ t ≤ b) := by
      constructor
      · intro ⟨h1, h2⟩; exact ⟨h1, le_of_lt h2⟩
      · intro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
    simp only [hiff]
  have hstep : IsStep1 f := by
    refine ⟨fun t => ⟨_, hlim t⟩, ?_⟩
    exact (Set.finite_singleton b).subset fun t ht => hdiff t ht
  refine ⟨hstep, ?_⟩
  rw [I1_eq_sum (S := {b}) hstep (fun t ht => Finset.mem_singleton.mpr (hdiff t ht))]
  rw [Finset.sum_singleton, leftLim_eq (hlim b)]
  simp only [f, lt_self_iff_false, and_false, ↓reduceIte, hab, le_refl, and_self, zero_sub]

noncomputable def indSet {α : Type*} (S : Set α) (x : α) : ℤ := by
  classical
  exact if x ∈ S then 1 else 0

lemma indSet_pos {α : Type*} {S : Set α} {x : α} (hx : x ∈ S) : indSet S x = 1 := by
  classical
  simp only [indSet, if_pos hx]

lemma indSet_neg {α : Type*} {S : Set α} {x : α} (hx : x ∉ S) : indSet S x = 0 := by
  classical
  simp only [indSet, if_neg hx]

noncomputable def Im : (m : ℕ) → ((Fin m → ℝ) → ℤ) → ℤ
  | 0, f => f Fin.elim0
  | m + 1, f => I1 (fun t => Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t)))

def IsStepM : (m : ℕ) → ((Fin m → ℝ) → ℤ) → Prop
  | 0, _ => True
  | m + 1, f =>
    (∀ t : ℝ, IsStepM m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t))) ∧
    IsStep1 (fun t => Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t)))

lemma isStepM_zero (m : ℕ) : IsStepM m (fun _ => (0 : ℤ)) ∧ Im m (fun _ => (0 : ℤ)) = 0 := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    refine ⟨⟨fun _ => ih.1, ?_⟩, ?_⟩
    · simp only [ih.2]; exact isStep1_zero
    · simp only [Im, ih.2]; exact I1_zero

lemma isStepM_add (m : ℕ) {f g : (Fin m → ℝ) → ℤ} (hf : IsStepM m f) (hg : IsStepM m g) :
    IsStepM m (fun x => f x + g x) ∧ Im m (fun x => f x + g x) = Im m f + Im m g := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    have hslice : ∀ t : ℝ,
        IsStepM m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t) + g (Fin.snoc (α := fun _ => ℝ) y t)) ∧
        Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t) + g (Fin.snoc (α := fun _ => ℝ) y t)) =
          Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t)) +
            Im m (fun y => g (Fin.snoc (α := fun _ => ℝ) y t)) :=
      fun t => ih (hf.1 t) (hg.1 t)
    have hfun : (fun t => Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t) +
          g (Fin.snoc (α := fun _ => ℝ) y t))) =
        (fun t => Im m (fun y => f (Fin.snoc (α := fun _ => ℝ) y t)) +
          Im m (fun y => g (Fin.snoc (α := fun _ => ℝ) y t))) :=
      funext fun t => (hslice t).2
    refine ⟨⟨fun t => (hslice t).1, ?_⟩, ?_⟩
    · rw [hfun]; exact isStep1_add hf.2 hg.2
    · simp only [Im]; rw [hfun]; exact I1_add hf.2 hg.2

lemma isStepM_sum {ι : Type*} [DecidableEq ι] (m : ℕ) (s : Finset ι)
    (F : ι → (Fin m → ℝ) → ℤ) (hF : ∀ i ∈ s, IsStepM m (F i)) :
    IsStepM m (fun x => ∑ i ∈ s, F i x) ∧ Im m (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, Im m (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using isStepM_zero m
  | insert a s ha ih =>
    have hFa : IsStepM m (F a) := hF a (Finset.mem_insert_self a s)
    have hFs := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun x => ∑ i ∈ insert a s, F i x) = (fun x => F a x + ∑ i ∈ s, F i x) :=
      funext fun x => Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have hadd := isStepM_add m hFa hFs.1
    exact ⟨hadd.1, by rw [hadd.2, hFs.2]⟩

lemma fin_snoc_comb {m : ℕ} (a b : ℝ) (hab : a + b = 1) (y₁ y₂ : Fin m → ℝ) (t : ℝ) :
    Fin.snoc (α := fun _ => ℝ) (a • y₁ + b • y₂) t =
      a • Fin.snoc (α := fun _ => ℝ) y₁ t + b • Fin.snoc (α := fun _ => ℝ) y₂ t := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [Fin.snoc_last, ← add_mul, hab]
  · intro j
    simp [Fin.snoc_castSucc]

lemma fin_snoc_eq_self {m : ℕ} (x : Fin (m + 1) → ℝ) :
    Fin.snoc (α := fun _ => ℝ) (Fin.init x) (x (Fin.last m)) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp [Fin.init]

lemma Im_compact_convex (m : ℕ) (K : Set (Fin m → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty) :
    IsStepM m (indSet K) ∧ Im m (indSet K) = 1 := by
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    have h0 : Fin.elim0 = x := Subsingleton.elim _ _
    refine ⟨trivial, ?_⟩
    simp only [Im]
    rw [h0]
    exact indSet_pos hx
  | succ m ih =>
    let K_t : ℝ → Set (Fin m → ℝ) := fun t => {y | Fin.snoc (α := fun _ => ℝ) y t ∈ K}
    have hsnoc_cont : ∀ t : ℝ, Continuous (fun y : Fin m → ℝ => Fin.snoc (α := fun _ => ℝ) y t) := by
      intro t
      refine continuous_pi fun i => ?_
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]; exact continuous_const
      · intro j; simp only [Fin.snoc_castSucc]; exact continuous_apply j
    have hinit_cont : Continuous (fun x : Fin (m + 1) → ℝ => Fin.init x) :=
      continuous_pi fun j => continuous_apply j.castSucc
    have hKt_compact : ∀ t : ℝ, IsCompact (K_t t) := by
      intro t
      refine (hK.image hinit_cont).of_isClosed_subset (hK.isClosed.preimage (hsnoc_cont t)) ?_
      intro y hy
      refine ⟨Fin.snoc (α := fun _ => ℝ) y t, hy, ?_⟩
      ext j
      simp [Fin.init]
    have hKt_conv : ∀ t : ℝ, Convex ℝ (K_t t) := by
      intro t y₁ hy₁ y₂ hy₂ a b ha hb hab
      change Fin.snoc (α := fun _ => ℝ) (a • y₁ + b • y₂) t ∈ K
      rw [fin_snoc_comb a b hab y₁ y₂ t]
      exact hconv hy₁ hy₂ ha hb hab
    have hslice : ∀ t : ℝ,
        IsStepM m (fun y => indSet K (Fin.snoc (α := fun _ => ℝ) y t)) ∧
        Im m (fun y => indSet K (Fin.snoc (α := fun _ => ℝ) y t)) =
          by classical exact if (K_t t).Nonempty then 1 else 0 := by
      intro t
      classical
      have hind_eq : (fun y => indSet K (Fin.snoc (α := fun _ => ℝ) y t)) = indSet (K_t t) := rfl
      rw [hind_eq]
      by_cases hnt : (K_t t).Nonempty
      · rw [if_pos hnt]
        exact ih (K_t t) (hKt_compact t) (hKt_conv t) hnt
      · rw [if_neg hnt]
        have hzero : indSet (K_t t) = fun _ => 0 := by
          ext y
          exact indSet_neg fun hy => hnt ⟨y, hy⟩
        rw [hzero]
        exact isStepM_zero m
    let proj : (Fin (m + 1) → ℝ) → ℝ := fun x => x (Fin.last m)
    let S : Set ℝ := proj '' K
    have hS_comp : IsCompact S := hK.image (continuous_apply (Fin.last m))
    have hS_ne : S.Nonempty := hne.image proj
    have hS_conv : Convex ℝ S := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
      exact ⟨a • x₁ + b • x₂, hconv hx₁ hx₂ ha hb hab, rfl⟩
    obtain ⟨a, haS, hamin⟩ := hS_comp.exists_isMinOn hS_ne continuousOn_id
    obtain ⟨b, hbS, hbmax⟩ := hS_comp.exists_isMaxOn hS_ne continuousOn_id
    have hab : a ≤ b := hamin hbS
    have hSeq : ∀ t : ℝ, (K_t t).Nonempty ↔ a ≤ t ∧ t ≤ b := by
      intro t
      have hne_iff : (K_t t).Nonempty ↔ t ∈ S := by
        constructor
        · rintro ⟨y, hy⟩; exact ⟨Fin.snoc (α := fun _ => ℝ) y t, hy, by simp [proj]⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨Fin.init x, by change Fin.snoc (α := fun _ => ℝ) (Fin.init x) (x (Fin.last m)) ∈ K; rwa [fin_snoc_eq_self]⟩
      rw [hne_iff]
      constructor
      · intro ht; exact ⟨hamin ht, hbmax ht⟩
      · intro ⟨hat, htb⟩; exact hS_conv.ordConnected.out haS hbS ⟨hat, htb⟩
    have hfun : (fun t => Im m (fun y => indSet K (Fin.snoc (α := fun _ => ℝ) y t))) =
        (fun t => if a ≤ t ∧ t ≤ b then (1 : ℤ) else 0) := by
      ext t
      rw [(hslice t).2]
      classical
      simp only [hSeq t]
    have hicc := I1_Icc a b hab
    refine ⟨⟨fun t => (hslice t).1, ?_⟩, ?_⟩
    · rw [hfun]; exact hicc.1
    · simp only [Im]; rw [hfun]; exact hicc.2

def IsRelOpenConvex {m : ℕ} (O : Set (Fin m → ℝ)) : Prop :=
  O.Nonempty ∧ Convex ℝ O ∧ (∃ R : ℝ, ∀ x ∈ O, ∀ i : Fin m, |x i| ≤ R) ∧
    ∀ x ∈ O, ∀ v ∈ vectorSpan ℝ O, ∃ ε : ℝ, 0 < ε ∧ x + ε • v ∈ O

lemma vsub_mem_vectorSpan_of_mem {m : ℕ} {O : Set (Fin m → ℝ)} {x y : Fin m → ℝ}
    (hx : x ∈ O) (hy : y ∈ O) : x - y ∈ vectorSpan ℝ O :=
  vsub_mem_vectorSpan ℝ hx hy

lemma fin_snoc_zero_mem_vectorSpan {m : ℕ} {O : Set (Fin (m + 1) → ℝ)} {t : ℝ}
    {w : Fin m → ℝ} (hw : w ∈ vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y t ∈ O}) :
    Fin.snoc (α := fun _ => ℝ) w 0 ∈ vectorSpan ℝ O := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun u => Fin.snoc (α := fun _ => ℝ) u 0
      map_add' := fun u v => by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      map_smul' := fun r u => by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
  have hmem : L w ∈ Submodule.map L (vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y t ∈ O}) :=
    Submodule.mem_map_of_mem hw
  have hsub : Submodule.map L (vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y t ∈ O}) ≤
      vectorSpan ℝ O := by
    rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
    rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    change Fin.snoc (α := fun _ => ℝ) (y₁ - y₂) 0 ∈ vectorSpan ℝ O
    have heq : Fin.snoc (α := fun _ => ℝ) (y₁ - y₂) (0 : ℝ) =
        Fin.snoc (α := fun _ => ℝ) y₁ t - Fin.snoc (α := fun _ => ℝ) y₂ t := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp
    rw [heq]
    exact vsub_mem_vectorSpan_of_mem hy₁ hy₂
  exact hsub hmem

lemma fin_init_mem_vectorSpan_of_const {m : ℕ} {O : Set (Fin (m + 1) → ℝ)} {c : ℝ}
    (hc : ∀ x ∈ O, x (Fin.last m) = c) {v : Fin (m + 1) → ℝ} (hv : v ∈ vectorSpan ℝ O) :
    v (Fin.last m) = 0 ∧ Fin.init v ∈ vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y c ∈ O} := by
  have h0 : v (Fin.last m) = 0 := by
    let P : Submodule ℝ (Fin (m + 1) → ℝ) :=
      { carrier := {u | u (Fin.last m) = 0}, add_mem' := fun {a b} ha hb => by change a _ + b _ = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun r {a} ha => by change r * a _ = 0; rw [ha, mul_zero] }
    have hle : vectorSpan ℝ O ≤ P := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro u ⟨x₁, hx₁, x₂, hx₂, rfl⟩
      change x₁ (Fin.last m) - x₂ (Fin.last m) = 0
      rw [hc x₁ hx₁, hc x₂ hx₂, sub_self]
    exact hle hv
  refine ⟨h0, ?_⟩
  let L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := Fin.init
      map_add' := fun u₁ u₂ => by ext j; simp [Fin.init]
      map_smul' := fun r u => by ext j; simp [Fin.init] }
  have hsub : Submodule.map L (vectorSpan ℝ O) ≤
      vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y c ∈ O} := by
    rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
    rintro u ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    change Fin.init (x₁ - x₂) ∈ vectorSpan ℝ {y : Fin m → ℝ | Fin.snoc (α := fun _ => ℝ) y c ∈ O}
    have h1 : Fin.snoc (α := fun _ => ℝ) (Fin.init x₁) c ∈ O := by
      rw [← hc x₁ hx₁, fin_snoc_eq_self]; exact hx₁
    have h2 : Fin.snoc (α := fun _ => ℝ) (Fin.init x₂) c ∈ O := by
      rw [← hc x₂ hx₂, fin_snoc_eq_self]; exact hx₂
    have heq : Fin.init (x₁ - x₂) = Fin.init x₁ - Fin.init x₂ := by ext j; simp [Fin.init]
    rw [heq]
    exact vsub_mem_vectorSpan_of_mem h1 h2
  exact hsub (Submodule.mem_map_of_mem hv)

lemma Im_relOpen_convex (m : ℕ) (O : Set (Fin m → ℝ)) (hO : IsRelOpenConvex O) :
    IsStepM m (indSet O) ∧ Im m (indSet O) = (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ O)) := by
  induction m with
  | zero =>
    obtain ⟨x, hx⟩ := hO.1
    have h0 : Fin.elim0 = x := Subsingleton.elim _ _
    have hbot : vectorSpan ℝ O = ⊥ := Subsingleton.elim _ _
    refine ⟨trivial, ?_⟩
    simp only [Im]
    rw [h0, indSet_pos hx, hbot, finrank_bot, pow_zero]
  | succ m ih =>
    let O_t : ℝ → Set (Fin m → ℝ) := fun t => {y | Fin.snoc (α := fun _ => ℝ) y t ∈ O}
    obtain ⟨hne, hconv, ⟨R, hR⟩, hopen⟩ := hO
    have hOt_conv : ∀ t : ℝ, Convex ℝ (O_t t) := by
      intro t y₁ hy₁ y₂ hy₂ a b ha hb hab
      change Fin.snoc (α := fun _ => ℝ) (a • y₁ + b • y₂) t ∈ O
      rw [fin_snoc_comb a b hab y₁ y₂ t]
      exact hconv hy₁ hy₂ ha hb hab
    have hOt_bdd : ∀ t : ℝ, ∃ R' : ℝ, ∀ y ∈ O_t t, ∀ i : Fin m, |y i| ≤ R' := by
      intro t
      refine ⟨R, fun y hy i => ?_⟩
      simpa only [Fin.snoc_castSucc] using hR (Fin.snoc (α := fun _ => ℝ) y t) hy i.castSucc
    have hOt_open : ∀ t : ℝ, ∀ y ∈ O_t t, ∀ w ∈ vectorSpan ℝ (O_t t),
        ∃ ε : ℝ, 0 < ε ∧ y + ε • w ∈ O_t t := by
      intro t y hy w hw
      have hvw : Fin.snoc (α := fun _ => ℝ) w 0 ∈ vectorSpan ℝ O := fin_snoc_zero_mem_vectorSpan hw
      obtain ⟨ε, hε, hmem⟩ := hopen (Fin.snoc (α := fun _ => ℝ) y t) hy (Fin.snoc (α := fun _ => ℝ) w 0) hvw
      refine ⟨ε, hε, ?_⟩
      change Fin.snoc (α := fun _ => ℝ) (y + ε • w) t ∈ O
      have heq : Fin.snoc (α := fun _ => ℝ) (y + ε • w) t =
          Fin.snoc (α := fun _ => ℝ) y t + ε • Fin.snoc (α := fun _ => ℝ) w 0 := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp
      rw [heq]
      exact hmem
    by_cases hconst : ∃ c : ℝ, ∀ x ∈ O, x (Fin.last m) = c
    · obtain ⟨c, hc⟩ := hconst
      obtain ⟨x₀, hx₀⟩ := hne
      have hOc_ne : (O_t c).Nonempty :=
        ⟨Fin.init x₀, by change Fin.snoc (α := fun _ => ℝ) (Fin.init x₀) c ∈ O; rw [← hc x₀ hx₀, fin_snoc_eq_self]; exact hx₀⟩
      have hOc_rel : IsRelOpenConvex (O_t c) := ⟨hOc_ne, hOt_conv c, hOt_bdd c, hOt_open c⟩
      have hrank : Module.finrank ℝ (vectorSpan ℝ (O_t c)) = Module.finrank ℝ (vectorSpan ℝ O) := by
        let e : vectorSpan ℝ (O_t c) ≃ₗ[ℝ] vectorSpan ℝ O :=
          { toFun := fun w => ⟨Fin.snoc (α := fun _ => ℝ) w.1 0, fin_snoc_zero_mem_vectorSpan w.2⟩
            map_add' := fun w₁ w₂ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
            map_smul' := fun r w => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
            invFun := fun v => ⟨Fin.init v.1, (fin_init_mem_vectorSpan_of_const hc v.2).2⟩
            left_inv := fun w => by ext j; simp [Fin.init]
            right_inv := fun v => by
              ext i
              refine Fin.lastCases ?_ ?_ i
              · simp [(fin_init_mem_vectorSpan_of_const hc v.2).1]
              · intro j; simp [Fin.init] }
        exact e.finrank_eq
      have hslice : ∀ t : ℝ,
          IsStepM m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) ∧
          Im m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) =
            (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ O)) * (if c ≤ t ∧ t ≤ c then 1 else 0) := by
        intro t
        have hind_eq : (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) = indSet (O_t t) := rfl
        rw [hind_eq]
        by_cases htc : t = c
        · subst htc
          have hih := ih (O_t t) hOc_rel
          rw [hrank] at hih
          simpa only [le_refl, and_self, ↓reduceIte, mul_one] using hih
        · have hzero : indSet (O_t t) = fun _ => 0 := by
            ext y
            exact indSet_neg fun hy => by
              have := hc (Fin.snoc (α := fun _ => ℝ) y t) hy
              simp only [Fin.snoc_last] at this
              exact htc this
          rw [hzero]
          have hcond : ¬ (c ≤ t ∧ t ≤ c) := fun h => htc (le_antisymm h.2 h.1)
          rw [if_neg hcond, mul_zero]
          exact isStepM_zero m
      have hfun : (fun t => Im m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t))) =
          (fun t => (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ O)) *
            (if c ≤ t ∧ t ≤ c then (1 : ℤ) else 0)) :=
        funext fun t => (hslice t).2
      have hicc := I1_Icc c c le_rfl
      refine ⟨⟨fun t => (hslice t).1, ?_⟩, ?_⟩
      · rw [hfun]; exact isStep1_mul_const _ hicc.1
      · simp only [Im]; rw [hfun, I1_mul_const _ hicc.1, hicc.2, mul_one]
    · push_neg at hconst
      obtain ⟨x₁, hx₁⟩ := hne
      obtain ⟨x₂, hx₂, hx12⟩ := hconst (x₁ (Fin.last m))
      let proj : (Fin (m + 1) → ℝ) → ℝ := fun x => x (Fin.last m)
      let S : Set ℝ := proj '' O
      have hS_ne : S.Nonempty := ⟨proj x₁, x₁, hx₁, rfl⟩
      have hS_bddB : BddBelow S := ⟨-R, by
        rintro _ ⟨x, hx, rfl⟩
        exact (abs_le.mp (hR x hx (Fin.last m))).1⟩
      have hS_bddA : BddAbove S := ⟨R, by
        rintro _ ⟨x, hx, rfl⟩
        exact (abs_le.mp (hR x hx (Fin.last m))).2⟩
      have hS_conv : Convex ℝ S := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb hab
        exact ⟨a • u + b • w, hconv hu hw ha hb hab, rfl⟩
      let a := sInf S
      let b := sSup S
      have hS_open_pt : ∀ t ∈ S, a < t ∧ t < b := by
        rintro t ⟨x, hx, rfl⟩
        let v := x₂ - x₁
        have hv : v ∈ vectorSpan ℝ O := vsub_mem_vectorSpan_of_mem hx₂ hx₁
        have hvne : v (Fin.last m) ≠ 0 := sub_ne_zero.mpr hx12
        have hnv : -v ∈ vectorSpan ℝ O := Submodule.neg_mem _ hv
        obtain ⟨ε₁, hε₁, hmem₁⟩ := hopen x hx v hv
        obtain ⟨ε₂, hε₂, hmem₂⟩ := hopen x hx (-v) hnv
        have ht₁ : proj x + ε₁ * v (Fin.last m) ∈ S := ⟨x + ε₁ • v, hmem₁, rfl⟩
        have ht₂ : proj x - ε₂ * v (Fin.last m) ∈ S :=
          ⟨x + ε₂ • (-v), hmem₂, by simp [proj, sub_eq_add_neg]⟩
        rcases lt_or_gt_of_ne hvne with hvneg | hvpos
        · have hlt1 : proj x + ε₁ * v (Fin.last m) < proj x := by nlinarith
          have hgt2 : proj x < proj x - ε₂ * v (Fin.last m) := by nlinarith
          exact ⟨lt_of_le_of_lt (csInf_le hS_bddB ht₁) hlt1,
            lt_of_lt_of_le hgt2 (le_csSup hS_bddA ht₂)⟩
        · have hgt1 : proj x < proj x + ε₁ * v (Fin.last m) := by nlinarith
          have hlt2 : proj x - ε₂ * v (Fin.last m) < proj x := by nlinarith
          exact ⟨lt_of_le_of_lt (csInf_le hS_bddB ht₂) hlt2,
            lt_of_lt_of_le hgt1 (le_csSup hS_bddA ht₁)⟩
      have hab : a < b := by
        have h := hS_open_pt (proj x₁) ⟨x₁, hx₁, rfl⟩
        linarith
      have hSeq : ∀ t : ℝ, (O_t t).Nonempty ↔ a < t ∧ t < b := by
        intro t
        have hne_iff : (O_t t).Nonempty ↔ t ∈ S := by
          constructor
          · rintro ⟨y, hy⟩; exact ⟨Fin.snoc (α := fun _ => ℝ) y t, hy, by simp [proj]⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨Fin.init x, by change Fin.snoc (α := fun _ => ℝ) (Fin.init x) (x (Fin.last m)) ∈ O; rwa [fin_snoc_eq_self]⟩
        rw [hne_iff]
        constructor
        · exact hS_open_pt t
        · intro ⟨hat, htb⟩
          obtain ⟨t₁, ht₁S, ht₁⟩ := exists_lt_of_csInf_lt hS_ne hat
          obtain ⟨t₂, ht₂S, ht₂⟩ := exists_lt_of_lt_csSup hS_ne htb
          exact hS_conv.ordConnected.out ht₁S ht₂S ⟨le_of_lt ht₁, le_of_lt ht₂⟩
      have hrank_pos : ∀ t : ℝ, (O_t t).Nonempty →
          Module.finrank ℝ (vectorSpan ℝ O) = Module.finrank ℝ (vectorSpan ℝ (O_t t)) + 1 := by
        intro t ⟨y₀, hy₀⟩
        let φ : vectorSpan ℝ O →ₗ[ℝ] ℝ :=
          { toFun := fun v => v.1 (Fin.last m)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hsurj : LinearMap.range φ = ⊤ := by
          rw [eq_top_iff]
          intro r _
          let v := x₂ - x₁
          have hv : v ∈ vectorSpan ℝ O := vsub_mem_vectorSpan_of_mem hx₂ hx₁
          have hvne : v (Fin.last m) ≠ 0 := sub_ne_zero.mpr hx12
          refine ⟨⟨(r / v (Fin.last m)) • v, Submodule.smul_mem _ _ hv⟩, ?_⟩
          change (r / v (Fin.last m)) * v (Fin.last m) = r
          exact div_mul_cancel₀ r hvne
        have hker : Module.finrank ℝ (LinearMap.ker φ) = Module.finrank ℝ (vectorSpan ℝ (O_t t)) := by
          let e : vectorSpan ℝ (O_t t) ≃ₗ[ℝ] LinearMap.ker φ :=
            { toFun := fun w => ⟨⟨Fin.snoc (α := fun _ => ℝ) w.1 0, fin_snoc_zero_mem_vectorSpan w.2⟩, by simp [φ]⟩
              map_add' := fun _ _ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
              map_smul' := fun _ _ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
              invFun := fun v => ⟨Fin.init v.1.1, by
                obtain ⟨ε, hε, hmem⟩ := hopen (Fin.snoc (α := fun _ => ℝ) y₀ t) hy₀ v.1.1 v.1.2
                have hv0 : v.1.1 (Fin.last m) = 0 := v.2
                have hyt : y₀ + ε • Fin.init v.1.1 ∈ O_t t := by
                  change Fin.snoc (α := fun _ => ℝ) (y₀ + ε • Fin.init v.1.1) t ∈ O
                  have heq : Fin.snoc (α := fun _ => ℝ) (y₀ + ε • Fin.init v.1.1) t =
                      Fin.snoc (α := fun _ => ℝ) y₀ t + ε • v.1.1 := by
                    ext i
                    refine Fin.lastCases ?_ ?_ i
                    · simp [hv0]
                    · intro j; simp [Fin.init]
                  rw [heq]
                  exact hmem
                have hdiff : ε • Fin.init v.1.1 ∈ vectorSpan ℝ (O_t t) := by
                  have heq : ε • Fin.init v.1.1 = (y₀ + ε • Fin.init v.1.1) - y₀ := by abel
                  rw [heq]
                  exact vsub_mem_vectorSpan_of_mem hyt hy₀
                have hsmul := Submodule.smul_mem (vectorSpan ℝ (O_t t)) ε⁻¹ hdiff
                rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε), one_smul] at hsmul⟩
              left_inv := fun w => by ext j; simp [Fin.init]
              right_inv := fun v => by
                ext i
                refine Fin.lastCases ?_ ?_ i
                · simp only [Fin.snoc_last]; exact (v.2 : v.1.1 (Fin.last m) = 0).symm
                · intro j; simp [Fin.init] }
          exact e.finrank_eq.symm
        have hrn := φ.finrank_range_add_finrank_ker
        rw [hsurj, finrank_top, Module.finrank_self, hker, add_comm] at hrn
        exact hrn.symm
      have hd_pos : 1 ≤ Module.finrank ℝ (vectorSpan ℝ O) := by
        obtain ⟨t₀, ht₀⟩ := hS_ne
        have hnt₀ : (O_t t₀).Nonempty := by
          obtain ⟨x, hx, rfl⟩ := ht₀
          exact ⟨Fin.init x, by change Fin.snoc (α := fun _ => ℝ) (Fin.init x) (x (Fin.last m)) ∈ O; rwa [fin_snoc_eq_self]⟩
        have := hrank_pos t₀ hnt₀
        omega
      let d' := Module.finrank ℝ (vectorSpan ℝ O) - 1
      have hd_eq : Module.finrank ℝ (vectorSpan ℝ O) = d' + 1 := by omega
      have hslice : ∀ t : ℝ,
          IsStepM m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) ∧
          Im m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) =
            (-1 : ℤ) ^ d' * (if a < t ∧ t < b then 1 else 0) := by
        intro t
        have hind_eq : (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t)) = indSet (O_t t) := rfl
        rw [hind_eq]
        by_cases hnt : (O_t t).Nonempty
        · have hcond : a < t ∧ t < b := (hSeq t).mp hnt
          rw [if_pos hcond, mul_one]
          have hih := ih (O_t t) ⟨hnt, hOt_conv t, hOt_bdd t, hOt_open t⟩
          have hr := hrank_pos t hnt
          have hrd : Module.finrank ℝ (vectorSpan ℝ (O_t t)) = d' := by omega
          rw [hrd] at hih
          exact hih
        · have hcond : ¬ (a < t ∧ t < b) := fun h => hnt ((hSeq t).mpr h)
          rw [if_neg hcond, mul_zero]
          have hzero : indSet (O_t t) = fun _ => 0 := by
            ext y
            exact indSet_neg fun hy => hnt ⟨y, hy⟩
          rw [hzero]
          exact isStepM_zero m
      have hfun : (fun t => Im m (fun y => indSet O (Fin.snoc (α := fun _ => ℝ) y t))) =
          (fun t => (-1 : ℤ) ^ d' * (if a < t ∧ t < b then (1 : ℤ) else 0)) :=
        funext fun t => (hslice t).2
      have hioo := I1_Ioo a b hab
      refine ⟨⟨fun t => (hslice t).1, ?_⟩, ?_⟩
      · rw [hfun]; exact isStep1_mul_const _ hioo.1
      · simp only [Im]; rw [hfun, I1_mul_const _ hioo.1, hioo.2, hd_eq, pow_succ]

def permSupp {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun i => (i, π i)

lemma permSupp_card {n : ℕ} (π : Equiv.Perm (Fin n)) : (permSupp π).card = n := by
  unfold permSupp
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
  simp

lemma permSupp_inj {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} (h : permSupp π₁ = permSupp π₂) :
    π₁ = π₂ := by
  refine Equiv.ext fun i => ?_
  have hi : (i, π₁ i) ∈ permSupp π₁ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [h] at hi
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hij : j = i := (Prod.mk.inj hj).1
  subst hij
  exact (Prod.mk.inj hj).2.symm

lemma permSupp_eq_of_subset {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : permSupp π₁ ⊆ permSupp π₂) : π₁ = π₂ := by
  apply permSupp_inj
  exact Finset.eq_of_subset_of_card_le h (by rw [permSupp_card, permSupp_card])

def birkhoffFace {n : ℕ} (Z : Finset (Fin n × Fin n)) : Set (Fin (n * n) → ℝ) :=
  {x | (∀ e : Fin n × Fin n, 0 ≤ x (finProdFinEquiv e)) ∧
       (∀ e : Fin n × Fin n, e ∉ Z → x (finProdFinEquiv e) = 0) ∧
       (∀ i : Fin n, ∑ j : Fin n, x (finProdFinEquiv (i, j)) = 1) ∧
       (∀ j : Fin n, ∑ i : Fin n, x (finProdFinEquiv (i, j)) = 1)}

def birkhoffOpen {n : ℕ} (U : Finset (Fin n × Fin n)) : Set (Fin (n * n) → ℝ) :=
  {x | (∀ e : Fin n × Fin n, e ∈ U → 0 < x (finProdFinEquiv e)) ∧
       (∀ e : Fin n × Fin n, e ∉ U → x (finProdFinEquiv e) = 0) ∧
       (∀ i : Fin n, ∑ j : Fin n, x (finProdFinEquiv (i, j)) = 1) ∧
       (∀ j : Fin n, ∑ i : Fin n, x (finProdFinEquiv (i, j)) = 1)}

def permVec {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin (n * n) → ℝ :=
  fun k => if (finProdFinEquiv.symm k).2 = π (finProdFinEquiv.symm k).1 then 1 else 0

lemma permVec_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    permVec π (finProdFinEquiv (i, j)) = if j = π i then 1 else 0 := by
  simp [permVec]

lemma permVec_mem_birkhoffFace {n : ℕ} {Z : Finset (Fin n × Fin n)} {π : Equiv.Perm (Fin n)}
    (hπ : permSupp π ⊆ Z) : permVec π ∈ birkhoffFace Z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨i, j⟩
    rw [permVec_apply]
    split_ifs <;> norm_num
  · intro ⟨i, j⟩ hne
    rw [permVec_apply]
    rw [if_neg]
    intro hji
    subst hji
    exact hne (hπ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro i
    simp [permVec_apply]
  · intro j
    have hsum : ∑ i : Fin n, permVec π (finProdFinEquiv (i, j)) =
        ∑ i : Fin n, if i = π.symm j then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [permVec_apply]
      have hiff : j = π i ↔ i = π.symm j := by
        constructor
        · intro h; rw [h, Equiv.symm_apply_apply]
        · intro h; rw [h, Equiv.apply_symm_apply]
      simp only [hiff]
    rw [hsum]
    simp

lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : α => (0 : ℝ)))
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hfs

lemma birkhoffFace_compact_convex {n : ℕ} (Z : Finset (Fin n × Fin n)) :
    IsCompact (birkhoffFace Z) ∧ Convex ℝ (birkhoffFace Z) := by
  have hsub : birkhoffFace Z ⊆ Set.pi Set.univ (fun _ : Fin (n * n) => Set.Icc (0 : ℝ) 1) := by
    intro x hx k _
    let e := finProdFinEquiv.symm k
    have he : finProdFinEquiv e = k := Equiv.apply_symm_apply _ _
    rw [← he]
    refine ⟨hx.1 e, ?_⟩
    have hle : x (finProdFinEquiv (e.1, e.2)) ≤ ∑ j : Fin n, x (finProdFinEquiv (e.1, j)) :=
      Finset.single_le_sum (fun j _ => hx.1 (e.1, j)) (Finset.mem_univ e.2)
    rw [hx.2.2.1 e.1] at hle
    exact hle
  have hclosed : IsClosed (birkhoffFace Z) := by
    have h1 : IsClosed {x : Fin (n * n) → ℝ | ∀ e : Fin n × Fin n, 0 ≤ x (finProdFinEquiv e)} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply _)
    have h2 : IsClosed {x : Fin (n * n) → ℝ | ∀ e : Fin n × Fin n, e ∉ Z → x (finProdFinEquiv e) = 0} := by
      rw [Set.setOf_forall]
      refine isClosed_iInter fun e => ?_
      rw [Set.setOf_forall]
      exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
    have h3 : IsClosed {x : Fin (n * n) → ℝ | ∀ i : Fin n, ∑ j : Fin n, x (finProdFinEquiv (i, j)) = 1} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (continuous_finset_sum_real _ _ fun j _ => continuous_apply _) continuous_const
    have h4 : IsClosed {x : Fin (n * n) → ℝ | ∀ j : Fin n, ∑ i : Fin n, x (finProdFinEquiv (i, j)) = 1} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun j => isClosed_eq (continuous_finset_sum_real _ _ fun i _ => continuous_apply _) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  refine ⟨(isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub, ?_⟩
  intro x hx y hy a b ha hb hab
  refine ⟨fun e => add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)), fun e he => by
    change a * x _ + b * y _ = 0
    rw [hx.2.1 e he, hy.2.1 e he, mul_zero, mul_zero, add_zero], fun i => by
    change ∑ j, (a * x (finProdFinEquiv (i, j)) + b * y (finProdFinEquiv (i, j))) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.1 i, hy.2.2.1 i]
    linarith, fun j => by
    change ∑ i, (a * x (finProdFinEquiv (i, j)) + b * y (finProdFinEquiv (i, j))) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.2 j, hy.2.2.2 j]
    linarith⟩

lemma exists_perm_of_birkhoffFace {n : ℕ} {Z : Finset (Fin n × Fin n)} {x : Fin (n * n) → ℝ}
    (hx : x ∈ birkhoffFace Z) : ∃ π : Equiv.Perm (Fin n), permSupp π ⊆ Z := by
  let t : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => (i, j) ∈ Z
  have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    have hle : (s.card : ℝ) ≤ ((s.biUnion t).card : ℝ) := by
      calc (s.card : ℝ)
          = ∑ i ∈ s, (1 : ℝ) := by simp
        _ = ∑ i ∈ s, ∑ j : Fin n, x (finProdFinEquiv (i, j)) := by
            refine Finset.sum_congr rfl fun i _ => (hx.2.2.1 i).symm
        _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, x (finProdFinEquiv (i, j)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnj => ?_).symm
            apply hx.2.1 (i, j)
            intro hij
            exact hnj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩⟩)
        _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, x (finProdFinEquiv (i, j)) := Finset.sum_comm
        _ ≤ ∑ j ∈ s.biUnion t, ∑ i : Fin n, x (finProdFinEquiv (i, j)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun i => hx.1 (i, j)
        _ = ∑ j ∈ s.biUnion t, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => hx.2.2.2 j
        _ = ((s.biUnion t).card : ℝ) := by simp
    exact_mod_cast hle
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact (Finset.mem_filter.mp (hf_mem i)).2

lemma exists_perm_through_edge_of_pos {n : ℕ} {U : Finset (Fin n × Fin n)} {x : Fin (n * n) → ℝ}
    (hx : x ∈ birkhoffOpen U) {u v : Fin n} (huv : (u, v) ∈ U) :
    ∃ π : Equiv.Perm (Fin n), permSupp π ⊆ U ∧ π u = v := by
  let I := {i : Fin n // i ≠ u}
  let J := {j : Fin n // j ≠ v}
  let t : I → Finset J := fun i => Finset.univ.filter fun j => (i.1, j.1) ∈ U
  have hpos : 0 < x (finProdFinEquiv (u, v)) := hx.1 (u, v) huv
  have hnonneg : ∀ e : Fin n × Fin n, 0 ≤ x (finProdFinEquiv e) := fun e => by
    by_cases he : e ∈ U
    · exact le_of_lt (hx.1 e he)
    · rw [hx.2.1 e he]
  have hhall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hlt
    push_neg at hlt
    have hle_nat : (s.biUnion t).card + 1 ≤ s.card := hlt
    have hle_real : ((s.biUnion t).card : ℝ) + 1 ≤ (s.card : ℝ) := by exact_mod_cast hle_nat
    let s' : Finset (Fin n) := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let b' : Finset (Fin n) := (s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩
    have hu_not : u ∉ s' := by
      simp only [s', Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨⟨i, hi⟩, _, h⟩
      exact hi h
    have hv_not : v ∉ b' := by
      simp only [b', Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨⟨j, hj⟩, _, h⟩
      exact hj h
    have hcol_v : ∑ i ∈ s', x (finProdFinEquiv (i, v)) ≤ 1 - x (finProdFinEquiv (u, v)) := by
      have hsum_le : ∑ i ∈ insert u s', x (finProdFinEquiv (i, v)) ≤
          ∑ i : Fin n, x (finProdFinEquiv (i, v)) :=
        Finset.sum_le_univ_sum_of_nonneg fun i => hnonneg (i, v)
      rw [Finset.sum_insert hu_not, hx.2.2.2 v] at hsum_le
      linarith
    have hrow_eq : ∑ i ∈ s', ∑ j : Fin n, x (finProdFinEquiv (i, j)) =
        ∑ i ∈ s', ∑ j ∈ insert v b', x (finProdFinEquiv (i, j)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnj => ?_).symm
      apply hx.2.1 (i, j)
      intro hij
      by_cases hjv : j = v
      · exact hnj (hjv ▸ Finset.mem_insert_self v b')
      · apply hnj
        apply Finset.mem_insert_of_mem
        simp only [b', Finset.mem_map, Function.Embedding.coeFn_mk]
        obtain ⟨⟨i', hi'⟩, hi's, rfl⟩ := Finset.mem_map.mp hi
        exact ⟨⟨j, hjv⟩, Finset.mem_biUnion.mpr ⟨⟨i', hi'⟩, hi's,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩, rfl⟩
    have hbound : (s.card : ℝ) ≤ (1 - x (finProdFinEquiv (u, v))) + ((s.biUnion t).card : ℝ) := by
      calc (s.card : ℝ)
          = (s'.card : ℝ) := by simp [s']
        _ = ∑ i ∈ s', (1 : ℝ) := by simp
        _ = ∑ i ∈ s', ∑ j : Fin n, x (finProdFinEquiv (i, j)) := by
            refine Finset.sum_congr rfl fun i _ => (hx.2.2.1 i).symm
        _ = ∑ i ∈ s', ∑ j ∈ insert v b', x (finProdFinEquiv (i, j)) := hrow_eq
        _ = ∑ i ∈ s', (x (finProdFinEquiv (i, v)) + ∑ j ∈ b', x (finProdFinEquiv (i, j))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_insert hv_not
        _ = (∑ i ∈ s', x (finProdFinEquiv (i, v))) + ∑ i ∈ s', ∑ j ∈ b', x (finProdFinEquiv (i, j)) :=
            Finset.sum_add_distrib
        _ = (∑ i ∈ s', x (finProdFinEquiv (i, v))) + ∑ j ∈ b', ∑ i ∈ s', x (finProdFinEquiv (i, j)) := by
            rw [Finset.sum_comm]
        _ ≤ (1 - x (finProdFinEquiv (u, v))) + ∑ j ∈ b', ∑ i : Fin n, x (finProdFinEquiv (i, j)) := by
            refine add_le_add hcol_v (Finset.sum_le_sum fun j _ => ?_)
            exact Finset.sum_le_univ_sum_of_nonneg fun i => hnonneg (i, j)
        _ = (1 - x (finProdFinEquiv (u, v))) + ∑ j ∈ b', (1 : ℝ) := by
            congr 1; refine Finset.sum_congr rfl fun j _ => hx.2.2.2 j
        _ = (1 - x (finProdFinEquiv (u, v))) + ((s.biUnion t).card : ℝ) := by simp [b']
    linarith
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  let g : Fin n → Fin n := fun i => if h : i = u then v else (f ⟨i, h⟩).1
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a = u <;> by_cases hb : b = u
    · rw [ha, hb]
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      exact False.elim ((f ⟨b, hb⟩).2 hab.symm)
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      exact False.elim ((f ⟨a, ha⟩).2 hab)
    · simp only [g, dif_neg ha, dif_neg hb] at hab
      have hsub : f ⟨a, ha⟩ = f ⟨b, hb⟩ := Subtype.ext hab
      exact congrArg Subtype.val (hf_inj hsub)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    change (i, g i) ∈ U
    by_cases hi : i = u
    · subst hi; simpa only [g, dif_pos rfl] using huv
    · simp only [g, dif_neg hi]
      exact (Finset.mem_filter.mp (hf_mem ⟨i, hi⟩)).2
  · change g u = v
    simp [g]

lemma birkhoffOpen_relOpenConvex {n : ℕ} {B U : Finset (Fin n × Fin n)}
    (hU : U ∈ (((Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B).powerset.filter
      fun S => S.Nonempty).image fun S => S.biUnion permSupp)) :
    IsRelOpenConvex (birkhoffOpen U) := by
  classical
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
  obtain ⟨_, hSne⟩ := Finset.mem_filter.mp hS
  have hScard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSne.card_pos
  let x₀ : Fin (n * n) → ℝ := fun k => (∑ π ∈ S, permVec π k) / (S.card : ℝ)
  have hx₀ : x₀ ∈ birkhoffOpen (S.biUnion permSupp) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ⟨i, j⟩ hij
      obtain ⟨π₀, hπ₀S, hπ₀⟩ := Finset.mem_biUnion.mp hij
      obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hπ₀
      have hii' : i = i' := (Prod.mk.inj hi').1.symm
      have hji' : π₀ i' = j := (Prod.mk.inj hi').2
      subst hii'
      have hterm : permVec π₀ (finProdFinEquiv (i, j)) = 1 := by
        rw [permVec_apply, if_pos hji'.symm]
      have hsum_pos : 0 < ∑ π ∈ S, permVec π (finProdFinEquiv (i, j)) := by
        have hle : permVec π₀ (finProdFinEquiv (i, j)) ≤
            ∑ π ∈ S, permVec π (finProdFinEquiv (i, j)) :=
          Finset.single_le_sum (f := fun π => permVec π (finProdFinEquiv (i, j)))
            (fun π _ => by rw [permVec_apply]; split_ifs <;> norm_num) hπ₀S
        linarith
      exact div_pos hsum_pos hScard
    · intro ⟨i, j⟩ hnij
      have hzero : ∑ π ∈ S, permVec π (finProdFinEquiv (i, j)) = 0 := by
        refine Finset.sum_eq_zero fun π hπ => ?_
        rw [permVec_apply, if_neg]
        intro hji
        subst hji
        exact hnij (Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      simp only [x₀, hzero, zero_div]
    · intro i
      simp only [x₀, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hinner : ∀ π ∈ S, ∑ j : Fin n, permVec π (finProdFinEquiv (i, j)) = 1 :=
        fun π _ => (permVec_mem_birkhoffFace (Z := permSupp π) Finset.Subset.rfl).2.2.1 i
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (ne_of_gt hScard)]
    · intro j
      simp only [x₀, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hinner : ∀ π ∈ S, ∑ i : Fin n, permVec π (finProdFinEquiv (i, j)) = 1 :=
        fun π _ => (permVec_mem_birkhoffFace (Z := permSupp π) Finset.Subset.rfl).2.2.2 j
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_one,
        div_self (ne_of_gt hScard)]
  refine ⟨⟨x₀, hx₀⟩, ?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    have hpos_comb : ∀ p q : ℝ, 0 < p → 0 < q → 0 < a * p + b * q := by
      intro p q hp hq
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; nlinarith
      · nlinarith
    refine ⟨fun e he => hpos_comb _ _ (hx.1 e he) (hy.1 e he), fun e he => by
      change a * x _ + b * y _ = 0
      rw [hx.2.1 e he, hy.2.1 e he, mul_zero, mul_zero, add_zero], fun i => by
      change ∑ j, (a * x (finProdFinEquiv (i, j)) + b * y (finProdFinEquiv (i, j))) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.1 i, hy.2.2.1 i]
      linarith, fun j => by
      change ∑ i, (a * x (finProdFinEquiv (i, j)) + b * y (finProdFinEquiv (i, j))) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2.2.2 j, hy.2.2.2 j]
      linarith⟩
  · refine ⟨1, fun x hx k => ?_⟩
    let e := finProdFinEquiv.symm k
    have he : finProdFinEquiv e = k := Equiv.apply_symm_apply _ _
    rw [← he]
    have hnn : ∀ e' : Fin n × Fin n, 0 ≤ x (finProdFinEquiv e') := fun e' => by
      by_cases h' : e' ∈ S.biUnion permSupp
      · exact le_of_lt (hx.1 e' h')
      · rw [hx.2.1 e' h']
    have hle : x (finProdFinEquiv (e.1, e.2)) ≤ 1 := by
      have := Finset.single_le_sum (fun j _ => hnn (e.1, j)) (Finset.mem_univ e.2)
      rwa [hx.2.2.1 e.1] at this
    exact abs_le.mpr ⟨by linarith [hnn e], hle⟩
  · intro x hx v hv
    let P : Submodule ℝ (Fin (n * n) → ℝ) :=
      { carrier := {w | (∀ e : Fin n × Fin n, e ∉ S.biUnion permSupp → w (finProdFinEquiv e) = 0) ∧
          (∀ i : Fin n, ∑ j : Fin n, w (finProdFinEquiv (i, j)) = 0) ∧
          (∀ j : Fin n, ∑ i : Fin n, w (finProdFinEquiv (i, j)) = 0)}, add_mem' := fun {a b} ha hb => ⟨fun e he => by
          change a _ + b _ = 0; rw [ha.1 e he, hb.1 e he, add_zero],
          fun i => by change ∑ j, (a _ + b _) = 0; rw [Finset.sum_add_distrib, ha.2.1 i, hb.2.1 i, add_zero],
          fun j => by change ∑ i, (a _ + b _) = 0; rw [Finset.sum_add_distrib, ha.2.2 j, hb.2.2 j, add_zero]⟩
        zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩
        smul_mem' := fun r {a} ha => ⟨fun e he => by
          change r * a _ = 0; rw [ha.1 e he, mul_zero],
          fun i => by change ∑ j, r * a _ = 0; rw [← Finset.mul_sum, ha.2.1 i, mul_zero],
          fun j => by change ∑ i, r * a _ = 0; rw [← Finset.mul_sum, ha.2.2 j, mul_zero]⟩ }
    have hvP : v ∈ P := by
      have hle : vectorSpan ℝ (birkhoffOpen (S.biUnion permSupp)) ≤ P := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro w ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        exact ⟨fun e he => by change x₁ _ - x₂ _ = 0; rw [hx₁.2.1 e he, hx₂.2.1 e he, sub_self],
          fun i => by
            change ∑ j, (x₁ _ - x₂ _) = 0
            rw [Finset.sum_sub_distrib, hx₁.2.2.1 i, hx₂.2.2.1 i, sub_self],
          fun j => by
            change ∑ i, (x₁ _ - x₂ _) = 0
            rw [Finset.sum_sub_distrib, hx₁.2.2.2 j, hx₂.2.2.2 j, sub_self]⟩
      exact hle hv
    let M : ℝ := 1 + ∑ e ∈ S.biUnion permSupp, |v (finProdFinEquiv e)|
    have hM : 0 < M := by
      have : 0 ≤ ∑ e ∈ S.biUnion permSupp, |v (finProdFinEquiv e)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    by_cases hUempty : (S.biUnion permSupp).Nonempty
    · obtain ⟨e₀, he₀, hmin⟩ := (S.biUnion permSupp).exists_min_image
        (fun e => x (finProdFinEquiv e)) hUempty
      have hmin_pos : 0 < x (finProdFinEquiv e₀) := hx.1 e₀ he₀
      let ε : ℝ := x (finProdFinEquiv e₀) / (2 * M)
      have hε : 0 < ε := div_pos hmin_pos (by linarith)
      refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
      · intro e he
        change 0 < x (finProdFinEquiv e) + ε * v (finProdFinEquiv e)
        have hle_M : |v (finProdFinEquiv e)| ≤ M := by
          have := Finset.single_le_sum (f := fun e' => |v (finProdFinEquiv e')|)
            (fun _ _ => abs_nonneg _) he
          linarith
        have hge_min : x (finProdFinEquiv e₀) ≤ x (finProdFinEquiv e) := hmin e he
        have hv_ge : -M ≤ v (finProdFinEquiv e) := (abs_le.mp hle_M).1
        have hprod : - (x (finProdFinEquiv e₀) / 2) ≤ ε * v (finProdFinEquiv e) := by
          calc - (x (finProdFinEquiv e₀) / 2)
              = ε * (-M) := by simp only [ε]; field_simp
            _ ≤ ε * v (finProdFinEquiv e) := mul_le_mul_of_nonneg_left hv_ge (le_of_lt hε)
        linarith
      · intro e he
        change x _ + ε * v _ = 0
        rw [hx.2.1 e he, hvP.1 e he, mul_zero, add_zero]
      · intro i
        change ∑ j, (x _ + ε * v _) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.1 i, hvP.2.1 i, mul_zero, add_zero]
      · intro j
        change ∑ i, (x _ + ε * v _) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.2 j, hvP.2.2 j, mul_zero, add_zero]
    · rw [Finset.not_nonempty_iff_eq_empty] at hUempty
      refine ⟨1, by norm_num, ?_, ?_, ?_, ?_⟩
      · intro e he; rw [hUempty] at he; exact False.elim (Finset.notMem_empty e he)
      · intro e he; change x _ + 1 * v _ = 0; rw [hx.2.1 e he, hvP.1 e he, mul_zero, add_zero]
      · intro i
        change ∑ j, (x _ + 1 * v _) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.1 i, hvP.2.1 i, mul_zero, add_zero]
      · intro j
        change ∑ i, (x _ + 1 * v _) = 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2.2 j, hvP.2.2 j, mul_zero, add_zero]

lemma accepts_indicator_eq_sum (n : ℕ) (B Z : Finset (Fin n × Fin n)) :
    let perms := Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B
    let unions := (perms.powerset.filter fun S => S.Nonempty).image fun S => S.biUnion permSupp
    (if ∃ π ∈ perms, permSupp π ⊆ Z then (1 : ℚ) else 0) =
      ∑ U ∈ unions, if U ⊆ Z then (-1 : ℚ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U))) else 0 := by
  classical
  intro perms unions
  have hZ : (if ∃ π ∈ perms, permSupp π ⊆ Z then (1 : ℤ) else 0) =
      ∑ U ∈ unions, if U ⊆ Z then (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U))) else 0 := by
    let F : Finset (Fin n × Fin n) → (Fin (n * n) → ℝ) → ℤ :=
      fun U x => indSet (birkhoffOpen U) x
    let S := unions.filter fun U => U ⊆ Z
    have hpt : ∀ x : Fin (n * n) → ℝ,
        indSet (birkhoffFace (Z ∩ B)) x = ∑ U ∈ S, F U x := by
      intro x
      by_cases hx : x ∈ birkhoffFace (Z ∩ B)
      · rw [indSet_pos hx]
        let U₀ : Finset (Fin n × Fin n) := Finset.univ.filter fun e => 0 < x (finProdFinEquiv e)
        have hU₀_sub : U₀ ⊆ Z ∩ B := by
          intro e he
          have hpos : 0 < x (finProdFinEquiv e) := (Finset.mem_filter.mp he).2
          by_contra hnot
          have := hx.2.1 e hnot
          linarith
        have hx_open : x ∈ birkhoffOpen U₀ := by
          refine ⟨fun e he => (Finset.mem_filter.mp he).2, fun e he => ?_, hx.2.2.1, hx.2.2.2⟩
          have hle : x (finProdFinEquiv e) ≤ 0 := by
            by_contra hgt
            push_neg at hgt
            exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hgt⟩)
          exact le_antisymm hle (hx.1 e)
        have hU₀_mem : U₀ ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨?_, Finset.Subset.trans hU₀_sub Finset.inter_subset_left⟩
          let T := perms.filter fun π => permSupp π ⊆ U₀
          have hTne : T.Nonempty := by
            obtain ⟨π, hπ⟩ := exists_perm_of_birkhoffFace
              (Z := U₀) ⟨hx.1, hx_open.2.1, hx.2.2.1, hx.2.2.2⟩
            refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ π,
              Finset.Subset.trans hπ (Finset.Subset.trans hU₀_sub Finset.inter_subset_right)⟩, hπ⟩⟩
          have hTbi : T.biUnion permSupp = U₀ := by
            ext ⟨u, v⟩
            constructor
            · intro h
              obtain ⟨π, hπT, hmem⟩ := Finset.mem_biUnion.mp h
              exact (Finset.mem_filter.mp hπT).2 hmem
            · intro huv
              obtain ⟨π, hπsub, hπuv⟩ := exists_perm_through_edge_of_pos hx_open huv
              refine Finset.mem_biUnion.mpr ⟨π, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ π,
                  Finset.Subset.trans hπsub (Finset.Subset.trans hU₀_sub Finset.inter_subset_right)⟩, hπsub⟩, ?_⟩
              rw [← hπuv]
              exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
          refine Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.filter_subset _ _), hTne⟩, hTbi⟩
        rw [Finset.sum_eq_single U₀]
        · exact (indSet_pos hx_open).symm
        · intro U _ hne
          refine indSet_neg fun hxU => hne ?_
          ext e
          simp only [U₀, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro heU; exact hxU.1 e heU
          · intro hpos
            by_contra hneU
            have := hxU.2.1 e hneU
            linarith
        · intro hnot; exact False.elim (hnot hU₀_mem)
      · rw [indSet_neg hx]
        symm
        refine Finset.sum_eq_zero fun U hU => ?_
        refine indSet_neg fun hxU => hx ?_
        obtain ⟨hUun, hUZ⟩ := Finset.mem_filter.mp hU
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hUun
        obtain ⟨hTpow, _⟩ := Finset.mem_filter.mp hT
        have hUB : T.biUnion permSupp ⊆ B := by
          intro e he
          obtain ⟨π, hπT, hmem⟩ := Finset.mem_biUnion.mp he
          exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hπT)).2 hmem
        refine ⟨fun e => by
          by_cases he : e ∈ T.biUnion permSupp
          · exact le_of_lt (hxU.1 e he)
          · rw [hxU.2.1 e he], fun e he => hxU.2.1 e fun hmem =>
            he (Finset.mem_inter.mpr ⟨hUZ hmem, hUB hmem⟩), hxU.2.2.1, hxU.2.2.2⟩
    have hsum_step := isStepM_sum (n * n) S F fun U hU =>
      (Im_relOpen_convex (n * n) (birkhoffOpen U)
        (birkhoffOpen_relOpenConvex (Finset.mem_filter.mp hU).1)).1
    have hsum_eq : Im (n * n) (indSet (birkhoffFace (Z ∩ B))) =
        ∑ U ∈ S, (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U))) := by
      have hfun : indSet (birkhoffFace (Z ∩ B)) = (fun x => ∑ U ∈ S, F U x) := funext hpt
      rw [hfun, hsum_step.2]
      refine Finset.sum_congr rfl fun U hU => ?_
      exact (Im_relOpen_convex (n * n) (birkhoffOpen U)
        (birkhoffOpen_relOpenConvex (Finset.mem_filter.mp hU).1)).2
    have hsum_filter : ∑ U ∈ S, (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U))) =
        ∑ U ∈ unions, if U ⊆ Z then (-1 : ℤ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U))) else 0 := by
      rw [Finset.sum_filter]
    rw [← hsum_filter, ← hsum_eq]
    by_cases hex : ∃ π ∈ perms, permSupp π ⊆ Z
    · rw [if_pos hex]
      obtain ⟨π, hπB, hπZ⟩ := hex
      have hsub : permSupp π ⊆ Z ∩ B :=
        Finset.subset_inter hπZ (Finset.mem_filter.mp hπB).2
      have hcc := birkhoffFace_compact_convex (Z ∩ B)
      exact (Im_compact_convex (n * n) (birkhoffFace (Z ∩ B)) hcc.1 hcc.2
        ⟨permVec π, permVec_mem_birkhoffFace hsub⟩).2.symm
    · rw [if_neg hex]
      have hemp : birkhoffFace (Z ∩ B) = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        obtain ⟨π, hπ⟩ := exists_perm_of_birkhoffFace hx
        exact hex ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π,
          Finset.Subset.trans hπ Finset.inter_subset_right⟩,
          Finset.Subset.trans hπ Finset.inter_subset_left⟩
      have hzero : indSet (birkhoffFace (Z ∩ B)) = fun _ => 0 := by
        ext x
        rw [hemp]
        exact indSet_neg (Set.notMem_empty x)
      rw [hzero]
      exact (isStepM_zero (n * n)).2.symm
  have hcast := congrArg (Int.cast (R := ℚ)) hZ
  simpa using hcast

lemma alt_binom_sum (t k : ℕ) (ht : t ≤ k) :
    ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (t.choose (j + 1) : ℚ) = if 0 < t then 1 else 0 := by
  by_cases h0 : t = 0
  · subst h0
    simp
  · rw [if_pos (Nat.pos_of_ne_zero h0)]
    have hsplit : ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (t.choose (j + 1) : ℚ) =
        ∑ j ∈ Finset.range t, (-1 : ℚ) ^ j * (t.choose (j + 1) : ℚ) := by
      refine (Finset.sum_subset (Finset.range_mono ht) fun j _ hnj => ?_).symm
      rw [Finset.mem_range] at hnj
      have hgt : t < j + 1 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt]
      simp
    rw [hsplit]
    have hbin : ∑ r ∈ Finset.range (t + 1), (-1 : ℚ) ^ r * (t.choose r : ℚ) = 0 := by
      have h := add_pow (-1 : ℚ) (1 : ℚ) t
      simp only [neg_add_cancel, zero_pow h0, one_pow, mul_one] at h
      rw [← h]
    rw [Finset.sum_range_succ'] at hbin
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hbin
    have hneg : ∑ j ∈ Finset.range t, (-1 : ℚ) ^ (j + 1) * (t.choose (j + 1) : ℚ) =
        - ∑ j ∈ Finset.range t, (-1 : ℚ) ^ j * (t.choose (j + 1) : ℚ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    linarith

def permsOf (n : ℕ) (B : Finset (Fin n × Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B

def unionsOf (n : ℕ) (B : Finset (Fin n × Fin n)) : Finset (Finset (Fin n × Fin n)) :=
  ((permsOf n B).powerset.filter fun S => S.Nonempty).image fun S => S.biUnion permSupp

lemma part3_bound (n : ℕ) (B : Finset (Fin n × Fin n)) (s k : ℕ)
    (P Q : Fin s → Finset (Fin n × Fin n) → Prop)
    (hcov : ∀ X Y : Finset (Fin n × Fin n),
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      let t := (Finset.univ.filter fun i : Fin s => P i X ∧ Q i Y).card
      (0 < t ↔ ∃ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B),
        permSupp π ⊆ X ∩ Y) ∧ t ≤ k) :
    let perms := Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B
    let unions := (perms.powerset.filter fun S => S.Nonempty).image fun S => S.biUnion permSupp
    unions.card ≤ (Finset.range k).sum fun j => s.choose (j + 1) := by
  classical
  intro perms unions
  let UType := {U : Finset (Fin n × Fin n) // U ∈ unions}
  let Idx := {J : Finset (Fin s) // 1 ≤ J.card ∧ J.card ≤ k}
  let M : Matrix UType UType ℚ := fun X Y =>
    if ∃ π ∈ perms, permSupp π ⊆ X.1 ∩ Y.1 then 1 else 0
  let A : Matrix UType Idx ℚ := fun X J =>
    (-1 : ℚ) ^ (J.1.card - 1) * if ∀ i ∈ J.1, P i X.1 then 1 else 0
  let C : Matrix Idx UType ℚ := fun J Y =>
    if ∀ i ∈ J.1, Q i Y.1 then 1 else 0
  have hfact : A * C = M := by
    ext X Y
    rw [Matrix.mul_apply]
    simp only [A, C, M]
    let T : Finset (Fin s) := Finset.univ.filter fun i => P i X.1 ∧ Q i Y.1
    have hT : (0 < T.card ↔ ∃ π ∈ perms, permSupp π ⊆ X.1 ∩ Y.1) ∧ T.card ≤ k := by
      have hc := hcov X.1 Y.1
      have hTeq : T.card = (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
          (Finset.univ.filter fun i : Fin s => P i X.1 ∧ Q i Y.1).card) := by
        congr 1; ext i; simp [T]
      have hpeq : (∃ π ∈ perms, permSupp π ⊆ X.1 ∩ Y.1) ↔
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
           ∃ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B),
             permSupp π ⊆ X.1 ∩ Y.1) := by
        simp only [perms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_inter_iff]
      rw [hTeq, hpeq]
      exact hc
    have hsum1 : ∑ J : Idx,
        ((-1 : ℚ) ^ (J.1.card - 1) * if ∀ i ∈ J.1, P i X.1 then 1 else 0) *
          (if ∀ i ∈ J.1, Q i Y.1 then 1 else 0) =
        ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * ((T.powersetCard (j + 1)).card : ℚ) := by
      let S_all : Finset (Finset (Fin s)) := Finset.univ.filter fun J => 1 ≤ J.card ∧ J.card ≤ k
      have h1 : ∑ J : Idx,
          ((-1 : ℚ) ^ (J.1.card - 1) * if ∀ i ∈ J.1, P i X.1 then 1 else 0) *
            (if ∀ i ∈ J.1, Q i Y.1 then 1 else 0) =
          ∑ J ∈ S_all, if J ⊆ T then (-1 : ℚ) ^ (J.card - 1) else 0 := by
        rw [← Finset.sum_coe_sort S_all]
        let eIdx : Idx ≃ ↥S_all :=
          { toFun := fun J => ⟨J.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩⟩
            invFun := fun J => ⟨J.1, (Finset.mem_filter.mp J.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        refine Fintype.sum_equiv eIdx _ _ fun J => ?_
        have hiff : J.1 ⊆ T ↔ (∀ i ∈ J.1, P i X.1) ∧ (∀ i ∈ J.1, Q i Y.1) := by
          simp only [T, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩,
            fun ⟨hp, hq⟩ i hi => ⟨hp i hi, hq i hi⟩⟩
        change ((-1 : ℚ) ^ (J.1.card - 1) * if ∀ i ∈ J.1, P i X.1 then 1 else 0) *
            (if ∀ i ∈ J.1, Q i Y.1 then 1 else 0) =
          if J.1 ⊆ T then (-1 : ℚ) ^ (J.1.card - 1) else 0
        by_cases hJ : J.1 ⊆ T
        · rw [if_pos hJ, if_pos (hiff.mp hJ).1, if_pos (hiff.mp hJ).2]; ring
        · rw [if_neg hJ]
          by_cases hp : ∀ i ∈ J.1, P i X.1
          · have hq : ¬ ∀ i ∈ J.1, Q i Y.1 := fun hq => hJ (hiff.mpr ⟨hp, hq⟩)
            rw [if_pos hp, if_neg hq]; ring
          · rw [if_neg hp]; ring
      rw [h1]
      have hS_bi : S_all = (Finset.range k).biUnion fun j =>
          (Finset.univ : Finset (Fin s)).powersetCard (j + 1) := by
        ext J
        simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨J.card - 1, by omega, by omega⟩
        · rintro ⟨j, hj, hcard⟩; omega
      rw [hS_bi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have hfilt : ((Finset.univ : Finset (Fin s)).powersetCard (j + 1)).filter (fun J => J ⊆ T) =
            T.powersetCard (j + 1) := by
          ext J
          simp [Finset.mem_powersetCard, and_comm]
        rw [← Finset.sum_filter, hfilt]
        have hconst : ∑ J ∈ T.powersetCard (j + 1), (-1 : ℚ) ^ (J.card - 1) =
            ∑ _J ∈ T.powersetCard (j + 1), (-1 : ℚ) ^ j := by
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [(Finset.mem_powersetCard.mp hJ).2, Nat.add_sub_cancel]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro J h1 h2
        have c1 := (Finset.mem_powersetCard.mp h1).2
        have c2 := (Finset.mem_powersetCard.mp h2).2
        omega
    rw [hsum1]
    have hcards : ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * ((T.powersetCard (j + 1)).card : ℚ) =
        ∑ j ∈ Finset.range k, (-1 : ℚ) ^ j * (T.card.choose (j + 1) : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.card_powersetCard]
    rw [hcards, alt_binom_sum T.card k hT.2]
    simp only [hT.1]
  have hMinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let d : UType → ℚ := fun U => (-1 : ℚ) ^ (Module.finrank ℝ (vectorSpan ℝ (birkhoffOpen U.1)))
    let w : UType → ℚ := fun U => ∑ Y : UType, if U.1 ⊆ Y.1 then v Y else 0
    have hMw : ∀ X : UType, ∑ U : UType, (if U.1 ⊆ X.1 then d U * w U else 0) = 0 := by
      intro X
      have hX : (M.mulVecLin v) X = 0 := congrFun hv X
      rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hX
      simp only [M] at hX
      have hrew : ∑ Y : UType, (if ∃ π ∈ perms, permSupp π ⊆ X.1 ∩ Y.1 then (1 : ℚ) else 0) * v Y =
          ∑ U : UType, if U.1 ⊆ X.1 then d U * w U else 0 := by
        calc ∑ Y : UType, (if ∃ π ∈ perms, permSupp π ⊆ X.1 ∩ Y.1 then (1 : ℚ) else 0) * v Y
            = ∑ Y : UType, (∑ U : UType, if U.1 ⊆ X.1 ∩ Y.1 then d U else 0) * v Y := by
              refine Finset.sum_congr rfl fun Y _ => ?_
              congr 1
              rw [accepts_indicator_eq_sum n B (X.1 ∩ Y.1), ← Finset.sum_coe_sort unions]
          _ = ∑ Y : UType, ∑ U : UType, (if U.1 ⊆ X.1 ∩ Y.1 then d U else 0) * v Y := by
              refine Finset.sum_congr rfl fun Y _ => Finset.sum_mul _ _ _
          _ = ∑ U : UType, ∑ Y : UType, (if U.1 ⊆ X.1 ∩ Y.1 then d U else 0) * v Y :=
              Finset.sum_comm
          _ = ∑ U : UType, if U.1 ⊆ X.1 then d U * w U else 0 := by
              refine Finset.sum_congr rfl fun U _ => ?_
              by_cases hUX : U.1 ⊆ X.1
              · rw [if_pos hUX]
                simp only [w, Finset.mul_sum]
                refine Finset.sum_congr rfl fun Y _ => ?_
                have hiff : U.1 ⊆ X.1 ∩ Y.1 ↔ U.1 ⊆ Y.1 :=
                  ⟨fun h => Finset.Subset.trans h Finset.inter_subset_right,
                    fun h => Finset.subset_inter hUX h⟩
                simp only [hiff]
                split_ifs <;> ring
              · rw [if_neg hUX]
                refine Finset.sum_eq_zero fun Y _ => ?_
                have hnot : ¬ (U.1 ⊆ X.1 ∩ Y.1) :=
                  fun h => hUX (Finset.Subset.trans h Finset.inter_subset_left)
                rw [if_neg hnot, zero_mul]
      rw [← hrew]
      exact hX
    have hw0 : ∀ X : UType, w X = 0 := by
      suffices h : ∀ m : ℕ, ∀ X : UType, X.1.card = m → w X = 0 from fun X => h X.1.card X rfl
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro X hXm
        have hsum := hMw X
        rw [Finset.sum_eq_single X] at hsum
        · rw [if_pos Finset.Subset.rfl] at hsum
          have hdne : d X ≠ 0 := by
            simp only [d]
            exact pow_ne_zero _ (by norm_num)
          exact (mul_eq_zero.mp hsum).resolve_left hdne
        · intro U _ hUXne
          by_cases hsub : U.1 ⊆ X.1
          · have hlt : U.1.card < m := by
              rw [← hXm]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun heq => hUXne (Subtype.ext heq)⟩)
            rw [if_pos hsub, ih U.1.card hlt U rfl, mul_zero]
          · rw [if_neg hsub]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ X))
    have hv0 : ∀ U : UType, v U = 0 := by
      suffices h : ∀ m : ℕ, ∀ U : UType, n * n - U.1.card = m → v U = 0 from
        fun U => h (n * n - U.1.card) U rfl
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro U hUm
        have hsum := hw0 U
        simp only [w] at hsum
        rw [Finset.sum_eq_single U] at hsum
        · rwa [if_pos Finset.Subset.rfl] at hsum
        · intro Y _ hYUne
          by_cases hsub : U.1 ⊆ Y.1
          · have hU_lt_Y : U.1.card < Y.1.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun heq => hYUne (Subtype.ext heq.symm)⟩)
            have hY_le : Y.1.card ≤ n * n := by
              have := Finset.card_le_univ Y.1
              simpa using this
            have hlt : n * n - Y.1.card < m := by omega
            rw [if_pos hsub, ih (n * n - Y.1.card) hlt Y rfl]
          · rw [if_neg hsub]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ U))
    exact funext hv0
  have hCinj : Function.Injective C.mulVecLin := by
    have hcomp : A.mulVecLin.comp C.mulVecLin = M.mulVecLin := by
      rw [← Matrix.mulVecLin_mul, hfact]
    intro v₁ v₂ h
    apply hMinj
    rw [← hcomp]
    simp only [LinearMap.comp_apply, h]
  have hcard_le : Fintype.card UType ≤ Fintype.card Idx := by
    have hfr := LinearMap.finrank_le_finrank_of_injective hCinj
    rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfr
  have hUcard : Fintype.card UType = unions.card := Fintype.card_coe unions
  have hIcard : Fintype.card Idx = (Finset.range k).sum fun j => s.choose (j + 1) := by
    let S_all : Finset (Finset (Fin s)) := Finset.univ.filter fun J => 1 ≤ J.card ∧ J.card ≤ k
    have h1 : Fintype.card Idx = S_all.card := by
      rw [← Fintype.card_coe S_all]
      refine Fintype.card_congr
        { toFun := fun J => ⟨J.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩⟩
          invFun := fun J => ⟨J.1, (Finset.mem_filter.mp J.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1]
    have hS_bi : S_all = (Finset.range k).biUnion fun j =>
        (Finset.univ : Finset (Fin s)).powersetCard (j + 1) := by
      ext J
      simp only [S_all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨J.card - 1, by omega, by omega⟩
      · rintro ⟨j, hj, hcard⟩; omega
    rw [hS_bi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => by simp
    · intro j₁ _ j₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro J h1 h2
      have c1 := (Finset.mem_powersetCard.mp h1).2
      have c2 := (Finset.mem_powersetCard.mp h2).2
      omega
  linarith

lemma pow_two_ge_64_sq (n : ℕ) (hn : 15 ≤ n) : 64 * n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : 64 * (k + 1) ^ 2 ≤ 2 * (64 * k ^ 2) := by
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [this]
      nlinarith
    calc 64 * (k + 1) ^ 2
        ≤ 2 * (64 * k ^ 2) := hsq
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

lemma bad_blocks_sum_lt (n : ℕ) (hn : 10 ≤ n) :
    2 * ∑ a ∈ Finset.Icc 1 (n - 1), (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) < 2 ^ (n * n) := by
  have hsmall : ∀ m : ℕ, m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 →
      2 * ∑ a ∈ Finset.Icc 1 (m - 1), (m.choose a) ^ 2 * 2 ^ (m * m - a * (m - a)) < 2 ^ (m * m) := by
    rintro m (rfl | rfl | rfl | rfl | rfl) <;> decide
  by_cases h15 : n < 15
  · exact hsmall n (by omega)
  · push_neg at h15
    have h64 := pow_two_ge_64_sq n h15
    let S1 : Finset ℕ := {1, n - 1}
    let S2 : Finset ℕ := {2, n - 2}
    let S3 : Finset ℕ := Finset.Icc 3 (n - 3)
    have hpart : Finset.Icc 1 (n - 1) = S1 ∪ (S2 ∪ S3) := by
      ext a
      simp only [S1, S2, S3, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have hdisj1 : Disjoint S1 (S2 ∪ S3) := by
      rw [Finset.disjoint_left]
      intro a ha
      simp only [S1, S2, S3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        Finset.mem_Icc] at ha ⊢
      omega
    have hdisj2 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]
      intro a ha
      simp only [S2, S3, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at ha ⊢
      omega
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have hterm1 : ∑ a ∈ S1, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) =
        2 * (n ^ 2 * 2 ^ (n * n - (n - 1))) := by
      have hne : (1 : ℕ) ≠ n - 1 := by omega
      simp only [S1, Finset.sum_pair hne]
      have hc1 : n.choose 1 = n := Nat.choose_one_right n
      have hcn1 : n.choose (n - 1) = n := by
        rw [Nat.choose_symm (by omega : 1 ≤ n)]; exact Nat.choose_one_right n
      have hsub1 : (n - 1) * (n - (n - 1)) = n - 1 := by
        have : n - (n - 1) = 1 := by omega
        rw [this, mul_one]
      rw [hc1, hcn1, one_mul, hsub1]
      ring
    have hb1 : 16 * ∑ a ∈ S1, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤ 2 ^ (n * n) := by
      rw [hterm1]
      have hle_nn : n - 1 ≤ n * n := by
        have : n ≤ n * n := Nat.le_mul_self n
        omega
      have hexp : n * n = (n * n - (n - 1)) + (n - 1) := by omega
      have hexp2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      have h32 : 32 * n ^ 2 ≤ 2 ^ (n - 1) := by omega
      calc 16 * (2 * (n ^ 2 * 2 ^ (n * n - (n - 1))))
          = (32 * n ^ 2) * 2 ^ (n * n - (n - 1)) := by ring
        _ ≤ 2 ^ (n - 1) * 2 ^ (n * n - (n - 1)) := Nat.mul_le_mul_right _ h32
        _ = 2 ^ ((n * n - (n - 1)) + (n - 1)) := by rw [← pow_add, add_comm]
        _ = 2 ^ (n * n) := by rw [← hexp]
    have hterm2 : ∑ a ∈ S2, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤
        2 * (n ^ 4 * 2 ^ (n * n - 2 * (n - 2))) := by
      have hne : (2 : ℕ) ≠ n - 2 := by omega
      simp only [S2, Finset.sum_pair hne]
      have hcn2 : n.choose (n - 2) = n.choose 2 := by
        rw [Nat.choose_symm (by omega : 2 ≤ n)]
      have hsub2 : (n - 2) * (n - (n - 2)) = 2 * (n - 2) := by
        have : n - (n - 2) = 2 := by omega
        rw [this, mul_comm]
      have hc2 : n.choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right]
        have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        have : n * n = n ^ 2 := by ring
        omega
      have hc2sq : (n.choose 2) ^ 2 ≤ n ^ 4 := by nlinarith
      rw [hcn2, hsub2]
      calc (n.choose 2) ^ 2 * 2 ^ (n * n - 2 * (n - 2)) +
              (n.choose 2) ^ 2 * 2 ^ (n * n - 2 * (n - 2))
          = 2 * ((n.choose 2) ^ 2 * 2 ^ (n * n - 2 * (n - 2))) := by ring
        _ ≤ 2 * (n ^ 4 * 2 ^ (n * n - 2 * (n - 2))) := by gcongr
    have hb2 : 16 * ∑ a ∈ S2, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤ 2 ^ (n * n) := by
      have hle_nn : 2 * (n - 2) ≤ n * n := by
        have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 2 ≤ n)
        omega
      have hexp : n * n = (n * n - 2 * (n - 2)) + 2 * (n - 2) := by omega
      have hpow2 : 2 ^ (2 * n) = 16 * 2 ^ (2 * (n - 2)) := by
        have h1 : 2 * n = 2 * (n - 2) + 4 := by omega
        rw [h1, pow_add]
        ring
      have h32_4 : 32 * n ^ 4 ≤ 2 ^ (2 * (n - 2)) := by
        have hsq : (64 * n ^ 2) ^ 2 ≤ (2 ^ n) ^ 2 := Nat.pow_le_pow_left h64 2
        have h2n : (2 ^ n) ^ 2 = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
        rw [h2n, hpow2] at hsq
        nlinarith
      calc 16 * ∑ a ∈ S2, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a))
          ≤ 16 * (2 * (n ^ 4 * 2 ^ (n * n - 2 * (n - 2)))) := Nat.mul_le_mul_left 16 hterm2
        _ = (32 * n ^ 4) * 2 ^ (n * n - 2 * (n - 2)) := by ring
        _ ≤ 2 ^ (2 * (n - 2)) * 2 ^ (n * n - 2 * (n - 2)) := Nat.mul_le_mul_right _ h32_4
        _ = 2 ^ ((n * n - 2 * (n - 2)) + 2 * (n - 2)) := by rw [← pow_add, add_comm]
        _ = 2 ^ (n * n) := by rw [← hexp]
    have hb3 : 16 * ∑ a ∈ S3, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤ 2 ^ (n * n) := by
      have hterm3 : ∑ a ∈ S3, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤
          2 ^ (2 * n) * 2 ^ (n * n - 3 * (n - 3)) := by
        have hprod : ∀ a ∈ S3, 3 * (n - 3) ≤ a * (n - a) := by
          intro a ha
          simp only [S3, Finset.mem_Icc] at ha
          have ha3 : 3 ≤ a := ha.1
          have han : a ≤ n := by omega
          have hna3 : 3 ≤ n - a := by omega
          have h3n : 3 ≤ n := by omega
          have hnn : 0 ≤ ((a : ℤ) - 3) * (((n : ℤ) - (a : ℤ)) - 3) := by
            have h1 : (0 : ℤ) ≤ (a : ℤ) - 3 := by omega
            have h2 : (0 : ℤ) ≤ ((n : ℤ) - (a : ℤ)) - 3 := by omega
            exact mul_nonneg h1 h2
          have hz : (3 : ℤ) * ((n : ℤ) - 3) ≤ (a : ℤ) * ((n : ℤ) - (a : ℤ)) := by linarith
          have hz' : ((3 * (n - 3) : ℕ) : ℤ) ≤ ((a * (n - a) : ℕ) : ℤ) := by
            push_cast [h3n, han]
            exact hz
          exact_mod_cast hz'
        have hle1 : ∑ a ∈ S3, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) ≤
            ∑ a ∈ S3, (n.choose a) ^ 2 * 2 ^ (n * n - 3 * (n - 3)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hprod a ha) _))
        rw [← Finset.sum_mul] at hle1
        have hsum_sq : ∑ a ∈ S3, (n.choose a) ^ 2 ≤ 2 ^ (2 * n) := by
          have hsub : S3 ⊆ Finset.range (n + 1) := by
            intro a ha
            simp only [S3, Finset.mem_Icc, Finset.mem_range] at ha ⊢
            omega
          calc ∑ a ∈ S3, (n.choose a) ^ 2
              ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a) ^ 2 :=
                Finset.sum_le_sum_of_subset hsub
            _ ≤ (∑ a ∈ Finset.range (n + 1), n.choose a) ^ 2 := by
                rw [sq, Finset.sum_mul]
                refine Finset.sum_le_sum fun a ha => ?_
                rw [sq]
                exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha)
            _ = (2 ^ n) ^ 2 := by rw [Nat.sum_range_choose]
            _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
        exact hle1.trans (Nat.mul_le_mul_right _ hsum_sq)
      have hle_nn : 3 * (n - 3) ≤ n * n := by
        have : 3 * n ≤ n * n := Nat.mul_le_mul_right n (by omega : 3 ≤ n)
        omega
      have hexp : n * n = (n * n - 3 * (n - 3)) + 3 * (n - 3) := by omega
      have h16 : 16 * 2 ^ (2 * n) ≤ 2 ^ (3 * (n - 3)) := by
        have h4 : 16 * 2 ^ (2 * n) = 2 ^ (2 * n + 4) := by
          rw [pow_add]; ring
        rw [h4]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 16 * ∑ a ∈ S3, (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a))
          ≤ 16 * (2 ^ (2 * n) * 2 ^ (n * n - 3 * (n - 3))) := Nat.mul_le_mul_left 16 hterm3
        _ = (16 * 2 ^ (2 * n)) * 2 ^ (n * n - 3 * (n - 3)) := by ring
        _ ≤ 2 ^ (3 * (n - 3)) * 2 ^ (n * n - 3 * (n - 3)) := Nat.mul_le_mul_right _ h16
        _ = 2 ^ ((n * n - 3 * (n - 3)) + 3 * (n - 3)) := by rw [← pow_add, add_comm]
        _ = 2 ^ (n * n) := by rw [← hexp]
    have hpos : 0 < 2 ^ (n * n) := by positivity
    omega

lemma part4_bound (n : ℕ) (hn : 10 ≤ n) :
    let perms := Finset.univ.filter fun π : Equiv.Perm (Fin n) => permSupp π ⊆ Finset.univ
    let unions := (perms.powerset.filter fun S => S.Nonempty).image fun S => S.biUnion permSupp
    2 ^ (n * n) < 2 * unions.card := by
  classical
  intro perms unions
  let E := Fin n × Fin n
  let allBoards : Finset (Finset E) := Finset.univ
  have hall_card : allBoards.card = 2 ^ (n * n) := by
    simp only [allBoards, E, Finset.card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin]
  let badBoards := allBoards \ unions
  have hbad_sub : badBoards ⊆ (Finset.Icc 1 (n - 1)).biUnion fun a =>
      ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
        (Finset.univ : Finset (Fin n)).powersetCard (n - a)).biUnion fun p =>
          (Finset.univ \ (p.1 ×ˢ p.2)).powerset := by
    intro X hX
    have hnot : X ∉ unions := (Finset.mem_sdiff.mp hX).2
    have hex_block : ∃ A B' : Finset (Fin n), 1 ≤ A.card ∧ A.card ≤ n - 1 ∧
        B'.card = n - A.card ∧ Disjoint X (A ×ˢ B') := by
      by_contra hno
      push_neg at hno
      have hX_ne : X.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        let A : Finset (Fin n) := {⟨0, by omega⟩}
        let B' : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
        have hdisj : Disjoint X (A ×ˢ B') := by rw [hemp]; exact Finset.disjoint_empty_left _
        exact hno A B' (by simp [A]) (by simp [A]; omega) (by simp [A, B']) hdisj
      have hX_ext : ∀ u v : Fin n, (u, v) ∈ X → ∃ π : Equiv.Perm (Fin n), permSupp π ⊆ X ∧ π u = v := by
        intro u v huv
        let I := {i : Fin n // i ≠ u}
        let J := {j : Fin n // j ≠ v}
        let t : I → Finset J := fun i => Finset.univ.filter fun j => (i.1, j.1) ∈ X
        have hhall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
          intro s
          by_contra hlt
          push_neg at hlt
          let A : Finset (Fin n) := s.map ⟨Subtype.val, Subtype.val_injective⟩
          let N : Finset (Fin n) := (s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩
          let C' : Finset (Fin n) := (Finset.univ.erase v) \ N
          have hA_pos : 1 ≤ A.card := by
            have : 0 < s.card := by omega
            simpa [A] using this
          have hA_le : A.card ≤ n - 1 := by
            have hu_not : u ∉ A := by
              simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk]
              rintro ⟨⟨i, hi⟩, _, h⟩; exact hi h
            have : A ⊆ Finset.univ.erase u := by
              intro i hi; exact Finset.mem_erase.mpr ⟨fun h => hu_not (h ▸ hi), Finset.mem_univ i⟩
            have hle := Finset.card_le_card this
            simpa using hle
          have hC_ge : n - A.card ≤ C'.card := by
            have hN_sub : N ⊆ Finset.univ.erase v := by
              intro j hj
              simp only [N, Finset.mem_map, Function.Embedding.coeFn_mk] at hj
              obtain ⟨⟨j', hj'⟩, _, rfl⟩ := hj
              exact Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩
            have hcard_C : C'.card = (Finset.univ.erase v).card - N.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub]
            have hcard_N : N.card = (s.biUnion t).card := by simp [N]
            have hcard_A : A.card = s.card := by simp [A]
            have hcard_ev : (Finset.univ.erase v).card = n - 1 := by simp
            omega
          obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hC_ge
          have hdisj : Disjoint X (A ×ˢ B') := by
            rw [Finset.disjoint_left]
            intro ⟨i, j⟩ hij hAB
            obtain ⟨hiA, hjB⟩ := Finset.mem_product.mp hAB
            have hjC := hB'sub hjB
            obtain ⟨hjev, hjN⟩ := Finset.mem_sdiff.mp hjC
            have hjv : j ≠ v := (Finset.mem_erase.mp hjev).1
            obtain ⟨⟨i', hi'⟩, hi's, rfl⟩ := Finset.mem_map.mp hiA
            apply hjN
            simp only [N, Finset.mem_map, Function.Embedding.coeFn_mk]
            exact ⟨⟨j, hjv⟩, Finset.mem_biUnion.mpr ⟨⟨i', hi'⟩, hi's,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩, rfl⟩
          exact hno A B' hA_pos hA_le hB'card hdisj
        obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
        let g : Fin n → Fin n := fun i => if h : i = u then v else (f ⟨i, h⟩).1
        have hg_inj : Function.Injective g := by
          intro a b hab
          by_cases ha : a = u <;> by_cases hb : b = u
          · rw [ha, hb]
          · simp only [g, dif_pos ha, dif_neg hb] at hab; exact False.elim ((f ⟨b, hb⟩).2 hab.symm)
          · simp only [g, dif_neg ha, dif_pos hb] at hab; exact False.elim ((f ⟨a, ha⟩).2 hab)
          · simp only [g, dif_neg ha, dif_neg hb] at hab
            exact congrArg Subtype.val (hf_inj (Subtype.ext hab))
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_, ?_⟩
        · intro e he
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
          change (i, g i) ∈ X
          by_cases hi : i = u
          · subst hi; simpa only [g, dif_pos rfl] using huv
          · simp only [g, dif_neg hi]
            exact (Finset.mem_filter.mp (hf_mem ⟨i, hi⟩)).2
        · change g u = v; simp [g]
      apply hnot
      let T := perms.filter fun π => permSupp π ⊆ X
      have hTne : T.Nonempty := by
        obtain ⟨⟨u, v⟩, huv⟩ := hX_ne
        obtain ⟨π, hπsub, _⟩ := hX_ext u v huv
        exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩, hπsub⟩⟩
      have hTbi : T.biUnion permSupp = X := by
        ext ⟨u, v⟩
        constructor
        · intro h
          obtain ⟨π, hπT, hmem⟩ := Finset.mem_biUnion.mp h
          exact (Finset.mem_filter.mp hπT).2 hmem
        · intro huv
          obtain ⟨π, hπsub, hπuv⟩ := hX_ext u v huv
          refine Finset.mem_biUnion.mpr ⟨π, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ _⟩, hπsub⟩, ?_⟩
          rw [← hπuv]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ u)
      exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.filter_subset _ _), hTne⟩, hTbi⟩
    obtain ⟨A, B', hA1, hA2, hBcard, hdisj⟩ := hex_block
    refine Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_Icc.mpr ⟨hA1, hA2⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(A, B'), Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩⟩, ?_⟩
    rw [Finset.mem_powerset]
    intro e he
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, Finset.disjoint_left.mp hdisj he⟩
  have hbad_card : badBoards.card ≤
      ∑ a ∈ Finset.Icc 1 (n - 1), (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) := by
    calc badBoards.card
        ≤ ((Finset.Icc 1 (n - 1)).biUnion fun a =>
            ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
              (Finset.univ : Finset (Fin n)).powersetCard (n - a)).biUnion fun p =>
                (Finset.univ \ (p.1 ×ˢ p.2)).powerset).card := Finset.card_le_card hbad_sub
      _ ≤ ∑ a ∈ Finset.Icc 1 (n - 1),
            (((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
              (Finset.univ : Finset (Fin n)).powersetCard (n - a)).biUnion fun p =>
                (Finset.univ \ (p.1 ×ˢ p.2)).powerset).card := Finset.card_biUnion_le
      _ ≤ ∑ a ∈ Finset.Icc 1 (n - 1),
            ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
              (Finset.univ : Finset (Fin n)).powersetCard (n - a)),
                ((Finset.univ \ (p.1 ×ˢ p.2)).powerset).card := by
            refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      _ = ∑ a ∈ Finset.Icc 1 (n - 1), (n.choose a) ^ 2 * 2 ^ (n * n - a * (n - a)) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha_le : a ≤ n := by
              have := (Finset.mem_Icc.mp ha).2
              omega
            have hinner : ∀ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard a ×ˢ
                (Finset.univ : Finset (Fin n)).powersetCard (n - a)),
                ((Finset.univ \ (p.1 ×ˢ p.2)).powerset).card = 2 ^ (n * n - a * (n - a)) := by
              intro p hp
              obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
              rw [Finset.card_powerset, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Finset.card_product,
                (Finset.mem_powersetCard.mp hp1).2, (Finset.mem_powersetCard.mp hp2).2]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
              Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, Nat.choose_symm ha_le, sq]
  have hsum_card : unions.card + badBoards.card = 2 ^ (n * n) := by
    have hsub : unions ⊆ allBoards := Finset.subset_univ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    change badBoards.card + unions.card = allBoards.card at this
    rw [hall_card] at this
    omega
  have hlt := bad_blocks_sum_lt n hn
  omega

lemma part3_bound_of (n : ℕ) (B : Finset (Fin n × Fin n)) (s k : ℕ)
    (P Q : Fin s → Finset (Fin n × Fin n) → Prop)
    (hcov : ∀ X Y : Finset (Fin n × Fin n),
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      let t := (Finset.univ.filter fun i : Fin s => P i X ∧ Q i Y).card
      (0 < t ↔ ∃ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => permSupp π ⊆ B),
        permSupp π ⊆ X ∩ Y) ∧ t ≤ k) :
    (unionsOf n B).card ≤ (Finset.range k).sum fun j => s.choose (j + 1) :=
  part3_bound n B s k P Q hcov

lemma part4_bound_of (n : ℕ) (hn : 10 ≤ n) :
    2 ^ (n * n) < 2 * (unionsOf n Finset.univ).card :=
  part4_bound n hn

end PEqualNP.Outside.L_pcx_513_aux

theorem PEqualNP.Outside.L_pcx_513 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (B : Finset (Fin n × Fin n)),
  let E := Fin n × Fin n
  let supp := fun π : Equiv.Perm (Fin n) => Finset.univ.image (fun i => (i,π i))
  let perms := Finset.univ.filter (fun π => supp π ⊆ B)
  let unions := (perms.powerset.filter (fun S => S.Nonempty)).image
    (fun S => S.biUnion supp)
  let accepts := fun X Y : Finset E => ∃ π ∈ perms, supp π ⊆ X ∩ Y
  let cover := fun s k : Nat =>
    ∃ P Q : Fin s → Finset E → Prop, ∀ X Y,
      let t := (Finset.univ.filter (fun i => P i X ∧ Q i Y)).card
      (0 < t ↔ accepts X Y) ∧ t ≤ k
  (∀ s, (∃ k, cover s k) ↔ perms.card ≤ s) ∧
  (∀ s, cover s 1 ↔ unions.card ≤ s) ∧
  (∀ s k, cover s k →
    unions.card ≤ (Finset.range k).sum (fun j => s.choose (j+1))) ∧
  ((B = Finset.univ ∧ 10 ≤ n) → 2^(n*n) < 2*unions.card)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n B
  dsimp only
  let E := Fin n × Fin n
  let supp := fun π : Equiv.Perm (Fin n) => Finset.univ.image (fun i => (i, π i))
  let perms := Finset.univ.filter (fun π => supp π ⊆ B)
  let unions := (perms.powerset.filter (fun S => S.Nonempty)).image (fun S => S.biUnion supp)
  have hsupp_eq : ∀ π : Equiv.Perm (Fin n),
      supp π = PEqualNP.Outside.L_pcx_513_aux.permSupp π := by
    intro π
    ext e
    simp [supp, PEqualNP.Outside.L_pcx_513_aux.permSupp]
  have hperms_eq : perms = PEqualNP.Outside.L_pcx_513_aux.permsOf n B := by
    ext π
    simp [perms, PEqualNP.Outside.L_pcx_513_aux.permsOf, hsupp_eq]
  have hunions_eq : unions = PEqualNP.Outside.L_pcx_513_aux.unionsOf n B := by
    ext U
    simp only [unions, PEqualNP.Outside.L_pcx_513_aux.unionsOf, hperms_eq, Finset.mem_image,
      Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      ext e
      simp [hsupp_eq]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      ext e
      simp [hsupp_eq]
  have hp3 : ∀ s k, (∃ P Q : Fin s → Finset E → Prop, ∀ X Y,
      let t := (Finset.univ.filter (fun i => P i X ∧ Q i Y)).card
      (0 < t ↔ ∃ π ∈ perms, supp π ⊆ X ∩ Y) ∧ t ≤ k) →
      unions.card ≤ (Finset.range k).sum (fun j => s.choose (j + 1)) := by
    intro s k ⟨P, Q, hcov⟩
    rw [hunions_eq]
    refine PEqualNP.Outside.L_pcx_513_aux.part3_bound_of n B s k P Q ?_
    intro X Y
    have hXY := hcov X Y
    dsimp only at hXY ⊢
    have hiff : (∃ π ∈ perms, supp π ⊆ X ∩ Y) ↔
        (∃ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) =>
          PEqualNP.Outside.L_pcx_513_aux.permSupp π ⊆ B),
          PEqualNP.Outside.L_pcx_513_aux.permSupp π ⊆ X ∩ Y) := by
      simp [perms, hsupp_eq, Finset.subset_inter_iff]
    exact ⟨hXY.1.trans hiff, hXY.2⟩
  refine ⟨?_, ?_, hp3, ?_⟩
  · intro s
    constructor
    · rintro ⟨k, P, Q, hcov⟩
      have hpick : ∀ π ∈ perms, ∃ i : Fin s, P i (supp π) ∧ Q i (supp π) := by
        intro π hπ
        have hacc : ∃ σ ∈ perms, supp σ ⊆ supp π ∩ supp π := ⟨π, hπ, by simp⟩
        have hpos : 0 < (Finset.univ.filter fun i : Fin s => P i (supp π) ∧ Q i (supp π)).card :=
          (hcov (supp π) (supp π)).1.mpr hacc
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        exact ⟨i, (Finset.mem_filter.mp hi).2⟩
      let f : {π : Equiv.Perm (Fin n) // π ∈ perms} → Fin s :=
        fun π => Classical.choose (hpick π.1 π.2)
      have hfinj : Function.Injective f := by
        intro π₁ π₂ heq
        have h1 : P (f π₁) (supp π₁.1) ∧ Q (f π₁) (supp π₁.1) := Classical.choose_spec (hpick π₁.1 π₁.2)
        have h2 : P (f π₂) (supp π₂.1) ∧ Q (f π₂) (supp π₂.1) := Classical.choose_spec (hpick π₂.1 π₂.2)
        rw [← heq] at h2
        have hpos : 0 < (Finset.univ.filter fun i : Fin s => P i (supp π₁.1) ∧ Q i (supp π₂.1)).card :=
          Finset.card_pos.mpr ⟨f π₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h2.2⟩⟩
        obtain ⟨σ, _, hσ⟩ := (hcov (supp π₁.1) (supp π₂.1)).1.mp hpos
        have hσ1sub : PEqualNP.Outside.L_pcx_513_aux.permSupp σ ⊆
            PEqualNP.Outside.L_pcx_513_aux.permSupp π₁.1 := by
          rw [← hsupp_eq, ← hsupp_eq]
          exact Finset.Subset.trans hσ Finset.inter_subset_left
        have hσ2sub : PEqualNP.Outside.L_pcx_513_aux.permSupp σ ⊆
            PEqualNP.Outside.L_pcx_513_aux.permSupp π₂.1 := by
          rw [← hsupp_eq, ← hsupp_eq]
          exact Finset.Subset.trans hσ Finset.inter_subset_right
        have hσ1 : σ = π₁.1 := PEqualNP.Outside.L_pcx_513_aux.permSupp_eq_of_subset hσ1sub
        have hσ2 : σ = π₂.1 := PEqualNP.Outside.L_pcx_513_aux.permSupp_eq_of_subset hσ2sub
        exact Subtype.ext (hσ1.symm.trans hσ2)
      have hcard := Fintype.card_le_of_injective f hfinj
      simpa using hcard
    · intro hle
      refine ⟨s, ?_⟩
      let e := perms.equivFin.symm
      let P : Fin s → Finset E → Prop := fun i X =>
        if h : i.val < perms.card then supp (e ⟨i.val, h⟩).1 ⊆ X else False
      let Q : Fin s → Finset E → Prop := fun i Y =>
        if h : i.val < perms.card then supp (e ⟨i.val, h⟩).1 ⊆ Y else False
      refine ⟨P, Q, fun X Y => ⟨?_, ?_⟩⟩
      · constructor
        · intro hpos
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
          obtain ⟨hPi, hQi⟩ := (Finset.mem_filter.mp hi).2
          by_cases h : i.val < perms.card
          · simp only [P, Q, dif_pos h] at hPi hQi
            exact ⟨(e ⟨i.val, h⟩).1, (e ⟨i.val, h⟩).2, Finset.subset_inter hPi hQi⟩
          · simp only [P, dif_neg h] at hPi
        · rintro ⟨π, hπ, hsub⟩
          let j := perms.equivFin ⟨π, hπ⟩
          have hj : j.val < s := lt_of_lt_of_le j.isLt hle
          refine Finset.card_pos.mpr ⟨⟨j.val, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · simp only [P, dif_pos j.isLt]
            have hej : (e ⟨j.val, j.isLt⟩).1 = π := by
              have : e j = ⟨π, hπ⟩ := Equiv.symm_apply_apply _ _
              exact congrArg Subtype.val this
            rw [hej]
            exact Finset.Subset.trans hsub Finset.inter_subset_left
          · simp only [Q, dif_pos j.isLt]
            have hej : (e ⟨j.val, j.isLt⟩).1 = π := by
              have : e j = ⟨π, hπ⟩ := Equiv.symm_apply_apply _ _
              exact congrArg Subtype.val this
            rw [hej]
            exact Finset.Subset.trans hsub Finset.inter_subset_right
      · exact (Finset.card_le_univ _).trans (by simp)
  · intro s
    constructor
    · intro h
      have h1 := hp3 s 1 h
      simpa using h1
    · intro hle
      let e := unions.equivFin.symm
      let u : Finset E → Finset E := fun X => (perms.filter fun π => supp π ⊆ X).biUnion supp
      let P : Fin s → Finset E → Prop := fun i X =>
        if h : i.val < unions.card then
          (perms.filter fun π => supp π ⊆ X).Nonempty ∧ u X = (e ⟨i.val, h⟩).1
        else False
      let Q : Fin s → Finset E → Prop := fun i Y =>
        if h : i.val < unions.card then
          ∃ π ∈ perms, supp π ⊆ (e ⟨i.val, h⟩).1 ∩ Y
        else False
      refine ⟨P, Q, fun X Y => ⟨?_, ?_⟩⟩
      · constructor
        · intro hpos
          obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
          obtain ⟨hPi, hQi⟩ := (Finset.mem_filter.mp hi).2
          by_cases h : i.val < unions.card
          · simp only [P, Q, dif_pos h] at hPi hQi
            obtain ⟨π, hπ, hsub⟩ := hQi
            have huX : u X ⊆ X := by
              intro a ha
              obtain ⟨σ, hσ, hmem⟩ := Finset.mem_biUnion.mp ha
              exact (Finset.mem_filter.mp hσ).2 hmem
            rw [← hPi.2] at hsub
            exact ⟨π, hπ, Finset.subset_inter
              (Finset.Subset.trans (Finset.Subset.trans hsub Finset.inter_subset_left) huX)
              (Finset.Subset.trans hsub Finset.inter_subset_right)⟩
          · simp only [P, dif_neg h] at hPi
        · rintro ⟨π, hπ, hsub⟩
          let T := perms.filter fun σ => supp σ ⊆ X
          have hTne : T.Nonempty := ⟨π, Finset.mem_filter.mpr
            ⟨hπ, Finset.Subset.trans hsub Finset.inter_subset_left⟩⟩
          have hu_mem : u X ∈ unions := Finset.mem_image.mpr
            ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hTne⟩, rfl⟩
          let j := unions.equivFin ⟨u X, hu_mem⟩
          have hj : j.val < s := lt_of_lt_of_le j.isLt hle
          have hej : (e ⟨j.val, j.isLt⟩).1 = u X := by
            have : e j = ⟨u X, hu_mem⟩ := Equiv.symm_apply_apply _ _
            exact congrArg Subtype.val this
          refine Finset.card_pos.mpr ⟨⟨j.val, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · simp only [P, dif_pos j.isLt, hej]
            exact ⟨hTne, trivial⟩
          · simp only [Q, dif_pos j.isLt, hej]
            refine ⟨π, hπ, Finset.subset_inter ?_ (Finset.Subset.trans hsub Finset.inter_subset_right)⟩
            exact Finset.subset_biUnion_of_mem supp
              (Finset.mem_filter.mpr ⟨hπ, Finset.Subset.trans hsub Finset.inter_subset_left⟩)
      · rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        have hP1 := (Finset.mem_filter.mp hi₁).2.1
        have hP2 := (Finset.mem_filter.mp hi₂).2.1
        by_cases h1 : i₁.val < unions.card
        · by_cases h2 : i₂.val < unions.card
          · simp only [P, dif_pos h1] at hP1
            simp only [P, dif_pos h2] at hP2
            have heq : e ⟨i₁.val, h1⟩ = e ⟨i₂.val, h2⟩ := Subtype.ext (hP1.2.symm.trans hP2.2)
            have hinj : (⟨i₁.val, h1⟩ : Fin unions.card) = ⟨i₂.val, h2⟩ := e.injective heq
            have hval : i₁.val = i₂.val := congrArg (fun x : Fin unions.card => x.val) hinj
            exact Fin.ext hval
          · simp only [P, dif_neg h2] at hP2
        · simp only [P, dif_neg h1] at hP1
  · rintro ⟨rfl, hn⟩
    change 2 ^ (n * n) < 2 * unions.card
    rw [hunions_eq]
    exact PEqualNP.Outside.L_pcx_513_aux.part4_bound_of n hn
