import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

-- Circuit and row lemmas adapted from lean/PEqualNP/Outside/L_meta_57317.lean
-- at commit 7fb642ff91205c062f011508472f397488e3cb9b.
namespace PEqualNP.Outside.L_meta_57325

section Perm

open Classical PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private def stepGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def mapGate (π : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map π⟩

private def remapC (π : ℕ → ℕ) (C : Circuit) : Circuit :=
  ⟨C.gates.map (mapGate π), π C.output⟩

private theorem fold_remap (m : ℕ) (π : ℕ → ℕ) (hπlt : ∀ i < m, π i < m)
    (hπge : ∀ i, m ≤ i → π i = i) :
    ∀ (gs : List Gate) (w₁ w₂ : List Bool),
      w₁.length = w₂.length → m ≤ w₁.length →
      (∀ i < w₁.length, w₂.getD (π i) false = w₁.getD i false) →
      ((gs.map (mapGate π)).foldl stepGate w₂).length = (gs.foldl stepGate w₁).length ∧
      ∀ i < (gs.foldl stepGate w₁).length,
        ((gs.map (mapGate π)).foldl stepGate w₂).getD (π i) false =
          (gs.foldl stepGate w₁).getD i false := by
  intro gs
  induction gs with
  | nil =>
    intro w₁ w₂ hl _ hget
    exact ⟨hl.symm, hget⟩
  | cons g gs ih =>
    intro w₁ w₂ hl hm hget
    simp only [List.map_cons, List.foldl_cons]
    have hstep_len : (stepGate w₁ g).length = (stepGate w₂ (mapGate π g)).length := by
      simp [stepGate, hl]
    have hm' : m ≤ (stepGate w₁ g).length := by
      simp [stepGate]; omega
    have hval : g.op.eval ((mapGate π g).inputs.map fun i => w₂.getD i false) =
        g.op.eval (g.inputs.map fun i => w₁.getD i false) := by
      congr 1
      simp only [mapGate, List.map_map, Function.comp_def]
      refine List.map_congr_left ?_
      intro i _
      by_cases hi : i < w₁.length
      · exact hget i hi
      · have hpi : π i = i := hπge i (by omega)
        rw [hpi, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have hget' : ∀ i < (stepGate w₁ g).length,
        (stepGate w₂ (mapGate π g)).getD (π i) false = (stepGate w₁ g).getD i false := by
      intro i hi
      simp only [stepGate, List.length_append, List.length_singleton] at hi
      by_cases hil : i < w₁.length
      · have hpil : π i < w₂.length := by
          by_cases him : i < m
          · exact (hπlt i him).trans_le (by omega)
          · rw [hπge i (by omega)]; omega
        simp only [stepGate]
        rw [List.getD_append _ _ _ _ hpil, List.getD_append _ _ _ _ hil, hget i hil]
      · have hieq : i = w₁.length := by omega
        subst hieq
        have hpi : π w₁.length = w₂.length := by
          rw [hπge w₁.length hm, hl]
        simp only [stepGate]
        rw [hpi, List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ le_rfl]
        simpa [mapGate] using hval
    exact ih (stepGate w₁ g) (stepGate w₂ (mapGate π g)) hstep_len hm' hget'

private theorem fit_transfer {X : Type*} [DecidableEq X] [DecidableEq (X → Bool)] (A : Finset X)
    (L₁ L₂ : List (X → Bool)) (hn₁ : L₁.Nodup) (hn₂ : L₂.Nodup)
    (hset : L₁.toFinset = L₂.toFinset) (T₁ T₂ : Finset (X → Bool)) (hT : T₁ = T₂) (g : ℕ) :
    (∃ C : Circuit, Monotone2 C ∧ ReadsBack L₁.length C ∧ C.output < L₁.length + C.size ∧
      C.size ≤ g ∧ ∀ target ∈ T₁, ∃ t < L₁.length + C.size,
        ∀ x ∈ A, (C.wires (L₁.map (fun col => col x))).getD t false = target x) →
    (∃ C : Circuit, Monotone2 C ∧ ReadsBack L₂.length C ∧ C.output < L₂.length + C.size ∧
      C.size ≤ g ∧ ∀ target ∈ T₂, ∃ t < L₂.length + C.size,
        ∀ x ∈ A, (C.wires (L₂.map (fun col => col x))).getD t false = target x) := by
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hn₁ hn₂).2 (fun a => by
    have := Finset.ext_iff.1 hset a
    simpa using this)
  have hlen : L₁.length = L₂.length := hperm.length_eq
  let π : ℕ → ℕ := fun i => if h : i < L₁.length then L₂.idxOf L₁[i] else i
  have hπlt : ∀ i < L₁.length, π i < L₁.length := by
    intro i hi
    have hpi : π i = L₂.idxOf L₁[i] := dif_pos hi
    rw [hpi, hlen]
    exact List.idxOf_lt_length_of_mem (hperm.mem_iff.1 (List.getElem_mem hi))
  have hπge : ∀ i, L₁.length ≤ i → π i = i := fun i hi => dite_cond_eq_false (eq_false (not_lt_of_ge hi))
  have hπL : ∀ i (hi : i < L₁.length), L₂.getD (π i) (fun _ => false) = L₁[i] := by
    intro i hi
    dsimp only [π]
    rw [dite_cond_eq_true (eq_true hi)]
    have hmem : L₁[i] ∈ L₂ := hperm.mem_iff.1 (List.getElem_mem hi)
    have hidx : L₂.idxOf L₁[i] < L₂.length := List.idxOf_lt_length_of_mem hmem
    rw [List.getD_eq_getElem _ _ hidx]
    exact List.getElem_idxOf hidx
  rintro ⟨C, hmono, hrb, hout, hsz, htargets⟩
  refine ⟨remapC π C, ?_, ?_, ?_, ?_, ?_⟩
  · intro gate hg
    simp only [remapC, List.mem_map] at hg
    obtain ⟨gate0, hg0, rfl⟩ := hg
    simpa [mapGate] using hmono gate0 hg0
  · intro j hj i hi
    simp only [remapC, List.length_map] at hj
    rw [gateAt, List.getD_eq_getElem _ _ (by simp [remapC, hj])] at hi
    simp only [remapC, List.getElem_map, mapGate, List.mem_map] at hi
    obtain ⟨i0, hi0, rfl⟩ := hi
    have hrb0 : i0 < L₁.length + j := by
      have hrbj := hrb j hj i0
      rw [gateAt, List.getD_eq_getElem _ _ hj] at hrbj
      exact hrbj hi0
    by_cases him : i0 < L₁.length
    · rw [← hlen]; exact (hπlt i0 him).trans_le (Nat.le_add_right _ _)
    · rw [hπge i0 (by omega), ← hlen]; exact hrb0
  · simp only [remapC, Circuit.size, List.length_map]
    rw [← hlen]
    by_cases h0 : C.output < L₁.length
    · exact (hπlt C.output h0).trans_le (Nat.le_add_right _ _)
    · rw [hπge C.output (by omega)]; exact hout
  · simpa [remapC, Circuit.size] using hsz
  · intro target ht
    rw [← hT] at ht
    obtain ⟨t, htlt, hxt⟩ := htargets target ht
    refine ⟨π t, ?_, ?_⟩
    · simp only [remapC, Circuit.size, List.length_map]
      rw [← hlen]
      by_cases h0 : t < L₁.length
      · exact (hπlt t h0).trans_le (Nat.le_add_right _ _)
      · rw [hπge t (by omega)]; exact htlt
    · intro x hx
      have hfold := fold_remap L₁.length π hπlt hπge C.gates
        (L₁.map (fun col => col x)) (L₂.map (fun col => col x))
        (by simp [hlen]) (by simp) (fun i hi => by
          simp only [List.length_map] at hi
          have hpi : π i < L₂.length := by rw [← hlen]; exact hπlt i hi
          rw [List.getD_eq_getElem _ _ (by simp [hpi]), List.getD_eq_getElem _ _ (by simp [hi])]
          simp only [List.getElem_map]
          have hget := hπL i hi
          rw [List.getD_eq_getElem _ _ (by rw [← hlen]; exact hπlt i hi)] at hget
          exact congrFun hget x)
      have hwlen : (C.wires (L₁.map (fun col => col x))).length = L₁.length + C.size := by
        rw [Circuit.wires]
        exact (LowMergeProof.fold_length C.gates _).trans (by simp [Circuit.size])
      have hwires := hfold.2 t (hwlen ▸ htlt)
      change ((remapC π C).wires (L₂.map (fun col => col x))).getD (π t) false =
        (C.wires (L₁.map (fun col => col x))).getD t false at hwires
      rw [hwires, hxt x hx]

end Perm

section Crit

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

theorem valCrit {n c : ℕ} (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c)
    (onto : Function.Surjective color) (sorted : ∀ e ∈ E, e.1 < e.2)
    (part : ∀ V : Finset (Fin n), (∀ e ∈ E, e.1 ∈ V ↔ e.2 ∈ V) ↔
      ∀ i k, color i = color k → (i ∈ V ↔ k ∈ V))
    (w : Finset (Fin n) → ℕ) (D : ℕ) (hD : 0 < D) :
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x)) E color) ↔
    (∀ j, D ≤ (Finset.univ.filter (fun u => Disjoint u (GraphSeedSamples.block color j))).sum
        (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j)))) ∧
    (∀ f ∈ target E, ∀ g ∈ target E, f ≠ g → D ≤ margin Finset.univ w f g) ∧
    (∀ f ∈ target E, ∀ g ∈ raw E, D ≤ margin Finset.univ w f g) := by
  set A := Finset.univ.filter (fun x : Finset (Fin n) => 0 < w x) with hA
  have pos : ∀ u ∈ A, 0 < w u := fun u hu => by simpa [hA] using hu
  have cr := GraphSampleDistance.criterion n c E color onto sorted part A w (D - 1) pos
  have lhs : (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x)) E color) ↔
      (∀ lost : Finset (Fin n) → ℕ, A.sum lost ≤ D - 1 →
        keeps (A.filter (fun u => lost u < w u)) E color) := by
    have fe : ∀ lost : Finset (Fin n) → ℕ, A.filter (fun u => lost u < w u) =
        Finset.univ.filter (fun x => lost x < w x) := by
      intro lost; ext x; simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    constructor
    · intro h lost hl
      rw [fe]
      have e2 : Finset.univ.filter (fun x => lost x < w x) =
          Finset.univ.filter (fun x => (if x ∈ A then lost x else 0) < w x) := by
        ext x; by_cases hx : x ∈ A
        · simp [hx]
        · have : w x = 0 := by simpa [hA] using hx
          simp [hx, this]
      rw [e2]
      apply h
      rw [← Finset.sum_filter]
      have : Finset.univ.filter (fun x => x ∈ A) = A := by ext; simp
      rw [this]
      have hl' : (∑ a ∈ A, lost a) ≤ D - 1 := hl
      omega
    · intro h lost hl
      rw [← fe]
      apply h
      have := Finset.sum_le_sum_of_subset (f := lost) (Finset.subset_univ A)
      change (∑ a ∈ A, lost a) ≤ D - 1
      omega
  rw [lhs]
  refine cr.trans ?_
  have m : ∀ f g : F n, margin A w f g = margin Finset.univ w f g := by
    intro f g
    unfold margin
    apply Finset.sum_subset
    · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x hx hx'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, hA] at hx hx'
      by_contra hw
      exact hx' (Nat.pos_of_ne_zero hw) hx
  have l : ∀ j, (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j))) =
      (Finset.univ.filter (fun u => Disjoint u (GraphSeedSamples.block color j))).sum
        (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j))) := by
    intro j
    apply Finset.sum_subset
    · intro x hx; simp only [lows, Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.1⟩
    · intro x hx hx'
      simp only [lows, Finset.mem_filter, Finset.mem_univ, true_and, not_and, hA] at hx hx'
      by_cases h1 : 0 < w x
      · have : ¬ 0 < w (x ∪ GraphSeedSamples.block color j) := hx' h1 hx
        simp [Nat.eq_zero_of_not_pos this]
      · simp [Nat.eq_zero_of_not_pos h1]
  change ((∀ j, D - 1 < (lows A (GraphSeedSamples.block color j)).sum
      (fun u => min (w u) (w (u ∪ GraphSeedSamples.block color j)))) ∧
    (∀ f ∈ target E, ∀ g ∈ target E, f ≠ g → D - 1 < margin A w f g) ∧
    (∀ f ∈ target E, ∀ g ∈ raw E, D - 1 < margin A w f g)) ↔ _
  simp only [l, m]
  have e : ∀ x, D - 1 < x ↔ D ≤ x := fun x => by omega
  simp only [e]

end Crit

section Bridge

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

def eV (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) where
  toFun v := ⟨2 * v.1.1 + if v.2 then 1 else 0, by have := v.1.isLt; cases v.2 <;> simp <;> omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, k.1 % 2 == 1)
  left_inv v := by
    rcases v with ⟨⟨j, hj⟩, b⟩
    cases b <;> simp <;> omega
  right_inv k := by
    ext
    simp only
    by_cases h : k.1 % 2 = 1 <;> simp [h] <;> omega

def eX (n : ℕ) : Finset (Fin n × Bool) ≃ Finset (Fin (2 * n)) where
  toFun x := x.map (eV n).toEmbedding
  invFun y := y.map (eV n).symm.toEmbedding
  left_inv x := by ext v; simp
  right_inv y := by ext k; simp

def mEdge {n : ℕ} (j : Fin n) : Fin (2 * n) × Fin (2 * n) :=
  (eV n (j, false), eV n (j, true))

def mE (n : ℕ) : Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.image (mEdge (n := n))

def mColor {n : ℕ} (k : Fin (2 * n)) : Fin n :=
  ((eV n).symm k).1

theorem mOnto (n : ℕ) : Function.Surjective (mColor (n := n)) := by
  intro j
  refine ⟨eV n (j, false), ?_⟩
  simp [mColor]

theorem mSorted (n : ℕ) : ∀ e ∈ mE n, e.1 < e.2 := by
  intro e he
  simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨j, rfl⟩ := he
  simp [mEdge, eV, Fin.lt_def]

theorem mPart (n : ℕ) : ∀ Z : Finset (Fin (2 * n)),
    (∀ e ∈ mE n, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i k, mColor i = mColor k → (i ∈ Z ↔ k ∈ Z) := by
  intro Z
  constructor
  · intro h i k hik
    have h1 := h (mEdge (mColor i)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h2 : i = eV n (mColor i, false) ∨ i = eV n (mColor i, true) := by
      rcases hb : ((eV n).symm i).2 with _ | _
      · left; exact ((eV n).apply_symm_apply i).symm.trans (congrArg (eV n) (Prod.ext rfl hb))
      · right; exact ((eV n).apply_symm_apply i).symm.trans (congrArg (eV n) (Prod.ext rfl hb))
    have h3 : k = eV n (mColor i, false) ∨ k = eV n (mColor i, true) := by
      rcases hb : ((eV n).symm k).2 with _ | _
      · left; exact ((eV n).apply_symm_apply k).symm.trans (congrArg (eV n) (Prod.ext hik.symm hb))
      · right; exact ((eV n).apply_symm_apply k).symm.trans (congrArg (eV n) (Prod.ext hik.symm hb))
    simp only [mEdge] at h1
    rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    · rw [h2, h3]
    · rw [h2, h3]; exact h1
    · rw [h2, h3]; exact h1.symm
    · rw [h2, h3]
  · intro h e he
    simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    exact h (mEdge j).1 (mEdge j).2 (by simp [mEdge, mColor])

theorem mEdge_inj {n : ℕ} : Function.Injective (mEdge (n := n)) := by
  intro i j hij
  have h1 := congrArg Prod.fst hij
  simp only [mEdge] at h1
  have := (eV n).injective h1
  exact congrArg Prod.fst this

theorem mBlock_eq (n : ℕ) (j : Fin n) :
    (eX n).symm (GraphSeedSamples.block (mColor (n := n)) j) = {(j, false), (j, true)} := by
  ext ⟨i, b⟩
  simp only [eX, Equiv.coe_fn_symm_mk, Finset.mem_map, Equiv.toEmbedding_apply,
    GraphSeedSamples.block, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  constructor
  · rintro ⟨k, hk, heq⟩
    have hck : mColor k = j := hk
    rcases heq with ⟨rfl, rfl⟩
    cases hb : ((eV n).symm k).2
    · left; exact ⟨hck, rfl⟩
    · right; exact ⟨hck, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨eV n (i, false), by simp [mColor], by simp⟩
    · exact ⟨eV n (i, true), by simp [mColor], by simp⟩

theorem target_ne_raw (n : ℕ) : ∀ f ∈ target (mE n), ∀ g ∈ raw (mE n), f ≠ g := by
  intro f hf g hg heq
  have hft : f (fun _ => true) = false := by
    simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩ <;> simp
  have hgt : g (fun _ => true) = false := heq ▸ hft
  simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and] at hg
  rcases hg with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, he, rfl⟩
  · simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩) | ⟨e, _, rfl⟩
    · exact absurd (congrFun heq (fun _ => false)) (by simp)
    · exact absurd (congrFun heq (fun _ => false)) (by simp)
    · exact absurd (congrFun heq (fun k => decide (k = e.1))) (by
        have hne : e.1 ≠ e.2 := by have := mSorted n e (by assumption); exact ne_of_lt this
        simp [oz, hne.symm])
    · exact absurd (congrFun heq (fun k => decide (k = e.2))) (by
        have hne : e.1 ≠ e.2 := by have := mSorted n e (by assumption); exact ne_of_lt this
        simp [zo, hne])
  · simp at hgt
  · simp [pos] at hgt
  · simp [eqBit] at hgt
  · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨j, rfl⟩ := he
    simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, _, rfl⟩) | ⟨e, he', rfl⟩) | ⟨e, he', rfl⟩
    · exact absurd (congrFun heq (fun _ => false)) (by simp)
    · exact absurd (congrFun heq (fun _ => false)) (by simp)
    · have hne : e.1 ≠ e.2 := ne_of_lt (mSorted n e he')
      by_cases heq' : e = mEdge j
      · subst heq'
        exact absurd (congrFun heq (fun k => decide (k = (mEdge j).2))) (by simp [oz, xorBit, hne])
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he'
        obtain ⟨j', rfl⟩ := he'
        have hjj : j' ≠ j := fun h => heq' (by rw [h])
        have hd1 : (mEdge j').1 ≠ (mEdge j).1 := fun h => hjj (congrArg Prod.fst ((eV n).injective h))
        have hd2 : (mEdge j').1 ≠ (mEdge j).2 := fun h => hjj (congrArg Prod.fst ((eV n).injective h))
        exact absurd (congrFun heq (fun k => decide (k = (mEdge j').1)))
          (by simp [oz, xorBit, hne.symm, hd1.symm, hd2.symm])
    · have hne : e.1 ≠ e.2 := ne_of_lt (mSorted n e he')
      by_cases heq' : e = mEdge j
      · subst heq'
        exact absurd (congrFun heq (fun k => decide (k = (mEdge j).1))) (by simp [zo, xorBit, hne.symm])
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he'
        obtain ⟨j', rfl⟩ := he'
        have hjj : j' ≠ j := fun h => heq' (by rw [h])
        have hd1 : (mEdge j').2 ≠ (mEdge j).1 := fun h => hjj (congrArg Prod.fst ((eV n).injective h))
        have hd2 : (mEdge j').2 ≠ (mEdge j).2 := fun h => hjj (congrArg Prod.fst ((eV n).injective h))
        exact absurd (congrFun heq (fun k => decide (k = (mEdge j').2)))
          (by simp [zo, xorBit, hne, hd1.symm, hd2.symm])

theorem univKeeps (n : ℕ) :
    GraphSampleDistance.keeps (Finset.univ : Finset (Finset (Fin (2 * n)))) (mE n) mColor := by
  have cr := GraphSampleDistance.criterion (2 * n) n (mE n) mColor (mOnto n) (mSorted n)
    (mPart n) Finset.univ (fun _ => 1) 0 (fun _ _ => Nat.one_pos)
  have injW : Function.Injective (GraphSampleDistance.asWord (n := 2 * n)) := by
    intro f g h
    funext x
    have := congrFun h (Finset.univ.filter (fun i => x i = true))
    have hx : (fun i => decide (i ∈ Finset.univ.filter (fun i => x i = true))) = x := by
      funext i; simp
    simpa only [GraphSampleDistance.asWord, hx] using this
  have hdisj := target_ne_raw n
  have hrhs : (∀ j, 0 < ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter
      (fun u => Disjoint u (GraphSeedSamples.block mColor j) ∧
        u ∪ GraphSeedSamples.block mColor j ∈ Finset.univ)).sum
      (fun u => min 1 1)) ∧
    (∀ f ∈ target (mE n), ∀ g ∈ target (mE n), f ≠ g →
      0 < ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter
        (fun u => asWord f u ≠ asWord g u)).sum (fun _ => 1)) ∧
    (∀ f ∈ target (mE n), ∀ g ∈ raw (mE n),
      0 < ((Finset.univ : Finset (Finset (Fin (2 * n)))).filter
        (fun u => asWord f u ≠ asWord g u)).sum (fun _ => 1)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨∅, by simp, by simp⟩
    · intro f _ g _ ne
      have : ∃ u, asWord f u ≠ asWord g u := by
        by_contra h
        push Not at h
        exact ne (injW (funext h))
      obtain ⟨u, hu⟩ := this
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨u, by simp [hu], by simp⟩
    · intro f hf g hg
      have ne := hdisj f hf g hg
      have : ∃ u, asWord f u ≠ asWord g u := by
        by_contra h
        push Not at h
        exact ne (injW (funext h))
      obtain ⟨u, hu⟩ := this
      apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨u, by simp [hu], by simp⟩
  have hlhs := cr.mpr hrhs (fun _ => 0) (by simp)
  have hfil : (Finset.univ : Finset (Finset (Fin (2 * n)))).filter (fun _ => 0 < 1) = Finset.univ := by
    ext; simp
  rwa [hfil] at hlhs

end Bridge

section Comb

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

def pat {n : ℕ} (x : Finset (Fin n × Bool)) (j : Fin n) : Fin 3 :=
  if ((j, false) ∈ x ↔ (j, true) ∈ x) then 0 else if (j, false) ∈ x then 1 else 2

def scp {n : ℕ} (A : Finset (Fin n)) (j : Fin n) : Fin 3 :=
  if j ∈ A then 0 else 1

def pbase {n : ℕ} : Fin n → Fin 3 := fun _ => 1

def pmark {n : ℕ} (i j : Fin n) : Fin 3 := if i = j then 2 else 1

def pair {n : ℕ} (j : Fin n) : Finset (Fin n × Bool) := {(j, false), (j, true)}

def mkRow {n : ℕ} (B A : Finset (Fin n)) : Finset (Fin n × Bool) :=
  Finset.univ.filter (fun v : Fin n × Bool => if v.1 ∈ B then v.1 ∈ A else !v.2)

def extract {n : ℕ} (B : Finset (Fin n)) (x : Finset (Fin n × Bool)) : Finset (Fin n) :=
  B.filter (fun j => (j, false) ∈ x)

def xbase (n : ℕ) : Finset (Fin n × Bool) := mkRow ∅ ∅

def xmark {n : ℕ} (i : Fin n) : Finset (Fin n × Bool) :=
  Finset.univ.filter (fun v : Fin n × Bool => if v.1 = i then v.2 else !v.2)

theorem scp_inj {n : ℕ} : Function.Injective (scp (n := n)) := by
  intro A B h
  ext j
  have := congrFun h j
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp_all [scp]

theorem scp_ne_single {n : ℕ} {A : Finset (Fin n)} (hA : 2 ≤ A.card) (j : Fin n) :
    scp A ≠ scp {j} := by
  intro h
  have := scp_inj h
  rw [this] at hA
  simp at hA

theorem scp_ne_base {n : ℕ} {A : Finset (Fin n)} (hne : A.Nonempty) :
    scp A ≠ (pbase : Fin n → Fin 3) := by
  intro h
  obtain ⟨j, hj⟩ := hne
  have := congrFun h j
  simp [scp, pbase, hj] at this

theorem scp_ne_mark {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    scp A ≠ pmark i := by
  intro h
  have := congrFun h i
  by_cases hi : i ∈ A <;> simp [scp, pmark, hi] at this

theorem base_ne_mark {n : ℕ} (i : Fin n) :
    (pbase : Fin n → Fin 3) ≠ pmark i := by
  intro h
  have := congrFun h i
  simp [pbase, pmark] at this

theorem mark_inj {n : ℕ} : Function.Injective (pmark (n := n)) := by
  intro i j h
  have := congrFun h i
  by_cases hij : i = j <;> simp_all [pmark]

theorem pat_mkRow {n : ℕ} (B A : Finset (Fin n)) : pat (mkRow B A) = scp B := by
  funext j
  by_cases hj : j ∈ B
  · by_cases ha : j ∈ A <;> simp [pat, mkRow, scp, hj, ha]
  · simp [pat, mkRow, scp, hj]

theorem extract_sub {n : ℕ} (B : Finset (Fin n)) (x : Finset (Fin n × Bool)) :
    extract B x ⊆ B := Finset.filter_subset _ _

theorem extract_mkRow {n : ℕ} (B A : Finset (Fin n)) (h : A ⊆ B) :
    extract B (mkRow B A) = A := by
  ext j
  simp only [extract, mkRow, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hj, hja⟩; simpa [hj] using hja
  · intro ha; exact ⟨h ha, by simp [h ha, ha]⟩

theorem mkRow_extract {n : ℕ} {B : Finset (Fin n)} {x : Finset (Fin n × Bool)}
    (hx : pat x = scp B) : mkRow B (extract B x) = x := by
  ext ⟨j, b⟩
  have hj := congrFun hx j
  simp only [mkRow, extract, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hB : j ∈ B
  · simp only [pat, scp, hB, ↓reduceIte] at hj
    have hiff : (j, false) ∈ x ↔ (j, true) ∈ x := by
      by_contra hc
      have : (if ((j, false) ∈ x ↔ (j, true) ∈ x) then (0 : Fin 3)
        else if (j, false) ∈ x then 1 else 2) ≠ 0 := by
        rw [if_neg hc]; split <;> decide
      exact this hj
    cases b <;> simp [hB, hiff]
  · simp only [pat, scp, hB, ↓reduceIte] at hj
    have h10 : (j, false) ∈ x ∧ (j, true) ∉ x := by
      by_cases hf : (j, false) ∈ x <;> by_cases ht : (j, true) ∈ x <;> simp_all
    cases b <;> simp [hB, h10.1, h10.2]

theorem pat_xbase (n : ℕ) : pat (xbase n) = pbase := by
  funext j
  simp [xbase, mkRow, pat, pbase]

theorem eq_xbase_of_pat {n : ℕ} {x : Finset (Fin n × Bool)} (hx : pat x = pbase) :
    x = xbase n := by
  have h1 := mkRow_extract (B := ∅) (by
    funext j; have := congrFun hx j; simpa [scp, pbase] using this)
  simpa [xbase, extract] using h1.symm

theorem pat_xmark {n : ℕ} (i : Fin n) : pat (xmark i) = pmark i := by
  funext j
  by_cases hij : j = i
  · subst hij; simp [xmark, pat, pmark]
  · simp [xmark, pat, pmark, hij, Ne.symm hij]

theorem eq_xmark_of_pat {n : ℕ} {i : Fin n} {x : Finset (Fin n × Bool)}
    (hx : pat x = pmark i) : x = xmark i := by
  ext ⟨j, b⟩
  have hj := congrFun hx j
  simp only [xmark, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hij : j = i
  · subst hij
    simp only [pat, pmark, ↓reduceIte] at hj
    have h01 : (j, false) ∉ x ∧ (j, true) ∈ x := by
      by_cases hf : (j, false) ∈ x <;> by_cases ht : (j, true) ∈ x <;> simp_all
    cases b <;> simp [h01.1, h01.2]
  · simp only [pat, pmark, Ne.symm hij, ↓reduceIte] at hj
    have h10 : (j, false) ∈ x ∧ (j, true) ∉ x := by
      by_cases hf : (j, false) ∈ x <;> by_cases ht : (j, true) ∈ x <;> simp_all
    cases b <;> simp [hij, h10.1, h10.2]

theorem pat_union_pair {n : ℕ} {x : Finset (Fin n × Bool)} {j : Fin n}
    (hd : Disjoint x (pair j)) : pat (x ∪ pair j) = pat x := by
  have hf : (j, false) ∉ x := fun h => Finset.disjoint_left.1 hd h (by simp [pair])
  have ht : (j, true) ∉ x := fun h => Finset.disjoint_left.1 hd h (by simp [pair])
  funext i
  by_cases hij : i = j
  · subst hij; simp [pat, pair, hf, ht]
  · simp [pat, pair, hij]

theorem pat_zero_of_disj {n : ℕ} {x : Finset (Fin n × Bool)} {j : Fin n}
    (hd : Disjoint x (pair j)) : pat x j = 0 := by
  have hf : (j, false) ∉ x := fun h => Finset.disjoint_left.1 hd h (by simp [pair])
  have ht : (j, true) ∉ x := fun h => Finset.disjoint_left.1 hd h (by simp [pair])
  simp [pat, hf, ht]

theorem mkRow_disj_pair {n : ℕ} (B A : Finset (Fin n)) (_ : A ⊆ B) (j : Fin n) :
    Disjoint (mkRow B A) (pair j) ↔ j ∈ B ∧ j ∉ A := by
  rw [Finset.disjoint_left]
  constructor
  · intro hd
    by_cases hj : j ∈ B
    · refine ⟨hj, ?_⟩
      intro ha
      exact hd (show (j, false) ∈ mkRow B A by simp [mkRow, hj, ha]) (by simp [pair])
    · exfalso
      exact hd (show (j, false) ∈ mkRow B A by simp [mkRow, hj]) (by simp [pair])
  · rintro ⟨hj, ha⟩ ⟨i, b⟩ hmem hp
    simp only [pair, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at hp
    simp only [mkRow, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem mkRow_union_pair {n : ℕ} (B A : Finset (Fin n)) {j : Fin n} (hj : j ∈ B) :
    mkRow B A ∪ pair j = mkRow B (insert j A) := by
  ext ⟨i, b⟩
  simp only [Finset.mem_union, mkRow, pair, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  by_cases hi : i = j
  · subst hi; cases b <;> simp [hj]
  · cases b <;> simp [hi]

theorem pair_disj_of_pat {n : ℕ} {B : Finset (Fin n)} {x : Finset (Fin n × Bool)}
    (hx : pat x = scp B) (j : Fin n) :
    Disjoint x (pair j) ↔ j ∈ B ∧ j ∉ extract B x := by
  rw [← mkRow_extract hx, mkRow_disj_pair B (extract B x) (extract_sub B x) j, mkRow_extract hx]

end Comb

section Margin

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

private theorem mem_cp_m {n : ℕ} (j : Fin n) (k : Fin (2 * n)) :
    k ∈ Finset.univ.filter (fun i => mColor i = j) ↔ k = eV n (j, false) ∨ k = eV n (j, true) := by
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mColor]
  constructor
  · intro h
    rcases hb : ((eV n).symm k).2 with _ | _
    · left; have hp : (eV n).symm k = (j, false) := Prod.ext h hb
      rw [← hp]; exact ((eV n).apply_symm_apply k).symm
    · right; have hp : (eV n).symm k = (j, true) := Prod.ext h hb
      rw [← hp]; exact ((eV n).apply_symm_apply k).symm
  · rintro (rfl | rfl) <;> simp [Equiv.symm_apply_apply]

private theorem loc_m {n : ℕ} (f : F (2 * n)) (hf : f ∈ target (mE n) ∨ f ∈ raw (mE n)) :
    ∀ (u : Finset (Fin (2 * n))) (j : Fin n),
      Disjoint u (GraphSeedSamples.block mColor j) →
      ((asWord f (u ∪ GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f u).toNat =
      ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat := by
  have hstep : ∀ (a b : Fin (2 * n)) (φ : Bool → Bool → Bool), mColor a = mColor b →
      (∀ x, f x = φ (x a) (x b)) →
      ∀ (u : Finset (Fin (2 * n))) (j : Fin n),
        Disjoint u (GraphSeedSamples.block mColor j) →
        ((asWord f (u ∪ GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f u).toNat =
        ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat := by
    intro a b φ hab hf' u j hd
    have ha : a ∈ u → mColor a ≠ j := fun h e =>
      Finset.disjoint_left.1 hd h (by simpa [GraphSeedSamples.block] using e)
    have hb : b ∈ u → mColor b ≠ j := fun h e =>
      Finset.disjoint_left.1 hd h (by simpa [GraphSeedSamples.block] using e)
    simp only [asWord, hf']
    by_cases hj : mColor a = j
    · have hb' : mColor b = j := hab ▸ hj
      have ha' : a ∉ u := fun h => ha h hj
      have hb'' : b ∉ u := fun h => hb h hb'
      simp [GraphSeedSamples.block, hj, hb', ha', hb'']
    · have hb' : mColor b ≠ j := hab ▸ hj
      simp [GraphSeedSamples.block, hj, hb']
  rcases hf with hf | hf
  · simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · exact hstep i i (fun p _ => !p) rfl (fun _ => rfl)
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, rfl⟩ := he
      exact hstep (mEdge k).1 (mEdge k).2 (fun p q => !p && !q) (by simp [mEdge, mColor]) (fun _ => rfl)
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, rfl⟩ := he
      exact hstep (mEdge k).1 (mEdge k).2 (fun p q => p && !q) (by simp [mEdge, mColor]) (fun _ => rfl)
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, rfl⟩ := he
      exact hstep (mEdge k).1 (mEdge k).2 (fun p q => !p && q) (by simp [mEdge, mColor]) (fun _ => rfl)
  · simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hf
    rcases hf with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · intro u j _; simp [asWord]
    · intro u j _; simp [asWord]
    · exact hstep i i (fun p _ => p) rfl (fun _ => rfl)
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, rfl⟩ := he
      exact hstep (mEdge k).1 (mEdge k).2 (fun p q => p == q) (by simp [mEdge, mColor]) (fun _ => rfl)
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, rfl⟩ := he
      exact hstep (mEdge k).1 (mEdge k).2 xor (by simp [mEdge, mColor]) (fun _ => rfl)

private theorem delta_diff_margin {n : ℕ} (w : Finset (Fin n × Bool) → ℕ)
    (f g : F (2 * n)) (hf : f ∈ target (mE n) ∨ f ∈ raw (mE n))
    (hg : g ∈ target (mE n) ∨ g ∈ raw (mE n)) (j : Fin n)
    (hdelta : ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat ≠
      ((asWord g (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord g ∅).toNat) :
    (Finset.univ.filter (fun x : Finset (Fin n × Bool) => Disjoint x (pair j))).sum
      (fun u => min (w u) (w (u ∪ pair j))) ≤
    (Finset.univ.filter (fun x : Finset (Fin n × Bool) =>
      asWord f (eX n x) ≠ asWord g (eX n x))).sum w := by
  have hpair : ∀ x : Finset (Fin n × Bool), Disjoint x (pair j) →
      asWord f (eX n x) ≠ asWord g (eX n x) ∨
      asWord f (eX n (x ∪ pair j)) ≠ asWord g (eX n (x ∪ pair j)) := by
    intro x hdx
    have hblk : (eX n).symm (GraphSeedSamples.block mColor j) = pair j := mBlock_eq n j
    have hd' : Disjoint (eX n x) (GraphSeedSamples.block mColor j) := by
      rw [Finset.disjoint_left]
      intro k hkx hkb
      have : (eV n).symm k ∈ pair j := by
        rw [← hblk]; exact Finset.mem_map.2 ⟨k, hkb, rfl⟩
      have hx' : (eV n).symm k ∈ x := by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hkx; simpa using hv
      exact Finset.disjoint_left.1 hdx hx' this
    have hu : eX n (x ∪ pair j) = eX n x ∪ GraphSeedSamples.block mColor j := by
      ext k
      simp only [Finset.mem_union, eX, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
      rw [← hblk]
      simp only [eX, Equiv.coe_fn_symm_mk, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v, hv | hv, rfl⟩
        · left; exact ⟨v, hv, rfl⟩
        · right; obtain ⟨a, ha, rfl⟩ := hv; simpa using ha
      · rintro (⟨v, hv, rfl⟩ | hk)
        · exact ⟨v, Or.inl hv, rfl⟩
        · exact ⟨(eV n).symm k, Or.inr ⟨k, hk, rfl⟩, (eV n).apply_symm_apply k⟩
    rw [hu]
    by_contra hc
    push Not at hc
    apply hdelta
    have s1 := loc_m f hf (eX n x) j hd'
    have s2 := loc_m g hg (eX n x) j hd'
    rw [← s1, ← s2, hc.1, hc.2]
  let hfun : Finset (Fin n × Bool) → ℕ :=
    fun x => if asWord f (eX n x) ≠ asWord g (eX n x) then w x else 0
  let A1 := Finset.univ.filter (fun x : Finset (Fin n × Bool) => Disjoint x (pair j))
  let A2 := Finset.univ.filter (fun x : Finset (Fin n × Bool) => pair j ⊆ x)
  have hdj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact Finset.disjoint_left.1 h1 (h2 (show (j, false) ∈ pair j by simp [pair])) (by simp [pair])
  have hbij : A1.sum (fun u => hfun (u ∪ pair j)) = A2.sum hfun := by
    apply Finset.sum_nbij' (fun u => u ∪ pair j) (fun x => x \ pair j)
    · intro u hu; simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact Finset.subset_union_right
    · intro x hx; simp only [A1, A2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact Finset.sdiff_disjoint
    · intro u hu; simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact Finset.union_sdiff_cancel_right hu
    · intro x hx; simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.sdiff_union_of_subset hx
    · intro _ _; rfl
  calc A1.sum (fun u => min (w u) (w (u ∪ pair j)))
      ≤ A1.sum (fun u => hfun u + hfun (u ∪ pair j)) := by
        apply Finset.sum_le_sum
        intro u hu
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        rcases hpair u hu with h | h
        · simp only [hfun, h, ne_eq, not_false_eq_true, ite_true]
          exact (min_le_left _ _).trans (Nat.le_add_right _ _)
        · simp only [hfun, h, ne_eq, not_false_eq_true, ite_true]
          exact (min_le_right _ _).trans (Nat.le_add_left _ _)
    _ = A1.sum hfun + A2.sum hfun := by rw [Finset.sum_add_distrib, hbij]
    _ = (A1 ∪ A2).sum hfun := (Finset.sum_union hdj).symm
    _ ≤ Finset.univ.sum hfun := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := (Finset.sum_filter _ _).symm

private theorem mem_eX_xbase {n : ℕ} (j : Fin n) (b : Bool) :
    eV n (j, b) ∈ eX n (xbase n) ↔ b = false := by
  simp [eX, xbase, mkRow]

private theorem mem_eX_xmark {n : ℕ} (k j : Fin n) (b : Bool) :
    eV n (j, b) ∈ eX n (xmark k) ↔ (if j = k then b = true else b = false) := by
  simp only [eX, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply,
    EmbeddingLike.apply_eq_iff_eq, exists_eq_right, xmark, Finset.mem_filter,
    Finset.mem_univ, true_and]
  split <;> cases b <;> simp

private theorem mem_block_eV {n : ℕ} (v : Fin n × Bool) (j : Fin n) :
    eV n v ∈ GraphSeedSamples.block mColor j ↔ v.1 = j := by
  rw [GraphSeedSamples.block, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, mColor, Equiv.symm_apply_apply]

private theorem delta_neg {n : ℕ} (v : Fin n × Bool) (j : Fin n) :
    ((asWord (GraphInversionSeeds.neg (eV n v)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.neg (eV n v)) ∅).toNat = if v.1 = j then -1 else 0 := by
  by_cases h : v.1 = j <;> simp [asWord, GraphInversionSeeds.neg, mem_block_eV, h]

private theorem delta_zz {n : ℕ} (i j : Fin n) :
    ((asWord (GraphInversionSeeds.zz (mEdge i)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.zz (mEdge i)) ∅).toNat = if i = j then -1 else 0 := by
  by_cases h : i = j <;> simp [asWord, GraphInversionSeeds.zz, mEdge, mem_block_eV, h]

private theorem delta_oz {n : ℕ} (i j : Fin n) :
    ((asWord (GraphInversionSeeds.oz (mEdge i)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.oz (mEdge i)) ∅).toNat = 0 := by
  by_cases h : i = j <;> simp [asWord, GraphInversionSeeds.oz, mEdge, mem_block_eV, h]

private theorem delta_zo {n : ℕ} (i j : Fin n) :
    ((asWord (GraphInversionSeeds.zo (mEdge i)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.zo (mEdge i)) ∅).toNat = 0 := by
  by_cases h : i = j <;> simp [asWord, GraphInversionSeeds.zo, mEdge, mem_block_eV, h]

private theorem delta_pos {n : ℕ} (v : Fin n × Bool) (j : Fin n) :
    ((asWord (GraphInversionSeeds.pos (eV n v)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.pos (eV n v)) ∅).toNat = if v.1 = j then 1 else 0 := by
  by_cases h : v.1 = j <;> simp [asWord, GraphInversionSeeds.pos, mem_block_eV, h]

private theorem delta_eqBit {n : ℕ} (i j : Fin n) :
    ((asWord (GraphInversionSeeds.eqBit (mEdge i)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.eqBit (mEdge i)) ∅).toNat = 0 := by
  by_cases h : i = j <;> simp [asWord, GraphInversionSeeds.eqBit, mEdge, mem_block_eV, h]

private theorem delta_xorBit {n : ℕ} (i j : Fin n) :
    ((asWord (GraphInversionSeeds.xorBit (mEdge i)) (GraphSeedSamples.block mColor j)).toNat : ℤ) -
      (asWord (GraphInversionSeeds.xorBit (mEdge i)) ∅).toNat = 0 := by
  by_cases h : i = j <;> simp [asWord, GraphInversionSeeds.xorBit, mEdge, mem_block_eV, h]

private theorem same_delta_distinguish {n : ℕ} (f g : F (2 * n))
    (hf : f ∈ target (mE n)) (hg : g ∈ target (mE n) ∨ g ∈ raw (mE n)) (hne : f ≠ g)
    (hdelta : ∀ j : Fin n,
      ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat =
      ((asWord g (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord g ∅).toNat) :
    asWord f (eX n (xbase n)) ≠ asWord g (eX n (xbase n)) ∨
    ∃ k : Fin n, asWord f (eX n (xmark k)) ≠ asWord g (eX n (xmark k)) := by
  have hmem : ∀ i : Fin (2 * n), i = eV n ((eV n).symm i) := fun i => ((eV n).apply_symm_apply i).symm
  have hneg_val : ∀ (v : Fin n × Bool),
      asWord (GraphInversionSeeds.neg (eV n v)) (eX n (xbase n)) = v.2 ∧
      asWord (GraphInversionSeeds.neg (eV n v)) (eX n (xmark v.1)) = !v.2 := by
    intro ⟨i, b⟩; cases b <;> simp [asWord, GraphInversionSeeds.neg, mem_eX_xbase, mem_eX_xmark]
  have hzz_val : ∀ i : Fin n,
      asWord (GraphInversionSeeds.zz (mEdge i)) (eX n (xbase n)) = false ∧
      asWord (GraphInversionSeeds.zz (mEdge i)) (eX n (xmark i)) = false := by
    intro i; simp [asWord, GraphInversionSeeds.zz, mEdge, mem_eX_xbase, mem_eX_xmark]
  have hoz_val : ∀ i k : Fin n,
      asWord (GraphInversionSeeds.oz (mEdge i)) (eX n (xbase n)) = true ∧
      asWord (GraphInversionSeeds.oz (mEdge i)) (eX n (xmark k)) = decide (i ≠ k) := by
    intro i k
    by_cases h : i = k <;> simp [asWord, GraphInversionSeeds.oz, mEdge, mem_eX_xbase, mem_eX_xmark, h]
  have hzo_val : ∀ i k : Fin n,
      asWord (GraphInversionSeeds.zo (mEdge i)) (eX n (xbase n)) = false ∧
      asWord (GraphInversionSeeds.zo (mEdge i)) (eX n (xmark k)) = decide (i = k) := by
    intro i k
    by_cases h : i = k <;> simp [asWord, GraphInversionSeeds.zo, mEdge, mem_eX_xbase, mem_eX_xmark, h]
  have hraw_zero : ∀ g' ∈ raw (mE n),
      (∀ j : Fin n, ((asWord g' (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord g' ∅).toNat = 0) →
      (∀ k : Fin n, asWord g' (eX n (xbase n)) = asWord g' (eX n (xmark k))) := by
    intro g' hg' hzd k
    simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hg'
    rcases hg' with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
    · simp [asWord]
    · simp [asWord]
    · obtain ⟨v, rfl⟩ := (eV n).surjective i
      exfalso
      have := hzd v.1
      rw [delta_pos] at this; simp at this
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨i, rfl⟩ := he
      by_cases h : i = k <;> simp [asWord, GraphInversionSeeds.eqBit, mEdge, mem_eX_xbase, mem_eX_xmark, h]
    · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨i, rfl⟩ := he
      by_cases h : i = k <;> simp [asWord, GraphInversionSeeds.xorBit, mEdge, mem_eX_xbase, mem_eX_xmark, h]
  have g_neg_cases : ∀ (i : Fin n) (hf_del : ∀ j : Fin n,
      ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat =
        if i = j then -1 else 0),
      (∃ b : Bool, g = GraphInversionSeeds.neg (eV n (i, b))) ∨
      g = GraphInversionSeeds.zz (mEdge i) := by
    intro i hf_del
    rcases hg with hg' | hg'
    · simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg'
      rcases hg' with ((⟨i', rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · obtain ⟨v', rfl⟩ := (eV n).surjective i'
        have h1 := (hf_del v'.1).symm.trans (hdelta v'.1)
        rw [delta_neg] at h1
        have heq : i = v'.1 := by by_contra hne'; simp [hne'] at h1
        exact Or.inl ⟨v'.2, by congr 2; exact Prod.ext heq.symm rfl⟩
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i', rfl⟩ := he
        have h1 := (hf_del i').symm.trans (hdelta i')
        rw [delta_zz] at h1
        have heq : i = i' := by by_contra hne'; simp [hne'] at h1
        subst heq; exact Or.inr rfl
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i', rfl⟩ := he
        exfalso; have h1 := (hf_del i).symm.trans (hdelta i); rw [delta_oz] at h1; simp at h1
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i', rfl⟩ := he
        exfalso; have h1 := (hf_del i).symm.trans (hdelta i); rw [delta_zo] at h1; simp at h1
    · exfalso
      simp only [raw, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and] at hg'
      have h1 := (hf_del i).symm.trans (hdelta i)
      rcases hg' with (((rfl | rfl) | ⟨i', rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · simp [asWord] at h1
      · simp [asWord] at h1
      · obtain ⟨v', rfl⟩ := (eV n).surjective i'
        rw [delta_pos] at h1; by_cases hv : v'.1 = i <;> simp [hv, eq_comm] at h1
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i', rfl⟩ := he; rw [delta_eqBit] at h1; simp at h1
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i', rfl⟩ := he; rw [delta_xorBit] at h1; simp at h1
  have g_zero_cases : (∀ j : Fin n,
      ((asWord f (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f ∅).toNat = 0) →
      (∃ i : Fin n, g = GraphInversionSeeds.oz (mEdge i) ∨
        g = GraphInversionSeeds.zo (mEdge i)) ∨ g ∈ raw (mE n) := by
    intro hf_del
    rcases hg with hg' | hg'
    · left
      simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg'
      rcases hg' with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
      · obtain ⟨v, rfl⟩ := (eV n).surjective i
        exfalso; have h1 := (hf_del v.1).symm.trans (hdelta v.1)
        rw [delta_neg] at h1; simp at h1
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he
        exfalso; have h1 := (hf_del i).symm.trans (hdelta i); rw [delta_zz] at h1; simp at h1
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he; exact ⟨i, Or.inl rfl⟩
      · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
        obtain ⟨i, rfl⟩ := he; exact ⟨i, Or.inr rfl⟩
    · exact Or.inr hg'
  simp only [target, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ((⟨i, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩
  · obtain ⟨v, rfl⟩ := (eV n).surjective i
    rcases g_neg_cases v.1 (fun j => by rw [delta_neg]) with ⟨b, rfl⟩ | rfl
    · have hb : v.2 ≠ b := fun h => hne (by congr 2; exact Prod.ext rfl h)
      have hv1 := hneg_val v
      have hv2 := hneg_val (v.1, b)
      left; rw [hv1.1, hv2.1]; exact hb
    · have hv1 := hneg_val v
      have hv2 := hzz_val v.1
      cases hb : v.2
      · right; refine ⟨v.1, ?_⟩; rw [hv1.2, hv2.2, hb]; simp
      · left; rw [hv1.1, hv2.1, hb]; simp
  · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    rcases g_neg_cases i (fun j => by rw [delta_zz]) with ⟨b, rfl⟩ | rfl
    · have hv1 := hzz_val i
      have hv2 := hneg_val (i, b)
      cases b
      · right; refine ⟨i, ?_⟩; rw [hv1.2, hv2.2]; simp
      · left; rw [hv1.1, hv2.1]; simp
    · exact absurd rfl hne
  · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    rcases g_zero_cases (fun j => delta_oz i j) with ⟨k, rfl | rfl⟩ | hg'
    · have hik : i ≠ k := fun h => hne (by rw [h])
      right; refine ⟨i, ?_⟩; rw [(hoz_val i i).2, (hoz_val k i).2]; simp [hik.symm]
    · left; rw [(hoz_val i i).1, (hzo_val k i).1]; simp
    · have hg0 : ∀ j : Fin n, ((asWord g (GraphSeedSamples.block mColor j)).toNat : ℤ) -
          (asWord g ∅).toNat = 0 := fun j => (hdelta j).symm.trans (delta_oz i j)
      have heq := hraw_zero g hg' hg0 i
      by_cases h1 : asWord (GraphInversionSeeds.oz (mEdge i)) (eX n (xbase n)) =
          asWord g (eX n (xbase n))
      · right; refine ⟨i, ?_⟩; rw [(hoz_val i i).2, ← heq, ← h1, (hoz_val i i).1]; simp
      · exact Or.inl h1
  · simp only [mE, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨i, rfl⟩ := he
    rcases g_zero_cases (fun j => delta_zo i j) with ⟨k, rfl | rfl⟩ | hg'
    · left; rw [(hzo_val i i).1, (hoz_val k i).1]; simp
    · have hik : i ≠ k := fun h => hne (by rw [h])
      right; refine ⟨i, ?_⟩; rw [(hzo_val i i).2, (hzo_val k i).2]; simp [hik.symm]
    · have hg0 : ∀ j : Fin n, ((asWord g (GraphSeedSamples.block mColor j)).toNat : ℤ) -
          (asWord g ∅).toNat = 0 := fun j => (hdelta j).symm.trans (delta_zo i j)
      have heq := hraw_zero g hg' hg0 i
      by_cases h1 : asWord (GraphInversionSeeds.zo (mEdge i)) (eX n (xbase n)) =
          asWord g (eX n (xbase n))
      · right; refine ⟨i, ?_⟩; rw [(hzo_val i i).2, ← heq, ← h1, (hzo_val i i).1]; simp
      · exact Or.inl h1

end Margin

section FitsBridge

def fitsDef {n : ℕ} (A : Finset (Finset (Fin n × Bool)))
    (S : Finset (Fin n × Bool)) (g : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let bit := fun (v : Fin n × Bool) (x : Finset (Fin n × Bool)) => decide (v ∈ x)
  let neg := fun (v : Fin n × Bool) (x : Finset (Fin n × Bool)) => !(bit v x)
  let same := fun (j : Fin n) (x : Finset (Fin n × Bool)) => bit (j,false) x == bit (j,true) x
  let raw : Finset (Finset (Fin n × Bool) → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let L := (raw ∪ S.image neg).toList
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
    C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
      ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

private theorem fits_iff_fitsAt {n : ℕ} (A : Finset (Finset (Fin n × Bool)))
    (S : Finset (Fin n × Bool)) (g : ℕ) :
    fitsDef A S g ↔
    GraphSampleDistance.fitsAt (A.map (eX n).toEmbedding) (mE n) (eX n S) g := by
  unfold fitsDef
  dsimp only
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let bit := fun (v : Fin n × Bool) (x : Finset (Fin n × Bool)) => decide (v ∈ x)
  let neg := fun (v : Fin n × Bool) (x : Finset (Fin n × Bool)) => !(bit v x)
  let same := fun (j : Fin n) (x : Finset (Fin n × Bool)) => bit (j,false) x == bit (j,true) x
  let raw0 : Finset (Finset (Fin n × Bool) → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need0 : Finset (Finset (Fin n × Bool) → Bool) := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let L₁ := (raw0 ∪ S.image neg).toList
  let pull : (Finset (Fin (2 * n)) → Bool) → (Finset (Fin n × Bool) → Bool) :=
    fun col x => col (eX n x)
  have hpull_inj : Function.Injective pull := by
    intro a b h; funext u; simpa [pull] using congrFun h ((eX n).symm u)
  let L₂ := (GraphSampleDistance.wire (mE n) (eX n S)).map pull
  have hn₁ : L₁.Nodup := Finset.nodup_toList _
  have hn₂ : L₂.Nodup := (Finset.nodup_toList _).map hpull_inj
  have hbit : ∀ (v : Fin n × Bool), pull (GraphSeedSamples.bit (eV n v)) = bit v := by
    intro v; funext x; simp [pull, GraphSeedSamples.bit, bit, eX]
  have hinv : ∀ (v : Fin n × Bool), pull (GraphSeedSamples.inv (eV n v)) = neg v := by
    intro v; funext x; simp [pull, GraphSeedSamples.inv, neg, bit, eX]
  have hsame : ∀ (j : Fin n), pull (GraphSeedSamples.same (mEdge j)) = same j := by
    intro j; funext x
    by_cases h1 : (j, false) ∈ x <;> by_cases h2 : (j, true) ∈ x <;>
      simp [pull, GraphSeedSamples.same, mEdge, same, bit, eX, h1, h2]
  have hcross : ∀ (j : Fin n), pull (GraphSeedSamples.cross (mEdge j)) = (fun x => !(same j x)) := by
    intro j; funext x; simp [pull, GraphSeedSamples.cross, ← hsame j]
  have hset : L₁.toFinset = L₂.toFinset := by
    ext f
    simp only [L₁, L₂, List.mem_toFinset, Finset.mem_toList, List.mem_map]
    constructor
    · intro hf
      simp only [Finset.mem_union, raw0, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((((rfl | rfl) | ⟨v, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨v, hv, rfl⟩
      · refine ⟨fun _ => false, ?_, rfl⟩; rw [GraphSeedSamples.bank]; simp
      · refine ⟨fun _ => true, ?_, rfl⟩; rw [GraphSeedSamples.bank]; simp
      · refine ⟨GraphSeedSamples.bit (eV n v), ?_, hbit v⟩; rw [GraphSeedSamples.bank]; simp
      · refine ⟨GraphSeedSamples.same (mEdge j), ?_, hsame j⟩; rw [GraphSeedSamples.bank]; simp [mE]
      · refine ⟨GraphSeedSamples.cross (mEdge j), ?_, hcross j⟩; rw [GraphSeedSamples.bank]; simp [mE]
      · refine ⟨GraphSeedSamples.inv (eV n v), ?_, hinv v⟩
        rw [GraphSeedSamples.bank]
        simp only [Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨eV n v, Finset.mem_map_of_mem (eV n).toEmbedding hv, rfl⟩
    · rintro ⟨col, hcol, rfl⟩
      rw [GraphSeedSamples.bank] at hcol
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and, mE] at hcol
      simp only [Finset.mem_union, raw0, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      rcases hcol with ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) |
        ⟨k, hk, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
      · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨(eV n).symm k, ?_⟩)))
        rw [← hbit ((eV n).symm k)]; simp
      · exact Or.inl (Or.inl (Or.inr ⟨j, (hsame j).symm⟩))
      · exact Or.inl (Or.inr ⟨j, (hcross j).symm⟩)
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hk
        exact Or.inr ⟨v, hv, (hinv v).symm⟩
  have hT : need0 = (GraphSampleDistance.req (mE n)).image pull := by
    ext f
    simp only [need0, GraphSampleDistance.req, GraphInversionSeeds.target, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, mE]
    constructor
    · rintro (((⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · refine ⟨_, ⟨_, Or.inl (Or.inl (Or.inl ⟨eV n v, rfl⟩)), rfl⟩, ?_⟩
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.neg, neg, bit, eX]
      · refine ⟨_, ⟨_, Or.inl (Or.inl (Or.inr ⟨mEdge j, ⟨j, rfl⟩, rfl⟩)), rfl⟩, ?_⟩
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.zz, mEdge, neg, bit, eX]
      · refine ⟨_, ⟨_, Or.inl (Or.inr ⟨mEdge j, ⟨j, rfl⟩, rfl⟩), rfl⟩, ?_⟩
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.oz, mEdge, neg, bit, eX]
      · refine ⟨_, ⟨_, Or.inr ⟨mEdge j, ⟨j, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.zo, mEdge, neg, bit, eX]
    · rintro ⟨_, ⟨_, ((⟨k, rfl⟩ | ⟨e, ⟨j, rfl⟩, rfl⟩) | ⟨e, ⟨j, rfl⟩, rfl⟩) |
        ⟨e, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · refine Or.inl (Or.inl (Or.inl ⟨(eV n).symm k, ?_⟩))
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.neg, neg, bit, eX]
      · refine Or.inl (Or.inl (Or.inr ⟨j, ?_⟩))
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.zz, mEdge, neg, bit, eX]
      · refine Or.inl (Or.inr ⟨j, ?_⟩)
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.oz, mEdge, neg, bit, eX]
      · refine Or.inr ⟨j, ?_⟩
        funext x; simp [pull, GraphSampleDistance.asWord, GraphInversionSeeds.zo, mEdge, neg, bit, eX]
  have heq_len : L₂.length = (GraphSampleDistance.wire (mE n) (eX n S)).length := List.length_map _
  have heq_map : ∀ x, L₂.map (fun col => col x) =
      (GraphSampleDistance.wire (mE n) (eX n S)).map (fun col => col (eX n x)) := by
    intro x; simp [L₂, pull]
  constructor
  · intro h
    have h' := fit_transfer A L₁ L₂ hn₁ hn₂ hset need0 ((GraphSampleDistance.req (mE n)).image pull) hT g h
    rcases h' with ⟨C, hm, hr, ho, hs, ht⟩
    refine ⟨C, hm, heq_len ▸ hr, heq_len ▸ ho, hs, ?_⟩
    intro target htarget
    obtain ⟨t, htlt, hxt⟩ := ht (pull target) (Finset.mem_image_of_mem pull htarget)
    refine ⟨t, heq_len ▸ htlt, ?_⟩
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hu
    simp only [Equiv.toEmbedding_apply]
    simpa only [← heq_map, pull] using hxt x hx
  · rintro ⟨C, hm, hr, ho, hs, ht⟩
    apply fit_transfer A L₂ L₁ hn₂ hn₁ hset.symm ((GraphSampleDistance.req (mE n)).image pull) need0 hT.symm g
    refine ⟨C, hm, heq_len.symm ▸ hr, heq_len.symm ▸ ho, hs, ?_⟩
    intro target htarget
    obtain ⟨col, hcol, rfl⟩ := Finset.mem_image.1 htarget
    obtain ⟨t, htlt, hxt⟩ := ht col hcol
    refine ⟨t, heq_len.symm ▸ htlt, ?_⟩
    intro x hx
    simpa only [heq_map, pull] using hxt (eX n x) (Finset.mem_map.2 ⟨x, hx, rfl⟩)

theorem valid_iff_crit {n D : ℕ} (hD : 0 < D) (w : Finset (Fin n × Bool) → ℕ) :
    (∀ loss : Finset (Fin n × Bool) → ℕ, (∑ x, loss x) < D →
      ∀ (seeds : Finset (Fin n × Bool)) (gates : ℕ),
        (fitsDef (Finset.univ.filter (fun x => loss x < w x)) seeds gates ↔
          fitsDef Finset.univ seeds gates)) ↔
    (∀ j : Fin n, D ≤ (Finset.univ.filter (fun u : Finset (Fin n × Bool) =>
        Disjoint u (pair j))).sum (fun u => min (w u) (w (u ∪ pair j)))) ∧
    (∀ f ∈ target (mE n), ∀ g ∈ target (mE n), f ≠ g →
      D ≤ (Finset.univ.filter (fun x => asWord f (eX n x) ≠ asWord g (eX n x))).sum w) ∧
    (∀ f ∈ target (mE n), ∀ g ∈ raw (mE n),
      D ≤ (Finset.univ.filter (fun x => asWord f (eX n x) ≠ asWord g (eX n x))).sum w) := by
  let w' : Finset (Fin (2 * n)) → ℕ := fun u => w ((eX n).symm u)
  have huniv : (Finset.univ : Finset (Finset (Fin n × Bool))).map (eX n).toEmbedding = Finset.univ := by
    ext u; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨(eX n).symm u, (eX n).apply_symm_apply u⟩
  have h1 : (∀ loss : Finset (Fin n × Bool) → ℕ, (∑ x, loss x) < D →
      ∀ (seeds : Finset (Fin n × Bool)) (gates : ℕ),
        (fitsDef (Finset.univ.filter (fun x => loss x < w x)) seeds gates ↔
          fitsDef Finset.univ seeds gates)) ↔
      (∀ lost : Finset (Fin (2 * n)) → ℕ, (∑ u, lost u) < D →
        keeps (Finset.univ.filter (fun u => lost u < w' u)) (mE n) mColor) := by
    constructor
    · intro h lost hlost S' p
      have h' := h (fun x => lost (eX n x)) (by
        have hsum := Equiv.sum_comp (eX n) lost
        exact hsum.symm ▸ hlost) ((eX n).symm S') p
      rw [fits_iff_fitsAt, fits_iff_fitsAt, huniv, (eX n).apply_symm_apply] at h'
      have hf : (Finset.univ.filter (fun x => lost (eX n x) < w x)).map (eX n).toEmbedding =
          Finset.univ.filter (fun u => lost u < w' u) := by
        ext u; simp [w']
      rw [hf] at h'
      exact h'.trans (univKeeps n S' p)
    · intro h loss hloss S p
      have h' := h (fun u => loss ((eX n).symm u)) (by
        have hsum := Equiv.sum_comp (eX n).symm loss
        exact hsum.symm ▸ hloss) (eX n S) p
      rw [fits_iff_fitsAt, fits_iff_fitsAt, huniv]
      have hf : (Finset.univ.filter (fun x => loss x < w x)).map (eX n).toEmbedding =
          Finset.univ.filter (fun u => loss ((eX n).symm u) < w' u) := by
        ext u; simp [w']
      rw [hf]
      exact h'.trans (univKeeps n (eX n S) p).symm
  rw [h1, valCrit (mE n) mColor (mOnto n) (mSorted n) (mPart n) w' D hD]
  refine and_congr ?_ (and_congr ?_ ?_)
  · apply forall_congr'; intro j
    have heq : (Finset.univ.filter (fun u => Disjoint u (GraphSeedSamples.block mColor j))).sum
        (fun u => min (w' u) (w' (u ∪ GraphSeedSamples.block mColor j))) =
        (Finset.univ.filter (fun u : Finset (Fin n × Bool) => Disjoint u (pair j))).sum
          (fun u => min (w u) (w (u ∪ pair j))) := by
      apply Finset.sum_nbij' (fun u => (eX n).symm u) (fun x => eX n x)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        unfold pair; rw [← mBlock_eq n j]
        rw [Finset.disjoint_left] at hu ⊢
        intro v hv1 hv2
        simp only [eX, Equiv.coe_fn_symm_mk, Finset.mem_map, Equiv.toEmbedding_apply] at hv1 hv2
        obtain ⟨k1, hk1, rfl⟩ := hv1
        obtain ⟨k2, hk2, heqk⟩ := hv2
        have : k1 = k2 := (eV n).symm.injective heqk.symm
        subst this
        exact hu hk1 hk2
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        unfold pair at hx; rw [← mBlock_eq n j] at hx
        rw [Finset.disjoint_left] at hx ⊢
        intro k hk1 hk2
        simp only [eX, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply] at hk1
        obtain ⟨v, hv, rfl⟩ := hk1
        exact hx hv (Finset.mem_map.2 ⟨eV n v, hk2, by simp⟩)
      · intro u _; simp
      · intro x _; simp
      · intro u _
        have hblock : (eX n).symm (u ∪ GraphSeedSamples.block mColor j) = (eX n).symm u ∪ pair j := by
          unfold pair; rw [← mBlock_eq n j]; ext v; simp [eX]
        simp [w', hblock]
    rw [heq]
  · apply forall_congr'; intro f; apply forall_congr'; intro _
    apply forall_congr'; intro g; apply forall_congr'; intro _; apply forall_congr'; intro _
    have hm : margin Finset.univ w' f g =
        (Finset.univ.filter (fun x => asWord f (eX n x) ≠ asWord g (eX n x))).sum w := by
      unfold margin
      symm
      apply Finset.sum_nbij' (fun x => eX n x) (fun u => (eX n).symm u)
      · intro x hx; simpa using hx
      · intro u hu; simpa using hu
      · intro x _; simp
      · intro u _; simp
      · intro x _; simp [w']
    rw [hm]
  · apply forall_congr'; intro f; apply forall_congr'; intro _
    apply forall_congr'; intro g; apply forall_congr'; intro _
    have hm : margin Finset.univ w' f g =
        (Finset.univ.filter (fun x => asWord f (eX n x) ≠ asWord g (eX n x))).sum w := by
      unfold margin
      symm
      apply Finset.sum_nbij' (fun x => eX n x) (fun u => (eX n).symm u)
      · intro x hx; simpa using hx
      · intro u hu; simpa using hu
      · intro x _; simp
      · intro u _; simp
      · intro x _; simp [w']
    rw [hm]

end FitsBridge

section Main

open Classical PEqualNP GraphInversionSeeds GraphSampleDistance

abbrev Rows (n : ℕ) := Finset (Fin n × Bool)

def prof {n f : ℕ} (D : ℕ) (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (H : Fin n → ℕ) (p : Fin n → Fin 3) : ℕ :=
  (∑ h, if p = scp (axes h) then mass h else 0) +
  (∑ j, if p = scp {j} then H j else 0) +
  (if p = pbase then D else 0) + ∑ j, if p = pmark j then D else 0

def overlap {n f : ℕ} (u : Fin f → Finset (Fin n) → ℕ) (j : Fin n) : ℕ :=
  ∑ h, ∑ A ∈ Finset.univ.filter (fun A => j ∉ A), min (u h A) (u h (insert j A))

def flips {n : ℕ} (w : Rows n → ℕ) (j : Fin n) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => Disjoint x (pair j)), min (w x) (w (x ∪ pair j))

def Robust {n : ℕ} (D : ℕ) (w : Rows n → ℕ) : Prop :=
  ∀ loss : Rows n → ℕ, (∑ x, loss x) < D → ∀ seeds gates,
    fitsDef (Finset.univ.filter (fun x => loss x < w x)) seeds gates ↔ fitsDef Finset.univ seeds gates

theorem robust_iff {n D : ℕ} (hD : 0 < D) (w : Rows n → ℕ)
    (hw_base : w (xbase n) = D) (hw_mark : ∀ i, w (xmark i) = D) :
    Robust D w ↔ ∀ j, D ≤ flips w j := by
  rw [Robust, valid_iff_crit hD w]
  refine ⟨fun h => h.1, fun hpair_all => ?_⟩
  have hmarg : ∀ f1 ∈ target (mE n), ∀ g1, (g1 ∈ target (mE n) ∨ g1 ∈ raw (mE n)) → f1 ≠ g1 →
      D ≤ (Finset.univ.filter (fun x => asWord f1 (eX n x) ≠ asWord g1 (eX n x))).sum w := by
    intro f1 hf1 g1 hg1 hne
    by_cases hex : ∃ j : Fin n,
        ((asWord f1 (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord f1 ∅).toNat ≠
        ((asWord g1 (GraphSeedSamples.block mColor j)).toNat : ℤ) - (asWord g1 ∅).toNat
    · obtain ⟨j, hj⟩ := hex
      exact (hpair_all j).trans (delta_diff_margin w f1 g1 (Or.inl hf1) hg1 j hj)
    · push Not at hex
      rcases same_delta_distinguish f1 g1 hf1 hg1 hne hex with hxb | ⟨k, hxm⟩
      · calc D = w (xbase n) := hw_base.symm
          _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxb⟩)
      · calc D = w (xmark k) := (hw_mark k).symm
          _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxm⟩)
  exact ⟨hpair_all,
    fun f1 hf1 g1 hg1 hne => hmarg f1 hf1 g1 (Or.inl hg1) hne,
    fun f1 hf1 g1 hg1 => hmarg f1 hf1 g1 (Or.inr hg1) (target_ne_raw n f1 hf1 g1 hg1)⟩

noncomputable def weight {n f : ℕ} (D : ℕ) (axes : Fin f → Finset (Fin n))
    (u : Fin f → Finset (Fin n) → ℕ) (a b : Fin n → ℕ) : Rows n → ℕ := fun x =>
    if h : ∃ h0 : Fin f, pat x = scp (axes h0) then u h.choose (extract (axes h.choose) x)
    else if j : ∃ j0 : Fin n, pat x = scp {j0} then if j.choose ∈ extract {j.choose} x then b j.choose else a j.choose
    else if pat x = pbase then D
    else if ∃ i : Fin n, pat x = pmark i then D
    else 0

theorem weight_spec {n f D : ℕ} (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (H a b : Fin n → ℕ) (hsplit : ∀ j, a j + b j = H j)
    (hinj : Function.Injective axes) (hcard : ∀ h, 2 ≤ (axes h).card)
    (u : Fin f → Finset (Fin n) → ℕ)
    (hmass : ∀ h, (∑ A, u h A) = mass h)
    (hsupp : ∀ h A, ¬ A ⊆ axes h → u h A = 0) :
    let w := weight D axes u a b
    (∀ p, (Finset.univ.filter (fun x => pat x = p)).sum w = prof D axes mass H p) ∧
    (∀ h A, A ⊆ axes h → w (mkRow (axes h) A) = u h A) ∧
    (∀ j, w (mkRow {j} ∅) = a j ∧ w (mkRow {j} {j}) = b j) := by
  intro w
  have hax_ne_single : ∀ h j, scp (axes h) ≠ scp {j} := fun h j => scp_ne_single (hcard h) j
  have hax_ne_base : ∀ h, scp (axes h) ≠ (pbase : Fin n → Fin 3) :=
    fun h => scp_ne_base (Finset.card_pos.1 (by have := hcard h; omega))
  have hsingle_ne_base : ∀ j, scp {j} ≠ (pbase : Fin n → Fin 3) :=
    fun j => scp_ne_base (Finset.singleton_nonempty j)
  have hw_ax : ∀ h A, pat (mkRow (axes h) A) = scp (axes h) ∧
      (A ⊆ axes h → w (mkRow (axes h) A) = u h A) := by
    intro h A
    refine ⟨pat_mkRow (axes h) A, fun hA => ?_⟩
    have hex : ∃ h0 : Fin f, pat (mkRow (axes h) A) = scp (axes h0) := ⟨h, pat_mkRow (axes h) A⟩
    simp only [w, weight, dif_pos hex]
    have heq : hex.choose = h := hinj (scp_inj (hex.choose_spec.symm.trans (pat_mkRow (axes h) A)))
    rw [heq, extract_mkRow (axes h) A hA]
  have hw_single : ∀ j A, A ⊆ {j} → w (mkRow {j} A) = if j ∈ A then b j else a j := by
    intro j A hA
    have hp : pat (mkRow {j} A) = scp {j} := pat_mkRow {j} A
    have hno : ¬ ∃ h0 : Fin f, pat (mkRow {j} A) = scp (axes h0) := by
      rintro ⟨h0, heq⟩; exact hax_ne_single h0 j (heq.symm.trans hp)
    have hex : ∃ j0 : Fin n, pat (mkRow {j} A) = scp {j0} := ⟨j, hp⟩
    simp only [w, weight, dif_neg hno, dif_pos hex]
    have hj0 : hex.choose = j := by
      have := scp_inj (hex.choose_spec.symm.trans hp)
      exact Finset.singleton_injective this
    rw [hj0, extract_mkRow _ _ hA]
  have hw_base : w (xbase n) = D := by
    have hp : pat (xbase n) = pbase := pat_xbase n
    have hno1 : ¬ ∃ h0 : Fin f, pat (xbase n) = scp (axes h0) := by
      rintro ⟨h0, heq⟩; exact hax_ne_base h0 (heq.symm.trans hp)
    have hno2 : ¬ ∃ j0 : Fin n, pat (xbase n) = scp {j0} := by
      rintro ⟨j0, heq⟩; exact hsingle_ne_base j0 (heq.symm.trans hp)
    dsimp only [w, weight]
    rw [dif_neg hno1, dif_neg hno2, if_pos hp]
  have hw_mark : ∀ i : Fin n, w (xmark i) = D := by
    intro i
    have hp : pat (xmark i) = pmark i := pat_xmark i
    have hno1 : ¬ ∃ h0 : Fin f, pat (xmark i) = scp (axes h0) := by
      rintro ⟨h0, heq⟩; exact scp_ne_mark (axes h0) i (heq.symm.trans hp)
    have hno2 : ¬ ∃ j0 : Fin n, pat (xmark i) = scp {j0} := by
      rintro ⟨j0, heq⟩; exact scp_ne_mark {j0} i (heq.symm.trans hp)
    have hno3 : pat (xmark i) ≠ pbase := by
      rw [hp]; exact (base_ne_mark i).symm
    dsimp only [w, weight]
    rw [dif_neg hno1, dif_neg hno2, if_neg hno3, if_pos ⟨i, hp⟩]
  have hw_prof : ∀ p : Fin n → Fin 3, (Finset.univ.filter (fun x => pat x = p)).sum w =
      ((∑ h : Fin f, if p = scp (axes h) then mass h else 0) +
       (∑ j : Fin n, if p = scp {j} then H j else 0) +
       (if p = pbase then D else 0) + ∑ j : Fin n, if p = pmark j then D else 0) := by
    intro p
    by_cases hp1 : ∃ h : Fin f, p = scp (axes h)
    · obtain ⟨h, rfl⟩ := hp1
      have hs1 : (∑ h' : Fin f, if scp (axes h) = scp (axes h') then mass h' else 0) = mass h := by
        rw [Finset.sum_eq_single h]
        · simp
        · intro h' _ hne; exact if_neg (fun e => hne (hinj (scp_inj e)).symm)
        · intro hm; exact absurd (Finset.mem_univ h) hm
      have hs2 : (∑ j : Fin n, if scp (axes h) = scp {j} then H j else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [hax_ne_single h j])
      have hs3 : (if scp (axes h) = (pbase : Fin n → Fin 3) then D else 0) = 0 := by
        simp [hax_ne_base h]
      have hs4 : (∑ j : Fin n, if scp (axes h) = pmark j then D else 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => by simp [scp_ne_mark (axes h) j])
      rw [hs1, hs2, hs3, hs4, add_zero, add_zero, add_zero]
      have hbij : (Finset.univ.filter (fun x => pat x = scp (axes h))).sum w =
          (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ axes h)).sum (fun A => u h A) := by
        apply Finset.sum_nbij' (extract (axes h)) (mkRow (axes h))
        · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact extract_sub (axes h) x
        · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
          exact pat_mkRow (axes h) A
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact mkRow_extract hx
        · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
          exact extract_mkRow (axes h) A hA
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          conv_lhs => rw [← mkRow_extract hx]
          exact (hw_ax h (extract (axes h) x)).2 (extract_sub (axes h) x)
      rw [hbij, ← hmass h]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro A _ hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      exact hsupp h A hA
    · by_cases hp2 : ∃ j : Fin n, p = scp {j}
      · obtain ⟨j, rfl⟩ := hp2
        have hs1 : (∑ h : Fin f, if scp {j} = scp (axes h) then mass h else 0) = 0 :=
          Finset.sum_eq_zero (fun h _ => by simp [(hax_ne_single h j).symm])
        have hs2 : (∑ j' : Fin n, if scp {j} = scp {j'} then H j' else 0) =
            H j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro j' _ hne
            exact if_neg (fun e => hne (Finset.singleton_injective (scp_inj e)).symm)
          · intro hm; exact absurd (Finset.mem_univ j) hm
        have hs3 : (if scp {j} = (pbase : Fin n → Fin 3) then D else 0) = 0 := by
          simp [hsingle_ne_base j]
        have hs4 : (∑ i : Fin n, if scp {j} = pmark i then D else 0) = 0 :=
          Finset.sum_eq_zero (fun i _ => by simp [scp_ne_mark {j} i])
        rw [hs1, hs2, hs3, hs4, zero_add, add_zero, add_zero]
        have hflt : Finset.univ.filter (fun x => pat x = scp {j}) =
            {mkRow {j} ∅, mkRow {j} {j}} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            have hs : extract {j} x ⊆ {j} := extract_sub {j} x
            rcases Finset.subset_singleton_iff.1 hs with h0 | h1
            · left; rw [← mkRow_extract hx, h0]
            · right; rw [← mkRow_extract hx, h1]
          · rintro (rfl | rfl) <;> exact pat_mkRow {j} _
        have hne : mkRow {j} (∅ : Finset (Fin n)) ≠ mkRow {j} {j} := by
          intro h
          have := congrArg (extract {j}) h
          rw [extract_mkRow {j} ∅ (Finset.empty_subset _),
            extract_mkRow {j} {j} Finset.Subset.rfl] at this
          exact Finset.empty_ne_singleton j this
        rw [hflt, Finset.sum_pair hne]
        change w (mkRow {j} ∅) + w (mkRow {j} {j}) = H j
        rw [hw_single j ∅ (Finset.empty_subset _), hw_single j {j} Finset.Subset.rfl]
        simpa using hsplit j
      · by_cases hp3 : p = pbase
        · subst hp3
          have hs1 : (∑ h : Fin f, if (pbase : Fin n → Fin 3) = scp (axes h) then mass h else 0) = 0 :=
            Finset.sum_eq_zero (fun h _ => by simp [(hax_ne_base h).symm])
          have hs2 : (∑ j : Fin n, if (pbase : Fin n → Fin 3) = scp {j} then H j else 0) = 0 :=
            Finset.sum_eq_zero (fun j _ => by simp [(hsingle_ne_base j).symm])
          have hs4 : (∑ i : Fin n, if (pbase : Fin n → Fin 3) = pmark i then D else 0) = 0 :=
            Finset.sum_eq_zero (fun i _ => by simp [base_ne_mark i])
          rw [hs1, hs2, if_pos rfl, hs4, zero_add, zero_add, add_zero]
          have hflt : Finset.univ.filter (fun x => pat x = pbase) = {xbase n} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨eq_xbase_of_pat, fun h => h ▸ pat_xbase n⟩
          rw [hflt, Finset.sum_singleton]; exact hw_base
        · by_cases hp4 : ∃ i : Fin n, p = pmark i
          · obtain ⟨i, rfl⟩ := hp4
            have hs1 : (∑ h : Fin f, if pmark i = scp (axes h) then mass h else 0) = 0 :=
              Finset.sum_eq_zero (fun h _ => by simp [(scp_ne_mark (axes h) i).symm])
            have hs2 : (∑ j : Fin n, if pmark i = scp {j} then H j else 0) = 0 :=
              Finset.sum_eq_zero (fun j _ => by simp [(scp_ne_mark {j} i).symm])
            have hs3 : (if pmark i = (pbase : Fin n → Fin 3) then D else 0) = 0 := by
              simp [(base_ne_mark i).symm]
            have hs4 : (∑ j : Fin n, if pmark i = pmark j then D else 0) = D := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hne; exact if_neg (fun e => hne (mark_inj e).symm)
              · intro hm; exact absurd (Finset.mem_univ i) hm
            rw [hs1, hs2, hs3, hs4, zero_add, zero_add, zero_add]
            have hflt : Finset.univ.filter (fun x => pat x = pmark i) = {xmark i} := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨eq_xmark_of_pat, fun h => h ▸ pat_xmark i⟩
            rw [hflt, Finset.sum_singleton]; exact hw_mark i
          · have hzero : ∀ x, pat x = p → w x = 0 := by
              intro x hx
              simp [w, weight, hx, hp1, hp2, hp3, hp4]
            rw [Finset.sum_eq_zero (fun x hx => hzero x (Finset.mem_filter.1 hx).2)]
            have hs1 : (∑ h : Fin f, if p = scp (axes h) then mass h else 0) = 0 :=
              Finset.sum_eq_zero (fun h _ => if_neg (fun e => hp1 ⟨h, e⟩))
            have hs2 : (∑ j : Fin n, if p = scp {j} then H j else 0) = 0 :=
              Finset.sum_eq_zero (fun j _ => if_neg (fun e => hp2 ⟨j, e⟩))
            have hs4 : (∑ j : Fin n, if p = pmark j then D else 0) = 0 :=
              Finset.sum_eq_zero (fun j _ => if_neg (fun e => hp4 ⟨j, e⟩))
            rw [hs1, hs2, if_neg hp3, hs4]; simp
  exact ⟨hw_prof, fun h A => (hw_ax h A).2, fun j =>
    ⟨by simpa using hw_single j ∅ (Finset.empty_subset _),
     by simpa using hw_single j {j} Finset.Subset.rfl⟩⟩

theorem flips_eq {n f D : ℕ} (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (S : Fin n → ℕ) (hinj : Function.Injective axes) (hcard : ∀ h, 2 ≤ (axes h).card)
    (w : Rows n → ℕ) (u : Fin f → Finset (Fin n) → ℕ)
    (hsupp : ∀ h A, ¬ A ⊆ axes h → u h A = 0)
    (hw_ax : ∀ h A, A ⊆ axes h → w (mkRow (axes h) A) = u h A)
    (hprof : ∀ p, (Finset.univ.filter (fun x => pat x = p)).sum w = prof D axes mass S p)
    (j : Fin n) : flips w j = overlap u j + min (w (mkRow {j} ∅)) (w (mkRow {j} {j})) := by
  unfold flips overlap prof at *
  have hax_ne_single : ∀ h j, scp (axes h) ≠ scp {j} := fun h j => scp_ne_single (hcard h) j
  let g : Fin f → Finset (Finset (Fin n × Bool)) := fun h =>
    (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ axes h ∧ j ∉ A)).image (mkRow (axes h))
  let H := Finset.univ.filter (fun h : Fin f => j ∈ axes h)
  have hnotmem : mkRow {j} ∅ ∉ H.biUnion g := by
    intro hm
    simp only [Finset.mem_biUnion, g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, H] at hm
    obtain ⟨h, _, A, _, heq⟩ := hm
    have := congrArg pat heq
    rw [pat_mkRow, pat_mkRow] at this
    exact hax_ne_single h j this
  have hdisj : Set.PairwiseDisjoint (H : Set (Fin f)) g := by
    intro h1 _ h2 _ hne
    change Disjoint (g h1) (g h2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [g, Finset.mem_image] at hx1 hx2
    obtain ⟨A1, _, rfl⟩ := hx1
    obtain ⟨A2, _, heq⟩ := hx2
    have := congrArg pat heq
    rw [pat_mkRow, pat_mkRow] at this
    exact hne (hinj (scp_inj this.symm))
  have hinj_g : ∀ h ∈ H, Set.InjOn (mkRow (axes h))
      (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ axes h ∧ j ∉ A)) := by
    intro h _ A1 hA1 A2 hA2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA1 hA2
    exact (extract_mkRow (axes h) A1 hA1.1).symm.trans
      ((congrArg (extract (axes h)) heq).trans (extract_mkRow (axes h) A2 hA2.1))
  have hzero_out : ∀ x ∈ Finset.univ.filter (fun x : Finset (Fin n × Bool) => Disjoint x (pair j)),
      x ∉ insert (mkRow {j} ∅) (H.biUnion g) → min (w x) (w (x ∪ pair j)) = 0 := by
    intro x hx hnx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    by_contra hnz
    have hwx : 0 < w x := by omega
    have hprof_nz : 0 < (Finset.univ.filter (fun y => pat y = pat x)).sum w :=
      lt_of_lt_of_le hwx (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))
    rw [hprof (pat x)] at hprof_nz
    have hp0 : pat x j = 0 := pat_zero_of_disj hx
    have hpos : (∃ h : Fin f, pat x = scp (axes h)) ∨ (∃ i : Fin n, pat x = scp {i}) := by
      by_contra hno
      push Not at hno
      have hs1 : (∑ h : Fin f, if pat x = scp (axes h) then mass h else 0) = 0 :=
        Finset.sum_eq_zero (fun h _ => if_neg (hno.1 h))
      have hs2 : (∑ i : Fin n, if pat x = scp {i} then S i else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => if_neg (hno.2 i))
      have hs3 : (if pat x = (pbase : Fin n → Fin 3) then D else 0) = 0 := by
        split_ifs with he
        · have := congrFun he j; simp [pbase, hp0] at this
        · rfl
      have hs4 : (∑ i : Fin n, if pat x = pmark i then D else 0) = 0 :=
        Finset.sum_eq_zero (fun i _ => if_neg (fun he => by
          have := congrFun he j; by_cases hij : i = j <;> simp [pmark, hp0, hij] at this))
      omega
    rcases hpos with ⟨h, hpx⟩ | ⟨i, hpx⟩
    · have hjh : j ∈ axes h := ((pair_disj_of_pat hpx j).1 hx).1
      have hjA : j ∉ extract (axes h) x := ((pair_disj_of_pat hpx j).1 hx).2
      apply hnx
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨h, by simp [H, hjh], ?_⟩)
      refine Finset.mem_image.2 ⟨extract (axes h) x, ?_, mkRow_extract hpx⟩
      simp [extract_sub (axes h) x, hjA]
    · have hij : i = j := by
        have := ((pair_disj_of_pat hpx j).1 hx).1
        exact (Finset.mem_singleton.1 this).symm
      subst hij
      have hsub : extract {i} x ⊆ {i} := extract_sub {i} x
      have hjA : i ∉ extract {i} x := ((pair_disj_of_pat hpx i).1 hx).2
      have hemp : extract {i} x = ∅ := by
        ext k; simp only [Finset.notMem_empty, iff_false]; intro hk
        have := Finset.mem_singleton.1 (hsub hk); subst this; exact hjA hk
      apply hnx
      rw [← mkRow_extract hpx, hemp]
      exact Finset.mem_insert_self _ _
  have heq_sum : (Finset.univ.filter (fun x : Finset (Fin n × Bool) => Disjoint x (pair j))).sum
      (fun x => min (w x) (w (x ∪ pair j))) =
      (insert (mkRow {j} ∅) (H.biUnion g)).sum (fun x => min (w x) (w (x ∪ pair j))) := by
    symm
    apply Finset.sum_subset_zero_on_sdiff
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (mkRow_disj_pair {j} ∅ (Finset.empty_subset _) j).2 ⟨Finset.mem_singleton_self j, by simp⟩
      · simp only [Finset.mem_biUnion, g, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, H] at hx
        obtain ⟨h, hjh, A, ⟨hA, hjA⟩, rfl⟩ := hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (mkRow_disj_pair (axes h) A hA j).2 ⟨hjh, hjA⟩
    · intro x hx; exact hzero_out x (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
    · intro _ _; rfl
  have hterm_h : ∀ h ∈ H, (g h).sum (fun x => min (w x) (w (x ∪ pair j))) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => j ∉ A),
        min (u h A) (u h (insert j A)) := by
    intro h hh
    have hjh : j ∈ axes h := by simpa [H] using hh
    rw [Finset.sum_image (hinj_g h hh)]
    have hcong : (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ axes h ∧ j ∉ A)).sum
        (fun A => min (w (mkRow (axes h) A)) (w (mkRow (axes h) A ∪ pair j))) =
        (Finset.univ.filter (fun A : Finset (Fin n) => A ⊆ axes h ∧ j ∉ A)).sum
          (fun A => min (u h A) (u h (insert j A))) := by
      apply Finset.sum_congr rfl
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
      rw [mkRow_union_pair (axes h) A hjh]
      rw [hw_ax h A hA.1, hw_ax h (insert j A) (Finset.insert_subset hjh hA.1)]
    rw [hcong]
    apply Finset.sum_subset
    · intro A hA; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢; exact hA.2
    · intro A hA hA'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hA hA'
      have hna : ¬ A ⊆ axes h := fun hsub => hA' hsub hA
      rw [hsupp h A hna, Nat.zero_min]
  have hother : ∀ h, h ∉ H → (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => j ∉ A),
      min (u h A) (u h (insert j A))) = 0 := by
    intro h hh
    have hnj : j ∉ axes h := by simpa [H] using hh
    apply Finset.sum_eq_zero
    intro A _
    have hns : ¬ insert j A ⊆ axes h := fun hs => hnj (hs (Finset.mem_insert_self j A))
    rw [hsupp h (insert j A) hns, Nat.min_zero]
  have hsum_all : (H.biUnion g).sum (fun x => min (w x) (w (x ∪ pair j))) =
      ∑ h : Fin f, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => j ∉ A),
        min (u h A) (u h (insert j A)) := by
    rw [Finset.sum_biUnion hdisj]
    rw [Finset.sum_congr rfl hterm_h]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro h _ hh; exact hother h hh
  rw [heq_sum, Finset.sum_insert hnotmem, hsum_all,
    mkRow_union_pair {j} ∅ (Finset.mem_singleton_self j)]
  exact Nat.add_comm _ _

def ProfileOK {n f : ℕ} (D : ℕ) (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (H : Fin n → ℕ) (w : Rows n → ℕ) : Prop :=
  ∀ p, (Finset.univ.filter (fun x => pat x = p)).sum w = prof D axes mass H p

theorem read_weight {n f D : ℕ} (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (H : Fin n → ℕ) (hcard : ∀ h, 2 ≤ (axes h).card)
    (w : Rows n → ℕ) (u : Fin f → Finset (Fin n) → ℕ)
    (hw_ax : ∀ h A, A ⊆ axes h → w (mkRow (axes h) A) = u h A)
    (hw : ProfileOK D axes mass H w) :
    let a := fun j : Fin n => w (mkRow {j} ∅)
    let b := fun j : Fin n => w (mkRow {j} {j})
    (∀ j, a j + b j = H j) ∧ w (xbase n) = D ∧ (∀ j, w (xmark j) = D) ∧
    w = weight D axes u a b := by
  intro a b
  have na : ∀ h j, scp (axes h) ≠ scp {j} := fun h j => scp_ne_single (hcard h) j
  have nb : ∀ h, scp (axes h) ≠ (pbase : Fin n → Fin 3) := fun h =>
    scp_ne_base (Finset.card_pos.1 (by have := hcard h; omega))
  have ns : ∀ j : Fin n, scp {j} ≠ pbase := fun j => scp_ne_base (Finset.singleton_nonempty j)
  have sing : ∀ j, a j + b j = H j := by
    intro j
    have hp := hw (scp {j})
    have hs : (∑ i : Fin n, if scp {j} = scp {i} then H i else 0) = H j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        exact if_neg (fun e => hi (Finset.singleton_injective (scp_inj e)).symm)
      · simp
    have hflt : Finset.univ.filter (fun x => pat x = scp {j}) = {mkRow {j} ∅, mkRow {j} {j}} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases Finset.subset_singleton_iff.1 (extract_sub {j} x) with h | h
        · exact Or.inl ((mkRow_extract hx).symm.trans (congrArg (mkRow {j}) h))
        · exact Or.inr ((mkRow_extract hx).symm.trans (congrArg (mkRow {j}) h))
      · rintro (rfl | rfl) <;> exact pat_mkRow {j} _
    have hne : mkRow {j} ∅ ≠ mkRow {j} {j} := by
      intro e
      have ee := congrArg (extract {j}) e
      rw [extract_mkRow _ _ (Finset.empty_subset _), extract_mkRow _ _ Finset.Subset.rfl] at ee
      exact Finset.empty_ne_singleton _ ee
    rw [hflt, Finset.sum_pair hne] at hp
    simpa [prof, hs, (na · j |>.symm), ns j, fun i => scp_ne_mark {j} i, a, b] using hp
  have hb : w (xbase n) = D := by
    have hp := hw pbase
    have hflt : Finset.univ.filter (fun x => pat x = pbase) = {xbase n} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_xbase_of_pat, fun h => h ▸ pat_xbase n⟩
    rw [hflt, Finset.sum_singleton] at hp
    simpa [prof, fun h => (nb h).symm, fun j => (ns j).symm, base_ne_mark] using hp
  have hm : ∀ j, w (xmark j) = D := by
    intro j
    have hp := hw (pmark j)
    have hflt : Finset.univ.filter (fun x => pat x = pmark j) = {xmark j} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_xmark_of_pat, fun h => h ▸ pat_xmark j⟩
    have hs : (∑ i : Fin n, if pmark j = pmark i then D else 0) = D := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; exact if_neg (fun e => hi (mark_inj e).symm)
      · simp
    rw [hflt, Finset.sum_singleton] at hp
    simpa [prof, hs, fun h => (scp_ne_mark (axes h) j).symm,
      fun i => (scp_ne_mark {i} j).symm, (base_ne_mark j).symm] using hp
  refine ⟨sing, hb, hm, ?_⟩
  funext x
  unfold weight
  split_ifs with ha hs hmem hbase hmark
  · conv_lhs => rw [← mkRow_extract ha.choose_spec]
    exact hw_ax _ _ (extract_sub _ _)
  · have h : extract {hs.choose} x = {hs.choose} := by
      rcases Finset.subset_singleton_iff.1 (extract_sub {hs.choose} x) with h | h
      · simp [h] at hmem
      · exact h
    exact congrArg w ((mkRow_extract hs.choose_spec).symm.trans (congrArg (mkRow {hs.choose}) h))
  · have h : extract {hs.choose} x = ∅ := by
      rcases Finset.subset_singleton_iff.1 (extract_sub {hs.choose} x) with h | h
      · exact h
      · simp [h] at hmem
    exact congrArg w ((mkRow_extract hs.choose_spec).symm.trans (congrArg (mkRow {hs.choose}) h))
  · rw [eq_xbase_of_pat hbase, hb]
  · rw [eq_xmark_of_pat hmark.choose_spec, hm]
  · have hh := hw (pat x)
    have hz : prof D axes mass H (pat x) = 0 := by
      simp [prof, hbase, fun h => show pat x ≠ scp (axes h) from fun e => ha ⟨h,e⟩,
        fun j => show pat x ≠ scp {j} from fun e => hs ⟨j,e⟩,
        fun j => show pat x ≠ pmark j from fun e => hmark ⟨j,e⟩]
    have le : w x ≤ (Finset.univ.filter (fun y => pat y = pat x)).sum w :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
    omega
theorem count_ineq (D q O a b : ℕ) (hq : q ≤ D) (hab : a + b = 2 * (D-q)) :
    D ≤ O + min a b ↔ q ≤ O ∧ D-O ≤ a ∧ a < D-O + (2 * (min D O - q) + 1) := by
  omega

def width (D q O : ℕ) : ℕ := if O < q then 0 else 2 * (min D O - q) + 1

theorem split_forward (D q O a b : ℕ) (hq : q ≤ D) (hab : a + b = 2 * (D-q))
    (h : D ≤ O + min a b) : D-O ≤ a ∧ a-(D-O) < width D q O := by
  have hh := (count_ineq D q O a b hq hab).1 h
  simp [width, Nat.not_lt.mpr hh.1]; omega

theorem split_backward (D q O z : ℕ) (hq : q ≤ D) (hz : z < width D q O) :
    let a := D-O+z
    let b := 2*(D-q)-a
    a+b = 2*(D-q) ∧ D ≤ O + min a b := by
  by_cases hh : O < q
  · simp [width, hh] at hz
  · simp [width, hh] at hz; omega

def LiftOK {n f K : ℕ} (D : ℕ) (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (q : Fin n → ℕ) (u : Fin f → Finset (Fin n) → ℕ) (w : Rows n → Fin K) : Prop :=
  (∀ h A, A ⊆ axes h → (w (mkRow (axes h) A)).val = u h A) ∧
  ProfileOK D axes mass (fun j => 2*(D-q j)) (fun x => (w x).val) ∧
  Robust D (fun x => (w x).val)

theorem count_lifts {n f D : ℕ} (axes : Fin f → Finset (Fin n)) (mass : Fin f → ℕ)
    (q : Fin n → ℕ) (u : Fin f → Finset (Fin n) → ℕ)
    (hD : 0 < D) (hinj : Function.Injective axes) (hcard : ∀ h, 2 ≤ (axes h).card)
    (hq : ∀ j, q j ≤ D) (hmass : ∀ h, (∑ A, u h A) = mass h)
    (hsupp : ∀ h A, ¬ A ⊆ axes h → u h A = 0) :
    let K := (∑ h, mass h) + 2*D + 1
    (Finset.univ.filter (LiftOK (K := K) D axes mass q u)).card =
      ∏ j, width D (q j) (overlap u j) := by
  intro K
  let H := fun j => 2*(D-q j)
  let O := overlap u
  let L := fun j => D - O j
  let N := fun j => width D (q j) (O j)
  let Good := LiftOK (K := K) D axes mass q u
  have decode (w : Rows n → Fin K) (hw : Good w) :
      let a := fun j : Fin n => (w (mkRow {j} ∅)).val
      let b := fun j : Fin n => (w (mkRow {j} {j})).val
      (∀ j, a j + b j = H j) ∧
      (∀ j, L j ≤ a j ∧ a j-L j < N j) ∧
      (fun x => (w x).val) = weight D axes u a b := by
    intro a b
    obtain ⟨hab, hb, hm, heq⟩ := read_weight axes mass H hcard _ u hw.1 hw.2.1
    have hf := (robust_iff hD _ hb hm).1 hw.2.2
    refine ⟨hab, fun j => ?_, heq⟩
    have hj := hf j
    rw [flips_eq axes mass H hinj hcard _ u hsupp hw.1 hw.2.1 j] at hj
    exact split_forward D (q j) (O j) (a j) (b j) (hq j) (hab j) hj
  let aOf := fun (z : ∀ j, Fin (N j)) j => L j + (z j).val
  let bOf := fun z j => H j - aOf z j
  have zsplit (z : ∀ j, Fin (N j)) (j : Fin n) :
      aOf z j + bOf z j = H j ∧ D ≤ O j + min (aOf z j) (bOf z j) :=
    split_backward D (q j) (O j) (z j).val (hq j) (z j).isLt
  have bounded (z : ∀ j, Fin (N j)) (x : Rows n) : weight D axes u (aOf z) (bOf z) x < K := by
    unfold weight
    split_ifs with ha hs hm ht
    · have h1 : u ha.choose (extract (axes ha.choose) x) ≤ mass ha.choose := by
        rw [← hmass]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have h2 : mass ha.choose ≤ ∑ h, mass h :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      dsimp [K]; omega
    all_goals try (have hh := (zsplit z hs.choose).1; dsimp [K, H] at *; omega)
    all_goals dsimp [K]; omega
  let build := fun (z : ∀ j, Fin (N j)) (x : Rows n) =>
    (⟨weight D axes u (aOf z) (bOf z) x, bounded z x⟩ : Fin K)
  have spec (z : ∀ j, Fin (N j)) :=
    weight_spec (D := D) axes mass H (aOf z) (bOf z) (fun j => (zsplit z j).1) hinj hcard u hmass hsupp
  have build_good (z : ∀ j, Fin (N j)) : Good (build z) := by
    obtain ⟨hp, ha, hs⟩ := spec z
    obtain ⟨_, hb, hm, _⟩ := read_weight axes mass H hcard _ u ha hp
    refine ⟨ha, hp, (robust_iff hD _ hb hm).2 fun j => ?_⟩
    rw [flips_eq axes mass H hinj hcard _ u hsupp ha hp j, (hs j).1, (hs j).2]
    exact (zsplit z j).2
  let equiv : {w // w ∈ Finset.univ.filter Good} ≃ (∀ j, Fin (N j)) :=
    { toFun := fun w j => ⟨(w.val (mkRow {j} ∅)).val - L j,
        ((decode w.val (Finset.mem_filter.1 w.property).2).2.1 j).2⟩
      invFun := fun z => ⟨build z, Finset.mem_filter.2 ⟨Finset.mem_univ _, build_good z⟩⟩
      left_inv := by
        intro w
        obtain ⟨hab, hh, he⟩ := decode w.val (Finset.mem_filter.1 w.property).2
        have ea : ∀ j, L j + ((w.val (mkRow {j} ∅)).val - L j) = (w.val (mkRow {j} ∅)).val :=
          fun j => Nat.add_sub_of_le (hh j).1
        apply Subtype.ext
        funext x
        apply Fin.ext
        change weight D axes u _ _ x = (w.val x).val
        rw [congrFun he x]
        congr 2
        · funext j; exact ea j
        · funext j
          change H j - (L j + ((w.val (mkRow {j} ∅)).val - L j)) = (w.val (mkRow {j} {j})).val
          rw [ea j, ← hab j]
          exact Nat.add_sub_cancel_left _ _
      right_inv := by
        intro z
        funext j
        apply Fin.ext
        change weight D axes u (aOf z) (bOf z) (mkRow {j} ∅) - L j = (z j).val
        rw [((spec z).2.2 j).1]
        simp [aOf] }
  change (Finset.univ.filter Good).card = ∏ j, N j
  rw [← Fintype.card_coe, Fintype.card_congr equiv, Fintype.card_pi]
  simp

end Main
end PEqualNP.Outside.L_meta_57325

theorem PEqualNP.Outside.L_meta_57325 : ∀ (n f D : Nat) (axes : Fin f → Finset (Fin n)) (mass : Fin f → Nat)
    (quota : Fin n → Nat), 0 < n → 0 < D → Function.Injective axes →
    (∀ h, 2 ≤ (axes h).card) → (∀ j, quota j ≤ D) →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let W := Finset (Fin n)
  let V := Fin n × Bool
  let X := Finset V
  let P := Fin n → Fin 3
  let pattern := fun (x : X) (j : Fin n) =>
    (if ((j,false) ∈ x ↔ (j,true) ∈ x) then 0 else if (j,false) ∈ x then 1 else 2 : Fin 3)
  let scope := fun (A : W) (j : Fin n) => (if j ∈ A then 0 else 1 : Fin 3)
  let base : P := fun _ => 1
  let mark := fun (i j : Fin n) => (if i = j then 2 else 1 : Fin 3)
  let profile := fun p : P =>
    (∑ h : Fin f, if p = scope (axes h) then mass h else 0) +
    (∑ j : Fin n, if p = scope {j} then 2*(D-quota j) else 0) +
    (if p = base then D else 0) + ∑ j : Fin n, if p = mark j then D else 0
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : Fin n) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  ∀ u : Fin f → W → Nat, (∀ h, (∑ A, u h A) = mass h) →
    (∀ h A, ¬ A ⊆ axes h → u h A = 0) →
  let embed := fun (h : Fin f) (A : W) =>
    Finset.univ.filter (fun v : V => if v.1 ∈ axes h then v.1 ∈ A else v.2 = false)
  let K := (∑ h, mass h) + 2*D + 1
  let O := fun (j : Fin n) => ∑ h : Fin f,
    ∑ A ∈ (Finset.univ.filter (fun A : W => j ∉ A)), min (u h A) (u h (insert j A))
  let lifts := Finset.univ.filter (fun w : X → Fin K =>
    (∀ h A, A ⊆ axes h → (w (embed h A)).val = u h A) ∧
    (∀ p : P, (Finset.univ.filter (fun x : X => pattern x = p)).sum
      (fun x => (w x).val) = profile p) ∧
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < (w x).val)) seeds gates ↔
        fits Finset.univ seeds gates))
  lifts.card = ∏ j : Fin n, if O j < quota j then 0 else 2 * (min D (O j) - quota j) + 1 := by
  intro n f D axes mass quota hn hD hinj hcard hquota
  intro W V X P pattern scope base mark profile bit neg same raw need fits u hmass hsupp embed K O lifts
  classical
  have hpat : pattern = L_meta_57325.pat := by
    funext x j; dsimp only [pattern, L_meta_57325.pat]; split_ifs <;> rfl
  have hscp : scope = L_meta_57325.scp := by
    funext A j; dsimp only [scope, L_meta_57325.scp]; split_ifs <;> rfl
  have hbase : base = L_meta_57325.pbase := rfl
  have hmark : mark = L_meta_57325.pmark := by
    funext i j; dsimp only [mark, L_meta_57325.pmark]; split_ifs <;> rfl
  have hfil : ∀ {α : Type} (Q : α → Prop) (d₁ d₂ : DecidablePred Q) (s : Finset α),
      @Finset.filter α Q d₁ s = @Finset.filter α Q d₂ s := by
    intro α Q d₁ d₂ s; ext a; simp only [Finset.mem_filter]
  have hfits : ∀ A S g, fits A S g = L_meta_57325.fitsDef A S g := fun _ _ _ => rfl
  have hemb : ∀ h A, embed h A = L_meta_57325.mkRow (axes h) A := by
    intro h A
    ext v
    simp only [embed, L_meta_57325.mkRow, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> cases v.2 <;> simp_all
  have hprof : ∀ p, profile p = L_meta_57325.prof D axes mass (fun j => 2 * (D-quota j)) p := by
    intro p
    simp only [profile, hscp, hbase, hmark, L_meta_57325.prof] <;> congr! 8
  have hO : ∀ j, O j = L_meta_57325.overlap u j := by
    intro j
    unfold O L_meta_57325.overlap
    congr! 8
  have hL : lifts = Finset.univ.filter (L_meta_57325.LiftOK (K := K) D axes mass quota u) := by
    ext w
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and, L_meta_57325.LiftOK,
      L_meta_57325.ProfileOK, L_meta_57325.Robust, hemb, hfits, hpat, hprof] <;>
      (congr! 8 <;> try apply hfil)
  rw [hL, L_meta_57325.count_lifts axes mass quota u hD hinj hcard hquota hmass hsupp] <;>
    simp only [L_meta_57325.width, hO]
