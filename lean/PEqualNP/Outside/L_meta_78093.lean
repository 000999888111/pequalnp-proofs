import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_78093

def NE (a b : Nat) : Bool :=
  ((a == 3 || a == 4) && (b == 6 || b == 7)) || ((b == 3 || b == 4) && (a == 6 || a == 7)) ||
  (a == 5 && b == 8) || (a == 8 && b == 5) || (a == 0 && (b == 5 || b == 8)) ||
  (b == 0 && (a == 5 || a == 8))

def R (a b : Fin 9) : Bool := decide (a.val / 3 ≠ b.val / 3) && !(NE a.val b.val)

def base (a : Fin 9) (x : Bool) : Fin 3 :=
  match a.val with
  | 0 => if x then 0 else 1
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 2
  | 5 => 1
  | 6 => 2
  | 7 => 2
  | _ => 1

def cls (a : Fin 9) : Fin 3 := ⟨a.val / 3, by omega⟩

lemma R_symm : ∀ a b : Fin 9, R a b = true → R b a = true := by decide
lemma R_cls : ∀ a b : Fin 9, R a b = true → cls a ≠ cls b := by decide
lemma R_base : ∀ a b : Fin 9, ∀ x y : Bool, R a b = true → base a x ≠ base b y := by decide
lemma cls_card : ∀ i : Fin 3, (Finset.univ.filter (fun a : Fin 9 => cls a = i)).card = 3 := by decide
lemma miss_card : ∀ b : Fin 9,
    (Finset.univ.filter (fun a : Fin 9 => cls a ≠ cls b ∧ ¬ R a b = true)).card ≤ 2 := by decide

lemma card_lift (t : Nat) (P : Fin 9 → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v : Fin (9*t) => P (finProdFinEquiv.symm v).1)).card
      = (Finset.univ.filter P).card * t := by
  rw [← Finset.card_map finProdFinEquiv.symm.toEmbedding]
  have : (Finset.univ.filter (fun v : Fin (9*t) => P (finProdFinEquiv.symm v).1)).map
      finProdFinEquiv.symm.toEmbedding = (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin t)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product, and_true, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_fin]

end PEqualNP.Outside.L_meta_78093

open PEqualNP.Outside.L_meta_78093 in
theorem PEqualNP.Outside.L_meta_78093 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ t : Nat, 1 ≤ t →
  ∃ (adj : Fin (9*t) → Fin (9*t) → Prop) (z : Fin (9*t) → Fin 3),
    (∀ u v, adj u v → adj v u) ∧
    (∀ i, (Finset.univ.filter (fun v => z v = i)).card = 3*t) ∧
    (∀ u v, adj u v → z u ≠ z v) ∧
    (∀ v, (Finset.univ.filter (fun u => z u ≠ z v ∧ ¬adj u v)).card ≤ 2*t) ∧
    6 * 2^t ≤ (Finset.univ.filter
      (fun f : Fin (9*t) → Fin 3 => ∀ u v, adj u v → f u ≠ f v)).card := by
  intro t ht
  let e : Fin (9*t) ≃ Fin 9 × Fin t := finProdFinEquiv.symm
  refine ⟨fun u v => R (e u).1 (e v).1 = true, fun v => cls (e v).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v h; exact R_symm _ _ h
  · intro i
    have h := card_lift t (fun a => cls a = i)
    rw [cls_card i] at h
    rw [show 3 * t = 3 * t from rfl, ← h]
    congr 1; apply Finset.filter_congr_decidable
  · intro u v h; exact R_cls _ _ h
  · intro v
    have h := card_lift t (fun a => cls a ≠ cls (e v).1 ∧ ¬ R a (e v).1 = true)
    have h2 := miss_card (e v).1
    have h3 : (Finset.univ.filter (fun u : Fin (9*t) => cls (e u).1 ≠ cls (e v).1 ∧
        ¬ R (e u).1 (e v).1 = true)).card = (Finset.univ.filter (fun a : Fin 9 => cls a ≠ cls (e v).1 ∧ ¬ R a (e v).1 = true)).card * t := by convert h
    have h4 := Nat.mul_le_mul_right t h2
    rw [← h3] at h4
    refine le_trans (le_of_eq ?_) h4
    congr 1
    ext u
    simp
  · let F : Equiv.Perm (Fin 3) × (Fin t → Bool) → (Fin (9*t) → Fin 3) :=
      fun p v => p.1 (base (e v).1 (p.2 (e v).2))
    have hinj : Function.Injective F := by
      intro p q hpq
      have hv : ∀ a : Fin 9, ∀ b : Fin t, F p (e.symm (a, b)) = F q (e.symm (a, b)) :=
        fun a b => congrFun hpq _
      have k : ∀ a : Fin 9, ∀ b : Fin t, p.1 (base a (p.2 b)) = q.1 (base a (q.2 b)) := by
        intro a b; have := hv a b; simpa [F] using this
      let b0 : Fin t := ⟨0, ht⟩
      have h1 : p.1 = q.1 := by
        ext c
        fin_cases c
        · have := k 1 b0; simp [base] at this; simp [this]
        · have := k 5 b0; simp [base] at this; simp [this]
        · have := k 3 b0; simp [base] at this; simp [this]
      have h2 : p.2 = q.2 := by
        funext b
        have := k 0 b
        rw [h1] at this
        have := q.1.injective this
        cases hp : p.2 b <;> cases hq : q.2 b <;> simp_all [base]
      exact Prod.ext h1 h2
    have hsub : (Finset.univ.image F) ⊆ Finset.univ.filter
        (fun f : Fin (9*t) → Fin 3 => ∀ u v, R (e u).1 (e v).1 = true → f u ≠ f v) := by
      intro f hf
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf
      obtain ⟨p, rfl⟩ := hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro u v h hc
      exact R_base _ _ _ _ h (p.1.injective hc)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_perm, Fintype.card_fun, Fintype.card_bool] at this
    simp only [Fintype.card_fin, Nat.factorial] at this
    refine le_trans (le_of_eq (by norm_num)) (le_trans this (le_of_eq ?_))
    congr 1
    ext f
    simp
