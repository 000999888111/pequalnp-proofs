import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_18959_aux

variable (G : Type) [Fintype G] [Group G] [DecidableEq G]

def words (L : ℕ) : Finset (Fin L → G) :=
  Finset.univ.filter fun s => ∀ i, s i ≠ 1

def loops (L : ℕ) : Finset (Fin L → G) :=
  (words G L).filter fun s => (List.ofFn s).prod = 1

lemma card_words (L : ℕ) :
    ((words G L).card : ℤ) = ((Fintype.card G : ℤ) - 1) ^ L := by
  have he : words G L = Fintype.piFinset (fun _ : Fin L => Finset.univ.erase (1 : G)) := by
    ext s
    simp [words, Fintype.mem_piFinset]
  rw [he, Fintype.card_piFinset_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_pow, Nat.cast_sub (Fintype.card_pos_iff.mpr inferInstance)]
  rfl

lemma card_step (L : ℕ) :
    ((loops G (L + 1)).card : ℤ) + (loops G L).card =
      ((Fintype.card G : ℤ) - 1) ^ L := by
  have bij : (loops G (L + 1)).card =
      ((words G L).filter fun s => (List.ofFn s).prod ≠ 1).card := by
    apply Finset.card_nbij' (fun s => Fin.tail s)
      (fun t => Fin.cons (α := fun _ => G) (List.ofFn t).prod⁻¹ t)
    · intro s hs
      simp only [loops, words, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hs ⊢
      refine ⟨fun i => hs.1 i.succ, fun h => hs.1 0 ?_⟩
      have hp := hs.2
      rw [List.ofFn_succ, List.prod_cons] at hp
      change s 0 * (List.ofFn (Fin.tail s)).prod = 1 at hp
      simpa [h] using hp
    · intro t ht
      simp only [loops, words, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      constructor
      · simpa only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, inv_ne_one] using
          And.intro ht.2 ht.1
      · simp [List.ofFn_succ]
    · intro s hs
      have hp := (Finset.mem_filter.mp hs).2
      rw [List.ofFn_succ, List.prod_cons] at hp
      change s 0 * (List.ofFn (Fin.tail s)).prod = 1 at hp
      change Fin.cons (α := fun _ => G) (List.ofFn (Fin.tail s)).prod⁻¹ (Fin.tail s) = s
      rw [← eq_inv_of_mul_eq_one_left hp, Fin.cons_self_tail]
    · intro t _
      exact Fin.tail_cons _ _
  rw [← card_words, bij]
  exact_mod_cast (Nat.add_comm _ _).trans
    ((words G L).card_filter_add_card_filter_not (fun s => (List.ofFn s).prod = 1))

lemma formula (L : ℕ) :
    (Fintype.card G : ℤ) * (loops G L).card =
      ((Fintype.card G : ℤ) - 1) ^ L + ((Fintype.card G : ℤ) - 1) * (-1 : ℤ) ^ L := by
  induction L with
  | zero => simp [loops, words]
  | succ L ih =>
    rw [pow_succ, pow_succ]
    linear_combination (Fintype.card G : ℤ) * card_step G L - ih

end PEqualNP.Outside.L_lib_18959_aux

theorem PEqualNP.Outside.L_lib_18959 :
∀ {G : Type} [Fintype G] [Group G] [DecidableEq G] (L : ℕ),
  (Fintype.card G : ℤ) *
    (((Finset.univ : Finset (Fin L → G)).filter (fun s =>
      (∀ i : Fin L, s i ≠ 1) ∧ (List.ofFn s).prod = 1)).card : ℤ) =
  ((Fintype.card G : ℤ) - 1) ^ L + ((Fintype.card G : ℤ) - 1) * (-1 : ℤ) ^ L := by
  intro G _ _ _ L
  simpa only [L_lib_18959_aux.loops, L_lib_18959_aux.words, Finset.filter_filter] using
    L_lib_18959_aux.formula G L
