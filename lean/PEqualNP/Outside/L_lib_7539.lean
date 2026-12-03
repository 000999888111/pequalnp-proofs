import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7539_aux

lemma telescope {α R : Type} [LinearOrder α] [CommRing R]
    (s : Finset α) (f : α → R) :
    s.sum (fun j => (s.filter (fun i => i < j)).prod f * (1 - f j)) = 1 - s.prod f := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hm ih =>
    have ha : a ∉ s := by
      intro h
      exact (lt_irrefl a) (hm a h)
    have hfa : (insert a s).filter (fun i => i < a) = s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hi, hlt⟩
        · exact False.elim ((lt_irrefl _) hlt)
        · exact hi
      · intro hi
        exact ⟨Or.inr hi, hm i hi⟩
    have hfs : s.sum (fun j => ((insert a s).filter (fun i => i < j)).prod f * (1 - f j)) =
        s.sum (fun j => (s.filter (fun i => i < j)).prod f * (1 - f j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hlt : ¬ a < j := not_lt.mpr (le_of_lt (hm j hj))
      simp [Finset.filter_insert, hlt]
    rw [Finset.sum_insert ha, hfa, hfs, Finset.prod_insert ha, ih]
    ring

end PEqualNP.Outside.L_lib_7539_aux

open PEqualNP.Outside.L_lib_7539_aux in
theorem PEqualNP.Outside.L_lib_7539 : ∀ (n r : ℕ) (e : Fin r → Fin n × Fin n),
  (¬ ∃ c : Fin n → ZMod 3, ∀ j : Fin r, c (e j).1 ≠ c (e j).2) →
  ∀ c : Fin n → ZMod 3,
    Finset.univ.sum (fun j : Fin r =>
      (Finset.univ.filter (fun i : Fin r => i < j)).prod
        (fun i => (c (e i).1 - c (e i).2) ^ 2) *
      (1 - (c (e j).1 - c (e j).2) ^ 2)) = 1 := by
  classical
  intro n r e hbad c
  push Not at hbad
  obtain ⟨j, hj⟩ := hbad c
  rw [telescope]
  have hz : Finset.univ.prod (fun i : Fin r => (c (e i).1 - c (e i).2) ^ 2) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hj]
    simp
  rw [hz, sub_zero]
