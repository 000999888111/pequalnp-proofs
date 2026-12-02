import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_608

private abbrev Coord := Fin 4

private def GeoHull (m : ℤ) (r : Coord → ℝ) (b : Finset Coord → ℤ) : Prop :=
  ∃ (v : Coord → Coord → ℤ) (w : Coord → ℝ),
    (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
    (∀ S : Finset Coord,
       (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
       (∀ j, (∑ i ∈ S, v j i) ≤ b S))

private theorem permuteHull (p : Equiv.Perm Coord) (m : ℤ) (r : Coord → ℝ)
    (b : Finset Coord → ℤ)
    (h : GeoHull m (fun i => r (p i)) (fun S => b (S.map p.toEmbedding))) :
    GeoHull m r b := by
  obtain ⟨v,w,hcard,hbin,hw,hone,hmean,hwidth⟩ := h
  refine ⟨fun j i => v j (p.symm i), w, ?_, fun j i => hbin j _, hw, hone, ?_, ?_⟩
  · intro j
    rw [p.symm.sum_comp]
    exact hcard j
  · intro i
    simpa only [Equiv.apply_symm_apply] using hmean (p.symm i)
  · intro S
    let A := S.map p.symm.toEmbedding
    have hA : A.map p.toEmbedding = S := by ext i; simp [A]
    rcases hwidth A with h | h
    · left
      intro j k
      simpa [A] using h j k
    · right
      intro j
      simpa only [hA, A, Finset.sum_map, Equiv.coe_toEmbedding] using h j

private theorem fixedWidth (v : Coord → Coord → ℤ) (b : Finset Coord → ℤ)
    (h : ∀ (S : Finset Coord) (j k : Coord),
       (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) :
    ∀ S : Finset Coord,
      (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
      (∀ j, (∑ i ∈ S, v j i) ≤ b S) :=
  fun S => Or.inl (h S)

private theorem exceptionalWidth (v : Coord → Coord → ℤ) (b : Finset Coord → ℤ)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3})
    (h : ∀ (S : Finset Coord), S ≠ {0,1} → S ≠ {2,3} → ∀ j k,
      (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1)
    (h1 : ∀ j, (∑ i ∈ ({0,1} : Finset Coord), v j i) ≤ 2)
    (h2 : ∀ j, (∑ i ∈ ({2,3} : Finset Coord), v j i) ≤ 2) :
    ∀ S : Finset Coord,
      (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
      (∀ j, (∑ i ∈ S, v j i) ≤ b S) := by
  intro S
  by_cases a : S = {0,1}
  · subst S; exact Or.inr (fun j => (h1 j).trans hp)
  by_cases a : S = {2,3}
  · subst S; exact Or.inr (fun j => (h2 j).trans hq)
  exact Or.inl (h S ‹_› a)

private theorem zeroHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 0) : GeoHull 0 r b := by
  let v : Coord → Coord → ℤ := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
  let w : Coord → ℝ := ![1, 0, 0, 0]
  have ht : r 0 + r 1 + r 2 + r 3 = 0 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

private theorem singleHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 1) : GeoHull 1 r b := by
  let v : Coord → Coord → ℤ := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let w : Coord → ℝ := ![r 0, r 1, r 2, r 3]
  have ht : r 0 + r 1 + r 2 + r 3 = 1 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

private theorem tripleHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 3) : GeoHull 3 r b := by
  let v : Coord → Coord → ℤ := ![![0, 1, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1], ![1, 1, 1, 0]]
  let w : Coord → ℝ := ![1 - r 0, 1 - r 1, 1 - r 2, 1 - r 3]
  have ht : r 0 + r 1 + r 2 + r 3 = 3 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

/-- A zero coordinate leaves the three edges of the opposite triangular face. -/
private theorem boundaryHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hz : r 0 = 0) : GeoHull 2 r b := by
  let v : Coord → Coord → ℤ := ![![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 0]]
  let w : Coord → ℝ := ![1 - r 3, 1 - r 2, 1 - r 1, 0]
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact fixedWidth v b (by decide +kernel)

/-- One tetrahedron around the diagonal joining the edges 01 and 23. -/
private theorem fanHull (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (h02 : 1 ≤ r 0 + r 2) (h03 : 1 ≤ r 0 + r 3)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3}) : GeoHull 2 r b := by
  let v : Coord → Coord → ℤ := ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![1, 0, 0, 1]]
  let w : Coord → ℝ := ![r 1, 1 - r 0, r 0 + r 2 - 1, r 0 + r 3 - 1]
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  obtain ⟨h0,h0u⟩ := hr 0
  obtain ⟨h1,h1u⟩ := hr 1
  obtain ⟨h2,h2u⟩ := hr 2
  obtain ⟨h3,h3u⟩ := hr 3
  refine ⟨v, w, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [w] <;> linarith
  · norm_num [w, Fin.sum_univ_four] <;> linarith
  · intro i; fin_cases i <;> norm_num [v, w, Fin.sum_univ_four] <;> linarith
  · exact exceptionalWidth v b hp hq (by decide +kernel) (by decide +kernel) (by decide +kernel)


private theorem fanPerm (p : Equiv.Perm Coord) (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (ha : 1 ≤ r (p 0) + r (p 2)) (hb : 1 ≤ r (p 0) + r (p 3))
    (hp : 2 ≤ b (({0,1} : Finset Coord).map p.toEmbedding))
    (hq : 2 ≤ b (({2,3} : Finset Coord).map p.toEmbedding)) :
    GeoHull 2 r b := by
  apply permuteHull p
  apply fanHull _ _ (fun i => hr _) _ ha hb hp hq
  exact (Equiv.sum_comp p r).trans hs

private theorem alongFirst (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hp : 2 ≤ b {0,1}) (hq : 2 ≤ b {2,3}) : GeoHull 2 r b := by
  have ht : r 0 + r 1 + r 2 + r 3 = 2 := by simpa [Fin.sum_univ_four, add_assoc] using hs
  by_cases x : 1 ≤ r 0 + r 2 <;> by_cases y : 1 ≤ r 0 + r 3
  · exact fanHull r b hr hs x y hp hq
  · let p : Equiv.Perm Coord := (Equiv.swap (0 : Coord) 2).trans (Equiv.swap (1 : Coord) 3)
    have p0 : p 0 = 2 := by decide +kernel
    have p2 : p 2 = 0 := by decide +kernel
    have p3 : p 3 = 1 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
  · let p : Equiv.Perm Coord := ((Equiv.swap (0 : Coord) 3).trans (Equiv.swap (1 : Coord) 2)).trans (Equiv.swap (1 : Coord) 0)
    have p0 : p 0 = 3 := by decide +kernel
    have p2 : p 2 = 0 := by decide +kernel
    have p3 : p 3 = 1 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
  · let p : Equiv.Perm Coord := (Equiv.swap (0 : Coord) 1)
    have p0 : p 0 = 1 := by decide +kernel
    have p2 : p 2 = 2 := by decide +kernel
    have p3 : p 3 = 3 := by decide +kernel
    exact fanPerm p r b hr hs (by rw [p0,p2]; linarith) (by rw [p0,p3]; linarith)
      (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 1} by decide +kernel]; exact hp)
      (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {2, 3} by decide +kernel]; exact hq)

private theorem alongPerm (p : Equiv.Perm Coord) (r : Coord → ℝ) (b : Finset Coord → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = 2)
    (hp : 2 ≤ b (({0,1} : Finset Coord).map p.toEmbedding))
    (hq : 2 ≤ b (({2,3} : Finset Coord).map p.toEmbedding)) :
    GeoHull 2 r b := by
  apply permuteHull p
  apply alongFirst _ _ (fun i => hr _) _ hp hq
  exact (Equiv.sum_comp p r).trans hs

/-- Decompose the four fractional coordinates into at most four binary vertices.
For residual total two, the permitted complementary pair is a diagonal of the octahedron.
The other three cases are simplices or a triangular boundary face. -/
theorem geom (m : ℤ) (r : Fin 4 → ℝ) (b : Finset (Fin 4) → ℤ)
    (hr : ∀ i, 0 ≤ r i ∧ r i < 1) (hs : ∑ i, r i = (m : ℝ))
    (good : m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2})) :
    ∃ (v : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
      (∀ S : Finset (Fin 4), (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
                             (∀ j, (∑ i ∈ S, v j i) ≤ b S)) := by
  change GeoHull m r b
  have ha : (0 : ℝ) ≤ (m : ℝ) := by
    rw [← hs]
    exact Finset.sum_nonneg (fun i _ => (hr i).1)
  have hb : (m : ℝ) < 4 := by
    rw [← hs, Fin.sum_univ_four]
    linarith [(hr 0).2, (hr 1).2, (hr 2).2, (hr 3).2]
  have hma : 0 ≤ m := by exact_mod_cast ha
  have hmb : m < 4 := by exact_mod_cast hb
  rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with h | h | h | h
  · subst m; exact zeroHull r b hr (by simpa using hs)
  · subst m; exact singleHull r b hr (by simpa using hs)
  · subst m
    have hs2 : ∑ i, r i = 2 := by simpa using hs
    by_cases pos : ∀ i, 0 < r i
    · rcases good rfl pos with h | h | h
      · exact alongFirst r b hr hs2 h.1 h.2
      · let p : Equiv.Perm Coord := (Equiv.swap (1 : Coord) 2)
        exact alongPerm p r b hr hs2
          (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 2} by decide +kernel]; exact h.1)
          (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {1, 3} by decide +kernel]; exact h.2)
      · let p : Equiv.Perm Coord := (Equiv.swap (1 : Coord) 3)
        exact alongPerm p r b hr hs2
          (by rw [show ({0, 1} : Finset Coord).map p.toEmbedding = {0, 3} by decide +kernel]; exact h.1)
          (by rw [show ({2, 3} : Finset Coord).map p.toEmbedding = {1, 2} by decide +kernel]; exact h.2)

    · push Not at pos
      obtain ⟨i,hi⟩ := pos
      have zi : r i = 0 := le_antisymm hi (hr i).1
      let p : Equiv.Perm Coord := Equiv.swap 0 i
      apply permuteHull p
      apply boundaryHull _ _ (fun j => hr _) _ _
      · exact (Equiv.sum_comp p r).trans hs2
      · simpa [p] using zi
  · subst m; exact tripleHull r b hr (by simpa using hs)

end PEqualNP.Outside.L_pcx_608

namespace PEqualNP.Outside.L_pcx_608

lemma blend_le (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (u : ℤ) (ha : ∀ j, a j ≤ u) :
    ∑ j, w j * (a j : ℝ) ≤ (u : ℝ) := by
  calc
    _ ≤ ∑ j, w j * (u : ℝ) := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast ha j) (hw j))
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

lemma blend_protect (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (u : ℤ) (h : ∑ j, w j * (a j : ℝ) ≤ (u : ℝ))
    (width : ∀ j k, a j ≤ a k + 1) (j : Fin 4) (hj : 0 < w j) : a j ≤ u := by
  by_contra! bad
  have lows : ∀ k, u ≤ a k := fun k => by have := width j k; omega
  have hl : ∑ k, w k * (u : ℝ) < ∑ k, w k * (a k : ℝ) :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (by exact_mod_cast lows k) (hw k))
      ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (by exact_mod_cast bad) hj⟩
  rw [← Finset.sum_mul, hs, one_mul] at hl
  exact (not_lt_of_ge h) hl

lemma blend_subset (w : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (y : Fin 4 → ℝ)
    (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) (S : Finset (Fin 4)) :
    ∑ i ∈ S, y i = ∑ j, w j * ((∑ i ∈ S, z j i : ℤ) : ℝ) := by
  calc
    _ = ∑ i ∈ S, ∑ j, w j * (z j i : ℝ) := Finset.sum_congr rfl (fun i _ => hy i)
    _ = ∑ j, ∑ i ∈ S, w j * (z j i : ℝ) := Finset.sum_comm
    _ = _ := by simp [Finset.mul_sum]

lemma replace_zero (w : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (y : Fin 4 → ℝ)
    (P : (Fin 4 → ℤ) → Prop) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) (hp : ∀ j, 0 < w j → P (z j)) :
    ∃ zz : Fin 4 → Fin 4 → ℤ, (∀ j, P (zz j)) ∧ ∀ i, y i = ∑ j, w j * (zz j i : ℝ) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, 0 < w k := by
    by_contra! h
    have h0 : ∀ k, w k = 0 := fun k => le_antisymm (h k) (hw k)
    simp [h0] at hs
  refine ⟨fun j => if 0 < w j then z j else z k, ?_, ?_⟩
  · intro j
    change P (if 0 < w j then z j else z k)
    split_ifs with h
    · exact hp _ h
    · exact hp _ hk
  · intro i
    rw [hy i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 0 < w j
    · simp [h]
    · have h0 : w j = 0 := le_antisymm (le_of_not_gt h) (hw j)
      simp [h0]

def star (u : Finset (Fin 4) → ℤ) (i : Fin 4) : ℤ :=
  (Finset.univ.erase i).sum fun j => u {i,j}

def triangle (u : Finset (Fin 4) → ℤ) (i : Fin 4) : ℤ :=
  (Finset.univ.erase i).sum fun j => u (({i,j} : Finset (Fin 4))ᶜ)

lemma star_vals (u : Finset (Fin 4) → ℤ) (i : Fin 4) :
    star u i = ![u ({0,1} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)), u ({0,1} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)), u ({0,2} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4)), u ({0,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))] i := by
  fin_cases i
  · change (Finset.univ.erase (0 : Fin 4)).sum (fun j => u {0,j}) = u ({0,1} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals ring
  · change (Finset.univ.erase (1 : Fin 4)).sum (fun j => u {1,j}) = u ({0,1} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({1,0} : Finset (Fin 4)) = {0,1} by decide]
    all_goals ring
  · change (Finset.univ.erase (2 : Fin 4)).sum (fun j => u {2,j}) = u ({0,2} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({2,0} : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show ({2,1} : Finset (Fin 4)) = {1,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (3 : Fin 4)).sum (fun j => u {3,j}) = u ({0,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({2,3} : Finset (Fin 4))
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show ({3,0} : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show ({3,1} : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show ({3,2} : Finset (Fin 4)) = {2,3} by decide]
    all_goals ring

lemma triangle_vals (u : Finset (Fin 4) → ℤ) (i : Fin 4) :
    triangle u i = ![u ({2,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4)), u ({2,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)), u ({1,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4)), u ({1,2} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))] i := by
  fin_cases i
  · change (Finset.univ.erase (0 : Fin 4)).sum (fun j => u (({0,j} : Finset (Fin 4))ᶜ)) = u ({2,3} : Finset (Fin 4)) + u ({1,3} : Finset (Fin 4)) + u ({1,2} : Finset (Fin 4))
    rw [show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({0,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {2,3} by decide]
    all_goals try rw [show (({0,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show (({0,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,2} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 0) = {2,3} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 0) = {1,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 0) = {1,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (1 : Fin 4)).sum (fun j => u (({1,j} : Finset (Fin 4))ᶜ)) = u ({2,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4))
    rw [show (Finset.univ.erase (1 : Fin 4)) = {0,2,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({1,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {2,3} by decide]
    all_goals try rw [show (({1,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show (({1,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 1) = {2,3} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 1) = {0,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 1) = {0,2} by decide]
    all_goals ring
  · change (Finset.univ.erase (2 : Fin 4)).sum (fun j => u (({2,j} : Finset (Fin 4))ᶜ)) = u ({1,3} : Finset (Fin 4)) + u ({0,3} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))
    rw [show (Finset.univ.erase (2 : Fin 4)) = {0,1,3} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({2,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,3} by decide]
    all_goals try rw [show (({2,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,3} by decide]
    all_goals try rw [show (({2,3} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,1} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 2) = {1,3} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 2) = {0,3} by decide]
    all_goals try rw [show (({3} : Finset (Fin 4))ᶜ.erase 2) = {0,1} by decide]
    all_goals ring
  · change (Finset.univ.erase (3 : Fin 4)).sum (fun j => u (({3,j} : Finset (Fin 4))ᶜ)) = u ({1,2} : Finset (Fin 4)) + u ({0,2} : Finset (Fin 4)) + u ({0,1} : Finset (Fin 4))
    rw [show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
    norm_num [Finset.sum_insert]
    all_goals try rw [show (({3,0} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {1,2} by decide]
    all_goals try rw [show (({3,1} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,2} by decide]
    all_goals try rw [show (({3,2} : Finset (Fin 4))ᶜ : Finset (Fin 4)) = {0,1} by decide]
    all_goals try rw [show (({0} : Finset (Fin 4))ᶜ.erase 3) = {1,2} by decide]
    all_goals try rw [show (({1} : Finset (Fin 4))ᶜ.erase 3) = {0,2} by decide]
    all_goals try rw [show (({2} : Finset (Fin 4))ᶜ.erase 3) = {0,1} by decide]
    all_goals ring

lemma star_id (z : Fin 4 → ℤ) (i : Fin 4) :
    star (fun S => ∑ k ∈ S, z k) i = 2 * z i + ∑ k, z k := by
  rw [star_vals]
  fin_cases i <;> norm_num [Fin.sum_univ_four] <;> ring

lemma triangle_id (z : Fin 4 → ℤ) (i : Fin 4) :
    triangle (fun S => ∑ k ∈ S, z k) i = 2 * ((∑ k, z k) - z i) := by
  rw [triangle_vals]
  fin_cases i <;> norm_num [Fin.sum_univ_four] <;> ring

lemma blend_ge (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (l : ℤ) (ha : ∀ j, l ≤ a j) :
    (l : ℝ) ≤ ∑ j, w j * (a j : ℝ) := by
  calc
    _ = ∑ j, w j * (l : ℝ) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by exact_mod_cast ha j) (hw j))

lemma protect_lo (w : Fin 4 → ℝ) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (a : Fin 4 → ℤ) (l : ℤ) (h : (l : ℝ) ≤ ∑ j, w j * (a j : ℝ))
    (width : ∀ j k, a j ≤ a k + 1) (j : Fin 4) (hj : 0 < w j) : l ≤ a j := by
  have hm : ∑ k, w k * ((-a k : ℤ) : ℝ) ≤ ((-l : ℤ) : ℝ) := by
    simpa only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using h
  have hn : ∀ j k, -a j ≤ -a k + 1 := fun j k => by have := width k j; omega
  have hz := blend_protect w hw hs (fun k => -a k) (-l) hm hn j hj
  change -a j ≤ -l at hz
  omega

lemma integer_round (T : ℤ) (u : Finset (Fin 4) → ℤ) (z : Fin 4 → ℤ)
    (hT : ∑ i, z i = T) (hS : ∀ S, (∑ i ∈ S, z i) ≤ u S) (i : Fin 4) :
    z i ≤ (star u i - T) / 2 ∧ T - z i ≤ triangle u i / 2 := by
  have h1 : star (fun S => ∑ k ∈ S, z k) i ≤ star u i :=
    Finset.sum_le_sum (fun j _ => hS {i,j})
  have h2 : triangle (fun S => ∑ k ∈ S, z k) i ≤ triangle u i :=
    Finset.sum_le_sum (fun j _ => hS (({i,j} : Finset (Fin 4))ᶜ))
  rw [star_id, hT] at h1
  rw [triangle_id, hT] at h2
  omega

lemma good_pair (T : ℤ) (u : Finset (Fin 4) → ℤ) (a : Fin 4 → ℤ)
    (b : Finset (Fin 4) → ℤ) (hb : ∀ S, b S = u S - ∑ i ∈ S, a i)
    (hT : T = (∑ i, a i) + 2)
    (hs : ∀ i, T + 2 * (a i + 1) ≤ star u i)
    (ht : ∀ i, 2 * (T - a i) ≤ triangle u i) :
    (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2}) := by
  have s0 := hs 0
  have s1 := hs 1
  have s2 := hs 2
  have s3 := hs 3
  have t0 := ht 0
  have t1 := ht 1
  have t2 := ht 2
  have t3 := ht 3
  norm_num [star_vals, triangle_vals, Fin.sum_univ_four, hb] at s0 s1 s2 s3 t0 t1 t2 t3 hT ⊢
  omega

def Geometry : Prop :=
  ∀ (m : ℤ) (r : Fin 4 → ℝ) (b : Finset (Fin 4) → ℤ),
    (∀ i, 0 ≤ r i ∧ r i < 1) → (∑ i, r i = (m : ℝ)) →
    (m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2})) →
    ∃ (v : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ∑ i, v j i = m) ∧ (∀ j i, 0 ≤ v j i ∧ v j i ≤ 1) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      (∀ i, r i = ∑ j, w j * (v j i : ℝ)) ∧
      (∀ S : Finset (Fin 4), (∀ j k, (∑ i ∈ S, v j i) ≤ (∑ i ∈ S, v k i) + 1) ∨
                            (∀ j, (∑ i ∈ S, v j i) ≤ b S))

lemma integer_hull (geo : Geometry) (T : ℤ) (u : Finset (Fin 4) → ℤ)
    (lo hi : Fin 4 → ℤ) (y : Fin 4 → ℝ) (hy : ∑ i, y i = (T : ℝ))
    (hS : ∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ))
    (hbox : ∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ))
    (hcut : ∀ i, y i ≤ (((star u i - T) / 2 : ℤ) : ℝ) ∧
                  (T : ℝ) - y i ≤ ((triangle u i / 2 : ℤ) : ℝ)) :
    ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, ((∑ i, z j i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z j i) ≤ u S) ∧
        ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ i, y i = ∑ j, w j * (z j i : ℝ) := by
  classical
  let a : Fin 4 → ℤ := fun i => ⌊y i⌋
  let r : Fin 4 → ℝ := fun i => y i - (a i : ℝ)
  let m : ℤ := T - ∑ i, a i
  let b : Finset (Fin 4) → ℤ := fun S => u S - ∑ i ∈ S, a i
  have hr : ∀ i, 0 ≤ r i ∧ r i < 1 := by
    intro i
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hm : ∑ i, r i = (m : ℝ) := by simp [r, m, Finset.sum_sub_distrib, hy]
  have good : m = 2 → (∀ i, 0 < r i) →
      (2 ≤ b {0,1} ∧ 2 ≤ b {2,3}) ∨ (2 ≤ b {0,2} ∧ 2 ≤ b {1,3}) ∨
      (2 ≤ b {0,3} ∧ 2 ≤ b {1,2}) := by
    intro hm2 hp
    apply good_pair T u a b (fun _ => rfl) (by dsimp [m] at hm2; omega)
    · intro i
      have hpos := hp i
      change 0 < y i - (a i : ℝ) at hpos
      have hh : (a i : ℝ) < (((star u i - T) / 2 : ℤ) : ℝ) := by linarith [(hcut i).1]
      have hh' : a i < (star u i - T) / 2 := by exact_mod_cast hh
      omega
    · intro i
      have hl : y i < (a i : ℝ) + 1 := Int.lt_floor_add_one _
      have hh : ((T - a i - 1 : ℤ) : ℝ) < ((triangle u i / 2 : ℤ) : ℝ) := by
        push_cast
        linarith [(hcut i).2]
      have hh' : T - a i - 1 < triangle u i / 2 := by exact_mod_cast hh
      omega
  obtain ⟨v, w, hv, hv01, hw, hws, hvr, hwidth⟩ := geo m r b hr hm good
  let z : Fin 4 → Fin 4 → ℤ := fun j i => a i + v j i
  have hyz (i : Fin 4) : y i = ∑ j, w j * (z j i : ℝ) := by
    calc
      _ = (a i : ℝ) + r i := by dsimp [r]; ring
      _ = (∑ j, w j) * (a i : ℝ) + ∑ j, w j * (v j i : ℝ) := by rw [hws, one_mul, ← hvr i]
      _ = _ := by simp [z, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  let P : (Fin 4 → ℤ) → Prop := fun t =>
    ((∑ i, t i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, t i) ≤ u S) ∧
      ∀ i, lo i ≤ t i ∧ t i ≤ hi i
  have valid (j : Fin 4) (hj : 0 < w j) : P (z j) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [z, Finset.sum_add_distrib, hv j, m]
    · intro S
      rcases hwidth S with narrow | bounded
      · apply blend_protect w hw hws (fun k => ∑ i ∈ S, z k i) (u S) _ _ j hj
        · rw [← blend_subset w z y hyz S]
          exact hS S
        · intro l k
          have hd := narrow l k
          simp only [z, Finset.sum_add_distrib]
          omega
      · have hb := bounded j
        dsimp [b] at hb
        simp only [z, Finset.sum_add_distrib]
        omega
    · intro i
      have narrow : ∀ p q, z p i ≤ z q i + 1 := by
        intro p q
        have hp := (hv01 p i).2
        have hq := (hv01 q i).1
        dsimp [z]
        omega
      have low := (hbox i).1
      have high := (hbox i).2
      rw [hyz i] at low high
      exact ⟨protect_lo w hw hws (fun k => z k i) (lo i) low narrow j hj,
        blend_protect w hw hws (fun k => z k i) (hi i) high narrow j hj⟩
  obtain ⟨zz, hzz, hyzz⟩ := replace_zero w z y P hw hws hyz valid
  exact ⟨zz, w, hzz, hw, hws, hyzz⟩

lemma hull_bounds (T : ℤ) (u : Finset (Fin 4) → ℤ) (lo hi : Fin 4 → ℤ)
    (y : Fin 4 → ℝ) (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ)
    (hz : ∀ j, ((∑ i, z j i = T) ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z j i) ≤ u S) ∧
      ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i)
    (hw : ∀ j, 0 ≤ w j) (hws : ∑ j, w j = 1) (hy : ∀ i, y i = ∑ j, w j * (z j i : ℝ)) :
    (∑ i, y i = (T : ℝ)) ∧ (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
    (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
    (∀ i, y i ≤ (((star u i - T) / 2 : ℤ) : ℝ) ∧
      (T : ℝ) - y i ≤ ((triangle u i / 2 : ℤ) : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blend_subset w z y hy Finset.univ]
    simp_rw [(hz _).1.1]
    rw [← Finset.sum_mul, hws, one_mul]
  · intro S
    rw [blend_subset w z y hy S]
    exact blend_le w hw hws _ _ (fun j => (hz j).1.2 S)
  · intro i
    rw [hy i]
    exact ⟨blend_ge w hw hws _ _ (fun j => ((hz j).2 i).1),
      blend_le w hw hws _ _ (fun j => ((hz j).2 i).2)⟩
  · intro i
    have bounds (j : Fin 4) := integer_round T u (z j) (hz j).1.1 (hz j).1.2 i
    have hlow := blend_le w hw hws (fun j => T - z j i) (triangle u i / 2) (fun j => (bounds j).2)
    have hx : ∑ j, w j * ((T - z j i : ℤ) : ℝ) = (T : ℝ) - y i := by
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul, ← hy i]
    rw [hx] at hlow
    exact ⟨by rw [hy i]; exact blend_le w hw hws _ _ (fun j => (bounds j).1), hlow⟩

end PEqualNP.Outside.L_pcx_608

open PEqualNP.Outside.L_pcx_608 in
theorem PEqualNP.Outside.L_pcx_608 :
∀ (T : ℤ) (u : Finset (Fin 4) → ℤ),
  let realizes := fun z : Fin 4 → ℤ =>
    (∑ i, z i) = T ∧ ∀ S : Finset (Fin 4), (∑ i ∈ S, z i) ≤ u S
  let star := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u ({i,j} : Finset (Fin 4)))
  let triangle := fun i : Fin 4 => (Finset.univ.erase i).sum (fun j => u (({i,j} : Finset (Fin 4))ᶜ))
  ∀ lo hi : Fin 4 → ℤ, ∀ y : Fin 4 → ℝ,
    ((∑ i, y i) = (T : ℝ) ∧
     (∀ S : Finset (Fin 4), (∑ i ∈ S, y i) ≤ (u S : ℝ)) ∧
     (∀ i, (lo i : ℝ) ≤ y i ∧ y i ≤ (hi i : ℝ)) ∧
     (∀ i, y i ≤ (((star i - T) / 2 : ℤ) : ℝ) ∧
       (T : ℝ) - y i ≤ ((triangle i / 2 : ℤ) : ℝ))) ↔
    ∃ (z : Fin 4 → Fin 4 → ℤ) (w : Fin 4 → ℝ),
      (∀ j, realizes (z j) ∧ ∀ i, lo i ≤ z j i ∧ z j i ≤ hi i) ∧
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      ∀ i, y i = ∑ j, w j * (z j i : ℝ) := by
  intro T u
  dsimp only
  intro lo hi y
  constructor
  · rintro ⟨hy, hS, hb, hc⟩
    exact integer_hull geom T u lo hi y hy hS hb hc
  · rintro ⟨z, w, hz, hw, hws, hy⟩
    exact hull_bounds T u lo hi y z w hz hw hws hy
