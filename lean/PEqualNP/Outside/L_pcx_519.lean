import Mathlib

namespace PEqualNP.Outside.L_pcx_519

section Extrema519


def legalGraph {n : Nat} (X : Finset (Fin n × Fin n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, (i, j) ∈ X ↔ p i = j

def signed {n : Nat} (P X : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  (X \ P) ∪ (P \ X)

theorem signed_mem_of_mem {n : Nat} {P X : Finset (Fin n × Fin n)}
    {z : Fin n × Fin n} (hz : z ∈ P) : z ∈ signed P X ↔ z ∉ X := by
  simp [signed, hz]

theorem signed_mem_of_not_mem {n : Nat} {P X : Finset (Fin n × Fin n)}
    {z : Fin n × Fin n} (hz : z ∉ P) : z ∈ signed P X ↔ z ∈ X := by
  simp [signed, hz]

theorem signed_meet {n : Nat} (P X Y : Finset (Fin n × Fin n)) :
    signed P (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) = signed P X ∩ signed P Y := by
  classical
  apply Finset.ext
  intro z
  by_cases hz : z ∈ P <;>
    simp only [signed, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto

theorem signed_join {n : Nat} (P X Y : Finset (Fin n × Fin n)) :
    signed P (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) = signed P X ∪ signed P Y := by
  classical
  apply Finset.ext
  intro z
  by_cases hz : z ∈ P <;>
    simp only [signed, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] <;> tauto

theorem signed_extrema {n : Nat} (P : Finset (Fin n × Fin n))
    (F : Finset (Finset (Fin n × Fin n))) (hne : F.Nonempty)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) :
    ∃ L U, L ∈ F ∧ U ∈ F ∧ ∀ X ∈ F,
      signed P L ⊆ signed P X ∧ signed P X ⊆ signed P U := by
  classical
  obtain ⟨A, hA⟩ := hne
  have aux (S : Finset (Finset (Fin n × Fin n))) : S ⊆ F →
      ∃ L U, L ∈ F ∧ U ∈ F ∧ ∀ X ∈ S,
        signed P L ⊆ signed P X ∧ signed P X ⊆ signed P U := by
    induction S using Finset.induction_on with
    | empty =>
        intro _
        refine ⟨A, A, hA, hA, ?_⟩
        simp
    | @insert Y S _ ih =>
        intro hSF
        have hY : Y ∈ F := hSF (Finset.mem_insert_self Y S)
        obtain ⟨L, U, hL, hU, hb⟩ := ih ((Finset.subset_insert Y S).trans hSF)
        refine ⟨_, _, (hclosed L hL Y hY).1, (hclosed U hU Y hY).2, ?_⟩
        intro X hX
        rw [signed_meet, signed_join]
        rcases Finset.mem_insert.mp hX with rfl | hXS
        · exact ⟨Finset.inter_subset_right, Finset.subset_union_right⟩
        · exact ⟨Finset.inter_subset_left.trans (hb X hXS).1,
            (hb X hXS).2.trans Finset.subset_union_left⟩
  exact aux F (Finset.Subset.refl F)

theorem legal_row_extrema {n : Nat} {P L U X : Finset (Fin n × Fin n)}
    {pL pU pX : Equiv.Perm (Fin n)}
    (hL : legalGraph L pL) (hU : legalGraph U pU) (hX : legalGraph X pX)
    (hLX : signed P L ⊆ signed P X) (hXU : signed P X ⊆ signed P U)
    (i : Fin n) : pX i = pL i ∨ pX i = pU i := by
  have hx : (i, pX i) ∈ X := (hX i (pX i)).mpr rfl
  by_cases hp : (i, pX i) ∈ P
  · left
    by_contra hne
    have hnL : (i, pX i) ∉ L := fun h => hne ((hL i (pX i)).mp h).symm
    have hsL := (signed_mem_of_mem hp).mpr hnL
    exact (signed_mem_of_mem hp).mp (hLX hsL) hx
  · right
    have hsX := (signed_mem_of_not_mem hp).mpr hx
    have hu := (signed_mem_of_not_mem hp).mp (hXU hsX)
    exact ((hU i (pX i)).mp hu).symm

end Extrema519

section Orbits519


open Function Equiv.Perm
open scoped Classical

variable {n : ℕ}

-- Minimum representatives and iterate slots adapted from L_pcx_386.lean
-- at 182fcef880fbbe6502ee334421e1c89ff848eada.
abbrev Root (τ : Equiv.Perm (Fin n)) := {r : Fin n // ∀ s, τ.SameCycle r s → r ≤ s}

abbrev Cycle (τ : Equiv.Perm (Fin n)) := {r : Root τ // τ r.val ≠ r.val}

abbrev RowSlot (τ : Equiv.Perm (Fin n)) := Σ r : Cycle τ, Fin (minimalPeriod τ r.val.val)

lemma periodPos (τ : Equiv.Perm (Fin n)) (i : Fin n) : 0 < minimalPeriod τ i :=
  minimalPeriod_pos_of_mem_periodicPts (τ.injective.mem_periodicPts i)

lemma cycleIff (τ : Equiv.Perm (Fin n)) (r s : Fin n) :
    τ.SameCycle r s ↔ ∃ j < minimalPeriod τ r, (τ^[j]) r = s := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hk
    exact ⟨k % minimalPeriod τ r, Nat.mod_lt _ (periodPos τ r), iterate_mod_minimalPeriod_eq.trans hk⟩
  · rintro ⟨j, -, rfl⟩
    rw [← Equiv.Perm.coe_pow]
    exact (SameCycle.refl τ r).pow_right

lemma existsRoot (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ r : Root τ, τ.SameCycle r.val i := by
  classical
  let O := Finset.univ.filter (fun r => τ.SameCycle r i)
  have hO : O.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SameCycle.refl τ i⟩⟩
  let r := O.min' hO
  have hr : τ.SameCycle r i := (Finset.mem_filter.mp (O.min'_mem hO)).2
  refine ⟨⟨r, ?_⟩, hr⟩
  intro s hs
  exact O.min'_le s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm.trans hr⟩)

lemma cycle_unique {τ : Equiv.Perm (Fin n)} {r s : Cycle τ} {i : Fin n}
    (hr : τ.SameCycle r.val.val i) (hs : τ.SameCycle s.val.val i) : r = s := by
  have hrs := hr.trans hs.symm
  exact Subtype.ext (Subtype.ext ((r.val.property _ hrs).antisymm (s.val.property _ hrs.symm)))

lemma exists_cycle {τ : Equiv.Perm (Fin n)} {i : Fin n} (hi : τ i ≠ i) :
    ∃ r : Cycle τ, τ.SameCycle r.val.val i := by
  obtain ⟨r, hr⟩ := existsRoot τ i
  exact ⟨⟨r, fun e => hi (hr.apply_eq_self_iff.mp e)⟩, hr⟩

noncomputable def rowSlot (τ : Equiv.Perm (Fin n)) : RowSlot τ ↪ Fin n where
  toFun a := (τ^[a.2.val]) a.1.val.val
  inj' := by
    rintro ⟨r, j⟩ ⟨s, k⟩ h
    have h1 : τ.SameCycle r.val.val ((τ^[j.val]) r.val.val) := (cycleIff τ _ _).2 ⟨_, j.isLt, rfl⟩
    have h2 : τ.SameCycle s.val.val ((τ^[k.val]) s.val.val) := (cycleIff τ _ _).2 ⟨_, k.isLt, rfl⟩
    change (τ^[j.val]) r.val.val = (τ^[k.val]) s.val.val at h
    rw [h] at h1
    have hrs := cycle_unique h1 h2
    subst s
    have hjk : j = k := Fin.ext
      ((iterate_eq_iterate_iff_of_lt_minimalPeriod j.isLt k.isLt).mp h)
    subst k
    rfl

lemma two_le_period (τ : Equiv.Perm (Fin n)) (r : Cycle τ) :
    2 ≤ minimalPeriod τ r.val.val := by
  have hp := periodPos τ r.val.val
  have hn : minimalPeriod τ r.val.val ≠ 1 := by
    intro h
    exact r.property (minimalPeriod_eq_one_iff_isFixedPt.mp h)
  omega

noncomputable def longCycles (τ : Equiv.Perm (Fin n)) : Finset (Cycle τ) := by
  classical
  exact Finset.univ.filter (fun r => 2 < minimalPeriod τ r.val.val)

lemma long_bound (τ : Equiv.Perm (Fin n)) :
    2 * Fintype.card (Cycle τ) + (longCycles τ).card ≤ n := by
  classical
  have hsize := Fintype.card_le_of_injective (rowSlot τ) (rowSlot τ).injective
  simp only [RowSlot, Fintype.card_sigma, Fintype.card_fin] at hsize
  calc
    2 * Fintype.card (Cycle τ) + (longCycles τ).card =
        ∑ r : Cycle τ, (2 + if 2 < minimalPeriod τ r.val.val then 1 else 0) := by
      simp [Finset.sum_add_distrib, longCycles, Nat.mul_comm]
    _ ≤ ∑ r : Cycle τ, minimalPeriod τ r.val.val := by
      apply Finset.sum_le_sum
      intro r _
      have h := two_le_period τ r
      split <;> omega
    _ ≤ n := hsize

noncomputable def rowVal (τ : Equiv.Perm (Fin n)) (b : Cycle τ → Bool) (i : Fin n) : Fin n := by
  classical
  exact if ∃ c : Cycle τ, τ.SameCycle c.val.val i ∧ b c = true then τ i else i

lemma rowVal_of_cycle {τ : Equiv.Perm (Fin n)} {b : Cycle τ → Bool}
    {c : Cycle τ} {i : Fin n} (hc : τ.SameCycle c.val.val i) :
    rowVal τ b i = if b c then τ i else i := by
  classical
  have he : (∃ d : Cycle τ, τ.SameCycle d.val.val i ∧ b d = true) ↔ b c = true := by
    constructor
    · rintro ⟨d, hd, hb⟩
      rwa [cycle_unique hd hc] at hb
    · exact fun hb => ⟨c, hc, hb⟩
  simp [rowVal, he]

lemma rowVal_of_fixed {τ : Equiv.Perm (Fin n)} (b : Cycle τ → Bool) {i : Fin n}
    (hi : τ i = i) : rowVal τ b i = i := by
  classical
  simp [rowVal, hi]

lemma choose_constant_cycle {τ ρ : Equiv.Perm (Fin n)}
    (hρ : ∀ i, ρ i = i ∨ ρ i = τ i) {x y : Fin n} (hxy : τ.SameCycle x y) :
    ρ x = τ x ↔ ρ y = τ y := by
  have step : ∀ i, ρ i = τ i → ρ (τ i) = τ (τ i) := by
    intro i hi
    rcases hρ (τ i) with h | h
    · have e : i = τ i := ρ.injective (hi.trans h.symm)
      exact h.trans (congrArg τ e)
    · exact h
  have forward : ∀ i j, τ.SameCycle i j → ρ i = τ i → ρ j = τ j := by
    intro i j hs hi
    obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hm
    rw [← hm]
    clear hm
    induction m with
    | zero => exact hi
    | succ m ih => rw [Function.iterate_succ_apply']; exact step _ ih
  exact ⟨forward x y hxy, forward y x hxy.symm⟩

noncomputable def orbitWord (τ ρ : Equiv.Perm (Fin n)) (c : Cycle τ) : Bool :=
  decide (ρ c.val.val = τ c.val.val)

lemma rowVal_orbitWord {τ ρ : Equiv.Perm (Fin n)} (hρ : ∀ i, ρ i = i ∨ ρ i = τ i) (i : Fin n) :
    rowVal τ (orbitWord τ ρ) i = ρ i := by
  by_cases hi : τ i = i
  · rw [rowVal_of_fixed _ hi]
    exact (show ρ i = i by simpa only [hi, or_self] using hρ i).symm
  · obtain ⟨c, hc⟩ := exists_cycle hi
    rw [rowVal_of_cycle hc]
    by_cases hb : ρ i = τ i
    · simp [orbitWord, (choose_constant_cycle hρ hc).mpr hb, hb]
    · have hl : ρ i = i := (hρ i).resolve_right hb
      have hn : ρ c.val.val ≠ τ c.val.val := fun e => hb ((choose_constant_cycle hρ hc).mp e)
      simp [orbitWord, hn, hl]

noncomputable def wordGraph (p τ : Equiv.Perm (Fin n)) (b : Cycle τ → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => p (rowVal τ b ij.1) = ij.2)

lemma mem_wordGraph {p τ : Equiv.Perm (Fin n)} {b : Cycle τ → Bool} {i j : Fin n} :
    (i,j) ∈ wordGraph p τ b ↔ p (rowVal τ b i) = j := by
  simp [wordGraph]

lemma wordGraph_injective (p τ : Equiv.Perm (Fin n)) : Function.Injective (wordGraph p τ) := by
  intro b d h
  funext c
  have hc := SameCycle.refl τ c.val.val
  have hm : (c.val.val, p (rowVal τ b c.val.val)) ∈ wordGraph p τ d := by
    rw [← h]
    exact mem_wordGraph.mpr rfl
  have he := p.injective (mem_wordGraph.mp hm)
  rw [rowVal_of_cycle hc, rowVal_of_cycle hc] at he
  cases hb : b c <;> cases hd : d c
  · rfl
  · exact (c.property (by simpa [hb, hd] using he)).elim
  · exact (c.property (by simpa [hb, hd] using he.symm)).elim
  · rfl

end Orbits519

section Slices519


variable {C : Type*} [Fintype C]

lemma mem_iff_implications (A : Finset (C → Bool))
    (hfalse : (fun _ => false) ∈ A) (htrue : (fun _ => true) ∈ A)
    (hand : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x && v x) ∈ A)
    (hor : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x || v x) ∈ A)
    (b : C → Bool) :
    b ∈ A ↔ ∀ x y, (∀ w ∈ A, w x = true → w y = true) → b x = true → b y = true := by
  classical
  refine ⟨fun hb x y h => h b hb, ?_⟩
  intro hb
  have meet : ∀ S : Finset (C → Bool), (∀ u ∈ S, u ∈ A) →
      ∃ m ∈ A, ∀ y, m y = true ↔ ∀ u ∈ S, u y = true := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨_, htrue, by simp⟩
    | @insert u S _ ih =>
      intro hS
      obtain ⟨m, hm, hmem⟩ := ih (fun v hv => hS v (Finset.mem_insert_of_mem hv))
      refine ⟨(fun y => u y && m y), hand u (hS u (Finset.mem_insert_self _ _)) m hm, ?_⟩
      intro y
      change (u y && m y) = true ↔ _
      rw [Bool.and_eq_true_iff, hmem y]
      constructor
      · rintro ⟨hu, h⟩ v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hu
        · exact h v hv
      · intro h
        exact ⟨h u (Finset.mem_insert_self _ _),
          fun v hv => h v (Finset.mem_insert_of_mem hv)⟩
  have gen : ∀ x : C, ∃ m ∈ A, ∀ y,
      m y = true ↔ ∀ u ∈ A, u x = true → u y = true := by
    intro x
    obtain ⟨m, hm, hmem⟩ := meet (A.filter fun u => u x = true)
      (fun u hu => (Finset.mem_filter.mp hu).1)
    refine ⟨m, hm, fun y => (hmem y).trans ?_⟩
    simp only [Finset.mem_filter, and_imp]
  choose f hf hgen using gen
  have join : ∀ S : Finset C, ∃ m ∈ A, ∀ y,
      m y = true ↔ ∃ x ∈ S, f x y = true := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, hfalse, by simp⟩
    | @insert x S _ ih =>
      obtain ⟨m, hm, hmem⟩ := ih
      refine ⟨(fun y => f x y || m y), hor (f x) (hf x) m hm, ?_⟩
      intro y
      change (f x y || m y) = true ↔ _
      rw [Bool.or_eq_true_iff, hmem y]
      constructor
      · rintro (h | ⟨z, hz, h⟩)
        · exact ⟨x, Finset.mem_insert_self _ _, h⟩
        · exact ⟨z, Finset.mem_insert_of_mem hz, h⟩
      · rintro ⟨z, hz, h⟩
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Or.inl h
        · exact Or.inr ⟨z, hz, h⟩
  obtain ⟨m, hm, hmem⟩ := join (Finset.univ.filter fun x => b x = true)
  have heq : m = b := by
    funext y
    have hi : m y = true ↔ b y = true := by
      rw [hmem y]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact hb x y ((hgen x y).mp hxy) (Finset.mem_filter.mp hx).2
      · intro hy
        exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩,
          (hgen y y).mpr (fun _ _ h => h)⟩
    exact Bool.eq_iff_iff.mpr hi
  exact heq ▸ hm

def flipAt [DecidableEq C] (b : C → Bool) (x : C) : C → Bool :=
  Function.update b x (!b x)

lemma flipAt_apply_self [DecidableEq C] (b : C → Bool) (x : C) :
    flipAt b x x = !b x := by
  simp [flipAt]

lemma flipAt_apply_of_ne [DecidableEq C] (b : C → Bool) {x y : C} (h : y ≠ x) :
    flipAt b x y = b y := by
  simp [flipAt, h]

lemma flipAt_apply_eq_of_ne [DecidableEq C] {b w : C → Bool} {x : C}
    (h : w x ≠ b x) : flipAt b x x = w x := by
  rw [flipAt_apply_self]
  revert h
  cases w x <;> cases b x <;> simp

lemma fiber_product [DecidableEq C] (A : Finset (C → Bool))
    (hfalse : (fun _ => false) ∈ A) (htrue : (fun _ => true) ∈ A)
    (hand : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x && v x) ∈ A)
    (hor : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x || v x) ∈ A)
    (D : Finset C)
    (hD : ∀ x y, x ≠ y → (∀ u ∈ A, u x = true → u y = true) → x ∈ D ∨ y ∈ D)
    (b : C → Bool) (hb : b ∈ A) (w : C → Bool) :
    (w ∈ A ∧ ∀ x ∈ D, w x = b x) ↔
      ∀ x, w x ≠ b x → x ∉ D ∧ flipAt b x ∈ A := by
  constructor
  · rintro ⟨hw, hpin⟩ x hx
    have hxD : x ∉ D := fun h => hx (hpin x h)
    refine ⟨hxD, (mem_iff_implications A hfalse htrue hand hor _).mpr ?_⟩
    intro y z hi hy
    by_cases hyz : y = z
    · exact hyz ▸ hy
    have hcover := hD y z hyz hi
    by_cases hyx : y = x
    · subst y
      have hzD : z ∈ D := hcover.resolve_left hxD
      rw [flipAt_apply_of_ne b (Ne.symm hyz), ← hpin z hzD]
      exact hi w hw ((flipAt_apply_eq_of_ne hx) ▸ hy)
    by_cases hzx : z = x
    · subst z
      have hyD : y ∈ D := hcover.resolve_right hxD
      rw [flipAt_apply_eq_of_ne hx]
      exact hi w hw ((hpin y hyD).symm ▸ ((flipAt_apply_of_ne b hyx) ▸ hy))
    rw [flipAt_apply_of_ne b hzx]
    exact hi b hb ((flipAt_apply_of_ne b hyx) ▸ hy)
  · intro h
    have hpin : ∀ x ∈ D, w x = b x := by
      intro x hx
      by_contra hne
      exact (h x hne).1 hx
    refine ⟨(mem_iff_implications A hfalse htrue hand hor _).mpr ?_, hpin⟩
    intro y z hi hy
    by_cases hyz : y = z
    · exact hyz ▸ hy
    have hcover := hD y z hyz hi
    by_cases hwy : w y = b y
    · by_cases hwz : w z = b z
      · rw [hwz]
        exact hi b hb (hwy ▸ hy)
      · obtain ⟨_, hf⟩ := h z hwz
        rw [← flipAt_apply_eq_of_ne hwz]
        apply hi _ hf
        rwa [flipAt_apply_of_ne b hyz, ← hwy]
    · obtain ⟨hyD, hf⟩ := h y hwy
      have hzD : z ∈ D := hcover.resolve_left hyD
      rw [hpin z hzD, ← flipAt_apply_of_ne b (Ne.symm hyz)]
      apply hi _ hf
      rwa [flipAt_apply_eq_of_ne hwy]

end Slices519

section Pins519


/-- For an implication `p → q`, the three possible pairs have distinct codes. -/
def pinPairCode : Bool → Bool → Fin 3
  | true, _ => 0
  | false, true => 1
  | false, false => 2

theorem pinPairCode_eq {p q p' q' : Bool}
    (h : p = true → q = true) (h' : p' = true → q' = true)
    (he : pinPairCode p q = pinPairCode p' q') : p = p' ∧ q = q' := by
  cases p <;> cases q <;> cases p' <;> cases q' <;>
    simp_all [pinPairCode, Fin.ext_iff]

def pinClearPair {C : Type*} [DecidableEq C] (x y : C) (b : C → Bool) (z : C) : Bool :=
  if z = x ∨ z = y then false else b z

theorem pin_card_image_clear {C : Type*} [DecidableEq C] [DecidableEq (C → Bool)]
    (A : Finset (C → Bool)) (x y : C)
    (h : ∀ b ∈ A, b x = true → b y = true) :
    A.card ≤ 3 * (A.image (pinClearPair x y)).card := by
  classical
  let f : ↥A → ↥(A.image (pinClearPair x y)) × Fin 3 := fun b =>
    (⟨pinClearPair x y b.1, Finset.mem_image_of_mem _ b.2⟩, pinPairCode (b.1 x) (b.1 y))
  have hf : Function.Injective f := by
    intro b b' he
    have hc : pinClearPair x y b.1 = pinClearPair x y b'.1 :=
      congrArg Subtype.val (congrArg Prod.fst he)
    have ht : pinPairCode (b.1 x) (b.1 y) = pinPairCode (b'.1 x) (b'.1 y) :=
      congrArg Prod.snd he
    have hbits := pinPairCode_eq (h b.1 b.2) (h b'.1 b'.2) ht
    apply Subtype.ext
    funext z
    by_cases hz : z = x
    · subst z
      exact hbits.1
    by_cases hz' : z = y
    · subst z
      exact hbits.2
    simpa [pinClearPair, hz, hz'] using congrFun hc z
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    Nat.mul_comm _ 3] using Fintype.card_le_of_injective f hf

theorem pin_card_supported {C : Type*} [DecidableEq C] (S : Finset C)
    (A : Finset (C → Bool)) (hs : ∀ b ∈ A, ∀ z ∉ S, b z = false) :
    A.card ≤ 2 ^ S.card := by
  classical
  let f : ↥A → (↥S → Bool) := fun b z => b.1 z.1
  have hf : Function.Injective f := by
    intro b b' he
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ S
    · exact congrFun he ⟨z, hz⟩
    · exact (hs b.1 b.2 z hz).trans (hs b'.1 b'.2 z hz).symm
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using
    Fintype.card_le_of_injective f hf

/-- Greedily delete endpoints of implications outside `B`. At each step,
projecting away both endpoints loses at most a factor of three. -/
theorem pin_greedy_packing {C : Type*} [DecidableEq C]
    (R : C → C → Prop) (B S : Finset C) (A : Finset (C → Bool))
    (hsupport : ∀ b ∈ A, ∀ z ∉ S, b z = false)
    (hR : ∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S, R x y → b x = true → b y = true) :
    ∃ (D : Finset C) (s : Nat), D.card ≤ 2 * s ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y → x ∉ B → y ∉ B → x ∈ D ∨ y ∈ D) ∧
      4 ^ s * A.card ≤ 2 ^ S.card * 3 ^ s := by
  classical
  suffices ∀ m : Nat, ∀ (S : Finset C), S.card = m → ∀ (A : Finset (C → Bool)),
      (∀ b ∈ A, ∀ z ∉ S, b z = false) →
      (∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S, R x y → b x = true → b y = true) →
      ∃ (D : Finset C) (s : Nat), D.card ≤ 2 * s ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → R x y → x ∉ B → y ∉ B → x ∈ D ∨ y ∈ D) ∧
        4 ^ s * A.card ≤ 2 ^ S.card * 3 ^ s from
    this S.card S rfl A hsupport hR
  clear hsupport hR A S
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hm A hsupport hR
    by_cases hedge : ∃ x y : C, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ R x y ∧ x ∉ B ∧ y ∉ B
    · obtain ⟨x, y, hx, hy, hxy, hr, _, _⟩ := hedge
      let S' := (S.erase x).erase y
      let A' := A.image (pinClearPair x y)
      have memS' {z : C} : z ∈ S' ↔ z ≠ y ∧ z ≠ x ∧ z ∈ S := by
        simp only [S', Finset.mem_erase]
      have hsize : S.card = S'.card + 2 := by
        have he₁ := Finset.card_erase_add_one hx
        have he₂ : S'.card + 1 = (S.erase x).card :=
          Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
        omega
      have hkeep {z : C} (hz : z ∈ S') (b : C → Bool) : pinClearPair x y b z = b z := by
        obtain ⟨hzy, hzx, _⟩ := memS'.mp hz
        simp [pinClearPair, hzx, hzy]
      have hs' : ∀ b ∈ A', ∀ z ∉ S', b z = false := by
        intro b hb z hz
        obtain ⟨b₀, hb₀, rfl⟩ :=
          Finset.mem_image.mp (show b ∈ A.image (pinClearPair x y) from hb)
        by_cases he : z = x ∨ z = y
        · simp [pinClearPair, he]
        · rw [pinClearPair, ite_eq_right he]
          exact hsupport b₀ hb₀ z fun hzS =>
            hz (memS'.mpr ⟨fun e => he (.inr e), fun e => he (.inl e), hzS⟩)
      have hr' : ∀ b ∈ A', ∀ u ∈ S', ∀ v ∈ S', R u v → b u = true → b v = true := by
        intro b hb u hu v hv huv hbu
        obtain ⟨b₀, hb₀, rfl⟩ :=
          Finset.mem_image.mp (show b ∈ A.image (pinClearPair x y) from hb)
        rw [hkeep hu b₀] at hbu
        rw [hkeep hv b₀]
        exact hR b₀ hb₀ u (memS'.mp hu).2.2 v (memS'.mp hv).2.2 huv hbu
      obtain ⟨D, s, hD, hcover, hcount⟩ := ih S'.card (by omega) S' rfl A' hs' hr'
      refine ⟨insert x (insert y D), s + 1, ?_, ?_, ?_⟩
      · have h₁ := Finset.card_insert_le x (insert y D)
        have h₂ := Finset.card_insert_le y D
        omega
      · intro u hu v hv huv huvR huB hvB
        by_cases huE : u = x ∨ u = y
        · exact Or.inl (by rcases huE with rfl | rfl <;> simp)
        by_cases hvE : v = x ∨ v = y
        · exact Or.inr (by rcases hvE with rfl | rfl <;> simp)
        have hu' : u ∈ S' := memS'.mpr ⟨fun e => huE (.inr e), fun e => huE (.inl e), hu⟩
        have hv' : v ∈ S' := memS'.mpr ⟨fun e => hvE (.inr e), fun e => hvE (.inl e), hv⟩
        exact (hcover u hu' v hv' huv huvR huB hvB).imp (by intro h; simp [h])
          (by intro h; simp [h])
      · have hproject : A.card ≤ 3 * A'.card :=
          pin_card_image_clear A x y fun b hb => hR b hb x hx y hy hr
        calc
          4 ^ (s + 1) * A.card ≤ 4 ^ (s + 1) * (3 * A'.card) := Nat.mul_le_mul_left _ hproject
          _ = 4 * 3 * (4 ^ s * A'.card) := by rw [pow_succ]; ac_rfl
          _ ≤ 4 * 3 * (2 ^ S'.card * 3 ^ s) := Nat.mul_le_mul_left _ hcount
          _ = 2 ^ S.card * 3 ^ (s + 1) := by
            rw [hsize, pow_add 2 S'.card 2, pow_succ 3 s, show (2 : Nat) ^ 2 = 4 by decide]
            ac_rfl
    · refine ⟨∅, 0, by simp, ?_, ?_⟩
      · intro x hx y hy hxy hr hxB hyB
        exact (hedge ⟨x, y, hx, hy, hxy, hr, hxB, hyB⟩).elim
      · simpa using pin_card_supported S A hsupport

/-- The exact integer exponent comparison uses `4^5 ≥ 2^2 * 3^5`. -/
theorem pin_packing_exponent (m k c s a : Nat)
    (ha : 2 ^ m ≤ 2 ^ k * a) (hs : 4 ^ s * a ≤ 2 ^ c * 3 ^ s) :
    5 * m + 2 * s ≤ 5 * (k + c) := by
  have hbase : 2 ^ m * 4 ^ s ≤ 2 ^ (k + c) * 3 ^ s := calc
    2 ^ m * 4 ^ s ≤ (2 ^ k * a) * 4 ^ s := Nat.mul_le_mul_right _ ha
    _ = 2 ^ k * (4 ^ s * a) := by ac_rfl
    _ ≤ 2 ^ k * (2 ^ c * 3 ^ s) := Nat.mul_le_mul_left _ hs
    _ = 2 ^ (k + c) * 3 ^ s := by rw [pow_add, Nat.mul_assoc]
  have hfactor : 2 ^ (2 * s) * ((3 : Nat) ^ s) ^ 5 ≤ ((4 : Nat) ^ s) ^ 5 := by
    rw [pow_mul 2 2 s, ← pow_mul' 3 5 s, pow_mul 3 5 s, ← mul_pow,
        ← pow_mul' 4 5 s, pow_mul 4 5 s]
    exact Nat.pow_le_pow_left (by decide) s
  have hp : 2 ^ (5 * m + 2 * s) * ((3 : Nat) ^ s) ^ 5 ≤
      2 ^ (5 * (k + c)) * ((3 : Nat) ^ s) ^ 5 := calc
    _ = ((2 : Nat) ^ m) ^ 5 * (2 ^ (2 * s) * ((3 : Nat) ^ s) ^ 5) := by
      rw [pow_add, pow_mul' 2 5 m, Nat.mul_assoc]
    _ ≤ ((2 : Nat) ^ m) ^ 5 * ((4 : Nat) ^ s) ^ 5 := Nat.mul_le_mul_left _ hfactor
    _ ≤ ((2 : Nat) ^ (k + c)) ^ 5 * ((3 : Nat) ^ s) ^ 5 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hbase 5
    _ = _ := by rw [pow_mul' 2 5 (k + c)]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right hp (by positivity))

theorem exists_bounded_pins {C : Type*} [DecidableEq C] [Fintype C]
    (R : C → C → Prop) (A : Finset (C → Bool)) (B : Finset C) (n k : Nat)
    (hR : ∀ b ∈ A, ∀ x y, R x y → b x = true → b y = true)
    (hsize : 2 * Fintype.card C + B.card ≤ n) (hcount : 2 ^ (n / 2) ≤ 2 ^ k * A.card) :
    ∃ D : Finset C, B ⊆ D ∧ D.card ≤ 5 * k + n % 2 ∧
      ∀ x y, x ≠ y → R x y → x ∈ D ∨ y ∈ D := by
  classical
  obtain ⟨D, s, hD, hcover, hs⟩ := pin_greedy_packing R B Finset.univ A
    (by simp) (fun b hb x _ y _ => hR b hb x y)
  have hs' : 4 ^ s * A.card ≤ 2 ^ Fintype.card C * 3 ^ s := by
    simpa only [Finset.card_univ] using hs
  have hexp := pin_packing_exponent (n / 2) k (Fintype.card C) s A.card hcount hs'
  have hparity := Nat.mod_add_div n 2
  refine ⟨B ∪ D, Finset.subset_union_left, ?_, ?_⟩
  · have hc := Finset.card_union_le B D
    omega
  · intro x y hxy hr
    by_cases hx : x ∈ B
    · exact Or.inl (Finset.mem_union_left D hx)
    by_cases hy : y ∈ B
    · exact Or.inr (Finset.mem_union_left D hy)
    exact (hcover x (Finset.mem_univ _) y (Finset.mem_univ _) hxy hr hx hy).imp
      (Finset.mem_union_right B) (Finset.mem_union_right B)

end Pins519

section Cubes519


open Function Equiv.Perm
open scoped Classical

variable {n : ℕ}

noncomputable def pairRow (τ : Equiv.Perm (Fin n)) (c : Cycle τ) (u : Bool) : Fin n :=
  rowSlot τ ⟨c, ⟨if u then 1 else 0, by
    have hh := two_le_period τ c
    cases u <;> simp <;> omega⟩⟩

lemma pairRow_false (τ : Equiv.Perm (Fin n)) (c : Cycle τ) :
    pairRow τ c false = c.val.val := rfl

lemma pairRow_true (τ : Equiv.Perm (Fin n)) (c : Cycle τ) :
    pairRow τ c true = τ c.val.val := rfl

lemma pairRow_related (τ : Equiv.Perm (Fin n)) (c : Cycle τ) (u : Bool) :
    τ.SameCycle c.val.val (pairRow τ c u) := by
  cases u
  · exact SameCycle.refl τ _
  · exact sameCycle_apply_right.mpr (SameCycle.refl τ _)

lemma pairRow_swap {τ : Equiv.Perm (Fin n)} {c : Cycle τ}
    (h : minimalPeriod τ c.val.val = 2) (u : Bool) :
    τ (pairRow τ c u) = pairRow τ c (!u) := by
  cases u
  · rfl
  · have hh : (τ^[minimalPeriod τ c.val.val]) c.val.val = c.val.val := iterate_minimalPeriod
    rw [h] at hh
    exact hh

lemma pairRow_inj {τ : Equiv.Perm (Fin n)} {c d : Cycle τ} {u v : Bool}
    (h : pairRow τ c u = pairRow τ d v) : c = d ∧ u = v := by
  have hc := pairRow_related τ c u
  rw [h] at hc
  have hcd := cycle_unique hc (pairRow_related τ d v)
  subst d
  refine ⟨rfl, ?_⟩
  cases u <;> cases v <;> simp [pairRow_false, pairRow_true, c.property, Ne.symm c.property] at h ⊢

lemma pairRow_cover {τ : Equiv.Perm (Fin n)} {c : Cycle τ} {i : Fin n}
    (hp : minimalPeriod τ c.val.val = 2) (hi : τ.SameCycle c.val.val i) :
    ∃ u, pairRow τ c u = i := by
  obtain ⟨j, hj, hji⟩ := (cycleIff τ _ _).mp hi
  rw [hp] at hj
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hj' with rfl | rfl
  · exact ⟨false, hji⟩
  · exact ⟨true, hji⟩

noncomputable def pairEmbedding {τ : Equiv.Perm (Fin n)} (E : Finset (Cycle τ)) :
    (Fin E.card × Bool) ↪ Fin n where
  toFun z := pairRow τ (E.equivFin.symm z.1).val z.2
  inj' := by
    rintro ⟨x,u⟩ ⟨y,v⟩ h
    obtain ⟨he, hu⟩ := pairRow_inj h
    exact Prod.ext (E.equivFin.symm.injective (Subtype.ext he)) hu

lemma fiber_cube {p τ : Equiv.Perm (Fin n)} {b : Cycle τ → Bool}
    {σ : Equiv.Perm (Fin n)} (hb : legalGraph (wordGraph p τ b) σ)
    (E : Finset (Cycle τ)) (hshort : ∀ c ∈ E, minimalPeriod τ c.val.val = 2)
    (H : Finset (Finset (Fin n × Fin n)))
    (hH : ∀ X, X ∈ H ↔ ∃ w : Cycle τ → Bool,
      (∀ c, w c ≠ b c → c ∈ E) ∧ X = wordGraph p τ w) :
    ∃ (t : Nat) (σ : Equiv.Perm (Fin n)) (a : (Fin t × Bool) ↪ Fin n),
      ∀ X : Finset (Fin n × Fin n), X ∈ H ↔ ∃ f : Fin t → Bool,
        (∀ i, (∀ z, a z ≠ i) → ∀ j, (i,j) ∈ X ↔ σ i = j) ∧
        ∀ h u j, (a (h,u),j) ∈ X ↔ σ (a (h, if f h then !u else u)) = j := by
  classical
  let e := E.equivFin.symm
  let a := pairEmbedding E
  have hσ : ∀ i, σ i = p (rowVal τ b i) :=
    fun i => (hb i _).mp (mem_wordGraph.mpr rfl)
  have outside : ∀ (w : Cycle τ → Bool), (∀ c, w c ≠ b c → c ∈ E) →
      ∀ i, (∀ z, a z ≠ i) → p (rowVal τ w i) = σ i := by
    intro w hw i hi
    rw [hσ]
    by_cases hfix : τ i = i
    · rw [rowVal_of_fixed _ hfix, rowVal_of_fixed _ hfix]
    obtain ⟨c, hc⟩ := exists_cycle hfix
    rw [rowVal_of_cycle hc, rowVal_of_cycle hc]
    by_cases hcb : w c = b c
    · rw [hcb]
    · have hcE := hw c hcb
      obtain ⟨u, hu⟩ := pairRow_cover (hshort c hcE) hc
      exfalso
      apply hi (e.symm ⟨c,hcE⟩,u)
      change pairRow τ (e (e.symm ⟨c,hcE⟩)).val u = i
      rwa [e.apply_symm_apply]
  have inside : ∀ (w : Cycle τ → Bool) (f : Fin E.card → Bool),
      (∀ h, w (e h).val = if f h then !(b (e h).val) else b (e h).val) →
      ∀ h u, p (rowVal τ w (a (h,u))) = σ (a (h, if f h then !u else u)) := by
    intro w f hw h u
    let c := (e h).val
    rw [hσ]
    change p (rowVal τ w (pairRow τ c u)) =
      p (rowVal τ b (pairRow τ c (if f h then !u else u)))
    rw [rowVal_of_cycle (pairRow_related τ c u), rowVal_of_cycle (pairRow_related τ c _)]
    have hwc : w c = if f h then !b c else b c := hw h
    rw [hwc]
    have hs := hshort c (e h).property
    cases hf : f h <;> cases hb' : b c <;>
      simp [hf, hb', pairRow_swap hs]
  refine ⟨E.card, σ, a, fun X => ?_⟩
  rw [hH]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let f : Fin E.card → Bool := fun h => decide (w (e h).val ≠ b (e h).val)
    have hf : ∀ h, w (e h).val = if f h then !(b (e h).val) else b (e h).val := by
      intro h
      have toggle (x y : Bool) : x = if decide (x ≠ y) then !y else y := by
        cases x <;> cases y <;> simp
      exact toggle _ _
    exact ⟨f, fun i hi j => mem_wordGraph.trans (by rw [outside w hw i hi]),
      fun h u j => mem_wordGraph.trans (by rw [inside w f hf h u])⟩
  · rintro ⟨f, ho, hi⟩
    let w : Cycle τ → Bool := fun c => if hc : c ∈ E then
      if f (e.symm ⟨c,hc⟩) then !b c else b c else b c
    have hw : ∀ c, w c ≠ b c → c ∈ E := by
      intro c hh
      by_contra hn
      exact hh (dif_neg hn)
    have hf : ∀ h, w (e h).val = if f h then !(b (e h).val) else b (e h).val := by
      intro h
      simp [w, (e h).property]
    refine ⟨w, hw, Finset.ext ?_⟩
    rintro ⟨i,j⟩
    by_cases he : ∃ z, a z = i
    · obtain ⟨⟨h,u⟩, rfl⟩ := he
      exact (hi h u j).trans (by rw [mem_wordGraph, inside w f hf h u])
    · have hx : ∀ z, a z ≠ i := fun z hz => he ⟨z,hz⟩
      exact (ho i hx j).trans (by rw [mem_wordGraph, outside w hw i hx])

end Cubes519

section Assemble519


open Function Equiv.Perm
open scoped Classical

variable {n : Nat}

lemma wordGraph_cover {P L U X : Finset (Fin n × Fin n)}
    {p q σ : Equiv.Perm (Fin n)} (hp : legalGraph L p) (hq : legalGraph U q)
    (hσ : legalGraph X σ) (hLX : signed P L ⊆ signed P X) (hXU : signed P X ⊆ signed P U) :
    ∃ b, wordGraph p (q.trans p.symm) b = X := by
  let τ := q.trans p.symm
  let ρ := σ.trans p.symm
  have he : ∀ i, ρ i = i ∨ ρ i = τ i := by
    intro i
    rcases legal_row_extrema hp hq hσ hLX hXU i with h | h
    · left
      exact (congrArg p.symm h).trans (p.symm_apply_apply i)
    · exact Or.inr (congrArg p.symm h)
  refine ⟨orbitWord τ ρ, Finset.ext ?_⟩
  rintro ⟨i,j⟩
  rw [mem_wordGraph, hσ, rowVal_orbitWord he]
  exact iff_of_eq (congrArg (fun x => x = j) (p.apply_symm_apply (σ i)))

lemma wordGraph_bottom {L : Finset (Fin n × Fin n)} {p τ : Equiv.Perm (Fin n)}
    (hp : legalGraph L p) : wordGraph p τ (fun _ => false) = L := by
  apply Finset.ext
  rintro ⟨i,j⟩
  rw [mem_wordGraph, hp]
  simp [rowVal]

lemma wordGraph_top {U : Finset (Fin n × Fin n)} {p q : Equiv.Perm (Fin n)}
    (hq : legalGraph U q) : wordGraph p (q.trans p.symm) (fun _ => true) = U := by
  let τ := q.trans p.symm
  have he : ∀ i, rowVal τ (fun _ => true) i = τ i := by
    intro i
    by_cases hi : τ i = i
    · rw [rowVal_of_fixed _ hi, hi]
    · obtain ⟨c, hc⟩ := exists_cycle hi
      rw [rowVal_of_cycle hc]
      rfl
  apply Finset.ext
  rintro ⟨i,j⟩
  rw [mem_wordGraph, hq, he]
  exact iff_of_eq (congrArg (fun x => x = j) (p.apply_symm_apply (q i)))

lemma signed_word_test {P L U : Finset (Fin n × Fin n)} {p q : Equiv.Perm (Fin n)}
    (hp : legalGraph L p) (hq : legalGraph U q) (hLU : signed P L ⊆ signed P U)
    (b : Cycle (q.trans p.symm) → Bool) (c : Cycle (q.trans p.symm)) :
    (c.val.val, q c.val.val) ∈ signed P (wordGraph p (q.trans p.symm) b) ↔ b c = true := by
  let τ := q.trans p.symm
  let i := c.val.val
  have hτ : p (τ i) = q i := p.apply_symm_apply (q i)
  have hne : p i ≠ q i := fun h => c.property (p.injective (hτ.trans h.symm))
  have hnotP : (i,q i) ∉ P := by
    intro hz
    have hnotL : (i,q i) ∉ L := fun h => hne ((hp i _).mp h)
    exact (signed_mem_of_mem hz).mp (hLU ((signed_mem_of_mem hz).mpr hnotL)) ((hq i _).mpr rfl)
  rw [signed_mem_of_not_mem hnotP, mem_wordGraph, rowVal_of_cycle (SameCycle.refl τ i)]
  cases b c <;> simp [i, hτ, hne]



open scoped Classical

variable {n : Nat}

lemma partition_with_pins (p τ : Equiv.Perm (Fin n))
    (F : Finset (Finset (Fin n × Fin n))) (A : Finset (Cycle τ → Bool))
    (hA : ∀ b, b ∈ A ↔ wordGraph p τ b ∈ F)
    (hcover : ∀ X ∈ F, ∃ b, wordGraph p τ b = X)
    (hlegal : ∀ X ∈ F, ∃ σ, legalGraph X σ)
    (hfalse : (fun _ => false) ∈ A) (htrue : (fun _ => true) ∈ A)
    (hand : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x && v x) ∈ A)
    (hor : ∀ u ∈ A, ∀ v ∈ A, (fun x => u x || v x) ∈ A)
    (D : Finset (Cycle τ)) (hDlong : longCycles τ ⊆ D)
    (hD : ∀ x y, x ≠ y → (∀ u ∈ A, u x = true → u y = true) → x ∈ D ∨ y ∈ D) :
    ∃ (r : Nat) (H : Fin r → Finset (Finset (Fin n × Fin n))),
      r ≤ 2^D.card ∧
      (∀ i, (∃ (t : Nat) (σ : Equiv.Perm (Fin n)) (a : (Fin t × Bool) ↪ Fin n),
        ∀ X : Finset (Fin n × Fin n), X ∈ H i ↔ ∃ b : Fin t → Bool,
          (∀ u, (∀ z, a z ≠ u) → ∀ j, (u,j) ∈ X ↔ σ u = j) ∧
          ∀ h u j, (a (h,u),j) ∈ X ↔ σ (a (h, if b h then !u else u)) = j) ∧ H i ⊆ F) ∧
      ∀ X ∈ F, ∃! i, X ∈ H i := by
  classical
  let restrict : (Cycle τ → Bool) → (D → Bool) := fun b x => b x.val
  let T := A.image restrict
  let e := T.equivFin.symm
  let H := fun i : Fin T.card => (A.filter (fun b => restrict b = (e i).val)).image (wordGraph p τ)
  have hre : ∀ b d : Cycle τ → Bool, restrict b = restrict d ↔ ∀ x ∈ D, b x = d x := by
    intro b d
    exact ⟨fun h x hx => congrFun h ⟨x,hx⟩, fun h => funext fun x => h x.val x.property⟩
  have hr : T.card ≤ 2^D.card := by
    simpa using (Finset.card_le_univ T)
  refine ⟨T.card, H, hr, ?_, ?_⟩
  · intro i
    have hmem : (e i).val ∈ T := (e i).property
    obtain ⟨b, hb, hrb⟩ := Finset.mem_image.mp hmem
    have hbF : wordGraph p τ b ∈ F := (hA b).mp hb
    obtain ⟨σ, hσ⟩ := hlegal _ hbF
    let E := Finset.univ.filter (fun c : Cycle τ => c ∉ D ∧ flipAt b c ∈ A)
    have hshort : ∀ c ∈ E, Function.minimalPeriod τ c.val.val = 2 := by
      intro c hc
      have hnD := ((Finset.mem_filter.mp hc).2).1
      have hle := two_le_period τ c
      by_contra hne
      apply hnD
      apply hDlong
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    refine ⟨fiber_cube hσ E hshort (H i) ?_, ?_⟩
    · intro X
      simp only [H, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
        have he := (fiber_product A hfalse htrue hand hor D hD b hb w).mp
          ⟨hw, (hre w b).mp (hwr.trans hrb.symm)⟩
        exact ⟨w, fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he c hc⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hp := (fiber_product A hfalse htrue hand hor D hD b hb w).mpr
          (fun c hc => (Finset.mem_filter.mp (hw c hc)).2)
        exact ⟨w, ⟨hp.1, ((hre w b).mpr hp.2).trans hrb⟩, rfl⟩
    · intro X hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      exact (hA w).mp (Finset.mem_filter.mp hw).1
  · intro X hx
    obtain ⟨b, rfl⟩ := hcover X hx
    have hb := (hA b).mpr hx
    let z : T := ⟨restrict b, Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
    let i := e.symm z
    have he : e i = z := e.apply_symm_apply z
    refine ⟨i, Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩, ?_⟩
    · rw [he]
    · intro j hj
      obtain ⟨d, hd, hdb⟩ := Finset.mem_image.mp hj
      have hd' := (Finset.mem_filter.mp hd).2
      rw [wordGraph_injective p τ hdb] at hd'
      exact e.injective (he ▸ (Subtype.ext hd'.symm : e j = z))

end Assemble519

end PEqualNP.Outside.L_pcx_519

open PEqualNP.Outside

theorem PEqualNP.Outside.L_pcx_519 :
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∀ n k : Nat,
    let V := Fin n
    let Cell := V × V
    let legal := fun (X : Finset Cell) =>
      ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
    let cube := fun (H : Finset (Finset Cell)) =>
      ∃ (t : Nat) (σ : Equiv.Perm V) (a : (Fin t × Bool) ↪ V),
        ∀ X : Finset Cell, X ∈ H ↔ ∃ b : Fin t → Bool,
          (∀ i, (∀ z, a z ≠ i) → ∀ j, (i,j) ∈ X ↔ σ i = j) ∧
          ∀ h u j, (a (h,u),j) ∈ X ↔ σ (a (h, if b h then !u else u)) = j
    ∀ (P : Finset Cell) (F : Finset (Finset Cell)),
      (∀ X ∈ F, legal X) →
      (∀ X ∈ F, ∀ Y ∈ F,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F) →
      2^(n/2) ≤ 2^k * F.card →
      ∃ (r : Nat) (H : Fin r → Finset (Finset Cell)),
        r ≤ 2^(5*k+n % 2) ∧ (∀ i, cube (H i) ∧ H i ⊆ F) ∧
        ∀ X ∈ F, ∃! i, X ∈ H i := by
  classical
  dsimp only
  intro n k P F hlegal hclose hcount
  have hpositive : 0 < (2 : Nat) ^ (n / 2) := by positivity
  have hdec :
      (fun a b : Fin n × Fin n => Classical.propDecidable (a = b)) =
        (instDecidableEqProd : DecidableEq (Fin n × Fin n)) := Subsingleton.elim _ _
  rw [hdec] at hclose
  have hnonempty : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hcount
    simp at hcount
  obtain ⟨L, U, hL, hU, hbds⟩ := L_pcx_519.signed_extrema P F hnonempty hclose
  obtain ⟨p, hp⟩ := hlegal L hL
  obtain ⟨q, hq⟩ := hlegal U hU
  let τ := q.trans p.symm
  have hLU := (hbds U hU).1
  let A : Finset (L_pcx_519.Cycle τ → Bool) :=
    Finset.univ.filter (fun b => L_pcx_519.wordGraph p τ b ∈ F)
  have hA : ∀ b, b ∈ A ↔ L_pcx_519.wordGraph p τ b ∈ F := by
    intro b
    simp [A]
  have hcover : ∀ X ∈ F, ∃ b, L_pcx_519.wordGraph p τ b = X := by
    intro X hX
    obtain ⟨σ, hσ⟩ := hlegal X hX
    exact L_pcx_519.wordGraph_cover hp hq hσ (hbds X hX).1 (hbds X hX).2
  have himage : A.image (L_pcx_519.wordGraph p τ) = F := by
    ext X
    constructor
    · intro hX
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hX
      exact (hA b).mp hb
    · intro hX
      obtain ⟨b, rfl⟩ := hcover X hX
      exact Finset.mem_image_of_mem _ ((hA b).mpr hX)
  have hcard : A.card = F.card := by
    rw [← himage, Finset.card_image_of_injective _ (L_pcx_519.wordGraph_injective p τ)]
  have hbot : (fun _ => false) ∈ A := (hA _).mpr (L_pcx_519.wordGraph_bottom hp ▸ hL)
  have htop : (fun _ => true) ∈ A := (hA _).mpr (L_pcx_519.wordGraph_top hq ▸ hU)
  have hand : ∀ u ∈ A, ∀ v ∈ A, (fun c => u c && v c) ∈ A := by
    intro u hu v hv
    have hM := (hclose _ ((hA u).mp hu) _ ((hA v).mp hv)).1
    obtain ⟨w, hw⟩ := hcover _ hM
    have he : w = fun c => u c && v c := by
      funext c
      apply Bool.eq_iff_iff.mpr
      rw [← L_pcx_519.signed_word_test hp hq hLU w c, hw, L_pcx_519.signed_meet,
        Finset.mem_inter, L_pcx_519.signed_word_test hp hq hLU u c,
        L_pcx_519.signed_word_test hp hq hLU v c, Bool.and_eq_true_iff]
    rw [← he]
    exact (hA w).mpr (hw ▸ hM)
  have hor : ∀ u ∈ A, ∀ v ∈ A, (fun c => u c || v c) ∈ A := by
    intro u hu v hv
    have hM := (hclose _ ((hA u).mp hu) _ ((hA v).mp hv)).2
    obtain ⟨w, hw⟩ := hcover _ hM
    have he : w = fun c => u c || v c := by
      funext c
      apply Bool.eq_iff_iff.mpr
      rw [← L_pcx_519.signed_word_test hp hq hLU w c, hw, L_pcx_519.signed_join,
        Finset.mem_union, L_pcx_519.signed_word_test hp hq hLU u c,
        L_pcx_519.signed_word_test hp hq hLU v c, Bool.or_eq_true_iff]
    rw [← he]
    exact (hA w).mpr (hw ▸ hM)
  let R := fun x y : L_pcx_519.Cycle τ => ∀ b ∈ A, b x = true → b y = true
  obtain ⟨D, hlong, hd, hD⟩ := L_pcx_519.exists_bounded_pins R A (L_pcx_519.longCycles τ) n k
    (fun b hb x y h => h b hb) (L_pcx_519.long_bound τ) (hcard ▸ hcount)
  obtain ⟨r, H, hr, hc, hu⟩ := L_pcx_519.partition_with_pins p τ F A hA hcover hlegal
    hbot htop hand hor D hlong hD
  refine ⟨r, H, hr.trans (Nat.pow_le_pow_right (by decide) hd), ?_, hu⟩
  have hbool (b u : Bool) :
      @ite Bool (b = true) (Classical.propDecidable _) (!u) u =
      @ite Bool (b = true) (instDecidableEqBool b true) (!u) u := by
    have hd' : Classical.propDecidable (b = true) = instDecidableEqBool b true :=
      Subsingleton.elim _ _
    rw [hd']
  simpa only [hbool] using hc
