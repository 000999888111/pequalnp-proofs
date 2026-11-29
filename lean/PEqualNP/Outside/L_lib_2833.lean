import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2833

abbrev V (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev edge (m : ℕ) (i j : V m) : Prop :=
  (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
abbrev Ed (m : ℕ) := {ij : V m × V m // edge m ij.1 ij.2}
abbrev C (m : ℕ) := Fin m × Fin m

def corner {m : ℕ} (c : C m) (o : Fin 2 × Fin 2) : V m :=
  (⟨c.1.val + o.1.val, by have := c.1.isLt; have := o.1.isLt; omega⟩,
   ⟨c.2.val + o.2.val, by have := c.2.isLt; have := o.2.isLt; omega⟩)

def ends : Fin 4 → (Fin 2 × Fin 2) × (Fin 2 × Fin 2) :=
  ![((0,0),(0,1)), ((1,0),(1,1)), ((0,0),(1,0)), ((0,1),(1,1))]

def f {m : ℕ} (c : C m) (k : Fin 4) : Ed m :=
  ⟨(corner c (ends k).1, corner c (ends k).2), by
    fin_cases k <;> simp [edge, corner, ends, Fin.ext_iff]⟩

def s (σ : Bool) : Fin 4 → Bool := ![σ, !σ, false, false]

lemma cellcol : ∀ (σ : Bool) (z : Fin 4), ∃ β : Fin 2 × Fin 2 → Bool,
    ∀ k, k ≠ z → Bool.xor (β (ends k).1) (β (ends k).2) = s σ k := by
  unfold ends s; decide

lemma full (σ : Bool) (β : Fin 2 × Fin 2 → Bool)
    (h : ∀ k, Bool.xor (β (ends k).1) (β (ends k).2) = s σ k) : False := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [ends, s] at h0 h1 h2 h3
  revert h0 h1 h2 h3
  cases σ <;> cases β (0,0) <;> cases β (0,1) <;> cases β (1,0) <;> cases β (1,1) <;> simp

lemma corner_inj {m : ℕ} {c c' : C m} {o o' : Fin 2 × Fin 2}
    (h1 : c.1.val % 2 = c'.1.val % 2) (h2 : c.2.val % 2 = c'.2.val % 2)
    (h : corner c o = corner c' o') : c = c' ∧ o = o' := by
  simp only [corner, Prod.mk.injEq, Fin.mk.injEq] at h
  have := o.1.isLt
  have := o.2.isLt
  have := o'.1.isLt
  have := o'.2.isLt
  refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩ <;> omega

lemma ends_inj : Function.Injective ends := by
  unfold ends; decide

lemma f_inj {m : ℕ} {c c' : C m} {k k' : Fin 4}
    (h1 : c.1.val % 2 = c'.1.val % 2) (h2 : c.2.val % 2 = c'.2.val % 2)
    (h : f c k = f c' k') : c = c' ∧ k = k' := by
  have h' := congrArg Subtype.val h
  simp only [f, Prod.mk.injEq] at h'
  have a := corner_inj h1 h2 h'.1
  have b := corner_inj h1 h2 h'.2
  exact ⟨a.1, ends_inj (Prod.ext a.2 b.2)⟩

lemma card_ge (m : ℕ) [Fintype (Ed m)] : 2*m*(m+1) ≤ Fintype.card (Ed m) := by
  let h : (Fin (m+1) × Fin m) ⊕ (Fin m × Fin (m+1)) → Ed m := fun x =>
    match x with
    | .inl p => ⟨((p.1, p.2.castSucc), (p.1, p.2.succ)), Or.inr ⟨by simp, rfl⟩⟩
    | .inr p => ⟨((p.1.castSucc, p.2), (p.1.succ, p.2)), Or.inl ⟨by simp, rfl⟩⟩
  have hi : Function.Injective h := by
    rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) e <;>
      simp only [h, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
        Fin.val_succ] at e
    · simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]; omega
    · omega
    · omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega
  have := Fintype.card_le_of_injective h hi
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
  nlinarith

lemma cover {m : ℕ} (hm : 0 < m) (e : Ed m) : ∃ c k, f (m := m) c k = e := by
  obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, h⟩ := e
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h2
    by_cases hb : b.val < m
    · refine ⟨(⟨a.val, by omega⟩, ⟨b.val, hb⟩), 2, ?_⟩
      apply Subtype.ext
      simp [f, corner, ends, Fin.ext_iff]
      omega
    · refine ⟨(⟨a.val, by omega⟩, ⟨m-1, by omega⟩), 3, ?_⟩
      apply Subtype.ext
      simp [f, corner, ends, Fin.ext_iff]
      omega
  · simp only at h1 h2
    subst h2
    by_cases ha : a.val < m
    · refine ⟨(⟨a.val, ha⟩, ⟨b.val, by omega⟩), 0, ?_⟩
      apply Subtype.ext
      simp [f, corner, ends, Fin.ext_iff]
      omega
    · refine ⟨(⟨m-1, by omega⟩, ⟨b.val, by omega⟩), 1, ?_⟩
      apply Subtype.ext
      simp [f, corner, ends, Fin.ext_iff]
      omega

lemma const {n : ℕ} (hn : 0 < n) (P : Fin n → Prop)
    (h : ∀ i j : Fin n, i.val + 1 = j.val → (P i ↔ P j)) (i : Fin n) : P i ↔ P ⟨0, hn⟩ := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ k ih =>
    exact (h ⟨k, by omega⟩ ⟨k+1, hi⟩ rfl).symm.trans (ih (by omega))

open Classical in
lemma cells {m : ℕ} [Fintype (Ed m)] [DecidableEq (Ed m)] (hm : 0 < m) (A : Finset (Ed m))
    (hA : Fintype.card (Ed m) ≤ 3*A.card) (hB : Fintype.card (Ed m) ≤ 3*Aᶜ.card) :
    ∃ g : Fin ((m+9)/10) → C m, Function.Injective g ∧
      (∀ i j, (g i).1.val % 2 = (g j).1.val % 2 ∧ (g i).2.val % 2 = (g j).2.val % 2) ∧
      ∀ i, (∃ k, f (g i) k ∈ A) ∧ (∃ k, f (g i) k ∉ A) := by
  set T : Finset (C m) := Finset.univ.filter
    (fun c => (∃ k, f c k ∈ A) ∧ (∃ k, f c k ∉ A)) with hT
  have key : 2*m ≤ 5*T.card := by
    by_contra hc
    have htm : T.card < m := by omega
    set R := T.image Prod.fst with hR
    set K := T.image Prod.snd with hK
    have hRc : R.card ≤ T.card := Finset.card_image_le
    have hKc : K.card ≤ T.card := Finset.card_image_le
    have ex : ∀ S : Finset (Fin m), S.card < m → ∃ x, x ∉ S := by
      intro S hS
      by_contra h
      push_neg at h
      have : S = Finset.univ := Finset.eq_univ_iff_forall.2 h
      rw [this] at hS
      simp at hS
    obtain ⟨r0, hr0⟩ := ex R (by omega)
    obtain ⟨c0, hc0⟩ := ex K (by omega)
    have unm : ∀ c : C m, c.1 ∉ R ∨ c.2 ∉ K → ∀ k, (f c k ∈ A ↔ f c 0 ∈ A) := by
      intro c hc k
      have hcT : c ∉ T := by
        intro h
        rcases hc with hc | hc
        · exact hc (Finset.mem_image_of_mem _ h)
        · exact hc (Finset.mem_image_of_mem _ h)
      by_contra hne
      apply hcT
      rw [hT, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h0 : f c 0 ∈ A
      · exact ⟨⟨0, h0⟩, ⟨k, fun hk => hne (iff_of_true hk h0)⟩⟩
      · refine ⟨⟨k, ?_⟩, ⟨0, h0⟩⟩
        by_contra hk
        exact hne (iff_of_false hk h0)
    have row : ∀ r, r ∉ R → ∀ j, (f (r, j) 0 ∈ A ↔ f (r, c0) 0 ∈ A) := by
      intro r hr
      have step : ∀ i j : Fin m, i.val + 1 = j.val → (f (r, i) 0 ∈ A ↔ f (r, j) 0 ∈ A) := by
        intro i j hij
        have e : f (r, i) 3 = f (r, j) 2 := by
          apply Subtype.ext
          simp [f, corner, ends, Fin.ext_iff]
          omega
        rw [← unm (r, i) (Or.inl hr) 3, e, unm (r, j) (Or.inl hr) 2]
      intro j
      exact (const hm (fun j => f (r, j) 0 ∈ A) step j).trans
        (const hm (fun j => f (r, j) 0 ∈ A) step c0).symm
    have col : ∀ c, c ∉ K → ∀ i, (f (i, c) 0 ∈ A ↔ f (r0, c) 0 ∈ A) := by
      intro c hc
      have step : ∀ i j : Fin m, i.val + 1 = j.val → (f (i, c) 0 ∈ A ↔ f (j, c) 0 ∈ A) := by
        intro i j hij
        have e : f (i, c) 1 = f (j, c) 0 := by
          apply Subtype.ext
          simp [f, corner, ends, Fin.ext_iff]
          omega
        rw [← unm (i, c) (Or.inr hc) 1, e]
      intro i
      exact (const hm (fun i => f (i, c) 0 ∈ A) step i).trans
        (const hm (fun i => f (i, c) 0 ∈ A) step r0).symm
    set χ : Prop := f (r0, c0) 0 ∈ A with hχ
    have mono : ∀ c : C m, c.1 ∉ R ∨ c.2 ∉ K → ∀ k, (f c k ∈ A ↔ χ) := by
      rintro ⟨r, c⟩ h k
      rw [unm (r, c) h k]
      rcases h with h | h
      · exact (row r h c).trans (col c0 hc0 r)
      · exact (col c h r).trans (row r0 hr0 c)
    have bad : ∀ B : Finset (Ed m), (∀ e ∈ B, ¬ (e ∈ A ↔ χ)) →
        B.card ≤ T.card * T.card * 4 := by
      intro B hBm
      have sub : B ⊆ ((R ×ˢ K) ×ˢ (Finset.univ : Finset (Fin 4))).image
          (fun p => f p.1 p.2) := by
        intro e he
        obtain ⟨c, k, rfl⟩ := cover hm e
        refine Finset.mem_image.2 ⟨(c, k), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_univ, and_true]
        constructor
        · by_contra h
          exact hBm _ he (mono c (Or.inl h) k)
        · by_contra h
          exact hBm _ he (mono c (Or.inr h) k)
      refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hRc hKc)
    have tot : Fintype.card (Ed m) ≤ 3 * (T.card * T.card * 4) := by
      by_cases h : χ
      · refine hB.trans (Nat.mul_le_mul_left _ (bad _ ?_))
        intro e he hiff
        exact (Finset.mem_compl.1 he) (hiff.2 h)
      · refine hA.trans (Nat.mul_le_mul_left _ (bad _ ?_))
        intro e he hiff
        exact h (hiff.1 he)
    have h2 := (card_ge m).trans tot
    have h3 : 5 * T.card + 1 ≤ 2 * m := by omega
    nlinarith [Nat.mul_le_mul h3 h3]
  have pig : ∃ p : Fin 2 × Fin 2, (m+9)/10 - 1 < (T.filter (fun c =>
      ((⟨c.1.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2),
       (⟨c.2.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) = p)).card := by
    have := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := T) (t := (Finset.univ : Finset (Fin 2 × Fin 2)))
      (f := fun c : C m => ((⟨c.1.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2),
       (⟨c.2.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)))
      (n := (m+9)/10 - 1) (fun _ _ => Finset.mem_univ _) (by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        omega)
    obtain ⟨p, _, hp⟩ := this
    exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := pig
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (n := (m+9)/10) (by omega :
    (m+9)/10 ≤ (T.filter (fun c =>
      ((⟨c.1.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2),
       (⟨c.2.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2)) = p)).card)
  let e := S.equivFinOfCardEq hSc
  refine ⟨fun i => (e.symm i).val, ?_, ?_, ?_⟩
  · intro i j h
    exact e.symm.injective (Subtype.ext h)
  · intro i j
    have a := (Finset.mem_filter.1 (hS (e.symm i).2)).2
    have b := (Finset.mem_filter.1 (hS (e.symm j).2)).2
    have := a.trans b.symm
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact this
  · intro i
    have a := (Finset.mem_filter.1 (hS (e.symm i).2)).1
    exact (Finset.mem_filter.1 a).2

end PEqualNP.Outside.L_lib_2833

open PEqualNP.Outside.L_lib_2833 in
theorem PEqualNP.Outside.L_lib_2833 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ m : ℕ, 0 < m →
  let V := Fin (m+1) × Fin (m+1)
  let edge := fun (i j : V) =>
    (i.1.val+1 = j.1.val ∧ i.2 = j.2) ∨ (i.2.val+1 = j.2.val ∧ i.1 = j.1)
  let E := {ij : V × V // edge ij.1 ij.2}
  let sign := fun e : E => decide (e.val.1.1 = e.val.2.1 ∧ e.val.1.1.val % 2 = 1)
  let good := fun D : Finset E =>
    ∃ b : V → Bool, ∀ e ∈ D, Bool.xor (b e.val.1) (b e.val.2) = sign e
  let I := Fin ((m+9)/10)
  ∀ A : Finset E, Fintype.card E ≤ 3*A.card → Fintype.card E ≤ 3*Aᶜ.card →
    ∃ (left right : I → E) (base : Finset E),
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i, left i ∈ A ∧ right i ∉ A ∧ left i ∉ base ∧ right i ∉ base) ∧
      ∀ X Y : Finset I,
        good ((base ∪ X.image left) ∪ Y.image right) ↔ Disjoint X Y) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  intro m hm V edge' E sign good I A hA hB
  have hc := cells (m := m) hm A hA hB
  obtain ⟨g, ginj, par, mix⟩ := hc
  choose kL hL using fun i => (mix i).1
  choose kR hR using fun i => (mix i).2
  have ne : ∀ i, kL i ≠ kR i := fun i h => hR i (h ▸ hL i)
  have inj : ∀ i j k k', f (g i) k = f (g j) k' → i = j ∧ k = k' := by
    intro i j k k' h
    have := f_inj (par i j).1 (par i j).2 h
    exact ⟨ginj this.1, this.2⟩
  have sg : ∀ (c : C m) (k : Fin 4), sign (f c k) = s (decide (c.1.val % 2 = 1)) k := by
    intro c k
    rw [Bool.eq_iff_iff]
    fin_cases k <;>
      simp [sign, s, f, corner, ends, Fin.ext_iff, Nat.succ_mod_two_eq_one_iff]
  let left : I → E := fun i => f (g i) (kL i)
  let right : I → E := fun i => f (g i) (kR i)
  let base : Finset E := Finset.univ.biUnion fun i : I =>
    (Finset.univ.filter fun k : Fin 4 => k ≠ kL i ∧ k ≠ kR i).image (fun k => f (g i) k)
  have memb : ∀ e : E, e ∈ base ↔ ∃ i k, (k ≠ kL i ∧ k ≠ kR i) ∧ f (g i) k = e := by
    intro e
    simp only [base, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    rfl
  refine ⟨left, right, base, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (inj _ _ _ _ h).1
  · intro i j h
    exact (inj _ _ _ _ h).1
  · intro i
    refine ⟨hL i, hR i, ?_, ?_⟩
    · intro h
      obtain ⟨j, k, hk, e⟩ := (memb _).1 h
      obtain ⟨rfl, rfl⟩ := inj _ _ _ _ e
      exact hk.1 rfl
    · intro h
      obtain ⟨j, k, hk, e⟩ := (memb _).1 h
      obtain ⟨rfl, rfl⟩ := inj _ _ _ _ e
      exact hk.2 rfl
  · intro X Y
    constructor
    · rintro ⟨b, hb⟩
      rw [Finset.disjoint_left]
      intro i hX hY
      apply full (decide ((g i).1.val % 2 = 1)) (fun o => b (corner (g i) o))
      intro k
      have mem : f (g i) k ∈ (base ∪ X.image left) ∪ Y.image right := by
        simp only [Finset.mem_union]
        by_cases h1 : k = kL i
        · exact Or.inl (Or.inr (Finset.mem_image.2 ⟨i, hX, by rw [h1]⟩))
        by_cases h2 : k = kR i
        · exact Or.inr (Finset.mem_image.2 ⟨i, hY, by rw [h2]⟩)
        exact Or.inl (Or.inl ((memb _).2 ⟨i, k, ⟨h1, h2⟩, rfl⟩))
      exact (hb _ mem).trans (sg (g i) k)
    · intro hd
      let z : I → Fin 4 := fun i => if i ∈ X then kR i else kL i
      choose β hβ using fun i => cellcol (decide ((g i).1.val % 2 = 1)) (z i)
      let b : V → Bool := fun v =>
        if h : ∃ p : I × (Fin 2 × Fin 2), corner (g p.1) p.2 = v
        then β h.choose.1 h.choose.2 else false
      have bc : ∀ i o, b (corner (g i) o) = β i o := by
        intro i o
        have h : ∃ p : I × (Fin 2 × Fin 2), corner (g p.1) p.2 = corner (g i) o :=
          ⟨(i, o), rfl⟩
        have sp := corner_inj (par h.choose.1 i).1 (par h.choose.1 i).2 h.choose_spec
        simp only [b, dif_pos h]
        rw [ginj sp.1, sp.2]
      have fin : ∀ i k, k ≠ z i →
          Bool.xor (b (f (g i) k).val.1) (b (f (g i) k).val.2) = sign (f (g i) k) := by
        intro i k hk
        rw [sg]
        show Bool.xor (b (corner (g i) (ends k).1)) (b (corner (g i) (ends k).2)) = _
        rw [bc, bc]
        exact hβ i k hk
      refine ⟨b, ?_⟩
      intro e he
      simp only [Finset.mem_union] at he
      rcases he with (he | he) | he
      · obtain ⟨i, k, hk, rfl⟩ := (memb _).1 he
        apply fin
        simp only [z]
        split
        · exact hk.2
        · exact hk.1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
        apply fin
        simp only [z, if_pos hi]
        exact ne i
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
        apply fin
        have : i ∉ X := fun h => Finset.disjoint_left.1 hd h hi
        simp only [z, if_neg this]
        exact (ne i).symm
