import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2500_aux

variable {H : Type} [Group H]

def pA (n : ℕ) (c : H) : Equiv.Perm (Fin (n+1) × H) :=
  Equiv.prodShear (finRotate (n+1)) (fun i => if i = Fin.last n then Equiv.mulRight c else Equiv.refl H)

def qA (n : ℕ) (v : Fin (n+1) → H) : Equiv.Perm (Fin (n+1) × H) :=
  Equiv.prodShear (Equiv.refl _) (fun i => if i = 0 then Equiv.refl H else Equiv.mulRight (v i))

def lab {m : ℕ} (π σ : Fin m → Fin m) (a b : Fin m → H) (t : Fin m → H) : Fin m ⊕ Fin m → H
  | Sum.inl i => t i * a i * (t (π i))⁻¹
  | Sum.inr i => t i * b i * (t (σ i))⁻¹

end PEqualNP.Outside.L_lib_2500_aux

namespace PEqualNP.Outside.L_lib_2500_aux

variable {H : Type} [Group H]

theorem g1_pA_apply (n : ℕ) (c : H) (i : Fin (n+1)) (h : H) :
    pA n c (i, h) = (finRotate (n+1) i, if i = Fin.last n then h * c else h) := by
  simp only [pA, Equiv.prodShear_apply]
  split_ifs <;> rfl

theorem g1_qA_apply (n : ℕ) (v : Fin (n+1) → H) (i : Fin (n+1)) (h : H) :
    qA n v (i, h) = (i, if i = 0 then h else h * v i) := by
  simp only [qA, Equiv.prodShear_apply]
  split_ifs <;> rfl

section
variable (n : ℕ) (v : Fin (n+1) → H)

abbrev g1_R : Fin (n+1) × H → Fin (n+1) × H → Prop :=
  fun a b => pA n (v 0) a = b ∨ pA n (v 0) b = a ∨ qA n v a = b ∨ qA n v b = a

theorem g1_symm {x y : Fin (n+1) × H} (hxy : Relation.ReflTransGen (g1_R n v) x y) :
    Relation.ReflTransGen (g1_R n v) y x := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rcases hbc with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

theorem g1_row (h : H) : ∀ k : ℕ, (hk : k < n+1) →
    Relation.ReflTransGen (g1_R n v) ((0 : Fin (n+1)), h) (⟨k, hk⟩, h) := by
  intro k
  induction k with
  | zero => intro hk; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    refine Relation.ReflTransGen.tail (ih (by omega)) (Or.inl ?_)
    have hne : (⟨k, by omega⟩ : Fin (n+1)) ≠ Fin.last n := by
      intro he; have := congrArg Fin.val he; simp at this; omega
    simp only [g1_pA_apply, hne, ↓reduceIte, finRotate_of_lt hkn]

theorem g1_gen (h : H) (i : Fin (n+1)) :
    Relation.ReflTransGen (g1_R n v) ((0 : Fin (n+1)), h) (0, h * v i) := by
  by_cases hi : i = 0
  · subst hi
    refine Relation.ReflTransGen.tail (g1_row n v h n (by omega)) (Or.inl ?_)
    have : (⟨n, by omega⟩ : Fin (n+1)) = Fin.last n := rfl
    rw [this, g1_pA_apply, finRotate_last]
    simp
  · have h1 := g1_row n v h i.val i.isLt
    have h2 := g1_symm n v (g1_row n v (h * v i) i.val i.isLt)
    simp only [Fin.eta] at h1 h2
    refine Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 ?_) h2
    refine Or.inr (Or.inr (Or.inl ?_))
    rw [g1_qA_apply]
    simp [hi]

end

theorem trans_A (n : ℕ) (v : Fin (n+1) → H) (hv : Subgroup.closure (Set.range v) = ⊤) :
    ∀ x y : Fin (n+1) × H, Relation.ReflTransGen
      (fun a b => pA n (v 0) a = b ∨ pA n (v 0) b = a ∨ qA n v a = b ∨ qA n v b = a) x y := by
  show ∀ x y, Relation.ReflTransGen (g1_R n v) x y
  let K : Subgroup H :=
    { carrier := {x | ∀ h, Relation.ReflTransGen (g1_R n v) ((0 : Fin (n+1)), h) (0, h * x)}
      one_mem' := by intro h; simp only [mul_one]; exact Relation.ReflTransGen.refl
      mul_mem' := by
        intro a b ha hb h
        have := (ha h).trans (hb (h * a))
        rwa [mul_assoc] at this
      inv_mem' := by
        intro x hx h
        have := hx (h * x⁻¹)
        simp only [inv_mul_cancel_right] at this
        exact g1_symm n v this }
  have hK : ∀ x, x ∈ K := by
    have hle : Subgroup.closure (Set.range v) ≤ K := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact fun h => g1_gen n v h i
    intro x
    exact hle (hv ▸ Subgroup.mem_top x)
  rintro ⟨i, a⟩ ⟨j, b⟩
  have h1 := g1_symm n v (g1_row n v a i.val i.isLt)
  have h2 := g1_row n v b j.val j.isLt
  simp only [Fin.eta] at h1 h2
  have h3 : Relation.ReflTransGen (g1_R n v) ((0 : Fin (n+1)), a) (0, b) := by
    have := hK (a⁻¹ * b) a
    simpa only [mul_inv_cancel_left] using this
  exact h1.trans (h3.trans h2)

theorem gens_nonid [Fintype H] (n : ℕ) (hH : 1 < Fintype.card H) (u : Fin (n+1) → H)
    (hu : Subgroup.closure (Set.range u) = ⊤) :
    ∃ v : Fin (n+1) → H, (∀ i, v i ≠ 1) ∧ Subgroup.closure (Set.range v) = ⊤ := by
  classical
  have := Fintype.one_lt_card_iff_nontrivial.mp hH
  obtain ⟨g0, hg0⟩ := exists_ne (1 : H)
  refine ⟨fun i => if u i = 1 then g0 else u i, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact hg0
    · exact h
  · rw [eq_top_iff, ← hu, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    by_cases h : u i = 1
    · rw [h]; exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨i, by simp only [h, ↓reduceIte]⟩

end PEqualNP.Outside.L_lib_2500_aux

namespace PEqualNP.Outside.L_lib_2500_aux

variable {H : Type} [Group H]

theorem g2_pA_apply (n : ℕ) (c : H) (i : Fin (n+1)) (h : H) :
    pA n c (i, h) = (finRotate (n+1) i, if i = Fin.last n then h * c else h) := by
  simp only [pA, Equiv.prodShear_apply]
  split_ifs <;> simp

theorem g2_qA_apply (n : ℕ) (v : Fin (n+1) → H) (i : Fin (n+1)) (h : H) :
    qA n v (i, h) = (i, if i = 0 then h else h * v i) := by
  simp only [qA, Equiv.prodShear_apply]
  split_ifs <;> simp

theorem g2_fst_zero (n : ℕ) (v : Fin (n+1) → H) (hv1 : ∀ i, i ≠ 0 → v i ≠ 1)
    (f : Equiv.Perm (Fin (n+1) × H)) (hq : ∀ x, f (qA n v x) = qA n v (f x)) (h : H) :
    (f (0, h)).1 = 0 := by
  have e := hq (0, h)
  rw [g2_qA_apply] at e
  simp only [ite_true] at e
  generalize f (0, h) = x at e ⊢
  obtain ⟨j, k⟩ := x
  rw [g2_qA_apply] at e
  by_contra hj
  simp only [hj, ite_false] at e
  have : k * v j = k := (congrArg Prod.snd e).symm
  exact hv1 j hj (mul_eq_left.mp this)

theorem g2_copy (n : ℕ) (c : H) (f : Equiv.Perm (Fin (n+1) × H))
    (hp : ∀ x, f (pA n c x) = pA n c (f x)) (h0 : ∀ h, (f (0, h)).1 = 0) :
    ∀ (k : ℕ) (hk : k < n+1) (h : H), f (⟨k, hk⟩, h) = (⟨k, hk⟩, (f (0, h)).2) := by
  intro k
  induction k with
  | zero =>
    intro hk h
    have e : (⟨0, hk⟩ : Fin (n+1)) = 0 := rfl
    rw [e]
    exact Prod.ext (h0 h) rfl
  | succ k ih =>
    intro hk h
    have hk' : k < n + 1 := by omega
    have hne : (⟨k, hk'⟩ : Fin (n+1)) ≠ Fin.last n := by
      intro hc
      have := congrArg Fin.val hc
      simp only [Fin.val_last] at this
      omega
    have hrot : finRotate (n+1) ⟨k, hk'⟩ = ⟨k+1, hk⟩ := by
      ext
      rw [coe_finRotate_of_ne_last hne]
    have e1 : pA n c (⟨k, hk'⟩, h) = (⟨k+1, hk⟩, h) := by
      rw [g2_pA_apply, hrot]
      simp only [hne, ite_false]
    rw [← e1, hp, ih hk' h, g2_pA_apply, hrot]
    simp only [hne, ite_false]

theorem cent_A (n : ℕ) (v : Fin (n+1) → H) (hv1 : ∀ i, i ≠ 0 → v i ≠ 1)
    (hv : Subgroup.closure (Set.range v) = ⊤) (f : Equiv.Perm (Fin (n+1) × H))
    (hf : ∀ x, f (pA n (v 0) x) = pA n (v 0) (f x) ∧ f (qA n v x) = qA n v (f x)) :
    ∃ g : H, ∀ x, f x = (x.1, g * x.2) := by
  have hp : ∀ x, f (pA n (v 0) x) = pA n (v 0) (f x) := fun x => (hf x).1
  have hq : ∀ x, f (qA n v x) = qA n v (f x) := fun x => (hf x).2
  have h0 := g2_fst_zero n v hv1 f hq
  have hc := g2_copy n (v 0) f hp h0
  obtain ⟨φ, hcopy⟩ : ∃ φ : H → H, ∀ (i : Fin (n+1)) (h : H), f (i, h) = (i, φ h) :=
    ⟨fun h => (f (0, h)).2, fun i h => hc i.val i.isLt h⟩
  have hstep : ∀ i h, φ (h * v i) = φ h * v i := by
    intro i h
    by_cases hi : i = 0
    · subst hi
      have e := hp (Fin.last n, h)
      simp only [g2_pA_apply, hcopy, ite_true, finRotate_last] at e
      exact (Prod.ext_iff.mp e).2
    · have e := hq (i, h)
      simp only [g2_qA_apply, hcopy, hi, ite_false] at e
      exact (Prod.ext_iff.mp e).2
  let S : Subgroup H :=
    { carrier := {x | ∀ h, φ (h * x) = φ h * x}
      mul_mem' := by
        intro a b ha hb h
        simp only [Set.mem_ofPred_eq] at *
        rw [← mul_assoc, hb, ha, mul_assoc]
      one_mem' := by
        intro h
        simp
      inv_mem' := by
        intro a ha h
        simp only [Set.mem_ofPred_eq] at *
        have := ha (h * a⁻¹)
        rw [inv_mul_cancel_right] at this
        rw [this, mul_inv_cancel_right] }
  have hS : Subgroup.closure (Set.range v) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hstep i
  have hall : ∀ x : H, ∀ h, φ (h * x) = φ h * x := by
    intro x
    have hx : x ∈ Subgroup.closure (Set.range v) := by
      rw [hv]
      exact Subgroup.mem_top x
    exact hS hx
  refine ⟨φ 1, ?_⟩
  rintro ⟨i, h⟩
  rw [hcopy]
  have := hall h 1
  rw [one_mul] at this
  rw [this]

theorem cent_A' (n : ℕ) (c : H) (v : Fin (n+1) → H) (g : H) (f : Equiv.Perm (Fin (n+1) × H))
    (hf : ∀ x, f x = (x.1, g * x.2)) :
    ∀ x, f (pA n c x) = pA n c (f x) ∧ f (qA n v x) = qA n v (f x) := by
  rintro ⟨i, h⟩
  simp only [hf, g2_pA_apply, g2_qA_apply]
  constructor
  · split_ifs <;> simp [mul_assoc]
  · split_ifs <;> simp [mul_assoc]

end PEqualNP.Outside.L_lib_2500_aux

namespace PEqualNP.Outside.L_lib_2500_aux

variable {H : Type} [Group H]

theorem lift_form {m : ℕ} (p : Equiv.Perm (Fin m × H))
    (hp : ∀ (g : H) (x : Fin m × H), p (x.1, g * x.2) = ((p x).1, g * (p x).2)) :
    ∀ i h, p (i, h) = ((p (i, 1)).1, h * (p (i, 1)).2) := by
  intro i h
  have := hp h (i, 1)
  simpa using this

theorem quot_conn {m : ℕ} (π σ : Fin m → Fin m) (a b : Fin m → H)
    (htrans : ∀ x y : Fin m × H, Relation.ReflTransGen
      (fun v z => (π v.1, v.2 * a v.1) = z ∨ (π z.1, z.2 * a z.1) = v ∨
        (σ v.1, v.2 * b v.1) = z ∨ (σ z.1, z.2 * b z.1) = v) x y) :
    ∀ i j : Fin m, Relation.ReflTransGen (fun j k => π j = k ∨ π k = j ∨ σ j = k ∨ σ k = j) i j := by
  intro i j
  have h1 := htrans (i, 1) (j, 1)
  refine Relation.ReflTransGen.lift Prod.fst (fun v z hvz => ?_) (i, 1) (j, 1) h1
  rcases hvz with h | h | h | h
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (Or.inl (congrArg Prod.fst h))
  · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst h)))
  · exact Or.inr (Or.inr (Or.inr (congrArg Prod.fst h)))

theorem g3_step {m : ℕ} (π σ : Fin m → Fin m) (a b : Fin m → H) (t : Fin m → H) (v z : Fin m × H)
    (hvz : (π v.1, v.2 * a v.1) = z ∨ (π z.1, z.2 * a z.1) = v ∨
        (σ v.1, v.2 * b v.1) = z ∨ (σ z.1, z.2 * b z.1) = v)
    (hv : v.2 * (t v.1)⁻¹ ∈ Subgroup.closure (Set.range (lab π σ a b t))) :
    z.2 * (t z.1)⁻¹ ∈ Subgroup.closure (Set.range (lab π σ a b t)) := by
  have hl : ∀ e, lab π σ a b t e ∈ Subgroup.closure (Set.range (lab π σ a b t)) :=
    fun e => Subgroup.subset_closure ⟨e, rfl⟩
  rcases hvz with h | h | h | h
  · subst h
    have := Subgroup.mul_mem _ hv (hl (Sum.inl v.1))
    simp only [lab] at this
    convert this using 1
    group
  · subst h
    have := Subgroup.mul_mem _ hv (Subgroup.inv_mem _ (hl (Sum.inl z.1)))
    simp only [lab] at this
    convert this using 1
    group
  · subst h
    have := Subgroup.mul_mem _ hv (hl (Sum.inr v.1))
    simp only [lab] at this
    convert this using 1
    group
  · subst h
    have := Subgroup.mul_mem _ hv (Subgroup.inv_mem _ (hl (Sum.inr z.1)))
    simp only [lab] at this
    convert this using 1
    group

theorem g3_card {m : ℕ} (hm : 0 < m) (E : Finset (Fin m ⊕ Fin m)) (hE : m - 1 ≤ E.card) :
    Eᶜ.card ≤ m + 1 := by
  rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin]
  omega

theorem gen_of_tree {m : ℕ} (hm : 0 < m) (π σ : Fin m → Fin m) (a b : Fin m → H)
    (htrans : ∀ x y : Fin m × H, Relation.ReflTransGen
      (fun v z => (π v.1, v.2 * a v.1) = z ∨ (π z.1, z.2 * a z.1) = v ∨
        (σ v.1, v.2 * b v.1) = z ∨ (σ z.1, z.2 * b z.1) = v) x y)
    (t : Fin m → H) (ht0 : t ⟨0, hm⟩ = 1) (E : Finset (Fin m ⊕ Fin m)) (hE : m - 1 ≤ E.card)
    (hlab : ∀ e ∈ E, lab π σ a b t e = 1) :
    ∃ u : Fin (m+1) → H, Subgroup.closure (Set.range u) = ⊤ := by
  classical
  have hinv : ∀ y : Fin m × H, y.2 * (t y.1)⁻¹ ∈ Subgroup.closure (Set.range (lab π σ a b t)) := by
    intro y
    have hy := htrans (⟨0, hm⟩, 1) y
    induction hy with
    | refl => simp [ht0]
    | tail _ hst ih => exact g3_step π σ a b t _ _ hst ih
  have htop : ∀ h : H, h ∈ Subgroup.closure (Set.range (lab π σ a b t)) := by
    intro h
    have := hinv (⟨0, hm⟩, h)
    simpa [ht0] using this
  have hc := g3_card hm E hE
  let u : Fin (m+1) → H := fun k =>
    if hk : k.val < Eᶜ.card then lab π σ a b t (Eᶜ.equivFin.symm ⟨k.val, hk⟩).val else 1
  refine ⟨u, ?_⟩
  rw [eq_top_iff]
  intro h _
  have hK : Subgroup.closure (Set.range (lab π σ a b t)) ≤ Subgroup.closure (Set.range u) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨e, rfl⟩
    by_cases he : e ∈ E
    · rw [hlab e he]; exact Subgroup.one_mem _
    · have he' : e ∈ Eᶜ := Finset.mem_compl.mpr he
      apply Subgroup.subset_closure
      refine ⟨⟨(Eᶜ.equivFin ⟨e, he'⟩).val, lt_of_lt_of_le (Fin.isLt _) hc⟩, ?_⟩
      simp [u]
  exact hK (htop h)

end PEqualNP.Outside.L_lib_2500_aux

namespace PEqualNP.Outside.L_lib_2500_aux

variable {H : Type} [Group H]

theorem g4_lab_eq {m : ℕ} (π σ : Fin m → Fin m) (a b : Fin m → H) (t : Fin m → H)
    (e : Fin m ⊕ Fin m) :
    lab π σ a b t e = t (Sum.elim id id e) * Sum.elim a b e * (t (Sum.elim π σ e))⁻¹ := by
  cases e <;> rfl

theorem g4_cross {m : ℕ} (π σ : Fin m → Fin m) (R : Finset (Fin m)) (x : Fin m) (hx : x ∈ R)
    (j : Fin m)
    (h : Relation.ReflTransGen (fun j k => π j = k ∨ π k = j ∨ σ j = k ∨ σ k = j) x j) :
    j ∈ R ∨ ∃ e : Fin m ⊕ Fin m, (Sum.elim id id e ∈ R ∧ Sum.elim π σ e ∉ R) ∨
      (Sum.elim id id e ∉ R ∧ Sum.elim π σ e ∈ R) := by
  induction h with
  | refl => exact Or.inl hx
  | @tail b c _ hbc ih =>
    rcases ih with hb | he
    · by_cases hc : c ∈ R
      · exact Or.inl hc
      · right
        rcases hbc with h1 | h1 | h1 | h1
        · exact ⟨Sum.inl b, Or.inl ⟨hb, by simpa [h1] using hc⟩⟩
        · exact ⟨Sum.inl c, Or.inr ⟨hc, by simpa [h1] using hb⟩⟩
        · exact ⟨Sum.inr b, Or.inl ⟨hb, by simpa [h1] using hc⟩⟩
        · exact ⟨Sum.inr c, Or.inr ⟨hc, by simpa [h1] using hb⟩⟩
    · exact Or.inr he

theorem g4_step {m : ℕ} (x : Fin m) (π σ : Fin m → Fin m) (a b : Fin m → H)
    (hconn : ∀ i : Fin m, Relation.ReflTransGen (fun j k => π j = k ∨ π k = j ∨ σ j = k ∨ σ k = j) x i)
    (R : Finset (Fin m)) (t : Fin m → H) (E : Finset (Fin m ⊕ Fin m)) (hx : x ∈ R)
    (hR : R.card < m) (ht : t x = 1)
    (hE : ∀ e ∈ E, Sum.elim id id e ∈ R ∧ Sum.elim π σ e ∈ R)
    (hl : ∀ e ∈ E, lab π σ a b t e = 1) :
    ∃ (R' : Finset (Fin m)) (t' : Fin m → H) (E' : Finset (Fin m ⊕ Fin m)), x ∈ R' ∧
      R'.card = R.card + 1 ∧ E'.card = E.card + 1 ∧ t' x = 1 ∧
      (∀ e ∈ E', Sum.elim id id e ∈ R' ∧ Sum.elim π σ e ∈ R') ∧
      ∀ e ∈ E', lab π σ a b t' e = 1 := by
  have hj : ∃ j, j ∉ R := by
    by_contra hcon
    push Not at hcon
    have hu : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
    rw [hu, Finset.card_univ, Fintype.card_fin] at hR
    omega
  obtain ⟨j, hj⟩ := hj
  rcases g4_cross π σ R x hx j (hconn j) with hj' | ⟨e, he⟩
  · exact absurd hj' hj
  have heE : e ∉ E := by
    intro h
    rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 (hE e h).2
    · exact h1 (hE e h).1
  have hne : ∀ {u v : Fin m}, u ∈ R → v ∉ R → u ≠ v := by
    intro u v hu hv huv
    exact hv (huv ▸ hu)
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨insert (Sum.elim π σ e) R,
      Function.update t (Sum.elim π σ e) (t (Sum.elim id id e) * Sum.elim a b e), insert e E,
      Finset.mem_insert_of_mem hx, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem heE, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (hne hx h2)]; exact ht
    · intro e' he'
      rw [Finset.mem_insert] at he'
      rcases he' with rfl | he'
      · exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_self _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (hE e' he').1, Finset.mem_insert_of_mem (hE e' he').2⟩
    · intro e' he'
      rw [Finset.mem_insert] at he'
      rw [g4_lab_eq]
      rcases he' with rfl | he'
      · rw [Function.update_self, Function.update_of_ne (hne h1 h2)]
        group
      · rw [Function.update_of_ne (hne (hE e' he').1 h2), Function.update_of_ne (hne (hE e' he').2 h2),
          ← g4_lab_eq]
        exact hl e' he'
  · refine ⟨insert (Sum.elim id id e) R,
      Function.update t (Sum.elim id id e) (t (Sum.elim π σ e) * (Sum.elim a b e)⁻¹), insert e E,
      Finset.mem_insert_of_mem hx, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem heE, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (hne hx h1)]; exact ht
    · intro e' he'
      rw [Finset.mem_insert] at he'
      rcases he' with rfl | he'
      · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem h2⟩
      · exact ⟨Finset.mem_insert_of_mem (hE e' he').1, Finset.mem_insert_of_mem (hE e' he').2⟩
    · intro e' he'
      rw [Finset.mem_insert] at he'
      rw [g4_lab_eq]
      rcases he' with rfl | he'
      · rw [Function.update_self, Function.update_of_ne (hne h2 h1)]
        group
      · rw [Function.update_of_ne (hne (hE e' he').1 h1), Function.update_of_ne (hne (hE e' he').2 h1),
          ← g4_lab_eq]
        exact hl e' he'

theorem g4_grow {m : ℕ} (x : Fin m) (π σ : Fin m → Fin m) (a b : Fin m → H)
    (hconn : ∀ i : Fin m, Relation.ReflTransGen (fun j k => π j = k ∨ π k = j ∨ σ j = k ∨ σ k = j) x i) :
    ∀ k : ℕ, k + 1 ≤ m → ∃ (R : Finset (Fin m)) (t : Fin m → H) (E : Finset (Fin m ⊕ Fin m)),
      x ∈ R ∧ R.card = k + 1 ∧ E.card = k ∧ t x = 1 ∧
      (∀ e ∈ E, Sum.elim id id e ∈ R ∧ Sum.elim π σ e ∈ R) ∧
      ∀ e ∈ E, lab π σ a b t e = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨{x}, fun _ => 1, ∅, Finset.mem_singleton_self x, Finset.card_singleton x,
      Finset.card_empty, rfl, ?_, ?_⟩
    · intro e he; simp at he
    · intro e he; simp at he
  | succ k ih =>
    intro hk
    obtain ⟨R, t, E, hx, hR, hEc, ht, hE, hl⟩ := ih (by omega)
    obtain ⟨R', t', E', hx', hR', hE', ht', hEE', hl'⟩ :=
      g4_step x π σ a b hconn R t E hx (by omega) ht hE hl
    exact ⟨R', t', E', hx', by omega, by omega, ht', hEE', hl'⟩

theorem tree_gauge {m : ℕ} (hm : 0 < m) (π σ : Fin m → Fin m) (a b : Fin m → H)
    (hconn : ∀ i : Fin m, Relation.ReflTransGen (fun j k => π j = k ∨ π k = j ∨ σ j = k ∨ σ k = j) ⟨0, hm⟩ i) :
    ∃ (t : Fin m → H) (E : Finset (Fin m ⊕ Fin m)), t ⟨0, hm⟩ = 1 ∧ m - 1 ≤ E.card ∧
      ∀ e ∈ E, lab π σ a b t e = 1 := by
  obtain ⟨R, t, E, -, -, hE, ht, -, hl⟩ := g4_grow (H := H) ⟨0, hm⟩ π σ a b hconn (m - 1) (by omega)
  exact ⟨t, E, ht, hE.ge, hl⟩

end PEqualNP.Outside.L_lib_2500_aux

open PEqualNP.Outside.L_lib_2500_aux

theorem PEqualNP.Outside.L_lib_2500 : (∀ (H : Type) [Group H] [Fintype H] (m : Nat), 1 < Fintype.card H → 0 < m →
  let S := Fin m × H
  let gen := fun k : Nat => ∃ u : Fin k → H, Subgroup.closure (Set.range u) = ⊤
  let realizes := ∃ p q : Equiv.Perm S,
    (∀ x y, Relation.ReflTransGen
      (fun v z => p v = z ∨ p z = v ∨ q v = z ∨ q z = v) x y) ∧
    ∀ f : Equiv.Perm S,
      (∀ x, f (p x) = p (f x) ∧ f (q x) = q (f x)) ↔
      ∃ g : H, ∀ x : S, f x = (x.1, g * x.2)
  (gen m → realizes) ∧ (realizes → gen (m + 1))) := by
  intro H _ _ m hH hm S gen realizes
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv1, hv⟩ := gens_nonid n hH u hu
    refine ⟨pA n (v 0), qA n v, trans_A n v hv, fun f => ⟨fun hf => cent_A n v (fun i _ => hv1 i) hv f hf, ?_⟩⟩
    rintro ⟨g, hg⟩
    exact cent_A' n (v 0) v g f hg
  · rintro ⟨p, q, htr, hcent⟩
    let Lg : H → Equiv.Perm (Fin (n+1) × H) := fun g => Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft g)
    have hL : ∀ g x, Lg g x = (x.1, g * x.2) := fun g x => rfl
    have hcomm : ∀ g x, Lg g (p x) = p (Lg g x) ∧ Lg g (q x) = q (Lg g x) :=
      fun g => (hcent (Lg g)).2 ⟨g, hL g⟩
    have hp : ∀ (g : H) (x : Fin (n+1) × H), p (x.1, g * x.2) = ((p x).1, g * (p x).2) := by
      intro g x; have h := (hcomm g x).1; rw [hL, hL] at h; exact h.symm
    have hq : ∀ (g : H) (x : Fin (n+1) × H), q (x.1, g * x.2) = ((q x).1, g * (q x).2) := by
      intro g x; have h := (hcomm g x).2; rw [hL, hL] at h; exact h.symm
    have hpf := lift_form p hp
    have hqf := lift_form q hq
    have e1 : ∀ v : Fin (n+1) × H, p v = ((fun i => (p (i, 1)).1) v.1, v.2 * (fun i => (p (i, 1)).2) v.1) := by
      rintro ⟨i, h⟩; exact hpf i h
    have e2 : ∀ v : Fin (n+1) × H, q v = ((fun i => (q (i, 1)).1) v.1, v.2 * (fun i => (q (i, 1)).2) v.1) := by
      rintro ⟨i, h⟩; exact hqf i h
    have htrans : ∀ x y : Fin (n+1) × H, Relation.ReflTransGen
        (fun v z => ((fun i => (p (i, 1)).1) v.1, v.2 * (fun i => (p (i, 1)).2) v.1) = z ∨
          ((fun i => (p (i, 1)).1) z.1, z.2 * (fun i => (p (i, 1)).2) z.1) = v ∨
          ((fun i => (q (i, 1)).1) v.1, v.2 * (fun i => (q (i, 1)).2) v.1) = z ∨
          ((fun i => (q (i, 1)).1) z.1, z.2 * (fun i => (q (i, 1)).2) z.1) = v) x y := by
      intro x y
      induction htr x y with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        rw [e1 b, e1 c, e2 b, e2 c] at hbc
        exact ih.tail hbc
    have hconn := quot_conn (fun i => (p (i, 1)).1) (fun i => (q (i, 1)).1)
      (fun i => (p (i, 1)).2) (fun i => (q (i, 1)).2) htrans
    obtain ⟨t, E, ht0, hE, hlab⟩ := tree_gauge (by omega : 0 < n+1) (fun i => (p (i, 1)).1)
      (fun i => (q (i, 1)).1) (fun i => (p (i, 1)).2) (fun i => (q (i, 1)).2) (fun i => hconn _ i)
    exact gen_of_tree (by omega) _ _ _ _ htrans t ht0 E hE hlab
