import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_499

private abbrev ZW := ℤ × ℤ

private def zAdd (x y : ZW) : ZW := (x.1 + y.1, x.2 + y.2)

private def zMul (x y : ZW) : ZW :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private def zOne : ZW := (1, 0)

private def zOmega : ZW := (0, 1)

private def zPow : ℕ → ZW
  | 0 => zOne
  | n + 1 => zMul zOmega (zPow n)

private def zNorm (x : ZW) : ℤ := x.1 * x.1 + x.1 * x.2 + x.2 * x.2

private def zDot (x y : ZW) : ℤ :=
  2 * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 + 2 * x.2 * y.2

private lemma zNorm_nonneg (x : ZW) : 0 ≤ zNorm x := by
  unfold zNorm
  nlinarith [sq_nonneg (2 * x.1 + x.2), sq_nonneg x.2]

private lemma zNorm_mul (x y : ZW) : zNorm (zMul x y) = zNorm x * zNorm y := by
  unfold zNorm zMul
  ring

private lemma zNorm_omega : zNorm zOmega = 1 := by
  unfold zNorm zOmega
  norm_num

private lemma zNorm_pow (n : ℕ) : zNorm (zPow n) = 1 := by
  induction n with
  | zero => unfold zNorm zPow zOne; norm_num
  | succ k ih => rw [zPow, zNorm_mul, zNorm_omega, ih, one_mul]

private lemma zAdd_comm (x y : ZW) : zAdd x y = zAdd y x := by
  unfold zAdd; ext <;> ring

private lemma zAdd_assoc (x y z : ZW) : zAdd (zAdd x y) z = zAdd x (zAdd y z) := by
  unfold zAdd; ext <;> ring

private lemma zZero_add (x : ZW) : zAdd (0, 0) x = x := by
  unfold zAdd; ext <;> ring

private lemma zMul_comm (x y : ZW) : zMul x y = zMul y x := by
  unfold zMul; ext <;> ring

private lemma zMul_assoc (x y z : ZW) : zMul (zMul x y) z = zMul x (zMul y z) := by
  unfold zMul; ext <;> ring

private lemma zMul_one (x : ZW) : zMul x zOne = x := by
  unfold zMul zOne; ext <;> ring

private lemma zOne_mul (x : ZW) : zMul zOne x = x := by
  unfold zMul zOne; ext <;> ring

private lemma zMul_add (x y z : ZW) : zMul x (zAdd y z) = zAdd (zMul x y) (zMul x z) := by
  unfold zMul zAdd; ext <;> ring

private lemma zAdd_mul (x y z : ZW) : zMul (zAdd x y) z = zAdd (zMul x z) (zMul y z) := by
  unfold zMul zAdd; ext <;> ring

private lemma zPow_add (a b : ℕ) : zPow (a + b) = zMul (zPow a) (zPow b) := by
  induction a with
  | zero => simp [zPow, zOne_mul]
  | succ k ih =>
    rw [Nat.succ_add, zPow, ih, zPow, zMul_assoc]

private lemma zNorm_add_le {x y : ZW} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : zNorm x ≤ a * a) (hy : zNorm y ≤ b * b) :
    zNorm (zAdd x y) ≤ (a + b) * (a + b) := by
  have hcs : zDot x y * zDot x y ≤ 4 * zNorm x * zNorm y := by
    unfold zDot zNorm
    nlinarith [sq_nonneg (x.1 * y.2 - x.2 * y.1)]
  have hnx : 0 ≤ zNorm x := zNorm_nonneg x
  have hny : 0 ≤ zNorm y := zNorm_nonneg y
  have hdot_sq : zDot x y * zDot x y ≤ (2 * a * b) * (2 * a * b) := by
    have h1 : 4 * zNorm x * zNorm y ≤ 4 * (a * a) * (b * b) := by
      have h2 : zNorm x * zNorm y ≤ (a * a) * (b * b) :=
        mul_le_mul hx hy hny (mul_nonneg ha ha)
      linarith
    linarith
  have hdot : zDot x y ≤ 2 * a * b := by
    have hab : 0 ≤ 2 * a * b := by nlinarith
    nlinarith
  have hsum : zNorm (zAdd x y) = zNorm x + zDot x y + zNorm y := by
    unfold zNorm zAdd zDot
    ring
  nlinarith

private def zSum {α : Type*} (s : Finset α) (f : α → ZW) : ZW :=
  (∑ x ∈ s, (f x).1, ∑ x ∈ s, (f x).2)

private lemma zSum_empty {α : Type*} (f : α → ZW) : zSum ∅ f = (0, 0) := by
  simp [zSum]

private lemma zSum_singleton {α : Type*} (a : α) (f : α → ZW) : zSum {a} f = f a := by
  simp [zSum]

private lemma zSum_insert {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s) (f : α → ZW) :
    zSum (insert a s) f = zAdd (f a) (zSum s f) := by
  simp [zSum, zAdd, Finset.sum_insert ha]

private lemma zSum_union {α : Type*} [DecidableEq α] {s t : Finset α} (hd : Disjoint s t) (f : α → ZW) :
    zSum (s ∪ t) f = zAdd (zSum s f) (zSum t f) := by
  simp [zSum, zAdd, Finset.sum_union hd]

private lemma zSum_biUnion {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (hd : Set.PairwiseDisjoint (s : Set α) t) (f : β → ZW) :
    zSum (s.biUnion t) f = zSum s (fun a => zSum (t a) f) := by
  simp [zSum, Finset.sum_biUnion hd]

private lemma zSum_image {α β : Type*} [DecidableEq β] {s : Finset α} {g : α → β}
    (hinj : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) (f : β → ZW) :
    zSum (s.image g) f = zSum s (fun x => f (g x)) := by
  simp [zSum, Finset.sum_image hinj]

private lemma zSum_mul_left {α : Type*} (s : Finset α) (c : ZW) (f : α → ZW) :
    zMul c (zSum s f) = zSum s (fun x => zMul c (f x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zSum, zMul]
  | insert a s ha ih =>
    rw [zSum_insert ha, zMul_add, ih, zSum_insert ha]

private lemma zSum_mul_right {α : Type*} (s : Finset α) (f : α → ZW) (c : ZW) :
    zMul (zSum s f) c = zSum s (fun x => zMul (f x) c) := by
  rw [zMul_comm, zSum_mul_left]
  simp_rw [zMul_comm c]

private lemma zNorm_zSum_le_card_sq {α : Type*} (s : Finset α) (f : α → ZW)
    (hf : ∀ x ∈ s, zNorm (f x) ≤ 1) :
    zNorm (zSum s f) ≤ (s.card : ℤ) * (s.card : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zSum, zNorm]
  | insert a s ha ih =>
    rw [zSum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have h1 : zNorm (f a) ≤ 1 * 1 := by simpa using hf a (Finset.mem_insert_self a s)
    have h2 : zNorm (zSum s f) ≤ (s.card : ℤ) * (s.card : ℤ) :=
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h3 := zNorm_add_le (by norm_num : (0 : ℤ) ≤ 1) (Nat.cast_nonneg s.card) h1 h2
    linarith

private lemma zNorm_row_sum (m c : ℕ) :
    3 * (m : ℤ) * (m : ℤ) ≤ 4 * zNorm ((m : ℤ) - (c : ℤ), (c : ℤ)) := by
  unfold zNorm
  nlinarith [sq_nonneg (2 * (c : ℤ) - (m : ℤ))]

private def zProdFin : ∀ {b : ℕ}, (Fin b → ZW) → ZW
  | 0, _ => zOne
  | _ + 1, f => zMul (f 0) (zProdFin (fun i => f i.succ))

private lemma zNorm_zProdFin : ∀ {b : ℕ} (f : Fin b → ZW) (L : ℕ),
    (∀ i, 3 * (L : ℤ) * (L : ℤ) ≤ 4 * zNorm (f i)) →
    (3 : ℤ) ^ b * ((L : ℤ) ^ b) * ((L : ℤ) ^ b) ≤ (4 : ℤ) ^ b * zNorm (zProdFin f)
  | 0, _, _, _ => by simp [zProdFin, zNorm, zOne]
  | k + 1, f, L, hf => by
    rw [zProdFin, zNorm_mul]
    have ih := zNorm_zProdFin (fun i => f i.succ) L (fun i => hf i.succ)
    have h0 := hf 0
    have h3 : (0 : ℤ) ≤ 3 ^ k * (L : ℤ) ^ k * (L : ℤ) ^ k := by positivity
    have h4 : (0 : ℤ) ≤ 4 * zNorm (f 0) := by linarith [zNorm_nonneg (f 0)]
    have hmul := mul_le_mul h0 ih h3 h4
    calc
      (3 : ℤ) ^ (k + 1) * (L : ℤ) ^ (k + 1) * (L : ℤ) ^ (k + 1)
          = (3 * (L : ℤ) * (L : ℤ)) * (3 ^ k * (L : ℤ) ^ k * (L : ℤ) ^ k) := by ring
      _ ≤ (4 * zNorm (f 0)) * ((4 : ℤ) ^ k * zNorm (zProdFin (fun i => f i.succ))) := hmul
      _ = (4 : ℤ) ^ (k + 1) * (zNorm (f 0) * zNorm (zProdFin (fun i => f i.succ))) := by ring

private lemma zSum_pi_eq_zProdFin {m : ℕ} :
    ∀ {b : ℕ} (w : Fin b → Fin m → ZW),
      zSum (Finset.univ : Finset (Fin b → Fin m)) (fun f => zProdFin (fun i => w i (f i))) =
      zProdFin (fun i => zSum (Finset.univ : Finset (Fin m)) (fun j => w i j))
  | 0, _ => by
    have huniv : (Finset.univ : Finset (Fin 0 → Fin m)) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniv, zSum_singleton, zProdFin, zProdFin]
  | k + 1, w => by
    classical
    let img : Fin m → Finset (Fin (k + 1) → Fin m) :=
      fun j => (Finset.univ : Finset (Fin k → Fin m)).image (fun g => Fin.cons (α := fun _ => Fin m) j g)
    have hbi : (Finset.univ : Finset (Fin (k + 1) → Fin m)) =
        (Finset.univ : Finset (Fin m)).biUnion img := by
      ext f
      simp only [img, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, true_iff]
      exact ⟨f 0, fun i => f i.succ, by ext i; refine Fin.cases ?_ ?_ i <;> simp⟩
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) img := by
      intro j1 _ j2 _ hne
      change Disjoint (img j1) (img j2)
      rw [Finset.disjoint_left]
      intro f h1 h2
      rcases Finset.mem_image.mp h1 with ⟨g1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨g2, _, hEq⟩
      have h0 : Fin.cons (α := fun _ => Fin m) j2 g2 0 = Fin.cons (α := fun _ => Fin m) j1 g1 0 :=
        congrFun hEq 0
      simp at h0
      exact hne h0.symm
    rw [hbi, zSum_biUnion _ _ hdisj]
    have hstep : ∀ j : Fin m,
        zSum (img j) (fun f => zProdFin (fun i => w i (f i))) =
        zMul (w 0 j) (zProdFin (fun i => zSum Finset.univ (fun j' => w i.succ j'))) := by
      intro j
      dsimp only [img]
      rw [zSum_image]
      · simp only [zProdFin, Fin.cons_zero, Fin.cons_succ]
        rw [← zSum_mul_left, zSum_pi_eq_zProdFin (fun i => w i.succ)]
      · intro g1 _ g2 _ hEq
        funext i
        have hi := congrFun hEq i.succ
        simpa using hi
    have hcongr : zSum (Finset.univ : Finset (Fin m))
        (fun j => zSum (img j) (fun f => zProdFin (fun i => w i (f i)))) =
        zSum (Finset.univ : Finset (Fin m))
          (fun j => zMul (w 0 j) (zProdFin (fun i => zSum Finset.univ (fun j' => w i.succ j')))) := by
      congr 1; funext j; exact hstep j
    rw [hcongr, ← zSum_mul_right, zProdFin]

private lemma zProdFin_pow {b : ℕ} (e : Fin b → ℕ) :
    zProdFin (fun i => zPow (e i)) = zPow (∑ i : Fin b, e i) := by
  induction b with
  | zero => simp [zProdFin, zPow]
  | succ k ih =>
    rw [zProdFin, ih (fun i => e i.succ), ← zPow_add, Fin.sum_univ_succ]

private lemma zSum_row_val {b m : ℕ} (P : Finset (Fin b × Fin m)) (i : Fin b) :
    let c := (Finset.univ.filter (fun j : Fin m => (i, j) ∈ P)).card
    zSum (Finset.univ : Finset (Fin m)) (fun j => zPow (if (i, j) ∈ P then 1 else 0)) =
      ((m : ℤ) - (c : ℤ), (c : ℤ)) := by
  classical
  intro c
  unfold zSum
  have h1 : ∀ j : Fin m, (zPow (if (i, j) ∈ P then 1 else 0)).1 = if (i, j) ∈ P then 0 else 1 := by
    intro j; split_ifs <;> rfl
  have h2 : ∀ j : Fin m, (zPow (if (i, j) ∈ P then 1 else 0)).2 = if (i, j) ∈ P then 1 else 0 := by
    intro j; split_ifs <;> rfl
  simp_rw [h1, h2]
  have hc_le : c ≤ m := by
    calc c ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hsum2 : (∑ j : Fin m, (if (i, j) ∈ P then (1 : ℤ) else 0)) = (c : ℤ) := by
    simp [c]
  have hsum1 : (∑ j : Fin m, (if (i, j) ∈ P then (0 : ℤ) else 1)) = (m : ℤ) - (c : ℤ) := by
    have hadd : (∑ j : Fin m, (if (i, j) ∈ P then (0 : ℤ) else 1)) +
        (∑ j : Fin m, (if (i, j) ∈ P then (1 : ℤ) else 0)) = (m : ℤ) := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ j : Fin m,
          (if (i, j) ∈ P then (0 : ℤ) else 1) + (if (i, j) ∈ P then (1 : ℤ) else 0) = 1 := by
        intro j; split_ifs <;> norm_num
      simp [hconst]
    linarith
  ext
  · exact hsum1
  · exact hsum2

private def graphOf {b m : ℕ} (f : Fin b → Fin m) : Finset (Fin b × Fin m) :=
  Finset.univ.image (fun i => (i, f i))

private lemma mem_graphOf {b m : ℕ} (f : Fin b → Fin m) (i : Fin b) (j : Fin m) :
    (i, j) ∈ graphOf f ↔ f i = j := by
  simp [graphOf, eq_comm]

private lemma card_graphOf_inter {b m : ℕ} (P : Finset (Fin b × Fin m)) (f : Fin b → Fin m) :
    (graphOf f ∩ P).card = ∑ i : Fin b, (if (i, f i) ∈ P then 1 else 0) := by
  classical
  have hbij : (graphOf f ∩ P).card = (Finset.univ.filter (fun i : Fin b => (i, f i) ∈ P)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_inter] at hp
      rw [Finset.mem_filter]
      have hpeq : f p.1 = p.2 := (mem_graphOf f p.1 p.2).mp hp.1
      exact ⟨Finset.mem_univ _, by rw [hpeq]; exact hp.2⟩
    · intro p1 hp1 p2 hp2 hEq
      have h1 : f p1.1 = p1.2 := (mem_graphOf f p1.1 p1.2).mp (Finset.mem_inter.mp hp1).1
      have h2 : f p2.1 = p2.2 := (mem_graphOf f p2.1 p2.2).mp (Finset.mem_inter.mp hp2).1
      exact Prod.ext hEq (by rw [← h1, ← h2, hEq])
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨(i, f i), Finset.mem_inter.mpr ⟨(mem_graphOf f i (f i)).mpr rfl, hi.2⟩, rfl⟩
  rw [hbij]
  simp

private def meetP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private def joinP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private def flipP {α : Type*} [DecidableEq α] (P X : Finset α) : Finset α :=
  (X \ P) ∪ (P \ X)

private lemma mem_flipP {α : Type*} [DecidableEq α] (P X : Finset α) (c : α) :
    c ∈ flipP P X ↔ (c ∈ X ∧ c ∉ P) ∨ (c ∈ P ∧ c ∉ X) := by
  simp [flipP]

private lemma flipP_meetP {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flipP P (meetP P X Y) = flipP P X ∩ flipP P Y := by
  ext c
  by_cases hc : c ∈ P <;> simp [flipP, meetP, hc]

private lemma flipP_joinP {α : Type*} [DecidableEq α] (P X Y : Finset α) :
    flipP P (joinP P X Y) = flipP P X ∪ flipP P Y := by
  ext c
  by_cases hc : c ∈ P
  · simp [flipP, joinP, hc]; tauto
  · simp [flipP, joinP, hc]

private lemma exists_min_max_P {α : Type*} [DecidableEq α] (P : Finset α)
    (F : Finset (Finset α)) (hne : F.Nonempty)
    (hmeet : ∀ X ∈ F, ∀ Y ∈ F, meetP P X Y ∈ F)
    (hjoin : ∀ X ∈ F, ∀ Y ∈ F, joinP P X Y ∈ F) :
    ∃ Xmin ∈ F, ∃ Xmax ∈ F, ∀ X ∈ F,
      flipP P Xmin ⊆ flipP P X ∧ flipP P X ⊆ flipP P Xmax := by
  classical
  have hgen : ∀ S : Finset (Finset α), S ⊆ F → S.Nonempty →
      ∃ A ∈ F, ∃ B ∈ F, ∀ X ∈ S, flipP P A ⊆ flipP P X ∧ flipP P X ⊆ flipP P B := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ hne; exact absurd hne (by simp)
    | insert X0 S' hX0 ih =>
      intro hsub _
      have hX0F : X0 ∈ F := hsub (Finset.mem_insert_self X0 S')
      by_cases hS' : S'.Nonempty
      · obtain ⟨A', hA'F, B', hB'F, hAB'⟩ := ih (fun X hX => hsub (Finset.mem_insert_of_mem hX)) hS'
        refine ⟨meetP P X0 A', hmeet X0 hX0F A' hA'F, joinP P X0 B', hjoin X0 hX0F B' hB'F, ?_⟩
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXS'
        · rw [flipP_meetP, flipP_joinP]
          exact ⟨Finset.inter_subset_left, Finset.subset_union_left⟩
        · rw [flipP_meetP, flipP_joinP]
          have h := hAB' X hXS'
          exact ⟨Finset.inter_subset_right.trans h.1, h.2.trans Finset.subset_union_right⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hS'
        subst hS'
        refine ⟨X0, hX0F, X0, hX0F, ?_⟩
        intro X hX
        rw [Finset.mem_singleton.mp hX]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  exact hgen F Finset.Subset.rfl hne

private lemma legal_iff_graphOf {b m : ℕ} (X : Finset (Fin b × Fin m)) :
    (∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j) ↔
      ∃ f : Fin b ↪ Fin m, X = graphOf f := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, by ext ⟨i, j⟩; rw [hf i j, mem_graphOf]⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, fun i j => mem_graphOf f i j⟩

private lemma piece_bounds {b m : ℕ} (hb : b ≤ 4) (P : Finset (Fin b × Fin m))
    (F : Finset (Finset (Fin b × Fin m))) (hne : F.Nonempty)
    (hleg : ∀ X ∈ F, ∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j)
    (hclosed : ∀ X ∈ F, ∀ Y ∈ F,
      X.image Prod.snd = Y.image Prod.snd ∧ meetP P X Y ∈ F ∧ joinP P X Y ∈ F) :
    F.card ^ 2 ≤ 2 ^ b ∧ zNorm (zSum F (fun X => zPow (X ∩ P).card)) ≤ 1 := by
  classical
  obtain ⟨Xmin, hXminF, Xmax, hXmaxF, hminmax⟩ :=
    exists_min_max_P P F hne (fun X hX Y hY => (hclosed X hX Y hY).2.1)
      (fun X hX Y hY => (hclosed X hX Y hY).2.2)
  obtain ⟨fMin, hfMin⟩ := (legal_iff_graphOf Xmin).mp (hleg Xmin hXminF)
  obtain ⟨fMax, hfMax⟩ := (legal_iff_graphOf Xmax).mp (hleg Xmax hXmaxF)
  have hcol_eq : ∀ i : Fin b, ∃ j : Fin b, fMin j = fMax i := by
    intro i
    have himg : Xmin.image Prod.snd = Xmax.image Prod.snd := (hclosed Xmin hXminF Xmax hXmaxF).1
    have hmemMax : fMax i ∈ Xmax.image Prod.snd := by
      rw [Finset.mem_image]
      exact ⟨(i, fMax i), by rw [hfMax, mem_graphOf], rfl⟩
    rw [← himg, Finset.mem_image] at hmemMax
    rcases hmemMax with ⟨⟨j, col⟩, hjmem, rfl⟩
    rw [hfMin, mem_graphOf] at hjmem
    exact ⟨j, hjmem⟩
  let sigma : Fin b → Fin b := fun i => Classical.choose (hcol_eq i)
  have hsigma : ∀ i : Fin b, fMin (sigma i) = fMax i := fun i => Classical.choose_spec (hcol_eq i)
  have hsigma_inj : Function.Injective sigma := by
    intro i1 i2 hEq
    apply fMax.injective
    rw [← hsigma i1, ← hsigma i2, hEq]
  have hsigma_bij : Function.Bijective sigma :=
    (Finite.injective_iff_bijective).mp hsigma_inj
  have hXmin_P : ∀ c ∈ Xmin, c ∉ Xmax → c ∈ P := by
    intro c hc1 hc2
    have hsub := (hminmax Xmax hXmaxF).1
    by_contra hcP
    have hmem : c ∈ flipP P Xmin := (mem_flipP P Xmin c).mpr (Or.inl ⟨hc1, hcP⟩)
    have hmem2 := (mem_flipP P Xmax c).mp (hsub hmem)
    rcases hmem2 with ⟨h, _⟩ | ⟨h, _⟩
    · exact hc2 h
    · exact hcP h
  have hXmax_nP : ∀ c ∈ Xmax, c ∉ Xmin → c ∉ P := by
    intro c hc1 hc2 hcP
    have hsub := (hminmax Xmax hXmaxF).1
    have hmem : c ∈ flipP P Xmin := (mem_flipP P Xmin c).mpr (Or.inr ⟨hcP, hc2⟩)
    have hmem2 := (mem_flipP P Xmax c).mp (hsub hmem)
    rcases hmem2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hcP
    · exact h hc1
  have hbetween : ∀ X ∈ F, Xmin ∩ Xmax ⊆ X ∧ X ⊆ Xmin ∪ Xmax := by
    intro X hXF
    have h1 := (hminmax X hXF).1
    have h2 := (hminmax X hXF).2
    constructor
    · intro c hc
      rcases Finset.mem_inter.mp hc with ⟨hc1, hc2⟩
      by_cases hcP : c ∈ P
      · by_contra hcX
        have hm : c ∈ flipP P X := (mem_flipP P X c).mpr (Or.inr ⟨hcP, hcX⟩)
        rcases (mem_flipP P Xmax c).mp (h2 hm) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h hcP
        · exact h hc2
      · have hm : c ∈ flipP P Xmin := (mem_flipP P Xmin c).mpr (Or.inl ⟨hc1, hcP⟩)
        rcases (mem_flipP P X c).mp (h1 hm) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hcP
    · intro c hc
      rw [Finset.mem_union]
      by_cases hcP : c ∈ P
      · left
        by_contra hc1
        have hm : c ∈ flipP P Xmin := (mem_flipP P Xmin c).mpr (Or.inr ⟨hcP, hc1⟩)
        rcases (mem_flipP P X c).mp (h1 hm) with ⟨_, h⟩ | ⟨_, h⟩
        · exact h hcP
        · exact h hc
      · right
        have hm : c ∈ flipP P X := (mem_flipP P X c).mpr (Or.inl ⟨hc, hcP⟩)
        rcases (mem_flipP P Xmax c).mp (h2 hm) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h hcP
  let Diff : Finset (Fin b) := Finset.univ.filter (fun i => fMin i ≠ fMax i)
  let A : Finset (Fin b × Fin m) → Finset (Fin b) :=
    fun X => Diff.filter (fun i => (i, fMin i) ∈ X)
  have hDiff_sigma : ∀ i : Fin b, i ∈ Diff ↔ sigma i ≠ i := by
    intro i
    simp only [Diff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hne hEq; apply hne; rw [← hsigma i, hEq]
    · intro hne hEq; apply hne; apply fMin.injective; rw [hsigma i, hEq]
  have hDiff_inv : ∀ i : Fin b, i ∈ Diff ↔ sigma i ∈ Diff := by
    intro i
    rw [hDiff_sigma, hDiff_sigma]
    constructor
    · intro h hEq; exact h (hsigma_inj hEq)
    · intro h hEq; exact h (congrArg sigma hEq)
  have hA_inj : ∀ X ∈ F, ∀ Y ∈ F, A X = A Y → X = Y := by
    intro X hXF Y hYF hEq
    obtain ⟨fX, hfX⟩ := (legal_iff_graphOf X).mp (hleg X hXF)
    obtain ⟨fY, hfY⟩ := (legal_iff_graphOf Y).mp (hleg Y hYF)
    have hfXY : ∀ i : Fin b, fX i = fY i := by
      intro i
      have hXi : (i, fX i) ∈ Xmin ∪ Xmax := (hbetween X hXF).2 (by rw [hfX, mem_graphOf])
      have hYi : (i, fY i) ∈ Xmin ∪ Xmax := (hbetween Y hYF).2 (by rw [hfY, mem_graphOf])
      rw [Finset.mem_union, hfMin, hfMax, mem_graphOf, mem_graphOf] at hXi hYi
      by_cases hdi : fMin i = fMax i
      · rcases hXi with h1 | h1 <;> rcases hYi with h2 | h2 <;> simp only [← h1, ← h2, hdi]
      · have hiD : i ∈ Diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdi⟩
        have himem : i ∈ A X ↔ i ∈ A Y := by rw [hEq]
        simp only [A, Finset.mem_filter, hiD, true_and, hfX, hfY, mem_graphOf] at himem
        rcases hXi with h1 | h1
        · have h2 : fY i = fMin i := (himem.mp h1.symm)
          rw [← h1, h2]
        · have h2' : fY i ≠ fMin i := by
            intro hh
            have hx := himem.mpr hh
            exact hdi (hx.symm.trans h1.symm)
          rcases hYi with hy | hy
          · exact absurd hy.symm h2'
          · rw [← h1, ← hy]
    rw [hfX, hfY]
    ext ⟨i, j⟩
    rw [mem_graphOf, mem_graphOf, hfXY i]
  have hA_sigma' : ∀ X ∈ F, ∀ i : Fin b, sigma i ∈ A X → i ∈ A X := by
    intro X hXF i hsiA
    obtain ⟨fX, hfX⟩ := (legal_iff_graphOf X).mp (hleg X hXF)
    have hsiD : sigma i ∈ Diff := (Finset.mem_filter.mp hsiA).1
    have hiD : i ∈ Diff := (hDiff_inv i).mpr hsiD
    have hsi_ne : sigma i ≠ i := (hDiff_sigma i).mp hiD
    have hfXsi : fX (sigma i) = fMin (sigma i) := by
      have hm := (Finset.mem_filter.mp hsiA).2
      rw [hfX, mem_graphOf] at hm; exact hm
    have hmem : (i, fX i) ∈ Xmin ∪ Xmax :=
      (hbetween X hXF).2 (by rw [hfX, mem_graphOf])
    rw [Finset.mem_union, hfMin, hfMax, mem_graphOf, mem_graphOf] at hmem
    rcases hmem with h1 | h2
    · exact Finset.mem_filter.mpr ⟨hiD, by rw [hfX, mem_graphOf]; exact h1.symm⟩
    · exfalso
      have hEq : fX i = fX (sigma i) := by rw [← h2, ← hsigma i, hfXsi]
      exact hsi_ne (fX.injective hEq).symm
  have hA_sigma_iff : ∀ X ∈ F, ∀ i : Fin b, i ∈ A X ↔ sigma i ∈ A X := by
    intro X hXF
    have hcard_pre : ((A X).image sigma).card = (A X).card :=
      Finset.card_image_of_injective _ hsigma_inj
    have hsub : A X ⊆ (A X).image sigma := by
      intro j hj
      obtain ⟨i, rfl⟩ := hsigma_bij.2 j
      exact Finset.mem_image.mpr ⟨i, hA_sigma' X hXF i hj, rfl⟩
    have heq_img : (A X).image sigma = A X :=
      (Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_pre)).symm
    intro i
    constructor
    · intro hi
      rw [← heq_img]
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · exact hA_sigma' X hXF i
  have hA_meet : ∀ X ∈ F, ∀ Y ∈ F, A (meetP P X Y) = A X ∪ A Y := by
    intro X _ Y _
    ext i
    simp only [A, Finset.mem_union, Finset.mem_filter]
    by_cases hiD : i ∈ Diff
    · have hne : fMin i ≠ fMax i := (Finset.mem_filter.mp hiD).2
      have hcMin : (i, fMin i) ∈ Xmin := by rw [hfMin, mem_graphOf]
      have hcNotMax : (i, fMin i) ∉ Xmax := by rw [hfMax, mem_graphOf]; exact Ne.symm hne
      have hcP : (i, fMin i) ∈ P := hXmin_P _ hcMin hcNotMax
      simp [hiD, meetP, hcP]
    · simp [hiD]
  have hA_join : ∀ X ∈ F, ∀ Y ∈ F, A (joinP P X Y) = A X ∩ A Y := by
    intro X _ Y _
    ext i
    simp only [A, Finset.mem_inter, Finset.mem_filter]
    by_cases hiD : i ∈ Diff
    · have hne : fMin i ≠ fMax i := (Finset.mem_filter.mp hiD).2
      have hcMin : (i, fMin i) ∈ Xmin := by rw [hfMin, mem_graphOf]
      have hcNotMax : (i, fMin i) ∉ Xmax := by rw [hfMax, mem_graphOf]; exact Ne.symm hne
      have hcP : (i, fMin i) ∈ P := hXmin_P _ hcMin hcNotMax
      simp [hiD, joinP, hcP]
    · simp [hiD]
  have hA_Xmin : A Xmin = Diff := by
    ext i; simp [A, hfMin, mem_graphOf]
  have hA_Xmax : A Xmax = ∅ := by
    ext i
    simp only [A, Diff, Finset.mem_filter, Finset.mem_univ, true_and, hfMax, mem_graphOf,
      Finset.notMem_empty, iff_false, not_and]
    intro hne hEq; exact hne hEq.symm
  let c0 : ℕ := ((Xmin ∩ Xmax) ∩ P).card
  have hcard_P : ∀ X ∈ F, (X ∩ P).card = c0 + (A X).card := by
    intro X hXF
    obtain ⟨fX, hfX⟩ := (legal_iff_graphOf X).mp (hleg X hXF)
    have hpart : X ∩ P = ((Xmin ∩ Xmax) ∩ P) ∪ (X ∩ (Xmin \ Xmax)) := by
      ext c
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hcX, hcP⟩
        have hcu := (hbetween X hXF).2 hcX
        rw [Finset.mem_union] at hcu
        by_cases hcMax : c ∈ Xmax
        · by_cases hcMin : c ∈ Xmin
          · left; exact ⟨⟨hcMin, hcMax⟩, hcP⟩
          · exact absurd hcP (hXmax_nP c hcMax hcMin)
        · rcases hcu with hcMin | hcM
          · right; exact ⟨hcX, hcMin, hcMax⟩
          · exact absurd hcM hcMax
      · rintro (⟨⟨hcMin, hcMax⟩, hcP⟩ | ⟨hcX, hcMin, hcMax⟩)
        · exact ⟨(hbetween X hXF).1 (Finset.mem_inter.mpr ⟨hcMin, hcMax⟩), hcP⟩
        · exact ⟨hcX, hXmin_P c hcMin hcMax⟩
    have hdisj : Disjoint ((Xmin ∩ Xmax) ∩ P) (X ∩ (Xmin \ Xmax)) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    have hbij : (X ∩ (Xmin \ Xmax)).card = (A X).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_inter.mp hp with ⟨hpX, hpSd⟩
        rcases Finset.mem_sdiff.mp hpSd with ⟨hpMin, hpNotMax⟩
        rw [hfMin, mem_graphOf] at hpMin
        rw [hfMax, mem_graphOf] at hpNotMax
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro hEq; exact hpNotMax (hEq.symm.trans hpMin)
        · rwa [hpMin]
      · intro p1 hp1 p2 hp2 hEq
        have h1 : fMin p1.1 = p1.2 := (mem_graphOf fMin p1.1 p1.2).mp (hfMin ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp1).2).1)
        have h2 : fMin p2.1 = p2.2 := (mem_graphOf fMin p2.1 p2.2).mp (hfMin ▸ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2).2).1)
        exact Prod.ext hEq (by rw [← h1, ← h2, hEq])
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiD, hiX⟩
        have hne : fMin i ≠ fMax i := (Finset.mem_filter.mp hiD).2
        refine ⟨(i, fMin i), Finset.mem_inter.mpr ⟨hiX, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩, rfl⟩
        · rw [hfMin, mem_graphOf]
        · rw [hfMax, mem_graphOf]; exact Ne.symm hne
    rw [hpart, Finset.card_union_of_disjoint hdisj, hbij]
  let AF : Finset (Finset (Fin b)) := F.image A
  have hAF_card : AF.card = F.card := Finset.card_image_of_injOn (fun X hX Y hY h => hA_inj X hX Y hY h)
  have hsum_eq : zSum F (fun X => zPow (X ∩ P).card) =
      zMul (zPow c0) (zSum AF (fun T => zPow T.card)) := by
    rw [zSum_mul_left, zSum_image (fun X hX Y hY h => hA_inj X hX Y hY h)]
    unfold zSum
    congr 1 <;> apply Finset.sum_congr rfl <;> intro X hX <;> dsimp only <;> rw [hcard_P X hX, zPow_add]
  have hAF_sub : ∀ T ∈ AF, T ⊆ Diff := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨X, _, rfl⟩
    exact Finset.filter_subset _ _
  have hAF_empty : ∅ ∈ AF := Finset.mem_image.mpr ⟨Xmax, hXmaxF, hA_Xmax⟩
  have hAF_Diff : Diff ∈ AF := Finset.mem_image.mpr ⟨Xmin, hXminF, hA_Xmin⟩
  have hAF_inter : ∀ T1 ∈ AF, ∀ T2 ∈ AF, T1 ∩ T2 ∈ AF := by
    intro T1 h1 T2 h2
    rcases Finset.mem_image.mp h1 with ⟨X1, hX1, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨X2, hX2, rfl⟩
    exact Finset.mem_image.mpr ⟨joinP P X1 X2, (hclosed X1 hX1 X2 hX2).2.2, hA_join X1 hX1 X2 hX2⟩
  have hAF_inv : ∀ T ∈ AF, ∀ i : Fin b, i ∈ T ↔ sigma i ∈ T := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨X, hX, rfl⟩
    exact hA_sigma_iff X hX
  have hinv_ge2 : ∀ T : Finset (Fin b), T ⊆ Diff → (∀ i, i ∈ T ↔ sigma i ∈ T) →
      T.Nonempty → 2 ≤ T.card := by
    intro T hsub hinv ⟨i, hi⟩
    have hsi : sigma i ∈ T := (hinv i).mp hi
    have hne : sigma i ≠ i := (hDiff_sigma i).mp (hsub hi)
    have h2 : ({i, sigma i} : Finset (Fin b)) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · rw [Finset.mem_singleton.mp hx']; exact hsi
    have hc : ({i, sigma i} : Finset (Fin b)).card = 2 := Finset.card_pair hne.symm
    calc 2 = ({i, sigma i} : Finset (Fin b)).card := hc.symm
      _ ≤ T.card := Finset.card_le_card h2
  have hT_card_cases : ∀ T ∈ AF, (T = ∅ ∨ 2 ≤ T.card) ∧ (T = Diff ∨ 2 ≤ (Diff \ T).card) := by
    intro T hT
    have hsub := hAF_sub T hT
    have hinv := hAF_inv T hT
    constructor
    · by_cases hne : T.Nonempty
      · right; exact hinv_ge2 T hsub hinv hne
      · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
    · by_cases hne : (Diff \ T).Nonempty
      · right
        apply hinv_ge2 (Diff \ T) Finset.sdiff_subset _ hne
        intro i
        simp only [Finset.mem_sdiff]
        rw [hDiff_inv i, hinv i]
      · left
        have hs0 : Diff \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hs0)
  have hDiff_le : Diff.card ≤ b := by
    calc Diff.card ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_filter_le _ _
      _ = b := by simp
  have hDiff_ne1 : Diff.card ≠ 1 := by
    intro h1
    have hne : Diff.Nonempty := Finset.card_pos.mp (by omega)
    have h2 := hinv_ge2 Diff Finset.Subset.rfl hDiff_inv hne
    omega
  rw [← hAF_card, hsum_eq, zNorm_mul, zNorm_pow, one_mul]
  have hd_cases : Diff.card = 0 ∨ Diff.card = 2 ∨ Diff.card = 3 ∨ Diff.card = 4 := by omega
  rcases hd_cases with hd0 | hd2 | hd3 | hd4
  · have hD0 : Diff = ∅ := Finset.card_eq_zero.mp hd0
    have hAF1 : AF = {∅} := by
      ext T
      simp only [Finset.mem_singleton]
      constructor
      · intro hT; exact Finset.subset_empty.mp (hD0 ▸ hAF_sub T hT)
      · rintro rfl; exact hAF_empty
    rw [hAF1]
    constructor
    · simp; exact Nat.one_le_two_pow
    · rw [zSum_singleton]
      simp [zNorm_pow]
  · have hAF2 : AF = {∅, Diff} := by
      ext T
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hT
        have hc := hT_card_cases T hT
        have hadd : (Diff \ T).card + T.card = Diff.card := Finset.card_sdiff_add_card_eq_card (hAF_sub T hT)
        rcases hc.1 with rfl | h1
        · left; rfl
        · rcases hc.2 with rfl | h2
          · right; rfl
          · omega
      · rintro (rfl | rfl)
        · exact hAF_empty
        · exact hAF_Diff
    have hne0 : (∅ : Finset (Fin b)) ≠ Diff := by intro h; rw [← h] at hd2; simp at hd2
    rw [hAF2, Finset.card_pair hne0]
    constructor
    · have hb2 : 2 ≤ b := by omega
      calc 2 ^ 2 = 2 ^ 2 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
    · rw [zSum_insert (by simp [hne0]), zSum_singleton, Finset.card_empty, hd2]
      decide
  · have hAF2 : AF = {∅, Diff} := by
      ext T
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hT
        have hc := hT_card_cases T hT
        have hadd : (Diff \ T).card + T.card = Diff.card := Finset.card_sdiff_add_card_eq_card (hAF_sub T hT)
        rcases hc.1 with rfl | h1
        · left; rfl
        · rcases hc.2 with rfl | h2
          · right; rfl
          · omega
      · rintro (rfl | rfl)
        · exact hAF_empty
        · exact hAF_Diff
    have hne0 : (∅ : Finset (Fin b)) ≠ Diff := by intro h; rw [← h] at hd3; simp at hd3
    rw [hAF2, Finset.card_pair hne0]
    constructor
    · have hb2 : 2 ≤ b := by omega
      calc 2 ^ 2 = 2 ^ 2 := rfl
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb2
    · rw [zSum_insert (by simp [hne0]), zSum_singleton, Finset.card_empty, hd3]
      decide
  · let Mid := AF.filter (fun T => T.card = 2)
    have hAF_part : AF = {∅, Diff} ∪ Mid := by
      ext T
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Mid, Finset.mem_filter]
      constructor
      · intro hT
        have hc := hT_card_cases T hT
        have hadd : (Diff \ T).card + T.card = Diff.card := Finset.card_sdiff_add_card_eq_card (hAF_sub T hT)
        rcases hc.1 with rfl | h1
        · left; left; rfl
        · rcases hc.2 with rfl | h2
          · left; right; rfl
          · right; exact ⟨hT, by omega⟩
      · rintro ((rfl | rfl) | ⟨hT, _⟩)
        · exact hAF_empty
        · exact hAF_Diff
        · exact hT
    have hne0 : (∅ : Finset (Fin b)) ≠ Diff := by intro h; rw [← h] at hd4; simp at hd4
    have hdisj_mid : Disjoint ({∅, Diff} : Finset (Finset (Fin b))) Mid := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      have hc2 : T.card = 2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h1'
      · simp at hc2
      · rw [Finset.mem_singleton.mp h1'] at hc2; omega
    have hMid_pw : Set.PairwiseDisjoint (Mid : Set (Finset (Fin b))) id := by
      intro T1 h1 T2 h2 hne
      rw [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hinter : T1 ∩ T2 ∈ AF := hAF_inter T1 h1.1 T2 h2.1
      have hc := (hT_card_cases (T1 ∩ T2) hinter).1
      rcases hc with h0 | hge2
      · exact Finset.disjoint_iff_inter_eq_empty.mpr h0
      · exfalso
        have hle1 : (T1 ∩ T2).card ≤ T1.card := Finset.card_le_card Finset.inter_subset_left
        have hle2 : (T1 ∩ T2).card ≤ T2.card := Finset.card_le_card Finset.inter_subset_right
        have heq1 : T1 ∩ T2 = T1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : T1 ∩ T2 = T2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne (heq1.symm.trans heq2)
    have hMid_le2 : Mid.card ≤ 2 := by
      have hbi : (Mid.biUnion id).card = ∑ T ∈ Mid, T.card := Finset.card_biUnion hMid_pw
      have hsum2 : ∑ T ∈ Mid, T.card = 2 * Mid.card := by
        calc ∑ T ∈ Mid, T.card = ∑ _T ∈ Mid, 2 :=
              Finset.sum_congr rfl (fun T hT => (Finset.mem_filter.mp hT).2)
          _ = 2 * Mid.card := by simp [mul_comm]
      have hsub : Mid.biUnion id ⊆ Diff := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨T, hT, hxT⟩
        exact hAF_sub T (Finset.mem_filter.mp hT).1 hxT
      have hle4 : (Mid.biUnion id).card ≤ 4 := by
        calc (Mid.biUnion id).card ≤ Diff.card := Finset.card_le_card hsub
          _ = 4 := hd4
      omega
    have hAF_sz : AF.card = 2 + Mid.card := by
      rw [hAF_part, Finset.card_union_of_disjoint hdisj_mid, Finset.card_pair hne0]
    have hMid_sum : zSum Mid (fun T => zPow T.card) = ((Mid.card : ℤ) * (zPow 2).1, (Mid.card : ℤ) * (zPow 2).2) := by
      unfold zSum
      have h1 : ∑ T ∈ Mid, (zPow T.card).1 = (Mid.card : ℤ) * (zPow 2).1 := by
        calc ∑ T ∈ Mid, (zPow T.card).1 = ∑ _T ∈ Mid, (zPow 2).1 :=
              Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2])
          _ = (Mid.card : ℤ) * (zPow 2).1 := by simp
      have h2 : ∑ T ∈ Mid, (zPow T.card).2 = (Mid.card : ℤ) * (zPow 2).2 := by
        calc ∑ T ∈ Mid, (zPow T.card).2 = ∑ _T ∈ Mid, (zPow 2).2 :=
              Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).2])
          _ = (Mid.card : ℤ) * (zPow 2).2 := by simp
      ext
      · exact h1
      · exact h2
    constructor
    · have hb4 : b = 4 := by omega
      subst hb4
      rw [hAF_sz]
      have hle4 : 2 + Mid.card ≤ 4 := by omega
      nlinarith
    · rw [hAF_part, zSum_union hdisj_mid, zSum_insert (by simp [hne0]), zSum_singleton,
        Finset.card_empty, hd4, hMid_sum]
      have hm_cases : Mid.card = 0 ∨ Mid.card = 1 ∨ Mid.card = 2 := by omega
      rcases hm_cases with hm0 | hm1 | hm2
      · rw [hm0]; decide
      · rw [hm1]; decide
      · rw [hm2]; decide

private lemma bernoulli_pow (a b : ℕ) : ∀ n : ℕ, a ^ n + n * a ^ (n - 1) * b ≤ (a + b) ^ n
  | 0 => by simp
  | 1 => by simp
  | k + 1 => by
    have ih := bernoulli_pow a b k
    cases k with
    | zero => simp
    | succ j =>
      have h1 : (a + b) ^ (j + 2) = (a + b) ^ (j + 1) * (a + b) := by ring
      rw [h1]
      have h2 : (a ^ (j + 1) + (j + 1) * a ^ j * b) * (a + b) ≤ (a + b) ^ (j + 1) * (a + b) :=
        Nat.mul_le_mul_right (a + b) ih
      have h3 : a ^ (j + 2) + (j + 2) * a ^ (j + 1) * b ≤
          (a ^ (j + 1) + (j + 1) * a ^ j * b) * (a + b) := by
        have hexp : (a ^ (j + 1) + (j + 1) * a ^ j * b) * (a + b) =
            a ^ (j + 2) + (j + 2) * a ^ (j + 1) * b + (j + 1) * a ^ j * b * b := by ring
        omega
      exact le_trans h3 h2

private lemma small_m_ineq : ∀ m b : ℕ, 1 ≤ b → b ≤ 4 → b ≤ m → m < 48 →
    3 ^ b * (m - b + 1) ^ 32 ≤ 2 ^ b * (m + 1) ^ 32 := by
  have hfin : ∀ m : Fin 48, ∀ b : Fin 5, 1 ≤ b.val → b.val ≤ m.val →
      3 ^ b.val * (m.val - b.val + 1) ^ 32 ≤ 2 ^ b.val * (m.val + 1) ^ 32 := by
    decide
  intro m b hb1 hb4 hbm hm48
  exact hfin ⟨m, hm48⟩ ⟨b, by omega⟩ hb1 hbm

private lemma descFactorial_mul_fac : ∀ b m : ℕ, b ≤ m →
    m.descFactorial b * (m - b).factorial = m.factorial
  | 0, m, _ => by simp
  | k + 1, m, hbm => by
    have h1 : m.descFactorial (k + 1) = (m - k) * m.descFactorial k := Nat.descFactorial_succ m k
    have h2 : (m - k).factorial = (m - k) * (m - (k + 1)).factorial := by
      obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
      have hj' : m - (k + 1) = j := by omega
      rw [hj, hj', Nat.factorial_succ]
    rw [h1]
    calc (m - k) * m.descFactorial k * (m - (k + 1)).factorial
        = m.descFactorial k * ((m - k) * (m - (k + 1)).factorial) := by ring
      _ = m.descFactorial k * (m - k).factorial := by rw [← h2]
      _ = m.factorial := descFactorial_mul_fac k m (by omega)

private lemma card_inj_fun : ∀ b m : ℕ,
    ((Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective).card = m.descFactorial b
  | 0, m => by
    classical
    have h1 : (Finset.univ : Finset (Fin 0 → Fin m)).filter Function.Injective = {Fin.elim0} := by
      ext f
      have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hf, iff_true]
      intro a; exact Fin.elim0 a
    rw [h1]; simp
  | k + 1, 0 => by
    classical
    have h0 : (Finset.univ : Finset (Fin (k + 1) → Fin 0)).filter Function.Injective = ∅ := by
      ext f; simp
    rw [h0]; simp [Nat.descFactorial_succ]
  | k + 1, m + 1 => by
    classical
    let S := (Finset.univ : Finset (Fin (k + 1) → Fin (m + 1))).filter Function.Injective
    let T := (Finset.univ : Finset (Fin k → Fin m)).filter Function.Injective
    let mkF : Fin (m + 1) × (Fin k → Fin m) → (Fin (k + 1) → Fin (m + 1)) :=
      fun p => Fin.cons p.1 (fun i => p.1.succAbove (p.2 i))
    have hex_sa : ∀ (j y : Fin (m + 1)), y ≠ j → ∃ x : Fin m, j.succAbove x = y := by
      intro j y hne
      by_cases hlt : y.val < j.val
      · refine ⟨⟨y.val, by omega⟩, ?_⟩
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        have hc : y.val < j.val := hlt
        simp [hc]
      · refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
        have hgt : j.val < y.val := by
          have : y.val ≠ j.val := fun h => hne (Fin.ext h)
          omega
        have hnot : ¬ y.val - 1 < j.val := by omega
        simp [hnot]
        omega
    have hbij : S.card = ((Finset.univ : Finset (Fin (m + 1))) ×ˢ T).card := by
      symm
      refine Finset.card_bij (fun p _ => mkF p) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨_, hg⟩
        have hginj : Function.Injective p.2 := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hEq
        · rfl
        · simp only [mkF, Fin.cons_zero, Fin.cons_succ] at hEq
          exact absurd hEq.symm (Fin.succAbove_ne p.1 (p.2 b'))
        · simp only [mkF, Fin.cons_zero, Fin.cons_succ] at hEq
          exact absurd hEq (Fin.succAbove_ne p.1 (p.2 a'))
        · simp only [mkF, Fin.cons_succ] at hEq
          exact congrArg Fin.succ (hginj (Fin.succAbove_right_injective hEq))
      · intro p1 _ p2 _ hEq
        have h0 : p1.1 = p2.1 := by
          have := congrFun hEq 0
          simpa [mkF] using this
        apply Prod.ext h0
        funext i
        have hi := congrFun hEq i.succ
        simp only [mkF, Fin.cons_succ, h0] at hi
        exact Fin.succAbove_right_injective hi
      · intro f hf
        have hfinj : Function.Injective f := (Finset.mem_filter.mp hf).2
        have hne : ∀ i : Fin k, f i.succ ≠ f 0 := fun i h => Fin.succ_ne_zero i (hfinj h)
        let g : Fin k → Fin m := fun i => Classical.choose (hex_sa (f 0) (f i.succ) (hne i))
        have hsg : ∀ i : Fin k, (f 0).succAbove (g i) = f i.succ := fun i =>
          Classical.choose_spec (hex_sa (f 0) (f i.succ) (hne i))
        have hginj : Function.Injective g := by
          intro i1 i2 hEq
          have h1 : f i1.succ = f i2.succ := by rw [← hsg i1, ← hsg i2, hEq]
          exact Fin.succ_injective _ (hfinj h1)
        refine ⟨(f 0, g), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hginj⟩⟩, ?_⟩
        funext i
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp [mkF]
        · simp [mkF, hsg i']
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, card_inj_fun k m,
      Nat.succ_descFactorial_succ]

private lemma desc_pow_diff (b m : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) (hbm : b ≤ m) :
    2 * (m ^ b - m.descFactorial b) ≤ b * (b - 1) * m ^ (b - 1) := by
  have hbc : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hbc with rfl | rfl | rfl | rfl
  · simp [Nat.descFactorial]
  · have hdesc : m.descFactorial 2 = m * (m - 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hdesc]
    have hmul : m * (m - 1) + m = m * m := by
      cases m with
      | zero => omega
      | succ k => simp; ring
    have hsub : m ^ 2 - m * (m - 1) = m := by
      have : m ^ 2 = m * m := by ring
      omega
    rw [hsub]; simp
  · have hdesc : m.descFactorial 3 = m * (m - 1) * (m - 2) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hdesc]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hle : (k + 3) * (k + 2) * (k + 1) ≤ (k + 3) ^ 3 := by nlinarith
    have hdif : (k + 3) ^ 3 - (k + 3) * (k + 2) * (k + 1) = 3 * (k + 3) ^ 2 - 2 * (k + 3) := by
      zify [hle, (by nlinarith : 2 * (k + 3) ≤ 3 * (k + 3) ^ 2)]
      ring
    have hsub1 : k + 3 - 1 = k + 2 := by omega
    have hsub2 : k + 3 - 2 = k + 1 := by omega
    rw [hsub1, hsub2, hdif]
    have h3 : 2 * (3 * (k + 3) ^ 2 - 2 * (k + 3)) ≤ 6 * (k + 3) ^ 2 := by omega
    simpa using h3
  · have hdesc : m.descFactorial 4 = m * (m - 1) * (m - 2) * (m - 3) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    rw [hdesc]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
    have hsub1 : k + 4 - 1 = k + 3 := by omega
    have hsub2 : k + 4 - 2 = k + 2 := by omega
    have hsub3 : k + 4 - 3 = k + 1 := by omega
    rw [hsub1, hsub2, hsub3]
    have hle : (k + 4) * (k + 3) * (k + 2) * (k + 1) ≤ (k + 4) ^ 4 := by
      calc (k + 4) * (k + 3) * (k + 2) * (k + 1)
          ≤ (k + 4) * (k + 4) * (k + 4) * (k + 4) := by gcongr <;> omega
        _ = (k + 4) ^ 4 := by ring
    have hdif : 2 * ((k + 4) ^ 4 - (k + 4) * (k + 3) * (k + 2) * (k + 1)) ≤ 12 * (k + 4) ^ 3 := by
      zify [hle]
      have hsq : (0 : ℤ) ≤ ((k : ℤ) ^ 2) := sq_nonneg (k : ℤ)
      nlinarith
    simpa using hdif

private lemma large_m_poly (b m : ℕ) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) (hm : 48 ≤ m) :
    let fall := m.descFactorial b
    let E := m ^ b - fall
    fall ≤ m ^ b ∧
    4 ^ b * (m + 1) ^ 32 * E ^ 2 ≤
      3 ^ b * (m ^ b * (m + 1) ^ 16 - fall * (m - b + 1) ^ 16) ^ 2 := by
  intro fall E
  have hbm : b ≤ m := by omega
  have hfall_le : fall ≤ m ^ b := by
    dsimp only [fall]
    rw [← card_inj_fun b m]
    calc ((Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective).card
        ≤ (Finset.univ : Finset (Fin b → Fin m)).card := Finset.card_filter_le _ _
      _ = m ^ b := by simp
  refine ⟨hfall_le, ?_⟩
  let P0 : ℕ := (m - b + 1) ^ 16
  let P1 : ℕ := (m + 1) ^ 16
  have hle16 : P0 ≤ P1 := Nat.pow_le_pow_left (by omega) 16
  have hA_le_B : fall * P0 ≤ m ^ b * P1 := Nat.mul_le_mul hfall_le hle16
  have hbern : P0 + 16 * (m - b + 1) ^ 15 * b ≤ P1 := by
    have h := bernoulli_pow (m - b + 1) b 16
    have heq : m - b + 1 + b = m + 1 := by omega
    rw [heq] at h
    exact h
  have hpow_mul : P0 * (m + 15 * b + 1) ≤ P1 * (m - b + 1) := by
    have h1 : (P0 + 16 * (m - b + 1) ^ 15 * b) * (m - b + 1) ≤ P1 * (m - b + 1) :=
      Nat.mul_le_mul_right _ hbern
    have h2 : P0 * (m + 15 * b + 1) = (P0 + 16 * (m - b + 1) ^ 15 * b) * (m - b + 1) := by
      have : m + 15 * b + 1 = (m - b + 1) + 16 * b := by omega
      dsimp only [P0]; rw [this]; ring
    linarith
  have hdiff_pow : 16 * b * P1 ≤ (P1 - P0) * (m + 15 * b + 1) := by
    zify [hle16]
    have hpm : (P0 : ℤ) * ((m + 15 * b + 1 : ℕ) : ℤ) ≤ (P1 : ℤ) * ((m - b + 1 : ℕ) : ℤ) := by
      exact_mod_cast hpow_mul
    have hmb : ((m - b + 1 : ℕ) : ℤ) + 16 * (b : ℤ) = ((m + 15 * b + 1 : ℕ) : ℤ) := by
      have : m - b + 1 + 16 * b = m + 15 * b + 1 := by omega
      exact_mod_cast this
    push_cast at hpm hmb ⊢
    nlinarith
  have hE_le : 2 * E ≤ b * (b - 1) * m ^ (b - 1) := desc_pow_diff b m hb1 hb4 hbm
  have hquad : 4 ^ b * (m + 15 * b + 1) ^ 2 * (b * (b - 1)) ^ 2 ≤
      3 ^ b * (32 * b * m) ^ 2 := by
    have hbc : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
    rcases hbc with rfl | rfl | rfl | rfl
    · simp
    · nlinarith
    · nlinarith
    · nlinarith
  have hstep1 : m ^ b * (P1 - P0) ≤ m ^ b * P1 - fall * P0 := by
    let M : ℕ := m ^ b
    change M * (P1 - P0) ≤ M * P1 - fall * P0
    have hAB : fall * P0 ≤ M * P1 := hA_le_B
    zify [hle16, hAB]
    have hf' : (fall : ℤ) ≤ (M : ℤ) := by exact_mod_cast hfall_le
    nlinarith
  have hstep2 : 32 * b * m * (m ^ (b - 1) * P1) ≤
      2 * (m + 15 * b + 1) * (m ^ b * P1 - fall * P0) := by
    have hmb : m * m ^ (b - 1) = m ^ b := by
      cases b with
      | zero => omega
      | succ j => simp [pow_succ, mul_comm]
    calc 32 * b * m * (m ^ (b - 1) * P1)
        = 2 * m ^ b * (16 * b * P1) := by rw [← hmb]; ring
      _ ≤ 2 * m ^ b * ((P1 - P0) * (m + 15 * b + 1)) :=
          Nat.mul_le_mul_left _ hdiff_pow
      _ = 2 * (m + 15 * b + 1) * (m ^ b * (P1 - P0)) := by ring
      _ ≤ 2 * (m + 15 * b + 1) * (m ^ b * P1 - fall * P0) :=
          Nat.mul_le_mul_left _ hstep1
  have hpos : 0 < 4 * (m + 15 * b + 1) ^ 2 := by positivity
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hE2 : 4 * E ^ 2 ≤ (b * (b - 1)) ^ 2 * (m ^ (b - 1)) ^ 2 := by
    have hsq := Nat.mul_le_mul hE_le hE_le
    calc 4 * E ^ 2 = (2 * E) * (2 * E) := by ring
      _ ≤ (b * (b - 1) * m ^ (b - 1)) * (b * (b - 1) * m ^ (b - 1)) := hsq
      _ = (b * (b - 1)) ^ 2 * (m ^ (b - 1)) ^ 2 := by ring
  have hsq2 : (32 * b * m) ^ 2 * (m ^ (b - 1) * P1) ^ 2 ≤
      4 * (m + 15 * b + 1) ^ 2 * (m ^ b * P1 - fall * P0) ^ 2 := by
    have h := Nat.mul_le_mul hstep2 hstep2
    calc (32 * b * m) ^ 2 * (m ^ (b - 1) * P1) ^ 2
        = (32 * b * m * (m ^ (b - 1) * P1)) * (32 * b * m * (m ^ (b - 1) * P1)) := by ring
      _ ≤ (2 * (m + 15 * b + 1) * (m ^ b * P1 - fall * P0)) *
          (2 * (m + 15 * b + 1) * (m ^ b * P1 - fall * P0)) := h
      _ = 4 * (m + 15 * b + 1) ^ 2 * (m ^ b * P1 - fall * P0) ^ 2 := by ring
  have hP1sq : P1 ^ 2 = (m + 1) ^ 32 := by dsimp only [P1]; ring
  calc 4 * (m + 15 * b + 1) ^ 2 * (4 ^ b * (m + 1) ^ 32 * E ^ 2)
      = 4 ^ b * (m + 15 * b + 1) ^ 2 * P1 ^ 2 * (4 * E ^ 2) := by rw [hP1sq]; ring
    _ ≤ 4 ^ b * (m + 15 * b + 1) ^ 2 * P1 ^ 2 * ((b * (b - 1)) ^ 2 * (m ^ (b - 1)) ^ 2) :=
        Nat.mul_le_mul_left _ hE2
    _ = (4 ^ b * (m + 15 * b + 1) ^ 2 * (b * (b - 1)) ^ 2) * (m ^ (b - 1) * P1) ^ 2 := by ring
    _ ≤ (3 ^ b * (32 * b * m) ^ 2) * (m ^ (b - 1) * P1) ^ 2 :=
        Nat.mul_le_mul_right _ hquad
    _ = 3 ^ b * ((32 * b * m) ^ 2 * (m ^ (b - 1) * P1) ^ 2) := by ring
    _ ≤ 3 ^ b * (4 * (m + 15 * b + 1) ^ 2 * (m ^ b * P1 - fall * P0) ^ 2) :=
        Nat.mul_le_mul_left _ hsq2
    _ = 4 * (m + 15 * b + 1) ^ 2 * (3 ^ b * (m ^ b * P1 - fall * P0) ^ 2) := by ring

private lemma aux_sq_step (c X Y Z M : ℕ) (hZM : Z ≤ M)
    (hY2 : Y ^ 2 ≤ c * (M - Z) ^ 2) (hM2 : c * M ^ 2 ≤ (X + Y) ^ 2) :
    c * Z ^ 2 ≤ X ^ 2 := by
  by_contra hlt
  push Not at hlt
  have hXY2 : (X * Y) ^ 2 ≤ (c * Z * (M - Z)) ^ 2 := by
    calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
      _ ≤ (c * Z ^ 2) * (c * (M - Z) ^ 2) := Nat.mul_le_mul (le_of_lt hlt) hY2
      _ = (c * Z * (M - Z)) ^ 2 := by ring
  have hXY : X * Y ≤ c * Z * (M - Z) := by
    by_contra hgt
    push Not at hgt
    have hlt2 : (c * Z * (M - Z)) ^ 2 < (X * Y) ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
    omega
  have hexp : c * M ^ 2 = c * Z ^ 2 + 2 * (c * Z * (M - Z)) + c * (M - Z) ^ 2 := by
    let d := M - Z
    change c * M ^ 2 = c * Z ^ 2 + 2 * (c * Z * d) + c * d ^ 2
    have hMd : M = Z + d := (Nat.add_sub_of_le hZM).symm
    rw [hMd]; ring
  have hXY_exp : (X + Y) ^ 2 = X ^ 2 + 2 * (X * Y) + Y ^ 2 := by ring
  omega

private lemma step_k_bound {b m k : ℕ} (hb1 : 1 ≤ b) (hb4 : b ≤ 4) (hbm : b ≤ m)
    (P : Finset (Fin b × Fin m)) (F : Fin k → Finset (Finset (Fin b × Fin m)))
    (hpart : ∀ X : Finset (Fin b × Fin m),
      (∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j) → ∃! i, X ∈ F i)
    (hpiece : ∀ i : Fin k, (F i).Nonempty ∧
      (∀ X ∈ F i, ∃ f : Fin b ↪ Fin m, ∀ j1 j2, (j1, j2) ∈ X ↔ f j1 = j2) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
        meetP P X Y ∈ F i ∧ joinP P X Y ∈ F i) :
    (m.descFactorial b) ^ 2 * 3 ^ b * (m - b + 1) ^ 32 ≤ (m + 1) ^ 32 * k ^ 2 * 4 ^ b := by
  classical
  let InjF0 : Finset (Fin b → Fin m) := (Finset.univ : Finset (Fin b → Fin m)).filter Function.Injective
  let Leg : Finset (Finset (Fin b × Fin m)) := InjF0.image graphOf
  have hLeg_mem : ∀ X : Finset (Fin b × Fin m),
      X ∈ Leg ↔ ∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j := by
    intro X
    rw [legal_iff_graphOf]
    simp only [Leg, InjF0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hfinj, rfl⟩; exact ⟨⟨f, hfinj⟩, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨f, f.injective, rfl⟩
  have hgraph_inj : Function.Injective (graphOf : (Fin b → Fin m) → Finset (Fin b × Fin m)) := by
    intro f1 f2 hEq
    funext i
    have hm : (i, f1 i) ∈ graphOf f2 := hEq ▸ (mem_graphOf f1 i (f1 i)).mpr rfl
    exact ((mem_graphOf f2 i (f1 i)).mp hm).symm
  have hLeg_card : Leg.card = m.descFactorial b := by
    rw [Finset.card_image_of_injective _ hgraph_inj, card_inj_fun]
  have hF_biUnion : (Finset.univ : Finset (Fin k)).biUnion F = Leg := by
    ext X
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hLeg_mem]
    constructor
    · rintro ⟨i, hi⟩; exact (hpiece i).2.1 X hi
    · intro hX; obtain ⟨i, hi, _⟩ := hpart X hX; exact ⟨i, hi⟩
  have hF_pw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k)) F := by
    intro i _ j _ hne
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro X hi hj
    have hX := (hpiece i).2.1 X hi
    obtain ⟨u, _, huniq⟩ := hpart X hX
    exact hne ((huniq i hi).trans (huniq j hj).symm)
  by_cases hm48 : m < 48
  · have hsum_card : m.descFactorial b = ∑ i : Fin k, (F i).card := by
      rw [← hLeg_card, ← hF_biUnion, Finset.card_biUnion hF_pw]
    have hsq_sum : (∑ i : Fin k, (F i).card) ^ 2 ≤ k ^ 2 * 2 ^ b := by
      have hcs : ∀ i : Fin k, (F i).card ^ 2 ≤ 2 ^ b := fun i =>
        (piece_bounds hb4 P (F i) (hpiece i).1 (hpiece i).2.1 (hpiece i).2.2).1
      have hgen : ∀ s : Finset (Fin k), (∑ i ∈ s, (F i).card) ^ 2 ≤ s.card ^ 2 * 2 ^ b := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have ha2 : (F a).card ^ 2 ≤ 2 ^ b := hcs a
          have hcross : (F a).card * (∑ i ∈ s, (F i).card) ≤ s.card * 2 ^ b := by
            have hsq : ((F a).card * (∑ i ∈ s, (F i).card)) ^ 2 ≤ (s.card * 2 ^ b) ^ 2 := by
              calc ((F a).card * (∑ i ∈ s, (F i).card)) ^ 2
                  = (F a).card ^ 2 * (∑ i ∈ s, (F i).card) ^ 2 := by ring
                _ ≤ 2 ^ b * (s.card ^ 2 * 2 ^ b) := Nat.mul_le_mul ha2 ih
                _ = (s.card * 2 ^ b) ^ 2 := by ring
            by_contra hgt
            push Not at hgt
            have hlt2 : (s.card * 2 ^ b) ^ 2 < ((F a).card * (∑ i ∈ s, (F i).card)) ^ 2 :=
              Nat.pow_lt_pow_left hgt (by norm_num)
            omega
          have hexp1 : ((F a).card + ∑ i ∈ s, (F i).card) ^ 2 =
              (F a).card ^ 2 + 2 * ((F a).card * ∑ i ∈ s, (F i).card) + (∑ i ∈ s, (F i).card) ^ 2 := by ring
          have hexp2 : (s.card + 1) ^ 2 * 2 ^ b =
              2 ^ b + 2 * (s.card * 2 ^ b) + s.card ^ 2 * 2 ^ b := by ring
          omega
      simpa using hgen Finset.univ
    have hsm := small_m_ineq m b hb1 hb4 hbm hm48
    have h24 : 2 ^ b * 2 ^ b = 4 ^ b := by
      rw [← mul_pow]; norm_num
    calc (m.descFactorial b) ^ 2 * 3 ^ b * (m - b + 1) ^ 32
        = (∑ i : Fin k, (F i).card) ^ 2 * (3 ^ b * (m - b + 1) ^ 32) := by rw [hsum_card]; ring
      _ ≤ (k ^ 2 * 2 ^ b) * (2 ^ b * (m + 1) ^ 32) := Nat.mul_le_mul hsq_sum hsm
      _ = (m + 1) ^ 32 * k ^ 2 * (2 ^ b * 2 ^ b) := by ring
      _ = (m + 1) ^ 32 * k ^ 2 * 4 ^ b := by rw [h24]
  · push Not at hm48
    let AllF : Finset (Fin b → Fin m) := Finset.univ
    let InjF : Finset (Fin b → Fin m) := AllF.filter Function.Injective
    let NonInjF : Finset (Fin b → Fin m) := AllF.filter (fun f => ¬ Function.Injective f)
    let wt : (Fin b → Fin m) → ZW := fun f => zPow (graphOf f ∩ P).card
    have hall_split : AllF = InjF ∪ NonInjF := by
      ext f; simp [AllF, InjF, NonInjF, em]
    have hdisj_in : Disjoint InjF NonInjF := by
      rw [Finset.disjoint_left]; intro f h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hSall_eq : zSum AllF wt =
        zProdFin (fun i : Fin b => zSum (Finset.univ : Finset (Fin m))
          (fun j => zPow (if (i, j) ∈ P then 1 else 0))) := by
      have hwt : ∀ f : Fin b → Fin m, wt f = zProdFin (fun i => zPow (if (i, f i) ∈ P then 1 else 0)) := by
        intro f
        rw [zProdFin_pow, ← card_graphOf_inter]
      have hc : zSum AllF wt = zSum AllF (fun f => zProdFin (fun i => zPow (if (i, f i) ∈ P then 1 else 0))) := by
        unfold zSum
        congr 1 <;> apply Finset.sum_congr rfl <;> intro f _ <;> rw [hwt f]
      rw [hc]
      exact zSum_pi_eq_zProdFin (fun i j => zPow (if (i, j) ∈ P then 1 else 0))
    have hSall_lb : (3 : ℤ) ^ b * ((m : ℤ) ^ b) * ((m : ℤ) ^ b) ≤ (4 : ℤ) ^ b * zNorm (zSum AllF wt) := by
      rw [hSall_eq]
      apply zNorm_zProdFin _ m
      intro i
      rw [zSum_row_val P i]
      exact zNorm_row_sum m _
    have hInj_img : InjF.image (fun f => graphOf f) = Leg := rfl
    have hInj_card : InjF.card = m.descFactorial b := card_inj_fun b m
    have hNonInj_card : NonInjF.card = m ^ b - m.descFactorial b := by
      have htot : InjF.card + NonInjF.card = m ^ b := by
        rw [← Finset.card_union_of_disjoint hdisj_in, ← hall_split]
        simp [AllF]
      omega
    have hSInj_eq : zSum InjF wt = zSum (Finset.univ : Finset (Fin k))
        (fun i => zSum (F i) (fun X => zPow (X ∩ P).card)) := by
      have h1 : zSum Leg (fun X => zPow (X ∩ P).card) = zSum InjF wt := by
        rw [← hInj_img, zSum_image]
        intro f1 _ f2 _ hEq
        funext i
        have hm : (i, f1 i) ∈ graphOf f2 := hEq ▸ (mem_graphOf f1 i (f1 i)).mpr rfl
        exact ((mem_graphOf f2 i (f1 i)).mp hm).symm
      rw [← h1, ← hF_biUnion, zSum_biUnion _ _ hF_pw]
    have hNorm_Inj : zNorm (zSum InjF wt) ≤ (k : ℤ) * (k : ℤ) := by
      rw [hSInj_eq]
      have h := zNorm_zSum_le_card_sq (Finset.univ : Finset (Fin k))
        (fun i => zSum (F i) (fun X => zPow (X ∩ P).card))
        (fun i _ => (piece_bounds hb4 P (F i) (hpiece i).1 (hpiece i).2.1 (hpiece i).2.2).2)
      simpa using h
    have hNorm_NonInj : zNorm (zSum NonInjF wt) ≤ (NonInjF.card : ℤ) * (NonInjF.card : ℤ) :=
      zNorm_zSum_le_card_sq NonInjF wt (fun f _ => by rw [zNorm_pow])
    have hNorm_All : zNorm (zSum AllF wt) ≤ ((k : ℤ) + (NonInjF.card : ℤ)) * ((k : ℤ) + (NonInjF.card : ℤ)) := by
      rw [hall_split, zSum_union hdisj_in]
      exact zNorm_add_le (Nat.cast_nonneg k) (Nat.cast_nonneg NonInjF.card) hNorm_Inj hNorm_NonInj
    have hmain_nat : 3 ^ b * (m ^ b) ^ 2 ≤ 4 ^ b * (k + (m ^ b - m.descFactorial b)) ^ 2 := by
      have hZ : (3 : ℤ) ^ b * ((m : ℤ) ^ b) * ((m : ℤ) ^ b) ≤
          (4 : ℤ) ^ b * (((k : ℤ) + (NonInjF.card : ℤ)) * ((k : ℤ) + (NonInjF.card : ℤ))) := by
        have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ b := by positivity
        calc (3 : ℤ) ^ b * ((m : ℤ) ^ b) * ((m : ℤ) ^ b)
            ≤ (4 : ℤ) ^ b * zNorm (zSum AllF wt) := hSall_lb
          _ ≤ (4 : ℤ) ^ b * (((k : ℤ) + (NonInjF.card : ℤ)) * ((k : ℤ) + (NonInjF.card : ℤ))) :=
              mul_le_mul_of_nonneg_left hNorm_All h4pos
      rw [hNonInj_card] at hZ
      have hZ' : ((3 ^ b * (m ^ b) ^ 2 : ℕ) : ℤ) ≤ ((4 ^ b * (k + (m ^ b - m.descFactorial b)) ^ 2 : ℕ) : ℤ) := by
        push_cast
        linarith
      exact_mod_cast hZ'
    obtain ⟨hfall_le, hpoly⟩ := large_m_poly b m hb1 hb4 hm48
    let M : ℕ := m ^ b * (m + 1) ^ 16
    let Z : ℕ := m.descFactorial b * (m - b + 1) ^ 16
    let X : ℕ := 2 ^ b * k * (m + 1) ^ 16
    let Y : ℕ := 2 ^ b * (m ^ b - m.descFactorial b) * (m + 1) ^ 16
    have hZM : Z ≤ M := Nat.mul_le_mul hfall_le (Nat.pow_le_pow_left (by omega) 16)
    have hY2 : Y ^ 2 ≤ 3 ^ b * (M - Z) ^ 2 := by
      have h1 : Y ^ 2 = 4 ^ b * (m + 1) ^ 32 * (m ^ b - m.descFactorial b) ^ 2 := by
        dsimp only [Y]
        have h24 : (2 ^ b) ^ 2 = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (2 ^ b * (m ^ b - m.descFactorial b) * (m + 1) ^ 16) ^ 2
            = (2 ^ b) ^ 2 * (m + 1) ^ 32 * (m ^ b - m.descFactorial b) ^ 2 := by ring
          _ = 4 ^ b * (m + 1) ^ 32 * (m ^ b - m.descFactorial b) ^ 2 := by rw [h24]
      rw [h1]
      exact hpoly
    have hM2 : 3 ^ b * M ^ 2 ≤ (X + Y) ^ 2 := by
      have h1 : (X + Y) ^ 2 = 4 ^ b * (k + (m ^ b - m.descFactorial b)) ^ 2 * (m + 1) ^ 32 := by
        dsimp only [X, Y]
        have h24 : (2 ^ b) ^ 2 = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc (2 ^ b * k * (m + 1) ^ 16 + 2 ^ b * (m ^ b - m.descFactorial b) * (m + 1) ^ 16) ^ 2
            = (2 ^ b) ^ 2 * (k + (m ^ b - m.descFactorial b)) ^ 2 * (m + 1) ^ 32 := by ring
          _ = 4 ^ b * (k + (m ^ b - m.descFactorial b)) ^ 2 * (m + 1) ^ 32 := by rw [h24]
      have h2 : 3 ^ b * M ^ 2 = 3 ^ b * (m ^ b) ^ 2 * (m + 1) ^ 32 := by
        dsimp only [M]; ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ hmain_nat
    have hXZ : 3 ^ b * Z ^ 2 ≤ X ^ 2 := aux_sq_step (3 ^ b) X Y Z M hZM hY2 hM2
    have h24 : (2 ^ b) ^ 2 = 4 ^ b := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc (m.descFactorial b) ^ 2 * 3 ^ b * (m - b + 1) ^ 32
        = 3 ^ b * Z ^ 2 := by dsimp only [Z]; ring
      _ ≤ X ^ 2 := hXZ
      _ = (2 ^ b) ^ 2 * k ^ 2 * (m + 1) ^ 32 := by dsimp only [X]; ring
      _ = (m + 1) ^ 32 * k ^ 2 * 4 ^ b := by rw [h24]; ring

private def StepSpec (prev : ℕ → ℕ → Prop) (m r : ℕ) : Prop :=
  (m = 0 ∧ r = 1) ∨
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ 4 ∧ b ≤ m ∧
    let Cell := Fin b × Fin m
    let legal := fun (X : Finset Cell) =>
      ∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j
    ∃ (P : Finset Cell) (k : ℕ) (F : Fin k → Finset (Finset Cell))
      (leaves : Fin k → ℕ),
      (∀ X, legal X → ∃! i, X ∈ F i) ∧
      (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
          meetP P X Y ∈ F i ∧ joinP P X Y ∈ F i) ∧
      (∀ i, prev (m - b) (leaves i)) ∧ r = Finset.univ.sum leaves

private def TreeSpec : ℕ → ℕ → ℕ → Prop
  | 0, m, r => m = 0 ∧ r = 1
  | H + 1, m, r => StepSpec (TreeSpec H) m r

private lemma lower_bound_spec : ∀ H m r, TreeSpec H m r →
    m.factorial ^ 2 * 3 ^ m ≤ (m + 1) ^ 32 * r ^ 2 * 4 ^ m := by
  intro H
  induction H with
  | zero =>
    rintro m r ⟨rfl, rfl⟩
    simp
  | succ H ih =>
    intro m r hstep
    rcases hstep with ⟨rfl, rfl⟩ | ⟨b, hb1, hb4, hbm, P, k, F, leaves, hpart, hpiece, hprev, hr⟩
    · simp
    · have hk_pos : 0 < k := by
        let f0 : Fin b ↪ Fin m := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hbm⟩,
          fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        obtain ⟨i0, _, _⟩ := hpart (graphOf f0) ⟨f0, fun i j => mem_graphOf f0 i j⟩
        exact Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ i0))
      have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty :=
        ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) leaves hne_fin
      have hkr : k * leaves i0 ≤ r := by
        rw [hr]
        calc k * leaves i0 = ∑ _i : Fin k, leaves i0 := by simp
          _ ≤ ∑ i : Fin k, leaves i := Finset.sum_le_sum (fun i _ => hi0_min i (Finset.mem_univ i))
      have hih0 := ih (m - b) (leaves i0) (hprev i0)
      have hkstep := step_k_bound hb1 hb4 hbm P F hpart hpiece
      have hfac : m.factorial = m.descFactorial b * (m - b).factorial :=
        (descFactorial_mul_fac b m hbm).symm
      have hm_eq : b + (m - b) = m := Nat.add_sub_of_le hbm
      have hpos : 0 < (m - b + 1) ^ 32 := by positivity
      apply Nat.le_of_mul_le_mul_right _ hpos
      have hkr2 : k ^ 2 * (leaves i0) ^ 2 ≤ r ^ 2 := by
        have hsq := Nat.mul_le_mul hkr hkr
        calc k ^ 2 * (leaves i0) ^ 2 = (k * leaves i0) * (k * leaves i0) := by ring
          _ ≤ r * r := hsq
          _ = r ^ 2 := by ring
      have h3m : 3 ^ m = 3 ^ b * 3 ^ (m - b) := by rw [← pow_add, hm_eq]
      calc m.factorial ^ 2 * 3 ^ m * (m - b + 1) ^ 32
          = ((m.descFactorial b) ^ 2 * 3 ^ b * (m - b + 1) ^ 32) *
            ((m - b).factorial ^ 2 * 3 ^ (m - b)) := by
              rw [hfac, h3m]; ring
        _ ≤ ((m + 1) ^ 32 * k ^ 2 * 4 ^ b) *
            ((m - b + 1) ^ 32 * (leaves i0) ^ 2 * 4 ^ (m - b)) :=
              Nat.mul_le_mul hkstep hih0
        _ = (m + 1) ^ 32 * (k ^ 2 * (leaves i0) ^ 2) * (4 ^ b * 4 ^ (m - b)) * (m - b + 1) ^ 32 := by ring
        _ ≤ (m + 1) ^ 32 * r ^ 2 * 4 ^ m * (m - b + 1) ^ 32 := by
              rw [← pow_add, hm_eq]
              have h1 := Nat.mul_le_mul_left ((m + 1) ^ 32) hkr2
              have h2 := Nat.mul_le_mul_right (4 ^ m) h1
              exact Nat.mul_le_mul_right ((m - b + 1) ^ 32) h2

private lemma upper_bound_spec : ∀ n : ℕ, ∃ H r, TreeSpec H n r ∧ r * 4 ^ (n / 2) ≤ n.factorial * 3 ^ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨0, 1, ⟨rfl, rfl⟩, by simp⟩
    | 1 =>
      refine ⟨1, 1, Or.inr ⟨1, le_refl 1, by omega, le_refl 1, ∅, 1,
        fun _ => {graphOf (fun _ : Fin 1 => (0 : Fin 1))}, fun _ => 1, ?_, ?_, ?_, ?_⟩, by simp⟩
      · intro X ⟨f, hf⟩
        refine ⟨0, ?_, fun j _ => Fin.ext (by omega)⟩
        dsimp only
        rw [Finset.mem_singleton]
        ext ⟨i, j⟩
        rw [hf i j, mem_graphOf, Subsingleton.elim i 0, Subsingleton.elim (f 0) 0]
      · intro i
        refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
        · intro X hX
          rw [Finset.mem_singleton.mp hX]
          exact ⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, fun a b => mem_graphOf _ a b⟩
        · intro X hX Y hY
          rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY]
          simp [meetP, joinP]
      · intro _; exact ⟨rfl, rfl⟩
      · simp
    | m + 2 =>
      classical
      obtain ⟨H', r', hT', hbd'⟩ := ih m (by omega)
      let N := m + 2
      let half := N / 2
      let P : Finset (Fin 2 × Fin N) :=
        Finset.univ.filter (fun p => (p.1 = 0 ∧ p.2.val < half) ∨ (p.1 = 1 ∧ half ≤ p.2.val))
      let Pairs : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let Keep : Finset (Fin N × Fin N) := Pairs.filter (fun p => ¬ (half ≤ p.1.val ∧ p.2.val < half))
      let mkG : Fin N × Fin N → Finset (Fin 2 × Fin N) := fun p => {(0, p.1), (1, p.2)}
      let mkPiece : Fin N × Fin N → Finset (Finset (Fin 2 × Fin N)) := fun p =>
        if p.1.val < half ∧ half ≤ p.2.val then {mkG p, mkG (p.2, p.1)} else {mkG p}
      let k := Keep.card
      let eK : Fin k ≃ {p // p ∈ Keep} := (Fintype.equivFinOfCardEq (Fintype.card_coe Keep)).symm
      let F : Fin k → Finset (Finset (Fin 2 × Fin N)) := fun i => mkPiece (eK i).1
      have hmkG_legal : ∀ p ∈ Pairs, ∃ f : Fin 2 ↪ Fin N, ∀ i j, (i, j) ∈ mkG p ↔ f i = j := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        let f : Fin 2 ↪ Fin N :=
          ⟨fun i => if i = 0 then p.1 else p.2, by
            intro a b hEq
            fin_cases a <;> fin_cases b
            · rfl
            · exact absurd hEq hne
            · exact absurd hEq.symm hne
            · rfl⟩
        refine ⟨f, fun i j => ?_⟩
        fin_cases i
        · simp [mkG, f]; exact eq_comm
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp [mkG, f, h10]; exact eq_comm
      have hmkG_inj : ∀ p q : Fin N × Fin N, mkG p = mkG q → p = q := by
        intro p q hEq
        have h0 : (0, p.1) ∈ mkG q := hEq ▸ Finset.mem_insert_self _ _
        have h1 : (1, p.2) ∈ mkG q := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [mkG] at h0 h1
        exact Prod.ext h0 h1
      have hlegal_eq : ∀ X : Finset (Fin 2 × Fin N),
          (∃ f : Fin 2 ↪ Fin N, ∀ i j, (i, j) ∈ X ↔ f i = j) →
          ∃ p ∈ Pairs, X = mkG p := by
        rintro X ⟨f, hf⟩
        refine ⟨(f 0, f 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by
          have h01 := f.injective h; exact absurd h01 (by decide)⟩, ?_⟩
        ext ⟨i, j⟩
        rw [hf i j]
        fin_cases i <;> simp [mkG, eq_comm]
      have hpart : ∀ X : Finset (Fin 2 × Fin N),
          (∃ f : Fin 2 ↪ Fin N, ∀ i j, (i, j) ∈ X ↔ f i = j) → ∃! i : Fin k, X ∈ F i := by
        intro X hX
        obtain ⟨p, hpP, rfl⟩ := hlegal_eq X hX
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpP).2
        by_cases hrev : half ≤ p.1.val ∧ p.2.val < half
        · have hswK : (p.2, p.1) ∈ Keep := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, ?_⟩
            dsimp only
            omega
          let i0 : Fin k := eK.symm ⟨(p.2, p.1), hswK⟩
          refine ⟨i0, ?_, ?_⟩
          · dsimp only [F, i0, mkPiece]
            rw [eK.apply_symm_apply]
            have hcond : p.2.val < half ∧ half ≤ p.1.val := ⟨hrev.2, hrev.1⟩
            simp [hcond]
          · intro j hj
            dsimp only [F, mkPiece] at hj
            have hqK := (eK j).2
            split_ifs at hj with hq
            · rcases Finset.mem_insert.mp hj with h1 | h2
              · have hpq := hmkG_inj _ _ h1
                exfalso; rw [← hpq] at hq; omega
              · have hpq := hmkG_inj _ _ (Finset.mem_singleton.mp h2)
                apply eK.injective
                apply Subtype.ext
                simp only [i0, eK.apply_symm_apply]
                exact Prod.ext (congrArg Prod.snd hpq).symm (congrArg Prod.fst hpq).symm
            · have hpq := hmkG_inj _ _ (Finset.mem_singleton.mp hj)
              exfalso
              have hnot := (Finset.mem_filter.mp hqK).2
              rw [← hpq] at hnot
              exact hnot hrev
        · have hpK : p ∈ Keep := Finset.mem_filter.mpr ⟨hpP, hrev⟩
          let i0 : Fin k := eK.symm ⟨p, hpK⟩
          refine ⟨i0, ?_, ?_⟩
          · dsimp only [F, i0, mkPiece]
            rw [eK.apply_symm_apply]
            split_ifs <;> simp
          · intro j hj
            dsimp only [F, mkPiece] at hj
            split_ifs at hj with hq
            · rcases Finset.mem_insert.mp hj with h1 | h2
              · have hpq := hmkG_inj _ _ h1
                apply eK.injective; apply Subtype.ext
                simp only [i0, eK.apply_symm_apply]; exact hpq.symm
              · have hpq := hmkG_inj _ _ (Finset.mem_singleton.mp h2)
                exfalso
                apply hrev
                have h1 : p.1 = (eK j).1.2 := congrArg Prod.fst hpq
                have h2 : p.2 = (eK j).1.1 := congrArg Prod.snd hpq
                omega
            · have hpq := hmkG_inj _ _ (Finset.mem_singleton.mp hj)
              apply eK.injective; apply Subtype.ext
              simp only [i0, eK.apply_symm_apply]; exact hpq.symm
      have hpiece : ∀ i : Fin k, (F i).Nonempty ∧
          (∀ X ∈ F i, ∃ f : Fin 2 ↪ Fin N, ∀ j1 j2, (j1, j2) ∈ X ↔ f j1 = j2) ∧
          ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
            meetP P X Y ∈ F i ∧ joinP P X Y ∈ F i := by
        intro i
        have hpP : (eK i).1 ∈ Pairs := (Finset.mem_filter.mp (eK i).2).1
        have hne : (eK i).1.1 ≠ (eK i).1.2 := (Finset.mem_filter.mp hpP).2
        have hswP : ((eK i).1.2, (eK i).1.1) ∈ Pairs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
        dsimp only [F, mkPiece]
        split_ifs with hc
        · have hsubP : mkG (eK i).1 ⊆ P := by
            intro c hcm
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hcm with rfl | hcm'
            · left; exact ⟨rfl, hc.1⟩
            · rw [Finset.mem_singleton.mp hcm']; right; exact ⟨rfl, hc.2⟩
          have hdisjP : Disjoint (mkG ((eK i).1.2, (eK i).1.1)) P := by
            rw [Finset.disjoint_left]
            intro c hcm hcP
            rw [Finset.mem_filter] at hcP
            rcases Finset.mem_insert.mp hcm with rfl | hcm'
            · rcases hcP.2 with ⟨_, hlt⟩ | ⟨h01, _⟩
              · dsimp only at hlt; omega
              · simp at h01
            · rw [Finset.mem_singleton.mp hcm'] at hcP
              rcases hcP.2 with ⟨h10, _⟩ | ⟨_, hge⟩
              · simp at h10
              · dsimp only at hge; omega
          have hmeet12 : meetP P (mkG (eK i).1) (mkG ((eK i).1.2, (eK i).1.1)) = mkG (eK i).1 := by
            ext c
            by_cases hcP : c ∈ P
            · simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hcP,
                not_true_eq_false, and_false, false_or, and_true]
              exact ⟨fun h => h.elim id (fun hy => absurd hcP (Finset.disjoint_left.mp hdisjP hy)), Or.inl⟩
            · simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hcP,
                not_false_eq_true, and_true, and_false, or_false]
              exact ⟨fun h => h.1, fun hx => absurd (hsubP hx) hcP⟩
          have hjoin12 : joinP P (mkG (eK i).1) (mkG ((eK i).1.2, (eK i).1.1)) = mkG ((eK i).1.2, (eK i).1.1) := by
            ext c
            by_cases hcP : c ∈ P
            · simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hcP,
                not_true_eq_false, and_false, false_or, and_true]
              exact ⟨fun h => h.2, fun hy => absurd hcP (Finset.disjoint_left.mp hdisjP hy)⟩
            · simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hcP,
                not_false_eq_true, and_true, and_false, or_false]
              exact ⟨fun h => h.elim (fun hx => absurd (hsubP hx) hcP) id, Or.inr⟩
          have hmeet_comm : ∀ A B : Finset (Fin 2 × Fin N), meetP P A B = meetP P B A := fun A B => by
            simp [meetP, Finset.inter_comm, Finset.union_comm]
          have hjoin_comm : ∀ A B : Finset (Fin 2 × Fin N), joinP P A B = joinP P B A := fun A B => by
            simp [joinP, Finset.inter_comm, Finset.union_comm]
          have hmeet_self : ∀ A : Finset (Fin 2 × Fin N), meetP P A A = A := fun A => by
            ext c; by_cases h : c ∈ P <;> simp [meetP]
          have hjoin_self : ∀ A : Finset (Fin 2 × Fin N), joinP P A A = A := fun A => by
            ext c; by_cases h : c ∈ P <;> simp [joinP]
          have himg_sw : (mkG (eK i).1).image Prod.snd = (mkG ((eK i).1.2, (eK i).1.1)).image Prod.snd := by
            ext x; simp [mkG]; tauto
          refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
          · intro X hX
            rcases Finset.mem_insert.mp hX with rfl | hX'
            · exact hmkG_legal _ hpP
            · rw [Finset.mem_singleton.mp hX']; exact hmkG_legal _ hswP
          · intro X hX Y hY
            rcases Finset.mem_insert.mp hX with rfl | hX' <;>
            rcases Finset.mem_insert.mp hY with rfl | hY'
            · exact ⟨rfl, by rw [hmeet_self]; simp, by rw [hjoin_self]; simp⟩
            · rw [Finset.mem_singleton.mp hY']
              exact ⟨himg_sw, by rw [hmeet12]; simp, by rw [hjoin12]; simp⟩
            · rw [Finset.mem_singleton.mp hX']
              exact ⟨himg_sw.symm, by rw [hmeet_comm, hmeet12]; simp, by rw [hjoin_comm, hjoin12]; simp⟩
            · rw [Finset.mem_singleton.mp hX', Finset.mem_singleton.mp hY']
              exact ⟨rfl, by rw [hmeet_self]; simp, by rw [hjoin_self]; simp⟩
        · refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
          · intro X hX; rw [Finset.mem_singleton.mp hX]; exact hmkG_legal _ hpP
          · intro X hX Y hY
            rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY]
            have hms : meetP P (mkG (eK i).1) (mkG (eK i).1) = mkG (eK i).1 := by
              ext c; by_cases h : c ∈ P <;> simp [meetP]
            have hjs : joinP P (mkG (eK i).1) (mkG (eK i).1) = mkG (eK i).1 := by
              ext c; by_cases h : c ∈ P <;> simp [joinP]
            exact ⟨rfl, by rw [hms]; simp, by rw [hjs]; simp⟩
      have hPairs_card : Pairs.card = N * (N - 1) := by
        have hdiag : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card = N := by
          have hb : (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card =
              (Finset.univ : Finset (Fin N)).card := by
            refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro p1 h1 p2 h2 hEq
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              exact Prod.ext hEq (e1.symm.trans (hEq.trans e2))
            · intro a _
              exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          simpa using hb
        have htot : Pairs.card + (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)).card = N * N := by
          have hu : Pairs ∪ Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2) = Finset.univ := by
            ext p; simp only [Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ne_or_eq p.1 p.2
          have hd : Disjoint Pairs (Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)) := by
            rw [Finset.disjoint_left]; intro p h1 h2
            exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hd, hu]; simp
        have hN : N * (N - 1) + N = N * N := by
          have hN1 : N - 1 = m + 1 := by omega
          rw [hN1]; dsimp only [N]; ring
        omega
      let Rev : Finset (Fin N × Fin N) := Pairs.filter (fun p => half ≤ p.1.val ∧ p.2.val < half)
      have hRev_card : Rev.card = half * (N - half) := by
        let A : Finset (Fin N) := Finset.univ.filter (fun x => x.val < half)
        let B : Finset (Fin N) := Finset.univ.filter (fun x => half ≤ x.val)
        have hReq : Rev = B ×ˢ A := by
          ext ⟨x, y⟩
          simp only [Rev, Pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, A, B]
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨fun h => by rw [h] at h1; omega, h1, h2⟩
        have hA_card : A.card = half := by
          have hb : A.card = (Finset.univ : Finset (Fin half)).card := by
            refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun x1 _ x2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun y _ => ⟨⟨y.val, lt_of_lt_of_le y.isLt (Nat.div_le_self N 2)⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, Fin.ext rfl⟩)
          simpa using hb
        have hB_card : B.card = N - half := by
          have hu : A ∪ B = Finset.univ := by ext x; simp [A, B]; omega
          have hd : Disjoint A B := by
            rw [Finset.disjoint_left]; intro x h1 h2
            have a1 := (Finset.mem_filter.mp h1).2
            have a2 := (Finset.mem_filter.mp h2).2
            omega
          have htot : A.card + B.card = N := by
            rw [← Finset.card_union_of_disjoint hd, hu]; simp
          omega
        rw [hReq, Finset.card_product, hB_card, hA_card, mul_comm]
      have hk_eq : k + half * (N - half) = N * (N - 1) := by
        have hu : Keep ∪ Rev = Pairs := by
          ext p; simp only [Keep, Rev, Finset.mem_union, Finset.mem_filter]
          tauto
        have hd : Disjoint Keep Rev := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have htot : Keep.card + Rev.card = Pairs.card := by
          rw [← Finset.card_union_of_disjoint hd, hu]
        rw [hRev_card, hPairs_card] at htot
        exact htot
      have h4k : 4 * k ≤ 3 * (m + 2) * (m + 1) := by
        have hN : N = m + 2 := rfl
        have hN1 : N - 1 = m + 1 := by omega
        have hhalf : half = m / 2 + 1 := by dsimp only [half, N]; omega
        rw [hN, hN1] at hk_eq
        have hm2' : m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 := by omega
        rcases hm2' with he | ho
        · have h2 : m + 2 - half = m / 2 + 1 := by omega
          rw [h2, hhalf] at hk_eq
          nlinarith
        · have h2 : m + 2 - half = m / 2 + 2 := by omega
          rw [h2, hhalf] at hk_eq
          nlinarith
      refine ⟨H' + 1, k * r', Or.inr ⟨2, by omega, by omega, by omega, P, k, F, fun _ => r',
        hpart, hpiece, fun _ => by simpa [N] using hT', by simp⟩, ?_⟩
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      have hfac2 : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
        simp [Nat.factorial_succ]; ring
      rw [hdiv, pow_succ, pow_succ, hfac2]
      calc (k * r') * (4 ^ (m / 2) * 4)
          = (4 * k) * (r' * 4 ^ (m / 2)) := by ring
        _ ≤ (3 * (m + 2) * (m + 1)) * (m.factorial * 3 ^ (m / 2)) := Nat.mul_le_mul h4k hbd'
        _ = (m + 2) * (m + 1) * m.factorial * (3 ^ (m / 2) * 3) := by ring

private lemma treeSpec_iff_classical :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let step := fun (prev : Nat → Nat → Prop) (m r : Nat) =>
      (m=0 ∧ r=1) ∨
      ∃ b : Nat, 1 ≤ b ∧ b ≤ 4 ∧ b ≤ m ∧
        let Cell := Fin b × Fin m
        let legal := fun (X : Finset Cell) =>
          ∃ f : Fin b ↪ Fin m, ∀ i j, (i,j) ∈ X ↔ f i = j
        ∃ (P : Finset Cell) (k : Nat) (F : Fin k → Finset (Finset Cell))
          (leaves : Fin k → Nat),
          (∀ X, legal X → ∃! i, X ∈ F i) ∧
          (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
            ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
              (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
              (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i) ∧
          (∀ i, prev (m-b) (leaves i)) ∧ r = Finset.univ.sum leaves
    let tree := fun H : Nat =>
      Nat.rec (motive := fun _ => Nat → Nat → Prop)
        (fun m r => m=0 ∧ r=1) (fun _ prev => step prev) H
    ∀ H m r, tree H m r ↔ TreeSpec H m r := by
  intro step tree H
  induction H with
  | zero => intro m r; rfl
  | succ H ih =>
    intro m r
    change step (tree H) m r ↔ StepSpec (TreeSpec H) m r
    dsimp only [step, StepSpec]
    apply or_congr Iff.rfl
    apply exists_congr; intro b
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply exists_congr; intro P
    apply exists_congr; intro k
    apply exists_congr; intro F
    apply exists_congr; intro leaves
    apply and_congr Iff.rfl
    apply and_congr
    · apply forall_congr'; intro i
      apply and_congr Iff.rfl
      apply and_congr Iff.rfl
      apply forall_congr'; intro X
      apply forall_congr'; intro _
      apply forall_congr'; intro Y
      apply forall_congr'; intro _
      apply and_congr
      · convert Iff.rfl
      · apply and_congr
        · unfold meetP; convert Iff.rfl
        · unfold joinP; convert Iff.rfl
    · apply and_congr
      · apply forall_congr'; intro i; exact ih (m - b) (leaves i)
      · rfl

end PEqualNP.Outside.L_pcx_499

theorem PEqualNP.Outside.L_pcx_499 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let step := fun (prev : Nat → Nat → Prop) (m r : Nat) =>
  (m=0 ∧ r=1) ∨
  ∃ b : Nat, 1 ≤ b ∧ b ≤ 4 ∧ b ≤ m ∧
    let Cell := Fin b × Fin m
    let legal := fun (X : Finset Cell) =>
      ∃ f : Fin b ↪ Fin m, ∀ i j, (i,j) ∈ X ↔ f i = j
    ∃ (P : Finset Cell) (k : Nat) (F : Fin k → Finset (Finset Cell))
      (leaves : Fin k → Nat),
      (∀ X, legal X → ∃! i, X ∈ F i) ∧
      (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i) ∧
      (∀ i, prev (m-b) (leaves i)) ∧ r = Finset.univ.sum leaves
let tree := fun H : Nat =>
  Nat.rec (motive := fun _ => Nat → Nat → Prop)
    (fun m r => m=0 ∧ r=1) (fun _ prev => step prev) H
∀ n : Nat,
  (∀ H r, tree H n r → n.factorial^2 * 3^n ≤ (n+1)^32 * r^2 * 4^n) ∧
  (∃ H r, tree H n r ∧ r * 4^(n/2) ≤ n.factorial * 3^(n/2))) := by
  intro step tree n
  have hiff := PEqualNP.Outside.L_pcx_499.treeSpec_iff_classical
  constructor
  · intro H r ht
    exact PEqualNP.Outside.L_pcx_499.lower_bound_spec H n r ((hiff H n r).mp ht)
  · obtain ⟨H, r, ht, hbd⟩ := PEqualNP.Outside.L_pcx_499.upper_bound_spec n
    exact ⟨H, r, (hiff H n r).mpr ht, hbd⟩
