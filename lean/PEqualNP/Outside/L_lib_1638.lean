import PEqualNP.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace PEqualNP.Outside.L_lib_1638_aux

open Finset
open scoped BigOperators

private def gram {A X : Type*} [Fintype X]
    (m : X → ℝ) (s : A → X → ℝ) (i j : A) : ℝ :=
  ∑ x, m x * s i x * s j x

private theorem gramSym {A X : Type*} [Fintype X]
    (m : X → ℝ) (s : A → X → ℝ) (i j : A) :
    gram m s i j = gram m s j i := by
  unfold gram
  apply sum_congr rfl
  intros
  ring

private theorem gramBound {A X : Type*} [Fintype X] (B : Finset A)
    (m : X → ℝ) (s : A → X → ℝ) (K : ℝ)
    (bound : ∀ i ∈ B, (∑ j ∈ B, |gram m s i j|) ≤ K)
    (c : A → ℝ) :
    (∑ x, m x * (∑ i ∈ B, c i * s i x)^2) ≤ K * ∑ i ∈ B, c i ^ 2 := by
  classical
  have expand (x : X) : m x * (∑ i ∈ B, c i * s i x)^2 =
      ∑ i ∈ B, ∑ j ∈ B, m x * s i x * s j x * (c i * c j) := by
    rw [pow_two, sum_mul, mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [mul_sum]
    apply sum_congr rfl
    intro j hj
    ring
  have expansion : (∑ x, m x * (∑ i ∈ B, c i * s i x)^2) =
      ∑ i ∈ B, ∑ j ∈ B, gram m s i j * (c i * c j) := by
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [gram, sum_mul]
  have first : (∑ i ∈ B, ∑ j ∈ B, |gram m s i j| * c i^2) ≤
      K * ∑ i ∈ B, c i^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (bound i hi) (sq_nonneg _)
  have second : (∑ i ∈ B, ∑ j ∈ B, |gram m s i j| * c j^2) ≤
      K * ∑ i ∈ B, c i^2 := by
    rw [sum_comm]
    have swap : (∑ j ∈ B, ∑ i ∈ B, |gram m s i j| * c j^2) =
        ∑ j ∈ B, ∑ i ∈ B, |gram m s j i| * c j^2 := by
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      rw [gramSym m s i j]
    rw [swap]
    exact first
  rw [expansion]

  calc
    _ ≤ ∑ i ∈ B, ∑ j ∈ B, |gram m s i j| * (c i^2 + c j^2) / 2 := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have key : |c i * c j| ≤ (c i^2 + c j^2) / 2 := by
        apply abs_le.mpr
        constructor <;> nlinarith [sq_nonneg (c i - c j), sq_nonneg (c i + c j)]
      calc
        gram m s i j * (c i * c j) ≤ |gram m s i j * (c i * c j)| := le_abs_self _
        _ = |gram m s i j| * |c i * c j| := abs_mul _ _
        _ ≤ |gram m s i j| * ((c i^2 + c j^2) / 2) :=
          mul_le_mul_of_nonneg_left key (abs_nonneg _)
        _ = _ := by ring
    _ = ((∑ i ∈ B, ∑ j ∈ B, |gram m s i j| * c i^2) +
        (∑ i ∈ B, ∑ j ∈ B, |gram m s i j| * c j^2)) / 2 := by
      simp_rw [div_eq_mul_inv, mul_add, add_mul, sum_add_distrib, ← sum_mul]
    _ ≤ _ := by linarith

private theorem weightedMoment {A X : Type*} [Fintype X] (B : Finset A)
    (m a : X → ℝ) (s : A → X → ℝ) (K R : ℝ)
    (ha : ∀ x, 0 ≤ a x) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (dom : ∀ x, R * a x ≤ m x)
    (rows : ∀ i ∈ B, (∑ j ∈ B, |gram m s i j|) ≤ K) :
    R * (∑ i ∈ B, (∑ x, a x * s i x)^2) ≤ (∑ x, a x) * K := by
  classical
  let u (i : A) := ∑ x, a x * s i x
  let f (x : X) := ∑ i ∈ B, u i * s i x
  let Q : ℝ := ∑ i ∈ B, u i^2
  have nonQ : 0 ≤ Q := sum_nonneg fun i hi => sq_nonneg _
  have Lpos : 0 ≤ ∑ x, a x := sum_nonneg fun x _ => ha x
  change R * Q ≤ (∑ x, a x) * K
  by_cases zer : Q = 0
  · rw [zer, mul_zero]
    exact mul_nonneg Lpos hK
  have identity : Q = ∑ x, a x * f x := by
    simp only [Q, f, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    calc
      u i^2 = (∑ x, a x * s i x) * u i := by rw [pow_two]
      _ = ∑ x, a x * s i x * u i := by rw [sum_mul]
      _ = _ := by
        apply sum_congr rfl
        intros
        ring
  have cs : Q^2 ≤ (∑ x, a x) * ∑ x, a x * (f x)^2 := by
    rw [identity]
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    · exact fun x _ => ha x
    · exact fun x _ => mul_nonneg (ha x) (sq_nonneg _)
    · intro x hx
      exact le_of_eq (by ring)
  have compress : R * (∑ x, a x * (f x)^2) ≤ ∑ x, m x * (f x)^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dom x) (sq_nonneg _)
  have last := (compress.trans (gramBound B m s K rows u))
  have product : R * Q^2 ≤ (∑ x, a x) * (K * Q) := calc
    _ ≤ R * ((∑ x, a x) * ∑ x, a x * (f x)^2) := mul_le_mul_of_nonneg_left cs hR
    _ = (∑ x, a x) * (R * ∑ x, a x * (f x)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left last Lpos
  apply le_of_mul_le_mul_of_pos_right _ (lt_of_le_of_ne nonQ (Ne.symm zer))
  convert product using 1 <;> ring

end PEqualNP.Outside.L_lib_1638_aux

namespace PEqualNP.Outside.L_lib_1638_aux

open Finset
open scoped BigOperators

private theorem component {A X Y : Type*} [Fintype X] [Fintype Y] (B : Finset A)
    (a m : X → ℝ) (b n : Y → ℝ) (s : A → X → ℝ) (t : A → Y → ℝ)
    (KL KR : ℝ) (hL : 0 ≤ KL) (hR : 0 ≤ KR)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (domL : ∀ x, (∑ y, b y) * a x ≤ m x)
    (domR : ∀ y, (∑ x, a x) * b y ≤ n y)
    (rowsL : ∀ i ∈ B, (∑ j ∈ B, |gram m s i j|) ≤ KL)
    (rowsR : ∀ i ∈ B, (∑ j ∈ B, |gram n t i j|) ≤ KR) :
    (∑ i ∈ B, (∑ x, a x * s i x) * (∑ y, b y * t i y))^2 ≤ KL * KR := by
  classical
  let L := ∑ x, a x
  let R := ∑ y, b y
  have nonL : 0 ≤ L := sum_nonneg fun x _ => ha x
  have nonR : 0 ≤ R := sum_nonneg fun y _ => hb y
  rcases nonL.eq_or_lt' with h | pL
  · have az (x : X) : a x = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun x _ => ha x)).mp h x (mem_univ _)
    simpa [az] using mul_nonneg hL hR
  rcases nonR.eq_or_lt' with h | pR
  · have bz (y : Y) : b y = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun y _ => hb y)).mp h y (mem_univ _)
    simpa [bz] using mul_nonneg hL hR
  let u (i : A) := ∑ x, a x * s i x
  let v (i : A) := ∑ y, b y * t i y
  let U := ∑ i ∈ B, u i^2
  let V := ∑ i ∈ B, v i^2
  have hm : R * U ≤ L * KL := weightedMoment B m a s KL R ha nonR hL domL rowsL
  have hn : L * V ≤ R * KR := weightedMoment B n b t KR L hb nonL hR domR rowsR
  have nU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have product : U * V ≤ KL * KR := by
    apply le_of_mul_le_mul_of_pos_left _ (mul_pos pL pR)
    calc
      (L * R) * (U * V) = (R * U) * (L * V) := by ring
      _ ≤ (L * KL) * (R * KR) := mul_le_mul hm hn
        (mul_nonneg nonL (sum_nonneg fun _ _ => sq_nonneg _)) (mul_nonneg nonL hL)
      _ = (L * R) * (KL * KR) := by ring
  exact (sum_mul_sq_le_sq_mul_sq B u v).trans product

private theorem factorTrace {A X Y P : Type*} [Fintype X] [Fintype Y]
    (B : Finset A) (parts : Finset P) (F : X → Y → ℕ) (a : P → X → ℕ) (b : P → Y → ℕ)
    (s : A → X → ℝ) (t : A → Y → ℝ) (KL KR : ℝ) (hL : 0 ≤ KL) (hR : 0 ≤ KR)
    (split : ∀ x y, F x y = ∑ z ∈ parts, a z x * b z y)
    (rowsL : ∀ i ∈ B, (∑ j ∈ B, |gram (fun x => ∑ y, (F x y : ℝ)) s i j|) ≤ KL)
    (rowsR : ∀ i ∈ B, (∑ j ∈ B, |gram (fun y => ∑ x, (F x y : ℝ)) t i j|) ≤ KR) :
    (∑ i ∈ B, ∑ x, ∑ y, (F x y : ℝ) * s i x * t i y)^2 ≤
      (parts.card : ℝ)^2 * (KL * KR) := by
  classical
  let a' (z : P) (x : X) : ℝ := a z x
  let b' (z : P) (y : Y) : ℝ := b z y
  have lift (x : X) (y : Y) : (F x y : ℝ) = ∑ z ∈ parts, a' z x * b' z y := by
    unfold a' b'
    exact_mod_cast split x y
  have nA (z : P) (x : X) : 0 ≤ a' z x := Nat.cast_nonneg _
  have nB (z : P) (y : Y) : 0 ≤ b' z y := Nat.cast_nonneg _
  have dominates (z : P) (hz : z ∈ parts) (x : X) (y : Y) :
      a' z x * b' z y ≤ (F x y : ℝ) := by
    rw [lift]
    exact single_le_sum (fun z _ => mul_nonneg (nA z x) (nB z y)) hz
  let f (z : P) := ∑ i ∈ B, (∑ x, a' z x * s i x) * (∑ y, b' z y * t i y)
  have each (z : P) (hz : z ∈ parts) : (f z)^2 ≤ KL * KR := by
    apply component B (a' z) (fun x => ∑ y, (F x y : ℝ))
      (b' z) (fun y => ∑ x, (F x y : ℝ)) s t KL KR hL hR (nA z) (nB z) ?_ ?_ rowsL rowsR
    · intro x
      rw [sum_mul]
      exact sum_le_sum fun y _ => by simpa only [mul_comm] using dominates z hz x y
    · intro y
      rw [sum_mul]
      exact sum_le_sum fun x _ => dominates z hz x y
  have expand (i : A) (z : P) :
      (∑ x, ∑ y, (a' z x * b' z y) * s i x * t i y) =
        (∑ x, a' z x * s i x) * (∑ y, b' z y * t i y) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    ring
  have reorder : (∑ i ∈ B, ∑ x, ∑ y, (F x y : ℝ) * s i x * t i y) =
      ∑ z ∈ parts, f z := by
    simp_rw [lift, sum_mul]
    calc
      _ = ∑ i ∈ B, ∑ x, ∑ z ∈ parts, ∑ y, a' z x * b' z y * s i x * t i y := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro x hx
        rw [sum_comm]
      _ = ∑ i ∈ B, ∑ z ∈ parts, ∑ x, ∑ y, a' z x * b' z y * s i x * t i y := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ = ∑ z ∈ parts, f z := by
        rw [sum_comm]
        simp only [expand, f]
  rw [reorder]
  have sumBound : (∑ z ∈ parts, (f z)^2) ≤ (parts.card : ℝ) * (KL * KR) := by
    calc
      _ ≤ ∑ z ∈ parts, KL * KR := sum_le_sum each
      _ = _ := by simp
  calc
    _ ≤ (parts.card : ℝ) * ∑ z ∈ parts, (f z)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq parts (fun _ => (1 : ℝ)) f
    _ ≤ (parts.card : ℝ) * ((parts.card : ℝ) * (KL * KR)) :=
      mul_le_mul_of_nonneg_left sumBound (Nat.cast_nonneg _)
    _ = _ := by ring

end PEqualNP.Outside.L_lib_1638_aux

namespace PEqualNP.Outside.L_lib_1638_aux

open Finset
open scoped BigOperators

private theorem hostFactor {V J : Type*} [Fintype V] [DecidableEq V] [DecidableEq J]
    (G : SimpleGraph V) (w : V → ℕ) (K : ℕ) (p q : J → V)
    (D A I O : Finset V) (F : Finset J → Finset J → ℕ)
    (hp : ∀ i, p i ∈ A ∧ p i ∉ D) (hq : ∀ i, q i ∉ A ∧ q i ∉ D)
    (sep : ∀ a b, G.Adj a b → a ∉ D → b ∉ D → (a ∈ A ↔ b ∈ A))
    (lower : ∀ C : Finset V, (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) → K ≤ C.sum w)
    (counts : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ∀ X Y, F X Y = (univ.filter (fun C : Finset V =>
        (∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C) ∧ C.sum w = K ∧ I ⊆ C ∧
        Disjoint C O ∧ (∀ j, j ∈ X ↔ p j ∈ C) ∧
        (∀ j, j ∈ Y ↔ q j ∈ C))).card) :
    ∃ l r : Finset V → Finset J → ℕ, ∀ X Y, F X Y = ∑ U ∈ D.powerset, l U X * r U Y := by
  classical
  let cover (C : Finset V) := ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
  let good (C : Finset V) := cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O
  let cut (C : Finset V) := C ∩ D
  let pieceL (C : Finset V) := C.filter (fun v => v ∈ A ∧ v ∉ D)
  let pieceR (C : Finset V) := C.filter (fun v => v ∉ A ∧ v ∉ D)
  let onL (X : Finset J) (C : Finset V) := ∀ j, j ∈ X ↔ p j ∈ C
  let onR (Y : Finset J) (C : Finset V) := ∀ j, j ∈ Y ↔ q j ∈ C
  let bank (U : Finset V) := univ.filter (fun C => good C ∧ cut C = U)
  let left (U : Finset V) (X : Finset J) := ((bank U).filter (onL X)).image pieceL
  let right (U : Finset V) (Y : Finset J) := ((bank U).filter (onR Y)).image pieceR

  let mix (C E : Finset V) : Finset V :=
    univ.filter (fun v => if v ∈ A ∨ v ∈ D then v ∈ C else v ∈ E)
  have mix_mem (C E : Finset V) (v : V) :
      v ∈ mix C E ↔ if v ∈ A ∨ v ∈ D then v ∈ C else v ∈ E := by simp [mix]
  have mix_cover (C E : Finset V) (hc : cover C) (he : cover E)
      (same : cut C = cut E) : cover (mix C E) := by
    have agree (v : V) (hd : v ∈ D) : v ∈ C ↔ v ∈ E := by
      have hv : v ∈ cut C ↔ v ∈ cut E := by rw [same]
      simpa [cut, hd] using hv
    intro a b edge
    by_cases ha : a ∈ A ∨ a ∈ D
    · by_cases hb : b ∈ A ∨ b ∈ D
      · simpa only [mix_mem, ite_eq_left ha, ite_eq_left hb] using hc a b edge
      · have hb' : b ∉ A ∧ b ∉ D := not_or.mp hb
        have ad : a ∈ D := by
          by_contra hd
          exact hb'.1 ((sep a b edge hd hb'.2).mp (ha.resolve_right hd))
        simpa only [mix_mem, ite_eq_left ha, ite_eq_right hb, agree a ad] using he a b edge
    · by_cases hb : b ∈ A ∨ b ∈ D
      · have ha' : a ∉ A ∧ a ∉ D := not_or.mp ha
        have bd : b ∈ D := by
          by_contra hd
          exact ha'.1 ((sep a b edge ha'.2 hd).mpr (hb.resolve_right hd))
        simpa only [mix_mem, ite_eq_right ha, ite_eq_left hb, agree b bd] using he a b edge
      · simpa only [mix_mem, ite_eq_right ha, ite_eq_right hb] using he a b edge
  have weight_pair (C E : Finset V) :
      (mix C E).sum w + (mix E C).sum w = C.sum w + E.sum w := by
    have repr (H : Finset V) : H.sum w = ∑ v, if v ∈ H then w v else 0 := by
      rw [← sum_filter]
      simp
    simp only [repr, ← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    by_cases side : v ∈ A ∨ v ∈ D <;>
      simp [mix_mem, side, Nat.add_comm]
  have mix_good (C E : Finset V) (hc : good C) (he : good E)
      (same : cut C = cut E) : good (mix C E) := by
    have m1 := mix_cover C E hc.1 he.1 same
    have m2 := mix_cover E C he.1 hc.1 same.symm
    have ws := weight_pair C E
    rw [hc.2.1, he.2.1] at ws
    refine ⟨m1, ?_, ?_, ?_⟩

    · have lb1 := lower _ m1
      have lb2 := lower _ m2
      omega
    · intro v hv
      by_cases side : v ∈ A ∨ v ∈ D
      · exact (mix_mem C E v).2 (by simpa [side] using hc.2.2.1 hv)
      · exact (mix_mem C E v).2 (by simpa [side] using he.2.2.1 hv)
    · apply disjoint_left.mpr
      intro v hm ho
      by_cases side : v ∈ A ∨ v ∈ D
      · exact disjoint_left.mp hc.2.2.2 (by simpa [mix_mem, side] using hm) ho
      · exact disjoint_left.mp he.2.2.2 (by simpa [mix_mem, side] using hm) ho
  have mix_cut (C E : Finset V) : cut (mix C E) = cut C := by
    ext v
    by_cases dd : v ∈ D <;> simp [cut, mix_mem, dd]
  have mix_l (C E : Finset V) : pieceL (mix C E) = pieceL C := by
    ext v
    by_cases aa : v ∈ A <;> simp [pieceL, mix_mem, aa]
  have mix_r (C E : Finset V) : pieceR (mix C E) = pieceR E := by
    ext v
    by_cases aa : v ∈ A <;> by_cases dd : v ∈ D <;>
      simp [pieceR, mix_mem, aa, dd]
  let f (C : Finset V) := (pieceL C, pieceR C)
  let cell (U : Finset V) (X Y : Finset J) :=
    (bank U).filter (fun C => onL X C ∧ onR Y C)
  have bank_mem (U C : Finset V) : C ∈ bank U ↔ good C ∧ cut C = U := by simp [bank]
  have cell_mem (U : Finset V) (X Y : Finset J) (C : Finset V) :
      C ∈ cell U X Y ↔ (good C ∧ cut C = U) ∧ onL X C ∧ onR Y C := by
    simp [cell, bank_mem]
  have cell_card (U : Finset V) (X Y : Finset J) :
      (cell U X Y).card = (left U X).card * (right U Y).card := by
    have inj : Set.InjOn f (cell U X Y) := by
      intro C hC E hE same
      have cs := ((cell_mem U X Y C).1 hC).1.2
      have es := ((cell_mem U X Y E).1 hE).1.2
      have ls : pieceL C = pieceL E := congrArg Prod.fst same
      have rs : pieceR C = pieceR E := congrArg Prod.snd same
      ext v
      by_cases hd : v ∈ D
      · have vv : v ∈ cut C ↔ v ∈ cut E := by rw [cs, es]
        simpa [cut, hd] using vv
      · by_cases ha : v ∈ A
        · have vv : v ∈ pieceL C ↔ v ∈ pieceL E := by rw [ls]
          simpa [pieceL, ha, hd] using vv
        · have vv : v ∈ pieceR C ↔ v ∈ pieceR E := by rw [rs]
          simpa [pieceR, ha, hd] using vv
    have im : (cell U X Y).image f = (left U X) ×ˢ (right U Y) := by
      ext z
      rw [mem_image, mem_product]
      rcases z with ⟨zL,zR⟩
      constructor
      · rintro ⟨C, hC, eq⟩
        obtain ⟨hb, hl, hr⟩ := (cell_mem U X Y C).1 hC
        have hbank := (bank_mem U C).2 hb
        exact ⟨mem_image.mpr ⟨C, mem_filter.mpr ⟨hbank, hl⟩, congrArg Prod.fst eq⟩,
          mem_image.mpr ⟨C, mem_filter.mpr ⟨hbank, hr⟩, congrArg Prod.snd eq⟩⟩
      · rintro ⟨hL,hR⟩
        obtain ⟨C, hC, eL⟩ := mem_image.mp hL
        obtain ⟨E, hE, eR⟩ := mem_image.mp hR
        obtain ⟨cb, cl⟩ := mem_filter.mp hC
        obtain ⟨eb, er⟩ := mem_filter.mp hE
        obtain ⟨cg, cu⟩ := (bank_mem U C).1 cb
        obtain ⟨eg, eu⟩ := (bank_mem U E).1 eb
        refine ⟨mix C E, (cell_mem U X Y _).2 ⟨⟨mix_good C E cg eg (cu.trans eu.symm),
          (mix_cut C E).trans cu⟩, ?_, ?_⟩, ?_⟩
        · intro j
          simpa only [mix_mem, ite_eq_left (Or.inl (hp j).1)] using cl j
        · intro j
          simpa only [mix_mem, ite_eq_right (not_or.mpr (hq j))] using er j
        · exact Prod.ext ((mix_l C E).trans eL) ((mix_r C E).trans eR)
    rw [← card_image_of_injOn inj, im, card_product]
  refine ⟨fun U X => (left U X).card, fun U Y => (right U Y).card, ?_⟩
  intro X Y
  let all := univ.filter (fun C => good C ∧ onL X C ∧ onR Y C)
  have countAll : F X Y = all.card := by
    rw [counts X Y]
    congr 1
    ext C
    simp only [all, mem_filter, mem_univ, true_and, good, onL, onR, cover]
    tauto
  have hd : Set.MapsTo cut all D.powerset := by
    intro C hC
    exact mem_powerset.mpr inter_subset_right
  rw [countAll, card_eq_sum_card_fiberwise hd]
  apply sum_congr rfl
  intro U hU
  rw [← cell_card U X Y]
  congr 1
  ext C
  simp only [all, cell_mem, mem_filter, mem_univ, true_and]
  tauto

end PEqualNP.Outside.L_lib_1638_aux

namespace PEqualNP.Outside.L_lib_1638_aux

open Finset
open scoped BigOperators

private def portBit {J : Type*} [DecidableEq J] (S X : Finset J) : ℕ :=
  (S ∩ X).card % 2

private noncomputable def portSign {J : Type*} [DecidableEq J] (S X : Finset J) : ℝ :=
  if portBit S X = 0 then 1 else -1

private theorem sign_product {J : Type*} [DecidableEq J] (S T X Y : Finset J) :
    portSign S X * portSign T Y = if portBit S X = portBit T Y then 1 else -1 := by
  have hs : portBit S X < 2 := Nat.mod_lt _ (by decide)
  have ht : portBit T Y < 2 := Nat.mod_lt _ (by decide)
  by_cases s : portBit S X = 0
  · by_cases t : portBit T Y = 0
    · simp [portSign, s, t]
    · simp [portSign, s, t, Ne.symm t]
  · by_cases t : portBit T Y = 0
    · simp [portSign, s, t]
    · have eq : portBit S X = portBit T Y := by omega
      simp [portSign, t, eq]

private def portBias {J : Type*} [Fintype J] [DecidableEq J] (N : ℕ)
    (m : Finset J → ℕ) (S T : Finset J) : ℕ :=
  let a := ∑ X : Finset J, if portBit S X = portBit T X then m X else 0
  let b := N - a
  (a - b) + (b - a)

private theorem bias_gram {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (m : Finset J → ℕ) (mass : (∑ X, m X) = N) (S T : Finset J) :
    |gram (fun X => (m X : ℝ)) portSign S T| = (portBias N m S T : ℝ) := by
  classical
  let a := ∑ X, if portBit S X = portBit T X then m X else 0
  let b := ∑ X, if portBit S X = portBit T X then 0 else m X
  have both : a + b = N := by
    rw [← mass]
    unfold a b
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro X hX
    split <;> simp_all
  have nb : N - a = b := by omega
  have g : gram (fun X => (m X : ℝ)) portSign S T = (a : ℝ) - (b : ℝ) := by
    unfold gram a b
    push_cast
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro X hX
    rw [mul_assoc, sign_product]
    by_cases h : portBit S X = portBit T X <;> simp [h]
  change |_| = (((a - (N - a)) + ((N - a) - a) : ℕ) : ℝ)
  rw [g, nb]
  rcases le_total a b with hab | hba
  · have h : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [Nat.sub_eq_zero_of_le hab, zero_add, Nat.cast_sub hab, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have h : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    rw [Nat.sub_eq_zero_of_le hba, add_zero, Nat.cast_sub hba, abs_of_nonneg (sub_nonneg.mpr h)]

private def portMismatch {J : Type*} [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (X Y : Finset J) (i : J) : ℕ :=
  if (i ∈ X ↔ i ∈ Y) then 0 else F X Y

private def portPenalty {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (B : Finset (Finset J)) : ℕ :=
  ∑ i, (B.filter (fun S => i ∈ S)).card * ∑ X, ∑ Y, portMismatch F X Y i

private def parityMismatch {J : Type*} [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (S X Y : Finset J) : ℕ :=
  if portBit S X = portBit S Y then 0 else F X Y

private theorem mismatch_le {J : Type*} [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (S X Y : Finset J) :
    parityMismatch F S X Y ≤ ∑ i ∈ S, portMismatch F X Y i := by
  by_cases eq : portBit S X = portBit S Y
  · simp [parityMismatch, eq]

  have existsDifferent : ∃ i ∈ S, ¬(i ∈ X ↔ i ∈ Y) := by
    by_contra no
    push Not at no
    apply eq
    have both : S ∩ X = S ∩ Y := by
      ext i
      by_cases h : i ∈ S
      · simpa [h] using no i h
      · simp [h]
    simp [portBit, both]
  obtain ⟨i,hi,diff⟩ := existsDifferent
  simpa [parityMismatch, eq, portMismatch, diff] using
    (single_le_sum (fun j _ => Nat.zero_le (portMismatch F X Y j)) hi)

private theorem loss_le {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (B : Finset (Finset J)) :
    (∑ S ∈ B, ∑ X, ∑ Y, parityMismatch F S X Y) ≤ portPenalty F B := by
  classical
  let bad (i : J) := ∑ X, ∑ Y, portMismatch F X Y i
  calc
    _ ≤ ∑ S ∈ B, ∑ X, ∑ Y, ∑ i ∈ S, portMismatch F X Y i :=
      sum_le_sum fun S _ => sum_le_sum fun X _ => sum_le_sum fun Y _ => mismatch_le F S X Y
    _ = ∑ S ∈ B, ∑ i ∈ S, bad i := by
      apply sum_congr rfl
      intro S hS
      calc
        _ = ∑ X, ∑ i ∈ S, ∑ Y, portMismatch F X Y i := by
          apply sum_congr rfl
          intro X hX
          rw [sum_comm]
        _ = _ := by rw [sum_comm]
    _ = ∑ i, ∑ S ∈ B, if i ∈ S then bad i else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [← sum_filter]
      simp
    _ = _ := by
      unfold portPenalty
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      simp [bad]

private theorem parityTrace {J : Type*} [Fintype J] [DecidableEq J]
    (F : Finset J → Finset J → ℕ) (B : Finset (Finset J)) :
    (∑ S ∈ B, ∑ X, ∑ Y, (F X Y : ℝ) * portSign S X * portSign S Y) =
      (∑ X, ∑ Y, (F X Y : ℝ)) * (B.card : ℝ) -
      2 * ∑ S ∈ B, ∑ X, ∑ Y, (parityMismatch F S X Y : ℝ) := by
  have atPoint (S X Y : Finset J) :
      (F X Y : ℝ) * portSign S X * portSign S Y =
        (F X Y : ℝ) - 2 * (parityMismatch F S X Y : ℝ) := by
    rw [mul_assoc, sign_product]
    by_cases eq : portBit S X = portBit S Y
    · simp [parityMismatch, eq]
    · simp [parityMismatch, eq]
      ring
  simp_rw [atPoint, sum_sub_distrib, ← mul_sum]
  simp [mul_comm]

end PEqualNP.Outside.L_lib_1638_aux

open PEqualNP.Outside.L_lib_1638_aux
open scoped BigOperators

theorem PEqualNP.Outside.L_lib_1638 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k h : Nat),
  let Word := Finset (Fin k)
  let host := fun (clean : Bool) (F : Word → Word → Nat) =>
    ∃ (v K : Nat) (G : SimpleGraph (Fin v)) (w : Fin v → Nat)
      (p q : Fin k → Fin v) (D A I O : Finset (Fin v)),
      D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ A ∧ p i ∉ D) ∧ (∀ i, q i ∉ A ∧ q i ∉ D) ∧
      (∀ a b, G.Adj a b → a ∉ D → b ∉ D → (a ∈ A ↔ b ∈ A)) ∧
      (clean = true → I = ∅ ∧ O = ∅ ∧ (∀ z, 0 < w z) ∧
        (∀ i, w (p i) = 1) ∧ (∀ i, w (q i) = 1)) ∧
      let cover := fun C : Finset (Fin v) => ∀ a b, G.Adj a b → a ∈ C ∨ b ∈ C
      (∃ C, cover C ∧ C.sum w = K) ∧ (∀ C, cover C → K ≤ C.sum w) ∧
      ∀ X Y, F X Y = (Finset.univ.filter (fun C : Finset (Fin v) =>
        cover C ∧ C.sum w = K ∧ I ⊆ C ∧ Disjoint C O ∧
        (∀ j, j ∈ X ↔ p j ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C))).card
  ∀ (F : Word → Word → Nat) (B : Finset Word), host false F →
    let left := fun X : Word => ∑ Y : Word, F X Y
    let right := fun Y : Word => ∑ X : Word, F X Y
    let N := ∑ X : Word, left X
    let bit := fun (S X : Word) => (S ∩ X).card % 2
    let bias := fun (m : Word → Nat) (S T : Word) =>
      let a := ∑ X : Word, if bit S X = bit T X then m X else 0
      let b := N - a
      (a - b) + (b - a)
    let bad := fun i : Fin k => ∑ X : Word, ∑ Y : Word,
      if (i ∈ X ↔ i ∈ Y) then 0 else F X Y
    let penalty := ∑ i : Fin k, (B.filter (fun S => i ∈ S)).card * bad i
    ∀ KL KR : Nat,
      (∀ S ∈ B, (∑ T ∈ B, bias left S T) ≤ KL) →
      (∀ S ∈ B, (∑ T ∈ B, bias right S T) ≤ KR) →
      (N * B.card - 2 * penalty) ^ 2 ≤ (2 ^ h) ^ 2 * KL * KR) := by
  classical
  intro k h Word host F B hostF left right N bit bias bad penalty KL KR rowsL rowsR
  rcases hostF with ⟨v, K, G, w, p, q, D, A, I, O, cutSize,
    _pInj, _qInj, hp, hq, separated, _clean, _opt, lower, counts⟩
  obtain ⟨a, b, factor⟩ := hostFactor G w K p q D A I O F hp hq separated lower counts
  have rightMass : (∑ Y : Word, right Y) = N := by
    change (∑ Y : Word, ∑ X : Word, F X Y) = ∑ X : Word, ∑ Y : Word, F X Y
    rw [Finset.sum_comm]
  have leftCast : (fun X : Word => ∑ Y : Word, (F X Y : ℝ)) =
      fun X => (left X : ℝ) := by
    funext X
    simp [left, Nat.cast_sum]
  have rightCast : (fun Y : Word => ∑ X : Word, (F X Y : ℝ)) =
      fun Y => (right Y : ℝ) := by
    funext Y
    simp [right, Nat.cast_sum]
  have bitEq (S X : Word) : bit S X = portBit S X := by
    unfold bit portBit
    congr 2
    ext i
    simp
    exact @Finset.mem_inter (Fin k) (fun a b => Classical.propDecidable (a = b)) i S X
  have biasEq (m : Word → ℕ) (S T : Word) : bias m S T = portBias N m S T := by
    have same :
        (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
         ∑ X : Word, if bit S X = bit T X then m X else 0) =
        ∑ X : Word, if portBit S X = portBit T X then m X else 0 := by
      apply Finset.sum_congr rfl
      intro X hX
      by_cases eq : portBit S X = portBit T X <;> simp [bitEq, eq]
    unfold bias portBias
    rw [same]
  have gramL : ∀ S ∈ B, (∑ T ∈ B, |gram (fun X => ∑ Y, (F X Y : ℝ)) portSign S T|) ≤
      (KL : ℝ) := by
    intro S hS
    rw [leftCast]
    have gramSum : (∑ T ∈ B, |gram (fun X => (left X : ℝ)) portSign S T|) =
        ((∑ T ∈ B, portBias N left S T : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro T hT
      exact bias_gram N left rfl S T
    rw [gramSum]
    have bound := rowsL S hS
    simp_rw [biasEq] at bound
    exact_mod_cast bound
  have gramR : ∀ S ∈ B, (∑ T ∈ B, |gram (fun Y => ∑ X, (F X Y : ℝ)) portSign S T|) ≤
      (KR : ℝ) := by
    intro S hS
    rw [rightCast]
    have gramSum : (∑ T ∈ B, |gram (fun Y => (right Y : ℝ)) portSign S T|) =
        ((∑ T ∈ B, portBias N right S T : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro T hT
      exact bias_gram N right rightMass S T
    rw [gramSum]
    have bound := rowsR S hS
    simp_rw [biasEq] at bound
    exact_mod_cast bound
  let trace : ℝ := ∑ S ∈ B, ∑ X, ∑ Y, (F X Y : ℝ) * portSign S X * portSign S Y
  let loss : ℕ := ∑ S ∈ B, ∑ X, ∑ Y, parityMismatch F S X Y
  have traceId : trace = (N : ℝ) * (B.card : ℝ) - 2 * (loss : ℝ) := by
    simpa [trace, N, left, loss, Nat.cast_sum] using parityTrace F B
  have penaltyEq : penalty = portPenalty F B := by
    simp only [penalty, portPenalty, bad, portMismatch]
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    · congr 1
      ext S
      simp
    · apply Finset.sum_congr rfl
      intro X hX
      apply Finset.sum_congr rfl
      intro Y hY
      by_cases eq : i ∈ X ↔ i ∈ Y <;> simp [eq]
  have lossBound : loss ≤ penalty := by
    rw [penaltyEq]
    exact loss_le F B
  have traceBound : trace^2 ≤ (D.powerset.card : ℝ)^2 * ((KL : ℝ) * (KR : ℝ)) :=
    factorTrace B D.powerset F a b portSign portSign KL KR
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) factor gramL gramR
  have cardBound : (D.powerset.card : ℝ) ≤ (2 : ℝ)^h := by
    rw [Finset.card_powerset]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) cutSize
  by_cases zero : N * B.card ≤ 2 * penalty
  · rw [Nat.sub_eq_zero_of_le zero]
    simp
  · have nonzero : 2 * penalty ≤ N * B.card := (lt_of_not_ge zero).le
    have diff : ((N * B.card - 2 * penalty : ℕ) : ℝ) ≤ trace := by
      rw [Nat.cast_sub nonzero, traceId]
      push_cast
      have lossBound' : (loss : ℝ) ≤ (penalty : ℝ) := by exact_mod_cast lossBound
      linarith
    have squared := pow_le_pow_left₀ (Nat.cast_nonneg (N * B.card - 2 * penalty)) diff 2
    have cardSquared := pow_le_pow_left₀ (Nat.cast_nonneg D.powerset.card) cardBound 2
    have endBound : ((N * B.card - 2 * penalty : ℕ) : ℝ)^2 ≤
        ((2 : ℝ)^h)^2 * (KL : ℝ) * (KR : ℝ) := by
      calc
        _ ≤ trace^2 := squared
        _ ≤ (D.powerset.card : ℝ)^2 * ((KL : ℝ) * (KR : ℝ)) := traceBound
        _ ≤ ((2 : ℝ)^h)^2 * ((KL : ℝ) * (KR : ℝ)) :=
          mul_le_mul_of_nonneg_right cardSquared (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = _ := by ring
    exact_mod_cast endBound

