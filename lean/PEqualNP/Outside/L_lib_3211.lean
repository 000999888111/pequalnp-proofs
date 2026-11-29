import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3211

abbrev Pm := Equiv.Perm (Fin 3)
abbrev Bd := Fin 3 → Fin 3 → Bool

def maskOf (L : List ℕ) : ℕ := L.foldr (fun t acc => acc ||| (1 <<< t)) 0

theorem testBit_maskOf (L : List ℕ) (k : ℕ) : (maskOf L).testBit k = true ↔ k ∈ L := by
  induction L with
  | nil => simp [maskOf]
  | cons t L ih =>
    show (maskOf L ||| (1 <<< t)).testBit k = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.one_shiftLeft, Nat.testBit_two_pow, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (of_decide_eq_true h).symm
    · rintro (h | h)
      · exact Or.inr (decide_eq_true h.symm)
      · exact Or.inl h

theorem maskOf_lt (w : ℕ) (L : List ℕ) (h : ∀ t ∈ L, t < w) : maskOf L < 2 ^ w := by
  induction L with
  | nil => simp [maskOf]
  | cons t L ih =>
    show maskOf L ||| (1 <<< t) < 2 ^ w
    apply Nat.or_lt_two_pow (ih fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right (by norm_num) (h t (by simp))

def tab : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1], ![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]

def mulF : Fin 6 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 2, 0, 5, 3, 4], ![2, 0, 1, 4, 5, 3],
    ![3, 4, 5, 0, 1, 2], ![4, 5, 3, 2, 0, 1], ![5, 3, 4, 1, 2, 0]]

def invF : Fin 6 → Fin 6 := ![0, 2, 1, 3, 4, 5]


theorem tab_li : ∀ (i : Fin 6) (x : Fin 3), tab (invF i) (tab i x) = x := by decide
theorem tab_ri : ∀ (i : Fin 6) (x : Fin 3), tab i (tab (invF i) x) = x := by decide
theorem tab_mul : ∀ (i j : Fin 6) (x : Fin 3), tab (mulF i j) x = tab i (tab j x) := by decide

def pp (i : Fin 6) : Pm := ⟨tab i, tab (invF i), fun x => tab_li i x, fun x => tab_ri i x⟩

theorem pp_inj {i j : Fin 6} (h : pp i = pp j) : i = j := by
  have key : ∀ i j : Fin 6, (∀ x, tab i x = tab j x) → i = j := by decide
  exact key i j fun x => congrArg (fun g : Pm => g x) h

theorem pp_zero : pp 0 = 1 := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.one_apply]
  show tab 0 x = x
  revert x
  decide

theorem pp_mul (i j : Fin 6) : pp i * pp j = pp (mulF i j) := by
  apply Equiv.ext
  intro x
  rw [Equiv.Perm.mul_apply]
  exact (tab_mul i j x).symm

theorem pp_surj (g : Pm) : ∃ i, g = pp i := by
  have h3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ i : Fin 6, tab i 0 = a ∧ tab i 1 = b ∧ tab i 2 = c := by decide
  have d01 : g 0 ≠ g 1 := fun e => absurd (g.injective e) (by decide)
  have d02 : g 0 ≠ g 2 := fun e => absurd (g.injective e) (by decide)
  have d12 : g 1 ≠ g 2 := fun e => absurd (g.injective e) (by decide)
  obtain ⟨i, h0, h1, h2⟩ := h3 _ _ _ d01 d02 d12
  refine ⟨i, Equiv.ext fun x => ?_⟩
  have hx : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hx x with rfl | rfl | rfl
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

theorem pp_symm (i : Fin 6) : (pp i).symm = pp (invF i) := Equiv.ext fun _ => rfl

def Mt (X : Set Pm) (m : ℕ) : Prop := ∀ k : Fin 6, pp k ∈ X ↔ m.testBit k.val = true

def Aset (D : Bd) : Set Pm := {k | ∀ a b : Fin 3, D a b = true → k b ≠ a}

def boardOf (n : ℕ) : Bd := fun a b => n.testBit (3 * a.val + b.val)

def Abit (n : ℕ) (k : Fin 6) : Bool :=
  decide (∀ a b : Fin 3, n.testBit (3 * a.val + b.val) = true → tab k b ≠ a)

def aMask (n : ℕ) : ℕ := maskOf (((List.finRange 6).filter fun k => Abit n k).map Fin.val)

theorem mt_A (n : ℕ) : Mt (Aset (boardOf n)) (aMask n) := by
  intro k
  rw [aMask, testBit_maskOf]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  constructor
  · intro h
    refine ⟨k, ?_, rfl⟩
    simp only [Abit, decide_eq_true_eq]
    exact h
  · rintro ⟨k', h, e⟩
    rw [← Fin.ext e]
    simp only [Abit, decide_eq_true_eq] at h
    exact h

theorem board_code (D : Bd) : ∃ n, n < 512 ∧ boardOf n = D := by
  refine ⟨maskOf ((((List.finRange 3) ×ˢ (List.finRange 3)).filter fun p => D p.1 p.2).map
    fun p => 3 * p.1.val + p.2.val), ?_, ?_⟩
  · apply maskOf_lt 9
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨p, -, rfl⟩ := ht
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    omega
  · funext a b
    apply Bool.eq_iff_iff.mpr
    show (maskOf _).testBit _ = true ↔ _
    rw [testBit_maskOf]
    simp only [List.mem_map, List.mem_filter, List.mem_product, List.mem_finRange, true_and,
      Prod.exists]
    constructor
    · rintro ⟨x, y, h, e⟩
      have hx := x.isLt
      have hy := y.isLt
      have ha := a.isLt
      have hb := b.isLt
      have e1 : x = a := Fin.ext (by omega)
      have e2 : y = b := Fin.ext (by omega)
      subst e1
      subst e2
      exact h
    · intro h
      exact ⟨a, b, h, rfl⟩

def lk (B : Bd) (x y : Pm) : Prop := ∀ a b : Fin 3, B a b = true → x a ≠ y b

theorem lk_iff (B : Bd) (x y : Pm) : lk B x y ↔ x⁻¹ * y ∈ Aset B := by
  show (∀ a b, B a b = true → x a ≠ y b) ↔ ∀ a b, B a b = true → (x⁻¹ * y) b ≠ a
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_
  rw [Equiv.Perm.mul_apply, Ne, Ne, Equiv.Perm.inv_eq_iff_eq]
  exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩

theorem pp_inv (i : Fin 6) : (pp i)⁻¹ = pp (invF i) := Equiv.ext fun _ => rfl

theorem lk_pp {B : Bd} {a : ℕ} (h : Mt (Aset B) a) (i k : Fin 6) :
    lk B (pp i) (pp k) ↔ a.testBit (mulF (invF i) k).val = true := by
  rw [lk_iff, pp_inv, pp_mul]
  exact h _

theorem mem_filter_g {α : Type} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem card_pp {F : Fintype Pm} (p : Pm → Prop) {d : DecidablePred p} (q : Fin 6 → Prop)
    [DecidablePred q] (h : ∀ i, p (pp i) ↔ q i) :
    (@Finset.filter Pm p d (@Finset.univ Pm F)).card = (Finset.univ.filter q).card := by
  symm
  refine Finset.card_bij (fun i _ => pp i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    rw [mem_filter_g]
    exact ⟨Finset.mem_univ _, (h i).2 hi.2⟩
  · intro i _ j _ e
    exact pp_inj e
  · intro g hg
    rw [mem_filter_g] at hg
    obtain ⟨i, rfl⟩ := pp_surj g
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (h i).1 hg.2⟩

def cnt (a1 a2 : ℕ) (i k : Fin 6) : ℕ :=
  (Finset.univ.filter fun f : Fin 6 =>
    a1.testBit (mulF (invF i) f).val = true ∧ a2.testBit (mulF (invF f) k).val = true).card

theorem cnt_spec {B1 B2 : Bd} {a1 a2 : ℕ} (h1 : Mt (Aset B1) a1) (h2 : Mt (Aset B2) a2)
    {x y : Pm} {i k : Fin 6} (hx : x = pp i) (hy : y = pp k) {F : Fintype Pm}
    {d : DecidablePred fun e => lk B1 x e ∧ lk B2 e y} :
    (@Finset.filter Pm (fun e => lk B1 x e ∧ lk B2 e y) d (@Finset.univ Pm F)).card =
      cnt a1 a2 i k := by
  subst hx
  subst hy
  exact card_pp _ _ fun f => and_congr (lk_pp h1 i f) (lk_pp h2 f k)

theorem card_pi2 {m : ℕ} {F : Fintype (Fin m → Fin 3 → Pm)} (Q : Fin m → Fin 3 → Pm → Prop)
    {d : DecidablePred fun f : Fin m → Fin 3 → Pm => ∀ (i : Fin m) (j : Fin 3), Q i j (f i j)}
    (S : Fin m → Fin 3 → Finset Pm) (hS : ∀ i j x, x ∈ S i j ↔ Q i j x) :
    (@Finset.filter _ _ d (@Finset.univ _ F)).card = ∏ i, ∏ j, (S i j).card := by
  have e : @Finset.filter _ _ d (@Finset.univ _ F) =
      Fintype.piFinset fun i => Fintype.piFinset (S i) := by
    ext f
    rw [mem_filter_g, Fintype.mem_piFinset]
    simp only [Fintype.mem_piFinset, hS]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_piFinset]

theorem card_pi1 {F : Fintype (Fin 2 → Pm)} (A : Prop) (Q : Fin 2 → Pm → Prop)
    {d : DecidablePred fun f : Fin 2 → Pm => A ∧ ∀ j : Fin 2, Q j (f j)}
    (S : Fin 2 → Finset Pm) (hS : ∀ j x, x ∈ S j ↔ Q j x) :
    (A → (@Finset.filter _ _ d (@Finset.univ _ F)).card = (S 0).card * (S 1).card) ∧
    (¬ A → (@Finset.filter _ _ d (@Finset.univ _ F)).card = 0) := by
  constructor
  · intro hA
    have e : @Finset.filter _ _ d (@Finset.univ _ F) = Fintype.piFinset S := by
      ext f
      rw [mem_filter_g, Fintype.mem_piFinset]
      simp only [hS]
      exact ⟨fun h => h.2.2, fun h => ⟨Finset.mem_univ _, hA, h⟩⟩
    rw [e, Fintype.card_piFinset, Fin.prod_univ_two]
  · intro hA
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
    rw [mem_filter_g] at hf
    exact hA hf.2.1

noncomputable def idx (g : Pm) : Fin 6 := Classical.choose (pp_surj g)

theorem idx_spec (g : Pm) : g = pp (idx g) := Classical.choose_spec (pp_surj g)

def nB1 : Fin 6 → Fin 3 → ℕ :=
  ![![98, 64, 64], ![98, 64, 16], ![98, 64, 4], ![98, 64, 4], ![98, 64, 64], ![98, 64, 16]]

def nB2 : Fin 6 → Fin 3 → ℕ :=
  ![![80, 1, 2], ![68, 2, 16], ![20, 1, 64], ![34, 1, 64], ![96, 4, 1], ![66, 4, 32]]

noncomputable def bds (b : Pm) (j : Fin 3) : Bd × Bd :=
  (boardOf (nB1 (idx b) j), boardOf (nB2 (idx b) j))

set_option maxRecDepth 100000 in
theorem dec1 : ∀ ib ix iy : Fin 6,
    cnt (aMask (nB1 ib 0)) (aMask (nB2 ib 0)) ix iy *
      cnt (aMask (nB1 ib 1)) (aMask (nB2 ib 1)) ix iy *
      cnt (aMask (nB1 ib 2)) (aMask (nB2 ib 2)) ix iy =
    if mulF (invF iy) ix = ib then 0 else 8 := by
  decide +kernel

theorem edge (b x y : Pm) {F : Fintype Pm}
    {dd : ∀ j : Fin 3, DecidablePred fun e => lk (bds b j).1 x e ∧ lk (bds b j).2 e y} :
    (y⁻¹ * x ≠ b → ∏ j : Fin 3, (@Finset.filter Pm _ (dd j) (@Finset.univ Pm F)).card = 8) ∧
    (y⁻¹ * x = b → ∏ j : Fin 3, (@Finset.filter Pm _ (dd j) (@Finset.univ Pm F)).card = 0) := by
  obtain ⟨ib, rfl⟩ := pp_surj b
  obtain ⟨ix, rfl⟩ := pp_surj x
  obtain ⟨iy, rfl⟩ := pp_surj y
  have hidx : idx (pp ib) = ib := pp_inj (idx_spec (pp ib)).symm
  have hc : ∀ j, (@Finset.filter Pm _ (dd j) (@Finset.univ Pm F)).card =
      cnt (aMask (nB1 ib j)) (aMask (nB2 ib j)) ix iy := by
    intro j
    have h1 : Mt (Aset (bds (pp ib) j).1) (aMask (nB1 ib j)) := by
      show Mt (Aset (boardOf (nB1 (idx (pp ib)) j))) _
      rw [hidx]
      exact mt_A _
    have h2 : Mt (Aset (bds (pp ib) j).2) (aMask (nB2 ib j)) := by
      show Mt (Aset (boardOf (nB2 (idx (pp ib)) j))) _
      rw [hidx]
      exact mt_A _
    exact cnt_spec h1 h2 rfl rfl
  rw [Fin.prod_univ_three, hc 0, hc 1, hc 2, dec1 ib ix iy]
  have e : (pp iy)⁻¹ * pp ix = pp ib ↔ mulF (invF iy) ix = ib := by
    rw [pp_inv, pp_mul]
    exact ⟨pp_inj, congrArg pp⟩
  constructor
  · intro h
    rw [if_neg (fun e' => h (e.2 e'))]
  · intro h
    rw [if_pos (e.1 h)]

theorem p1 (n m : ℕ) (s t : Fin m → Fin n) (ban : Fin m → Pm) (c : Fin n → Pm)
    {F : Fintype (Fin m → Fin 3 → Pm)}
    {d : DecidablePred fun f : Fin m → Fin 3 → Pm => ∀ (i : Fin m) (j : Fin 3),
      lk (bds (ban i) j).1 (c (s i)) (f i j) ∧ lk (bds (ban i) j).2 (f i j) (c (t i))}
    {di : Decidable (∀ i : Fin m, (c (s i)).trans (c (t i)).symm ≠ ban i)} :
    (@Finset.filter _ _ d (@Finset.univ _ F)).card =
      @ite _ (∀ i : Fin m, (c (s i)).trans (c (t i)).symm ≠ ban i) di (8 ^ m) 0 := by
  classical
  rw [card_pi2 (fun i j e => lk (bds (ban i) j).1 (c (s i)) e ∧ lk (bds (ban i) j).2 e (c (t i)))
    (fun i j => Finset.univ.filter fun e =>
      lk (bds (ban i) j).1 (c (s i)) e ∧ lk (bds (ban i) j).2 e (c (t i)))
    (fun i j x => by
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)]
  by_cases h : ∀ i : Fin m, (c (s i)).trans (c (t i)).symm ≠ ban i
  · rw [if_pos h, Finset.prod_congr rfl (fun i _ => (edge (ban i) (c (s i)) (c (t i))).1 (h i)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      ((edge (ban i) (c (s i)) (c (t i))).2 (not_not.mp hi))

def AL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24,
  25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51,
  52, 53, 54, 63]

def ZF : List (Fin 5 → ℕ) := [![1, 1, 1, 1, 2], ![1, 1, 1, 2, 1], ![1, 1, 2, 1, 1],
  ![2, 2, 1, 1, 3], ![2, 2, 1, 3, 1], ![2, 2, 3, 1, 1]]

set_option maxRecDepth 100000 in
theorem decAL : ∀ n : Fin 512, aMask n.val ∈ AL := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem decD : ∀ n : Fin 512,
    (∀ e : Fin 6, e ≠ 0 → (aMask n.val).testBit (mulF (invF 0) e).val = true) →
      (aMask n.val).testBit (mulF (invF 0) 0).val = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem decZ : ∀ a1 ∈ AL, ∀ a2 ∈ AL, cnt a1 a2 0 0 = 0 →
    (∀ e : Fin 6, e ≠ 0 → 0 < cnt a1 a2 0 e) → (fun e : Fin 5 => cnt a1 a2 0 e.succ) ∈ ZF := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem decQ : ∀ z ∈ ZF, ∀ a3 ∈ AL, ∀ a4 ∈ AL,
    (∀ e : Fin 5, z e * cnt a3 a4 0 e.succ = z 0 * cnt a3 a4 0 (Fin.succ 0)) →
      z 0 * cnt a3 a4 0 (Fin.succ 0) = 0 := by
  decide +kernel

theorem p2 {F : Fintype (Fin 2 → Pm)}
    {dF : ∀ (T : Fin 2 → Bd × Bd) (D : Bd) (y : Pm), DecidablePred fun f : Fin 2 → Pm =>
      lk D 1 y ∧ ∀ j : Fin 2, lk (T j).1 1 (f j) ∧ lk (T j).2 (f j) y}
    {dy : ∀ y : Pm, Decidable (y = 1)} :
    ¬ ∃ (T : Fin 2 → Bd × Bd) (D : Bd) (k : ℕ), 0 < k ∧ ∀ y : Pm,
      (@Finset.filter _ _ (dF T D y) (@Finset.univ _ F)).card = @ite _ (y = 1) (dy y) 0 k := by
  rintro ⟨T, D, k, hk, h⟩
  classical
  obtain ⟨nD, hnD, rfl⟩ := board_code D
  obtain ⟨n1, hn1, e1⟩ := board_code (T 0).1
  obtain ⟨n2, hn2, e2⟩ := board_code (T 0).2
  obtain ⟨n3, hn3, e3⟩ := board_code (T 1).1
  obtain ⟨n4, hn4, e4⟩ := board_code (T 1).2
  have m1 : Mt (Aset (T 0).1) (aMask n1) := e1 ▸ mt_A n1
  have m2 : Mt (Aset (T 0).2) (aMask n2) := e2 ▸ mt_A n2
  have m3 : Mt (Aset (T 1).1) (aMask n3) := e3 ▸ mt_A n3
  have m4 : Mt (Aset (T 1).2) (aMask n4) := e4 ▸ mt_A n4
  have key : ∀ e : Fin 6,
      ((aMask nD).testBit (mulF (invF 0) e).val = true →
        (@Finset.filter _ _ (dF T (boardOf nD) (pp e)) (@Finset.univ _ F)).card =
          cnt (aMask n1) (aMask n2) 0 e * cnt (aMask n3) (aMask n4) 0 e) ∧
      ((aMask nD).testBit (mulF (invF 0) e).val = false →
        (@Finset.filter _ _ (dF T (boardOf nD) (pp e)) (@Finset.univ _ F)).card = 0) := by
    intro e
    have hl : lk (boardOf nD) 1 (pp e) ↔ (aMask nD).testBit (mulF (invF 0) e).val = true := by
      rw [← pp_zero]
      exact lk_pp (mt_A nD) 0 e
    obtain ⟨c1, c2⟩ := card_pi1 (F := F) (d := dF T (boardOf nD) (pp e))
      (lk (boardOf nD) 1 (pp e))
      (fun j x => lk (T j).1 1 x ∧ lk (T j).2 x (pp e))
      (fun j => Finset.univ.filter fun x => lk (T j).1 1 x ∧ lk (T j).2 x (pp e))
      (fun j x => by
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩)
    constructor
    · intro hb
      rw [c1 (hl.2 hb), cnt_spec (i := 0) (k := e) m1 m2 pp_zero.symm rfl,
        cnt_spec (i := 0) (k := e) m3 m4 pp_zero.symm rfl]
    · intro hb
      refine c2 fun hh => ?_
      rw [hl.1 hh] at hb
      exact Bool.noConfusion hb
  have hne : ∀ e : Fin 6, e ≠ 0 → pp e ≠ 1 := fun e he h1 =>
    he (pp_inj (h1.trans pp_zero.symm))
  have hpos : ∀ e : Fin 6, e ≠ 0 → (aMask nD).testBit (mulF (invF 0) e).val = true ∧
      cnt (aMask n1) (aMask n2) 0 e * cnt (aMask n3) (aMask n4) 0 e = k := by
    intro e he
    have hv := h (pp e)
    rw [if_neg (hne e he)] at hv
    cases hb : (aMask nD).testBit (mulF (invF 0) e).val
    · rw [(key e).2 hb] at hv
      omega
    · exact ⟨rfl, ((key e).1 hb).symm.trans hv⟩
  have hb0 : (aMask nD).testBit (mulF (invF 0) 0).val = true :=
    decD ⟨nD, hnD⟩ fun e he => (hpos e he).1
  have h0 : cnt (aMask n1) (aMask n2) 0 0 * cnt (aMask n3) (aMask n4) 0 0 = 0 := by
    have hv := h (pp 0)
    rw [if_pos pp_zero, (key 0).1 hb0] at hv
    exact hv
  have u1 := decAL ⟨n1, hn1⟩
  have u2 := decAL ⟨n2, hn2⟩
  have u3 := decAL ⟨n3, hn3⟩
  have u4 := decAL ⟨n4, hn4⟩
  have hk1 := (hpos (Fin.succ 0) (Fin.succ_ne_zero 0)).2
  rcases Nat.mul_eq_zero.mp h0 with z | z
  · have hz := decZ _ u1 _ u2 z fun e he => Nat.pos_of_ne_zero fun h' => by
      have := (hpos e he).2
      rw [h', zero_mul] at this
      omega
    have hq : cnt (aMask n1) (aMask n2) 0 (Fin.succ 0) *
        cnt (aMask n3) (aMask n4) 0 (Fin.succ 0) = 0 :=
      decQ _ hz _ u3 _ u4 fun e => ((hpos e.succ (Fin.succ_ne_zero e)).2).trans hk1.symm
    omega
  · have hz := decZ _ u3 _ u4 z fun e he => Nat.pos_of_ne_zero fun h' => by
      have := (hpos e he).2
      rw [h', mul_zero] at this
      omega
    have hq : cnt (aMask n3) (aMask n4) 0 (Fin.succ 0) *
        cnt (aMask n1) (aMask n2) 0 (Fin.succ 0) = 0 :=
      decQ _ hz _ u1 _ u2 fun e => by
        show cnt (aMask n3) (aMask n4) 0 e.succ * cnt (aMask n1) (aMask n2) 0 e.succ =
          cnt (aMask n3) (aMask n4) 0 (Fin.succ 0) * cnt (aMask n1) (aMask n2) 0 (Fin.succ 0)
        rw [Nat.mul_comm, (hpos e.succ (Fin.succ_ne_zero e)).2, Nat.mul_comm, hk1]
    rw [Nat.mul_comm] at hq
    omega

end PEqualNP.Outside.L_lib_3211


theorem PEqualNP.Outside.L_lib_3211 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let link := fun (B : Board) (x y : P) =>
  ∀ a b : Fin 3, B a b = true → x a ≠ y b
let branchOK := fun (T : Board × Board) (x y d : P) =>
  link T.1 x d ∧ link T.2 d y
(∃ boards : P → Fin 3 → Board × Board,
  ∀ (n m : Nat) (s t : Fin m → Fin n) (ban : Fin m → P) (c : Fin n → P),
    ((Finset.univ : Finset (Fin m → Fin 3 → P)).filter (fun d =>
      ∀ (i : Fin m) (j : Fin 3),
        branchOK (boards (ban i) j) (c (s i)) (c (t i)) (d i j))).card =
      if ∀ i : Fin m, (c (s i)).trans (c (t i)).symm ≠ ban i then 8 ^ m else 0) ∧
  (¬ ∃ (T : Fin 2 → Board × Board) (D : Board) (k : Nat), 0 < k ∧
    ∀ y : P, ((Finset.univ : Finset (Fin 2 → P)).filter (fun d =>
      link D 1 y ∧ ∀ j : Fin 2, branchOK (T j) 1 y (d j))).card =
        if y = 1 then 0 else k)) := by
  intro P Board link branchOK
  exact ⟨⟨PEqualNP.Outside.L_lib_3211.bds, fun n m s t ban c => PEqualNP.Outside.L_lib_3211.p1 n m s t ban c⟩,
    PEqualNP.Outside.L_lib_3211.p2⟩
