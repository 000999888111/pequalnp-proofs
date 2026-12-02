import Mathlib

namespace PEqualNP.Outside.L_lib_7467

private def permSum {r : ℕ} {S : Type*} [CommSemiring S] (A : Fin r → Fin r → S) : S :=
  ∑ π : Equiv.Perm (Fin r), ∏ a, A a (π a)

-- The first-row expansion is adapted from lean/PEqualNP/Outside/L_lib_7420.lean at
-- 4573612e52824fe6ee52c011ac725ef0b5d01ce2, with general coefficients.
private lemma permSum_first {r : ℕ} {S : Type*} [CommSemiring S]
    (A : Fin (r + 2) → Fin (r + 2) → S) :
    permSum A = ∑ j : Fin (r + 2), A 0 j * permSum (fun a b : Fin (r + 1) =>
      A a.succ (j.succAbove b)) := by
  unfold permSum
  rw [← Equiv.Perm.decomposeFin'.symm.sum_comp (fun π => ∏ a, A a (π a)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin'_symm,
    Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_succ]

private lemma permSum_single {r : ℕ} {S : Type*} [CommSemiring S] (hr : 0 < r)
    (A : Fin (r + 1) → Fin (r + 1) → S) (hz : ∀ j : Fin r, A 0 j.succ = 0) :
    permSum A = A 0 0 * permSum (fun a b : Fin r => A a.succ b.succ) := by
  cases r with
  | zero => omega
  | succ s =>
    rw [permSum_first, Fin.sum_univ_succ]
    simp [hz]

private lemma mem_count {r : ℕ} (A : Fin r → Fin r → Bool) :
    permSum (fun a b => if A a b = true then (1 : ℕ) else 0) =
      ((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
        (fun π => ∀ a, A a (π a) = true)).card := by
  unfold permSum
  simp only [Fintype.prod_ite_zero, Finset.prod_const_one, Finset.sum_boole, Nat.cast_id]

-- This sign cancellation also follows the pinned L_lib_7420.lean.
private lemma det_permSum {r : ℕ} (A : Fin r → Fin r → ZMod 2) :
    (Matrix.of A).det = permSum A := by
  rw [← Matrix.det_transpose, Matrix.det_apply', permSum]
  apply Finset.sum_congr rfl
  intro π _
  have hsign : (↑(↑(Equiv.Perm.sign π) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · rw [h]
      simp
    · rw [h]
      decide
  simp only [hsign, one_mul, Matrix.transpose_apply, Matrix.of_apply]

private lemma permSum_unweighted {r : ℕ} (A : Fin r → Fin r → Bool) :
    permSum (fun a b => if A a b = true then (1 : ZMod 2) else 0) =
      (↑(permSum (S := ℕ) (fun a b => if A a b = true then 1 else 0)) : ZMod 2) := by
  simp only [permSum, Nat.cast_sum, Nat.cast_prod, apply_ite (fun n : ℕ => (n : ZMod 2)),
    Nat.cast_one, Nat.cast_zero]

private lemma one_of_nonzero : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide

private def SquareFree {m n : ℕ} (adj : Fin m → Fin n → Bool) : Prop :=
  ∀ (u₁ u₂ : Fin m) (v₁ v₂ : Fin n), u₁ ≠ u₂ → v₁ ≠ v₂ →
    adj u₁ v₁ = true → adj u₁ v₂ = true → adj u₂ v₁ = true → adj u₂ v₂ = false

private lemma remove_pair {m n k : ℕ} {adj : Fin m → Fin n → Bool} (hfree : SquareFree adj)
    {U : Finset (Fin m)} {V : Finset (Fin n)} {u : Fin m} {v : Fin n}
    (hu : u ∈ U) (hv : v ∈ V)
    (hrow : ∀ x ∈ U, k + 3 ≤ (V.filter (fun y => adj x y = true)).card)
    (hcol : ∀ y ∈ V, k + 3 ≤ (U.filter (fun x => adj x y = true)).card) :
    (U.erase u).Nonempty ∧
    (∀ x ∈ U.erase u, k + 2 ≤ ((V.filter (fun y => adj u y = false)).filter
      (fun y => adj x y = true)).card) ∧
    (∀ y ∈ V.filter (fun y => adj u y = false),
      k + 2 ≤ ((U.erase u).filter (fun x => adj x y = true)).card) := by
  have hh := hcol v hv
  have hle := Finset.card_filter_le (s := U) (p := fun x => adj x v = true)
  refine ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega), ?_, ?_⟩
  · intro x hx
    obtain ⟨hxne, hxU⟩ := Finset.mem_erase.mp hx
    let N := V.filter (fun y => adj x y = true)
    have hN : k + 3 ≤ N.card := hrow x hxU
    have hshared : (N.filter (fun y => adj u y = true)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro y hy z hz
      have hy' := Finset.mem_filter.mp hy
      have hz' := Finset.mem_filter.mp hz
      by_contra hne
      have e := (Finset.mem_filter.mp hz'.1).2.symm.trans
        (hfree u x y z hxne.symm hne hy'.2 hz'.2 (Finset.mem_filter.mp hy'.1).2)
      cases e
    have hpart := Finset.card_filter_add_card_filter_not (s := N) (p := fun y => adj u y = true)
    have heq : N.filter (fun y => ¬ adj u y = true) =
        (V.filter (fun y => adj u y = false)).filter (fun y => adj x y = true) := by
      ext y
      cases e : adj u y <;> simp [N, e, and_comm]
    rw [heq] at hpart
    omega
  · intro y hy
    obtain ⟨hyV, hyu⟩ := Finset.mem_filter.mp hy
    have hkeep : (U.erase u).filter (fun x => adj x y = true) =
        U.filter (fun x => adj x y = true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩,
        fun h => ⟨⟨fun e => Bool.false_ne_true (hyu.symm.trans (e ▸ h.2)), h.1⟩, h.2⟩⟩
    rw [hkeep]
    have := hcol y hyV
    omega

private def HasTwo {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (U : Finset (Fin m)) (V : Finset (Fin n)) : Prop :=
  ∃ (r : ℕ) (R : Fin r → Fin m) (C : Fin r → Fin n),
    0 < r ∧ Function.Injective R ∧ Function.Injective C ∧
    (∀ a, R a ∈ U) ∧ (∀ b, C b ∈ V) ∧
    permSum (fun a b => if adj (R a) (C b) = true then (1 : ℕ) else 0) = 2

private lemma choose_minor {m n : ℕ} {adj : Fin m → Fin n → Bool} (hfree : SquareFree adj)
    (hbase : ∀ (U : Finset (Fin m)) (V : Finset (Fin n)), U.Nonempty →
      (∀ x ∈ U, 2 ≤ (V.filter (fun y => adj x y = true)).card) →
      (∀ y ∈ V, 2 ≤ (U.filter (fun x => adj x y = true)).card) → HasTwo adj U V)
    (k : ℕ) (U : Finset (Fin m)) (V : Finset (Fin n)) (hU : U.Nonempty)
    (hrow : ∀ x ∈ U, k + 2 ≤ (V.filter (fun y => adj x y = true)).card)
    (hcol : ∀ y ∈ V, k + 2 ≤ (U.filter (fun x => adj x y = true)).card)
    (eval : Fin k → Fin m → Fin n → ZMod 2) :
    ∃ (r : ℕ) (R : Fin r → Fin m) (C : Fin r → Fin n),
      0 < r ∧ Function.Injective R ∧ Function.Injective C ∧
      (∀ a, R a ∈ U) ∧ (∀ b, C b ∈ V) ∧
      permSum (fun a b => if adj (R a) (C b) = true then (1 : ℕ) else 0) = 2 ∧
      ∀ t, permSum (fun a b => if adj (R a) (C b) = true then eval t (R a) (C b) else 0) = 0 := by
  induction k generalizing U V with
  | zero =>
    obtain ⟨r, R, C, hr, hRi, hCi, hRU, hCV, htwo⟩ := hbase U V hU hrow hcol
    exact ⟨r, R, C, hr, hRi, hCi, hRU, hCV, htwo, fun t => Fin.elim0 t⟩
  | succ k ih =>
    by_cases hz : ∃ u ∈ U, ∃ v ∈ V, adj u v = true ∧ eval 0 u v = 0
    · obtain ⟨u, hu, v, hv, he, hev⟩ := hz
      let U' := U.erase u
      let V' := V.filter (fun y => adj u y = false)
      obtain ⟨hu', hrow', hcol'⟩ := remove_pair hfree hu hv hrow hcol
      obtain ⟨r, R, C, hr, hRi, hCi, hRU, hCV, htwo, hzero⟩ :=
        ih U' V' hu' hrow' hcol' (fun t => eval t.succ)
      have hcv (j : Fin r) : adj u (C j) = false := (Finset.mem_filter.mp (hCV j)).2
      have hRi' : Function.Injective (Fin.cons u R) := by
        apply Fin.cons_injective_of_injective _ hRi
        rintro ⟨a, ha⟩
        exact (Finset.mem_erase.mp (hRU a)).1 ha
      have hCi' : Function.Injective (Fin.cons v C) := by
        apply Fin.cons_injective_of_injective _ hCi
        rintro ⟨j, hj⟩
        have hfalse := hcv j
        rw [hj] at hfalse
        have e := he.symm.trans hfalse
        cases e
      refine ⟨r + 1, Fin.cons u R, Fin.cons v C, by omega, hRi', hCi', ?_, ?_, ?_, ?_⟩
      · intro a
        refine Fin.cases ?_ (fun i => ?_) a
        · simpa using hu
        · simpa using (Finset.mem_erase.mp (hRU i)).2
      · intro b
        refine Fin.cases ?_ (fun j => ?_) b
        · simpa using hv
        · simpa using (Finset.mem_filter.mp (hCV j)).1
      · rw [permSum_single hr _ (fun j => by simp [hcv j])]
        simpa [he] using htwo
      · intro t
        rw [permSum_single hr _ (fun j => by simp [hcv j])]
        refine Fin.cases ?_ (fun i => ?_) t
        · simp [he, hev]
        · simp [he, hzero i]
    · have hrow' (x) (hx : x ∈ U) : k + 2 ≤ (V.filter (fun y => adj x y = true)).card := by
        have := hrow x hx
        omega
      have hcol' (y) (hy : y ∈ V) : k + 2 ≤ (U.filter (fun x => adj x y = true)).card := by
        have := hcol y hy
        omega
      obtain ⟨r, R, C, hr, hRi, hCi, hRU, hCV, htwo, hzero⟩ :=
        ih U V hU hrow' hcol' (fun t => eval t.succ)
      refine ⟨r, R, C, hr, hRi, hCi, hRU, hCV, htwo, ?_⟩
      intro t
      refine Fin.cases ?_ hzero t
      have hentry (a b : Fin r) : (if adj (R a) (C b) = true then eval 0 (R a) (C b) else 0) =
          (if adj (R a) (C b) = true then (1 : ZMod 2) else 0) := by
        split
        · rename_i he
          exact one_of_nonzero _ (fun e => hz ⟨R a, hRU a, C b, hCV b, he, e⟩)
        · rfl
      change permSum (fun a b => if adj (R a) (C b) = true then eval 0 (R a) (C b) else 0) = 0
      rw [show (fun a b => if adj (R a) (C b) = true then eval 0 (R a) (C b) else 0) =
          (fun a b => if adj (R a) (C b) = true then (1 : ZMod 2) else 0) from funext fun a =>
          funext (hentry a)]
      rw [permSum_unweighted (fun a b => adj (R a) (C b)), htwo]
      decide

open SimpleGraph

private def cycleGraph {A B : Type} (adj : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj x y := match x, y with
    | .inl a, .inr b => adj a b = true
    | .inr b, .inl a => adj a b = true
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

private def cycleSide {A B : Type} : A ⊕ B → ℕ
  | .inl _ => 1
  | .inr _ => 0

private lemma cycleSide_adj {A B : Type} {adj : A → B → Bool} {x y : A ⊕ B}
    (h : (cycleGraph adj).Adj x y) : cycleSide x + cycleSide y = 1 := by
  cases x <;> cases y <;> simp_all [cycleGraph, cycleSide]

private lemma cycleSide_walk {A B : Type} {adj : A → B → Bool} {b : B} {x : A ⊕ B}
    (w : (cycleGraph adj).Walk (.inr b) x) (i : ℕ) (hi : i ≤ w.length) :
    cycleSide (w.getVert i) = i % 2 := by
  induction i with
  | zero => simp [cycleSide]
  | succ i ih =>
    have h := cycleSide_adj (w.adj_getVert_succ (i := i) (by omega))
    have he := ih (by omega)
    omega

private lemma shortest_cycle_no_chord {W : Type} {G : SimpleGraph W} {x : W}
    {w : G.Walk x x} (hw : w.IsCycle) (hmin : G.girth = w.length)
    {i j : ℕ} (hj : j < w.length) (hij : i + 1 < j) (hgap : j + 1 < w.length + i) :
    ¬ G.Adj (w.getVert i) (w.getVert j) := by
  intro hadj
  let p : G.Walk (w.getVert i) (w.getVert j) :=
    ((w.take j).drop i).copy (by rw [Walk.take_getVert, min_eq_right (by omega)]) rfl
  have hp : p.IsPath := by
    simpa only [p, Walk.isPath_copy] using (hw.isPath_take hj).drop i
  have hplen : p.length = j - i := by
    simp [p, min_eq_left hj.le]
  have hc : (Walk.cons hadj.symm p).IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · rw [Walk.tail_cons]
      exact (Walk.isPath_copy _ _ _).mpr hp
    · rw [Walk.length_cons, hplen]
      omega
  have hle := hc.girth_le_length
  rw [hmin, Walk.length_cons, hplen] at hle
  omega

private lemma cycle_min_degree {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (hdeg : ∀ x, 2 ≤ G.degree x) :
    ∃ (x : W) (w : G.Walk x x), w.IsCycle ∧ G.girth = w.length := by
  apply SimpleGraph.exists_girth_eq_length.mpr
  apply SimpleGraph.not_isAcyclic_iff_exists_isCycle.mpr
  apply G.exists_isCycle_of_card_le
  have hsum : (∑ _x : W, (2 : ℕ)) ≤ ∑ x : W, G.degree x :=
    Finset.sum_le_sum (fun x _ => hdeg x)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.mul_comm _ 2,
    G.sum_degrees_eq_twice_card_edges] at hsum
  simpa only [Nat.card_eq_fintype_card, Nat.cast_id, id_eq, SimpleGraph.edgeFinset_card,
    Set.fintypeCard_eq_ncard] using Nat.le_of_mul_le_mul_left hsum Nat.two_pos

private lemma cycle_rotate_val {r : ℕ} (a : Fin r) :
    (finRotate r a).val = if a.val + 1 = r then 0 else a.val + 1 := by
  cases r with
  | zero => exact a.elim0
  | succ r =>
    rw [coe_finRotate]
    have h : a = Fin.last r ↔ a.val + 1 = r + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    by_cases he : a = Fin.last r
    · simp only [ite_eq_left he, ite_eq_left (h.mp he)]
    · simp only [ite_eq_right he, ite_eq_right (fun ha => he (h.mpr ha))]

private lemma cycle_bipartite_degree {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (U : Finset (Fin m)) (V : Finset (Fin n))
    (hrow : ∀ u ∈ U, 2 ≤ (V.filter (fun v => adj u v = true)).card)
    (hcol : ∀ v ∈ V, 2 ≤ (U.filter (fun u => adj u v = true)).card) (x : U ⊕ V) :
    let G := cycleGraph (fun (u : U) (v : V) => adj u v)
    letI : DecidableRel G.Adj := Classical.decRel _
    2 ≤ G.degree x := by
  classical
  dsimp only
  change 1 < _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.one_lt_card]
  cases x with
  | inl u =>
    obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (hrow u u.property)
    rw [Finset.mem_filter] at hv hw
    refine ⟨.inr ⟨v, hv.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv.2,
      .inr ⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2, ?_⟩
    intro he
    exact hne (congrArg Subtype.val (Sum.inr.inj he))
  | inr v =>
    obtain ⟨u, hu, w, hw, hne⟩ := Finset.one_lt_card.mp (hcol v v.property)
    rw [Finset.mem_filter] at hu hw
    refine ⟨.inl ⟨u, hu.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu.2,
      .inl ⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2, ?_⟩
    intro he
    exact hne (congrArg Subtype.val (Sum.inl.inj he))

lemma cycle_shape {m n : ℕ} (adj : Fin m → Fin n → Bool) (U : Finset (Fin m))
    (V : Finset (Fin n)) (hU : U.Nonempty)
    (hrow : ∀ u ∈ U, 2 ≤ (V.filter (fun v => adj u v = true)).card)
    (hcol : ∀ v ∈ V, 2 ≤ (U.filter (fun u => adj u v = true)).card) :
    ∃ (r : ℕ) (R : Fin r → Fin m) (C : Fin r → Fin n),
      2 ≤ r ∧ Function.Injective R ∧ Function.Injective C ∧ (∀ a, R a ∈ U) ∧
      (∀ b, C b ∈ V) ∧ (∀ a b, adj (R a) (C b) = true ↔ b = a ∨ b = finRotate r a) := by
  classical
  obtain ⟨u, hu⟩ := hU
  let G : SimpleGraph (U ⊕ V) := cycleGraph (fun (u : U) (v : V) => adj u v)
  let : Nonempty (U ⊕ V) := ⟨.inl ⟨u, hu⟩⟩
  let : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨x, p, hp, hplen⟩ := cycle_min_degree G (cycle_bipartite_degree adj U V hrow hcol)
  have ⟨v, w, hw, hlen⟩ : ∃ (v : V) (w : G.Walk (.inr v) (.inr v)),
      w.IsCycle ∧ G.girth = w.length := by
    cases x with
    | inr v => exact ⟨v, p, hp, hplen⟩
    | inl u =>
      have h := cycleSide_adj (p.adj_getVert_succ (i := 0) (by have := hp.three_le_length; omega))
      rw [Walk.getVert_zero] at h
      cases he : p.getVert 1 with
      | inl u' => simp [he, cycleSide] at h
      | inr v =>
        have hm : (Sum.inr v : U ⊕ V) ∈ p.support := he ▸ p.getVert_mem_support 1
        exact ⟨v, p.rotate _ hm, hp.rotate hm, by simpa using hplen⟩
  have hpar : ∀ i, i ≤ w.length → cycleSide (w.getVert i) = i % 2 := cycleSide_walk w
  have heven : w.length % 2 = 0 := by
    simpa [cycleSide] using (hpar w.length le_rfl).symm
  let r := w.length / 2
  have hrlen : w.length = 2 * r := by omega
  have hthree := hw.three_le_length
  have hr : 2 ≤ r := by omega
  have hR : ∀ a : Fin r, ∃ u : U, w.getVert (2 * a.val + 1) = Sum.inl u := by
    intro a
    have h := hpar (2 * a.val + 1) (by have := a.isLt; omega)
    cases he : w.getVert (2 * a.val + 1) with
    | inl u => exact ⟨u, rfl⟩
    | inr v => rw [he] at h; simp [cycleSide] at h
  have hC : ∀ b : Fin r, ∃ v : V, w.getVert (2 * b.val) = Sum.inr v := by
    intro b
    have h := hpar (2 * b.val) (by have := b.isLt; omega)
    cases he : w.getVert (2 * b.val) with
    | inl u => rw [he] at h; simp [cycleSide] at h
    | inr v => exact ⟨v, rfl⟩
  choose R hR using hR
  choose C hC using hC
  have hindex : ∀ {i j : ℕ}, i < w.length → j < w.length →
      w.getVert i = w.getVert j → i = j := by
    intro i j hi hj he
    exact hw.getVert_injOn' (by change i ≤ w.length - 1; omega)
      (by change j ≤ w.length - 1; omega) he
  refine ⟨r, fun a => (R a).val, fun b => (C b).val, hr, ?_, ?_,
    fun a => (R a).property, fun b => (C b).property, ?_⟩
  · intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hv : w.getVert (2 * a.val + 1) = w.getVert (2 * b.val + 1) := by
      rw [hR, hR, Subtype.ext hab]
    have h := hindex (by omega) (by omega) hv
    exact Fin.ext (by omega)
  · intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hv : w.getVert (2 * a.val) = w.getVert (2 * b.val) := by
      rw [hC, hC, Subtype.ext hab]
    have h := hindex (by omega) (by omega) hv
    exact Fin.ext (by omega)
  · intro a b
    change G.Adj (Sum.inl (R a)) (Sum.inr (C b)) ↔ _
    rw [← hR, ← hC]
    have ha := a.isLt
    have hb := b.isLt
    have hrot := cycle_rotate_val a
    constructor
    · intro hadj
      by_cases hdiag : b.val = a.val
      · exact Or.inl (Fin.ext hdiag)
      right
      apply Fin.ext
      by_cases hlast : a.val + 1 = r
      · rw [hrot, ite_eq_left hlast]
        by_contra hne
        exact shortest_cycle_no_chord hw hlen (i := 2 * b.val) (j := 2 * a.val + 1)
          (by omega) (by omega) (by omega) hadj.symm
      · rw [hrot, ite_eq_right hlast]
        by_contra hne
        by_cases hlt : b.val < a.val
        · exact shortest_cycle_no_chord hw hlen (i := 2 * b.val) (j := 2 * a.val + 1)
            (by omega) (by omega) (by omega) hadj.symm
        · exact shortest_cycle_no_chord hw hlen (i := 2 * a.val + 1) (j := 2 * b.val)
            (by omega) (by omega) (by omega) hadj
    · rintro (hdiag | hnext)
      · rw [hdiag]
        exact (w.adj_getVert_succ (i := 2 * a.val) (by omega)).symm
      rw [hnext]
      by_cases hlast : a.val + 1 = r
      · rw [hrot, ite_eq_left hlast, Nat.mul_zero]
        have hwrap : 2 * a.val + 1 + 1 = w.length := by omega
        have hend : w.getVert w.length = w.getVert 0 :=
          w.getVert_length.trans w.getVert_zero.symm
        simpa only [hwrap, hend] using w.adj_getVert_succ (i := 2 * a.val + 1) (by omega)
      · rw [hrot, ite_eq_right hlast]
        have hnext : 2 * (a.val + 1) = (2 * a.val + 1) + 1 := by omega
        rw [hnext]
        exact w.adj_getVert_succ (by omega)

lemma single_cycle_count {α : Type*} [Fintype α] [DecidableEq α]
    (A : α → α → Bool) (σ : Equiv.Perm α) (hσ : σ.IsCycle)
    (hA : ∀ a b, A a b = true ↔ b = a ∨ b = σ a) :
    ((Finset.univ : Finset (Equiv.Perm α)).filter (fun π => ∀ a, A a (π a) = true)).card = 2 := by
  classical
  have classify (π : Equiv.Perm α) (hπ : ∀ a, A a (π a) = true) :
      π = 1 ∨ π = σ := by
    have choices (a : α) : π a = a ∨ π a = σ a := (hA a (π a)).mp (hπ a)
    by_cases hfix : ∀ a, π a = a
    · left
      ext a
      exact hfix a
    · right
      push Not at hfix
      obtain ⟨x, hx⟩ := hfix
      have hxσ : π x = σ x := (choices x).resolve_left hx
      have move {a : α} (ha : σ a ≠ a) (h : π a = σ a) : π (σ a) = σ (σ a) := by
        refine (choices (σ a)).resolve_left ?_
        intro hfixed
        exact ha (π.injective (hfixed.trans h.symm))
      have hxmove : σ x ≠ x := fun h => hx (hxσ.trans h)
      have follow (n : ℕ) : σ ((σ ^ n) x) ≠ (σ ^ n) x ∧
          π ((σ ^ n) x) = σ ((σ ^ n) x) := by
        induction n with
        | zero => exact ⟨hxmove, hxσ⟩
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ⟨fun h => ih.1 (σ.injective h), move ih.1 ih.2⟩
      ext a
      by_cases ha : σ a = a
      · exact (choices a).elim (·.trans ha.symm) id
      · obtain ⟨n, hn⟩ := hσ.exists_pow_eq hxmove ha
        exact hn ▸ (follow n).2
  have hs : ((Finset.univ : Finset (Equiv.Perm α)).filter
      (fun π => ∀ a, A a (π a) = true)) = {1, σ} := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨classify π, ?_⟩
    rintro (rfl | h) a
    · exact (hA a a).mpr (Or.inl rfl)
    · rw [h]
      exact (hA a (σ a)).mpr (Or.inr rfl)
  rw [hs]
  simp [hσ.ne_one.symm]

lemma cycle_count {r : ℕ} (A : Fin r → Fin r → Bool) (hr : 2 ≤ r)
    (hA : ∀ a b, A a b = true ↔ b = a ∨ b = finRotate r a) :
    ((Finset.univ : Finset (Equiv.Perm (Fin r))).filter
      (fun π => ∀ a : Fin r, A a (π a) = true)).card = 2 := by
  convert single_cycle_count A (finRotate r) (isCycle_finRotate_of_le hr) hA using 1
  congr 1
  ext π
  simp

end PEqualNP.Outside.L_lib_7467

open PEqualNP.Outside.L_lib_7467 in
theorem PEqualNP.Outside.L_lib_7467 :
    ∀ (m n d k : ℕ) (adj : Fin m → Fin n → Bool),
      0 < m → 2 ≤ d → k + 1 < d →
      (∀ u : Fin m, d ≤ ((Finset.univ : Finset (Fin n)).filter (fun v => adj u v = true)).card) →
      (∀ v : Fin n, d ≤ ((Finset.univ : Finset (Fin m)).filter (fun u => adj u v = true)).card) →
      (∀ (u₁ u₂ : Fin m) (v₁ v₂ : Fin n),
        u₁ ≠ u₂ → v₁ ≠ v₂ →
        adj u₁ v₁ = true → adj u₁ v₂ = true → adj u₂ v₁ = true → adj u₂ v₂ = false) →
      ∀ eval : Fin k → Fin m → Fin n → ZMod 2,
        ∃ (r : ℕ) (R : Fin r → Fin m) (C : Fin r → Fin n),
          Function.Injective R ∧ Function.Injective C ∧
          ((Finset.univ : Finset (Equiv.Perm (Fin r))).filter (fun π =>
            ∀ a : Fin r, adj (R a) (C (π a)) = true)).card = 2 ∧
          ∀ t : Fin k,
            Matrix.det (Matrix.of (fun a b : Fin r =>
              if adj (R a) (C b) = true then eval t (R a) (C b) else (0 : ZMod 2))) = 0 := by
  intro m n d k adj hm _hd hk hrow hcol hfree eval
  have hbase (U : Finset (Fin m)) (V : Finset (Fin n)) (hU : U.Nonempty)
      (hu : ∀ x ∈ U, 2 ≤ (V.filter (fun y => adj x y = true)).card)
      (hv : ∀ y ∈ V, 2 ≤ (U.filter (fun x => adj x y = true)).card) : HasTwo adj U V := by
    obtain ⟨r, R, C, hr, hRi, hCi, hR, hC, hc⟩ := cycle_shape adj U V hU hu hv
    refine ⟨r, R, C, by omega, hRi, hCi, hR, hC, ?_⟩
    rw [mem_count (fun a b => adj (R a) (C b))]
    exact cycle_count (fun a b => adj (R a) (C b)) hr hc
  have hU : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hbound : k + 2 ≤ d := by omega
  obtain ⟨r, R, C, _, hRi, hCi, _, _, htwo, hzero⟩ :=
    choose_minor (adj := adj) hfree hbase k Finset.univ Finset.univ hU
      (fun x _ => hbound.trans (hrow x)) (fun y _ => hbound.trans (hcol y)) eval
  refine ⟨r, R, C, hRi, hCi, ?_, fun t => (det_permSum _).trans (hzero t)⟩
  exact (mem_count (fun a b => adj (R a) (C b))).symm.trans htwo
