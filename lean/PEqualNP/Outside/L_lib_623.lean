import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_lib_623

def bF (b : Bool) : ZMod 2 := if b then 1 else 0

def wr (gs : List Gate) (l : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) l

def lin (r : ℕ) (e : ZMod 2 × (Fin r → ZMod 2)) (x : Fin r → ZMod 2) : ZMod 2 :=
  e.1 + ∑ i, e.2 i * x i

theorem z2 : ∀ a : ZMod 2, a + a = 0 := by decide

theorem z01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

theorem z11 : ∀ a : ZMod 2, 1 + a = 0 ↔ a = 1 := by decide

theorem bdec : ∀ a : ZMod 2, bF (decide (a = 1)) = a := by decide

theorem bF_eq : ∀ u b : Bool, bF u + bF b = 0 ↔ u = b := by decide

theorem bF_zero : ∀ u : Bool, bF u = 0 → u = false := by decide

theorem bF_one : ∀ u : Bool, bF u = 1 → u = true := by decide

theorem bmod0 : bF ((GateOp.mod 2).eval []) = 1 := by decide

theorem bmod1 : ∀ p : Bool, bF ((GateOp.mod 2).eval [p]) = 1 + bF p := by decide

theorem bmod2 : ∀ p q : Bool, bF ((GateOp.mod 2).eval [p, q]) = 1 + (bF p + bF q) := by decide

theorem bnot : ∀ p : Bool, bF (GateOp.not.eval [p]) = 1 + bF p := by decide

theorem band_f : ∀ q : Bool, bF (GateOp.and.eval [false, q]) = 0 := by decide

theorem band_t : ∀ q : Bool, bF (GateOp.and.eval [true, q]) = bF q := by decide

theorem bor_f : ∀ q : Bool, bF (GateOp.or.eval [false, q]) = bF q := by decide

theorem bor_t : ∀ q : Bool, bF (GateOp.or.eval [true, q]) = 1 := by decide

theorem lin_zero (r : ℕ) (x : Fin r → ZMod 2) : lin r (0, 0) x = 0 := by
  simp [lin]

theorem lin_one (r : ℕ) (x : Fin r → ZMod 2) : lin r (1, 0) x = 1 := by
  simp [lin]

theorem lin_c_add (r : ℕ) (c : ZMod 2) (e : ZMod 2 × (Fin r → ZMod 2)) (x : Fin r → ZMod 2) :
    lin r (c + e.1, e.2) x = c + lin r e x := by
  simp [lin, add_assoc]

theorem lin_one_add (r : ℕ) (e : ZMod 2 × (Fin r → ZMod 2)) (x : Fin r → ZMod 2) :
    lin r (1 + e.1, e.2) x = 1 + lin r e x := by
  simp [lin, add_assoc]

theorem lin_add (r : ℕ) (e f : ZMod 2 × (Fin r → ZMod 2)) (x : Fin r → ZMod 2) :
    lin r (e.1 + f.1, e.2 + f.2) x = lin r e x + lin r f x := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem lin_shift (r : ℕ) (e : ZMod 2 × (Fin r → ZMod 2)) (x w : Fin r → ZMod 2)
    (hw : ∑ i, e.2 i * w i = 0) : lin r e (x + w) = lin r e x := by
  simp only [lin, Pi.add_apply, mul_add, Finset.sum_add_distrib, hw, add_zero]

theorem base (r : ℕ) (E : List (ZMod 2 × (Fin r → ZMod 2))) (hE : E.length < r) :
    ((Finset.univ.filter (fun x : Fin r → ZMod 2 => ∀ e ∈ E, lin r e x = 0)).card : ZMod 2) = 0 := by
  let phi : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin E.length → ZMod 2) :=
    { toFun := fun x t => ∑ i, (E.get t).2 i * x i
      map_add' := by
        intro x y
        funext t
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext t
        simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.ker phi ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa using hE
  obtain ⟨w, hwk, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  have hw : ∀ e ∈ E, ∑ i, e.2 i * w i = 0 := by
    intro e he
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp he
    have h1 : phi w = 0 := LinearMap.mem_ker.mp hwk
    exact congrFun h1 t
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution (fun x _ => x + w) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Nat.cast_one]
    exact z2 1
  · intro x _ _ h
    apply hw0
    simpa using h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro e he
    rw [lin_shift r e x w (hw e he)]
    exact hx e he
  · intro x _
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, z2, add_zero]

theorem getD_snoc (l : List Bool) (v : Bool) (i : ℕ) :
    (l ++ [v]).getD i false
      = if i < l.length then l.getD i false else if i = l.length then v else false := by
  by_cases h : i < l.length
  · rw [List.getD_append _ _ _ _ h, if_pos h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : i = l.length
    · subst h2; simp
    · rw [if_neg h2]
      apply List.getD_eq_default
      simp only [List.length_singleton]
      omega

theorem aff_snoc (r : ℕ) (Z : (Fin r → ZMod 2) → Prop) (init : (Fin r → ZMod 2) → List Bool)
    (L : ℕ) (hlen : ∀ x, (init x).length = L)
    (haff : ∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF ((init x).getD i false) = lin r e x)
    (v : (Fin r → ZMod 2) → Bool)
    (hv : ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x → bF (v x) = lin r e x) :
    ∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF ((init x ++ [v x]).getD i false) = lin r e x := by
  intro i
  by_cases h : i < L
  · obtain ⟨e, he⟩ := haff i
    refine ⟨e, fun x hx => ?_⟩
    rw [getD_snoc, if_pos (by rw [hlen x]; exact h)]
    exact he x hx
  · by_cases h2 : i = L
    · obtain ⟨e, he⟩ := hv
      refine ⟨e, fun x hx => ?_⟩
      rw [getD_snoc, if_neg (by rw [hlen x]; exact h), if_pos (by rw [hlen x]; exact h2)]
      exact he x hx
    · refine ⟨(0, 0), fun x _ => ?_⟩
      rw [getD_snoc, if_neg (by rw [hlen x]; exact h), if_neg (by rw [hlen x]; exact h2), lin_zero]
      rfl

theorem aff_lin (r : ℕ) (Z : (Fin r → ZMod 2) → Prop) (init : (Fin r → ZMod 2) → List Bool)
    (haff : ∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF ((init x).getD i false) = lin r e x)
    (op : GateOp) (ins : List ℕ)
    (hg : (op = GateOp.mod 2 ∧ ins.length ≤ 2) ∨ (op = GateOp.not ∧ ins.length = 1)) :
    ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF (op.eval (ins.map fun i => (init x).getD i false)) = lin r e x := by
  rcases hg with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · refine ⟨(1, 0), fun x _ => ?_⟩
      rw [lin_one]
      exact bmod0
    · obtain ⟨ea, ha⟩ := haff a
      refine ⟨(1 + ea.1, ea.2), fun x hx => ?_⟩
      rw [lin_one_add, ← ha x hx]
      exact bmod1 _
    · obtain ⟨ea, ha⟩ := haff a
      obtain ⟨eb, hb⟩ := haff b
      refine ⟨(1 + (ea.1 + eb.1, ea.2 + eb.2).1, (ea.1 + eb.1, ea.2 + eb.2).2), fun x hx => ?_⟩
      rw [lin_one_add, lin_add, ← ha x hx, ← hb x hx]
      exact bmod2 _ _
    · simp at hl
  · rcases ins with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hl
    · obtain ⟨ea, ha⟩ := haff a
      refine ⟨(1 + ea.1, ea.2), fun x hx => ?_⟩
      rw [lin_one_add, ← ha x hx]
      exact bnot _
    · simp at hl

theorem aff_and (r : ℕ) (Z : (Fin r → ZMod 2) → Prop) (init : (Fin r → ZMod 2) → List Bool)
    (haff : ∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF ((init x).getD i false) = lin r e x)
    (op : GateOp) (a b : ℕ) (hop : op = GateOp.and ∨ op = GateOp.or)
    (ea : ZMod 2 × (Fin r → ZMod 2))
    (hea : ∀ x, Z x → bF ((init x).getD a false) = lin r ea x) (t : ZMod 2) :
    ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, (lin r ea x = t ∧ Z x) →
      bF (op.eval ([a, b].map fun i => (init x).getD i false)) = lin r e x := by
  obtain ⟨eb, hb⟩ := haff b
  rcases hop with rfl | rfl <;> rcases z01 t with rfl | rfl
  · refine ⟨(0, 0), fun x hx => ?_⟩
    have h1 : (init x).getD a false = false := bF_zero _ (by rw [hea x hx.2]; exact hx.1)
    rw [lin_zero]
    simp only [List.map_cons, List.map_nil, h1]
    exact band_f _
  · refine ⟨eb, fun x hx => ?_⟩
    have h1 : (init x).getD a false = true := bF_one _ (by rw [hea x hx.2]; exact hx.1)
    rw [← hb x hx.2]
    simp only [List.map_cons, List.map_nil, h1]
    exact band_t _
  · refine ⟨eb, fun x hx => ?_⟩
    have h1 : (init x).getD a false = false := bF_zero _ (by rw [hea x hx.2]; exact hx.1)
    rw [← hb x hx.2]
    simp only [List.map_cons, List.map_nil, h1]
    exact bor_f _
  · refine ⟨(1, 0), fun x hx => ?_⟩
    have h1 : (init x).getD a false = true := bF_one _ (by rw [hea x hx.2]; exact hx.1)
    rw [lin_one]
    simp only [List.map_cons, List.map_nil, h1]
    exact bor_t _

theorem wr_cons (g : Gate) (gs : List Gate) (l : List Bool) :
    wr (g :: gs) l = wr gs (l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) := rfl

theorem split_card {α : Type} [Fintype α] (A B P0 P1 : α → Prop) [DecidablePred A]
    [DecidablePred B] [DecidablePred P0] [DecidablePred P1] (u : α → ZMod 2)
    (h0 : ∀ x, P0 x ↔ (u x = 0 ∧ A x)) (h1 : ∀ x, P1 x ↔ (u x = 1 ∧ A x))
    (k0 : ((Finset.univ.filter (fun x => P0 x ∧ B x)).card : ZMod 2) = 0)
    (k1 : ((Finset.univ.filter (fun x => P1 x ∧ B x)).card : ZMod 2) = 0) :
    ((Finset.univ.filter (fun x => A x ∧ B x)).card : ZMod 2) = 0 := by
  rw [Finset.natCast_card_filter] at k0 k1 ⊢
  have hpt : ∀ x : α, (if A x ∧ B x then (1 : ZMod 2) else 0)
      = (if P0 x ∧ B x then (1 : ZMod 2) else 0) + (if P1 x ∧ B x then (1 : ZMod 2) else 0) := by
    intro x
    rcases z01 (u x) with h | h <;> by_cases hA : A x <;> by_cases hB : B x <;>
      simp [h0 x, h1 x, h, hA, hB]
  rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib, k0, k1, add_zero]

theorem key (r : ℕ) (gs : List Gate) :
    ∀ (E : List (ZMod 2 × (Fin r → ZMod 2))) (init : (Fin r → ZMod 2) → List Bool) (L : ℕ),
    (∀ x, (init x).length = L) →
    (∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, (∀ e' ∈ E, lin r e' x = 0) →
      bF ((init x).getD i false) = lin r e x) →
    (∀ g ∈ gs, ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
        (g.op = GateOp.mod 2 ∧ g.inputs.length ≤ 2) ∨
        (g.op = GateOp.not ∧ g.inputs.length = 1)) →
    ∀ (T : List (ℕ × Bool)),
      E.length + T.length + gs.countP (fun g =>
        @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) < r →
    ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
        (∀ e ∈ E, lin r e x = 0) ∧
          ∀ p ∈ T, (wr gs (init x)).getD p.1 false = p.2)).card : ZMod 2) = 0 := by
  induction gs with
  | nil =>
    intro E init L hlen haff _ T hcnt
    choose ef hef using haff
    have hset : (Finset.univ.filter (fun x : Fin r → ZMod 2 =>
        (∀ e ∈ E, lin r e x = 0) ∧ ∀ p ∈ T, (wr [] (init x)).getD p.1 false = p.2))
        = Finset.univ.filter (fun x : Fin r → ZMod 2 =>
            ∀ e ∈ E ++ T.map (fun p => (bF p.2 + (ef p.1).1, (ef p.1).2)), lin r e x = 0) := by
      apply Finset.filter_congr
      intro x _
      simp only [List.mem_append, wr, List.foldl_nil]
      constructor
      · rintro ⟨h1, h2⟩ e (he | he)
        · exact h1 e he
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
          rw [lin_c_add, ← hef p.1 x h1, add_comm]
          exact (bF_eq _ _).mpr (h2 p hp)
      · intro h
        have h1 : ∀ e ∈ E, lin r e x = 0 := fun e he => h e (Or.inl he)
        refine ⟨h1, fun p hp => ?_⟩
        have h3 := h _ (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩))
        rw [lin_c_add, ← hef p.1 x h1, add_comm] at h3
        exact (bF_eq _ _).mp h3
    rw [hset]
    apply base
    simp only [List.countP_nil, add_zero] at hcnt
    simp only [List.length_append, List.length_map]
    exact hcnt
  | cons g gs ih =>
    intro E init L hlen haff hgs T hcnt
    have hgs' : ∀ g' ∈ gs, ((g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧ g'.inputs.length = 2) ∨
        (g'.op = GateOp.mod 2 ∧ g'.inputs.length ≤ 2) ∨
        (g'.op = GateOp.not ∧ g'.inputs.length = 1) :=
      fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    have hlen' : ∀ x, (init x ++
        [g.op.eval (g.inputs.map fun i => (init x).getD i false)]).length = L + 1 := by
      intro x
      simp [hlen x]
    simp only [wr_cons]
    rcases hgs g List.mem_cons_self with ⟨hop, hl⟩ | hlinear
    · obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hl
      obtain ⟨ea, hea⟩ := haff a
      have hp : @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)
          = true := by simpa using hop
      simp only [List.countP_cons, hp, ↓reduceIte] at hcnt
      have mk : ∀ (t : ZMod 2) (e0 : ZMod 2 × (Fin r → ZMod 2)),
          (∀ x, lin r e0 x = 0 ↔ lin r ea x = t) →
          ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
            (∀ e ∈ e0 :: E, lin r e x = 0) ∧
              ∀ p ∈ T, (wr gs (init x ++
                [g.op.eval (g.inputs.map fun i => (init x).getD i false)])).getD p.1 false
                  = p.2)).card : ZMod 2) = 0 := by
        intro t e0 he0
        apply ih (e0 :: E) _ (L + 1) hlen' _ hgs' T (by simp only [List.length_cons]; omega)
        apply aff_snoc r _ init L hlen
        · intro i
          obtain ⟨e, he⟩ := haff i
          exact ⟨e, fun x hx => he x (fun e' he' => hx e' (List.mem_cons_of_mem _ he'))⟩
        · obtain ⟨e, he⟩ := aff_and r (fun x => ∀ e' ∈ E, lin r e' x = 0) init haff g.op a b hop
            ea hea t
          refine ⟨e, fun x hx => ?_⟩
          rw [hab]
          exact he x ⟨(he0 x).mp (hx e0 List.mem_cons_self),
            fun e' he' => hx e' (List.mem_cons_of_mem _ he')⟩
      have k0 := mk 0 ea (fun x => Iff.rfl)
      have k1 := mk 1 (1 + ea.1, ea.2) (fun x => by rw [lin_one_add]; exact z11 _)
      exact split_card (fun x => ∀ e ∈ E, lin r e x = 0) _
        (fun x => ∀ e ∈ ea :: E, lin r e x = 0)
        (fun x => ∀ e ∈ (1 + ea.1, ea.2) :: E, lin r e x = 0)
        (fun x => lin r ea x)
        (fun x => by simp only [List.forall_mem_cons])
        (fun x => by simp only [List.forall_mem_cons, lin_one_add, z11]) k0 k1
    · have hp : @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)
          = false := by
        rcases hlinear with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      simp only [List.countP_cons, hp, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
      apply ih E _ (L + 1) hlen' _ hgs' T hcnt
      apply aff_snoc r _ init L hlen haff
      exact aff_lin r _ init haff g.op g.inputs hlinear

def ind (k : ℕ) (S : Finset (Fin k)) : Fin k → ZMod 2 := fun j => if j ∈ S then 1 else 0

theorem h10 : (1 : ZMod 2) ≠ 0 := by decide

theorem h01 : (0 : ZMod 2) ≠ 1 := by decide

theorem prod_ind (k : ℕ) (S T : Finset (Fin k)) :
    ∏ j ∈ S, ind k T j = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro j hj
    simp [ind, h hj]
  · rw [if_neg h]
    obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp h
    apply Finset.prod_eq_zero hj
    simp [ind, hjT]

theorem ind_surj (k : ℕ) (y : Fin k → ZMod 2) : ∃ U : Finset (Fin k), y = ind k U := by
  refine ⟨Finset.univ.filter (fun j => y j = 1), ?_⟩
  funext j
  rcases z01 (y j) with h | h <;> simp [ind, h, h01]

theorem icc_even (k : ℕ) (S U : Finset (Fin k)) (h : S.card < U.card) :
    ((Finset.Icc S U).card : ZMod 2) = 0 := by
  by_cases hs : S ⊆ U
  · rw [Finset.card_Icc_finset hs]
    obtain ⟨n, hn⟩ : ∃ n, U.card - S.card = n + 1 := ⟨U.card - S.card - 1, by omega⟩
    rw [hn, pow_succ]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, mul_zero]
  · have he : Finset.Icc S U = ∅ := by
      by_contra hne
      obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_Icc] at hT
      exact hs (hT.1.trans hT.2)
    rw [he]
    simp

theorem mob (k : ℕ) (g : Finset (Fin k) → ZMod 2) (U : Finset (Fin k)) :
    ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g T = g U := by
  have hcomm : ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, g T
      = ∑ T ∈ U.powerset, ∑ _S ∈ Finset.Icc T U, g T := by
    apply Finset.sum_comm'
    intro S T
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨h2, h1⟩
  rw [hcomm, Finset.sum_eq_single U]
  · simp
  · intro T hT hne
    rw [Finset.sum_const, nsmul_eq_mul, icc_even, zero_mul]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hT, hne⟩)
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl U)) h

theorem deg_up (k d : ℕ) (f : (Fin k → ZMod 2) → ZMod 2)
    (h : ∀ S : Finset (Fin k), d < S.card → ∑ T ∈ S.powerset, f (ind k T) = 0) :
    ∃ coeff : Finset (Fin k) → ZMod 2, ∀ y : Fin k → ZMod 2,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ d),
        coeff S * ∏ j ∈ S, y j) = f y := by
  refine ⟨fun S => ∑ T ∈ S.powerset, f (ind k T), fun y => ?_⟩
  obtain ⟨U, rfl⟩ := ind_surj k y
  rw [Finset.sum_filter]
  have h1 : ∀ S : Finset (Fin k),
      (if S.card ≤ d then (∑ T ∈ S.powerset, f (ind k T)) * ∏ j ∈ S, ind k U j else 0)
        = if S ∈ U.powerset then ∑ T ∈ S.powerset, f (ind k T) else 0 := by
    intro S
    rw [prod_ind]
    by_cases hc : S.card ≤ d
    · by_cases hs : S ⊆ U <;> simp [hc, hs]
    · rw [if_neg hc, h S (by omega)]
      simp
  have h2 : Finset.univ.filter (fun S : Finset (Fin k) => S ∈ U.powerset) = U.powerset := by
    ext S
    simp
  rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Finset.sum_filter, h2]
  exact mob k (fun T => f (ind k T)) U

theorem deg_low (k d : ℕ) (f : (Fin k → ZMod 2) → ZMod 2)
    (hdeg : ∃ coeff : Finset (Fin k) → ZMod 2, ∀ y : Fin k → ZMod 2,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ d),
        coeff S * ∏ j ∈ S, y j) = f y)
    (S0 : Finset (Fin k)) (h : d < S0.card) :
    ∑ T ∈ S0.powerset, f (ind k T) = 0 := by
  obtain ⟨coeff, hc⟩ := hdeg
  have h1 : ∀ T ∈ S0.powerset, f (ind k T)
      = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ d),
          coeff S * (if S ⊆ T then 1 else 0) := by
    intro T _
    rw [← hc (ind k T)]
    apply Finset.sum_congr rfl
    intro S _
    rw [prod_ind]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro S hS
  rw [← Finset.mul_sum]
  have h2 : ∑ T ∈ S0.powerset, (if S ⊆ T then (1 : ZMod 2) else 0)
      = ((Finset.Icc S S0).card : ZMod 2) := by
    rw [← Finset.natCast_card_filter]
    congr 2
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
    tauto
  have h3 : S.card ≤ d := (Finset.mem_filter.mp hS).2
  rw [h2, icc_even k S S0 (by omega), mul_zero]

theorem fiber (r k : ℕ) (send : (Fin r → ZMod 2) → (Fin k → ZMod 2)) (S : Finset (Fin k)) :
    ∑ T ∈ S.powerset, ((Finset.univ.filter (fun x => send x = ind k T)).card : ZMod 2)
      = ((Finset.univ.filter (fun x => ∀ j, j ∉ S → send x j = 0)).card : ZMod 2) := by
  rw [← Nat.cast_sum]
  congr 1
  symm
  have hmap : ∀ x ∈ Finset.univ.filter (fun x => ∀ j, j ∉ S → send x j = 0),
      (Finset.univ.filter (fun j => send x j = 1)) ∈ S.powerset := by
    intro x hx
    rw [Finset.mem_powerset]
    intro j hj
    by_contra hjS
    have e0 := (Finset.mem_filter.mp hx).2 j hjS
    have e1 := (Finset.mem_filter.mp hj).2
    rw [e0] at e1
    exact h01 e1
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, e2⟩
    funext j
    rcases z01 (send x j) with e | e
    · have hj : j ∉ T := by
        rw [← e2]
        simp [e, h01]
      simp [ind, hj, e]
    · have hj : j ∈ T := by
        rw [← e2]
        simp [e]
      simp [ind, hj, e]
  · intro e
    refine ⟨fun j hj => ?_, ?_⟩
    · have hjT : j ∉ T := fun hjT => hj (Finset.mem_powerset.mp hT hjT)
      rw [e]
      simp [ind, hjT]
    · rw [e]
      ext j
      by_cases hj : j ∈ T <;> simp [ind, hj, h01]

def snd (r k : ℕ) (gs : List Gate) (out : Fin k → ℕ) (x : Fin r → ZMod 2) : Fin k → ZMod 2 :=
  fun j => if (wr gs (List.ofFn (fun i => decide (x i = 1)))).getD (out j) false then 1 else 0

def fib (r k : ℕ) (gs : List Gate) (out : Fin k → ℕ) (y : Fin k → ZMod 2) : ZMod 2 :=
  (((Finset.univ.filter (fun x : Fin r → ZMod 2 => snd r k gs out x = y)).card : ℕ) : ZMod 2)

theorem ofFn_getD_lt {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (a : ℕ) (ha : a < m) :
    (List.ofFn f).getD a d = f ⟨a, ha⟩ := by
  have hlt : a < (List.ofFn f).length := by simpa using ha
  rw [List.getD_eq_getElem _ _ hlt]
  simp

theorem lin_single (r : ℕ) (i : Fin r) (x : Fin r → ZMod 2) :
    lin r (0, Pi.single i 1) x = x i := by
  simp [lin, Pi.single_apply]

theorem aff_init (r : ℕ) (Z : (Fin r → ZMod 2) → Prop) :
    ∀ i : ℕ, ∃ e : ZMod 2 × (Fin r → ZMod 2), ∀ x, Z x →
      bF ((List.ofFn (fun i : Fin r => decide (x i = 1))).getD i false) = lin r e x := by
  intro i
  by_cases h : i < r
  · refine ⟨(0, Pi.single ⟨i, h⟩ 1), fun x _ => ?_⟩
    rw [ofFn_getD_lt r _ false i h, bdec, lin_single]
  · refine ⟨(0, 0), fun x _ => ?_⟩
    have hd : (List.ofFn (fun i : Fin r => decide (x i = 1))).getD i false = false := by
      apply List.getD_eq_default
      simp only [List.length_ofFn]
      omega
    rw [lin_zero, hd]
    rfl

theorem cnt (r k : ℕ) (gs : List Gate) (out : Fin k → ℕ)
    (hv : ∀ g ∈ gs, ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
        (g.op = GateOp.mod 2 ∧ g.inputs.length ≤ 2) ∨
        (g.op = GateOp.not ∧ g.inputs.length = 1))
    (S : Finset (Fin k))
    (hS : (k - S.card) + gs.countP (fun g =>
        @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) < r) :
    ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
      ∀ j, j ∉ S → snd r k gs out x j = 0)).card : ZMod 2) = 0 := by
  have hk := key r gs [] (fun x => List.ofFn (fun i => decide (x i = 1))) r
    (by intro x; simp) (aff_init r _) hv (Sᶜ.toList.map (fun j => (out j, false)))
    (by
      simp only [List.length_nil, List.length_map, Finset.length_toList, Finset.card_compl,
        Fintype.card_fin]
      omega)
  have hset : Finset.univ.filter (fun x : Fin r → ZMod 2 =>
        ∀ j, j ∉ S → snd r k gs out x j = 0)
      = Finset.univ.filter (fun x : Fin r → ZMod 2 =>
        (∀ e ∈ ([] : List (ZMod 2 × (Fin r → ZMod 2))), lin r e x = 0) ∧
          ∀ p ∈ Sᶜ.toList.map (fun j => (out j, false)),
            (wr gs (List.ofFn (fun i => decide (x i = 1)))).getD p.1 false = p.2) := by
    apply Finset.filter_congr
    intro x _
    constructor
    · intro h
      refine ⟨by simp, ?_⟩
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      exact bF_zero _ (h j (by simpa using hj))
    · rintro ⟨_, h⟩ j hj
      have h3 := h (out j, false) (List.mem_map.mpr ⟨j, by simpa using hj, rfl⟩)
      show bF _ = 0
      rw [h3]
      rfl
  rw [hset]
  exact hk

theorem part1g (r k : ℕ) (gs : List Gate) (out : Fin k → ℕ)
    (hv : ∀ g ∈ gs, ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
        (g.op = GateOp.mod 2 ∧ g.inputs.length ≤ 2) ∨
        (g.op = GateOp.not ∧ g.inputs.length = 1)) :
    (∃ coeff : Finset (Fin k) → ZMod 2, ∀ y : Fin k → ZMod 2,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ k + gs.countP (fun g =>
        @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) - r),
        coeff S * ∏ j ∈ S, y j) = fib r k gs out y) ∧
    (k + gs.countP (fun g =>
        @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) < r →
      ∀ y, fib r k gs out y = 0) := by
  have hS : ∀ S : Finset (Fin k), S.card ≤ k := fun S => by
    simpa using Finset.card_le_univ S
  have hcoef : ∀ S : Finset (Fin k), (k - S.card) + gs.countP (fun g =>
        @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) < r →
      ∑ T ∈ S.powerset, fib r k gs out (ind k T) = 0 :=
    fun S h => (fiber r k (snd r k gs out) S).trans (cnt r k gs out hv S h)
  refine ⟨deg_up k _ (fib r k gs out) (fun S h => hcoef S (by have := hS S; omega)), ?_⟩
  intro hlt y
  obtain ⟨U, rfl⟩ := ind_surj k y
  rw [← mob k (fun T => fib r k gs out (ind k T)) U]
  apply Finset.sum_eq_zero
  intro S _
  exact hcoef S (by have := hS S; omega)

theorem wr_snoc (gs : List Gate) (g : Gate) (l : List Bool) :
    wr (gs ++ [g]) l
      = wr gs l ++ [g.op.eval (g.inputs.map fun i => (wr gs l).getD i false)] := by
  simp [wr, List.foldl_append]

theorem wr_length (gs : List Gate) (l : List Bool) :
    (wr gs l).length = l.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wr]
  | append_singleton gs g ih =>
    rw [wr_snoc]
    simp only [List.length_append, List.length_singleton, ih]
    omega

theorem wr_app_getD (gs ex : List Gate) (l : List Bool) (i : ℕ) (h : i < l.length + gs.length) :
    (wr (gs ++ ex) l).getD i false = (wr gs l).getD i false := by
  induction ex using List.reverseRecOn with
  | nil => simp
  | append_singleton ex g ih =>
    have hlt : i < (wr (gs ++ ex) l).length := by
      rw [wr_length, List.length_append]; omega
    rw [← List.append_assoc, wr_snoc, List.getD_append _ _ _ _ hlt, ih]

theorem wr_snoc_new (gs : List Gate) (g : Gate) (l : List Bool) :
    (wr (gs ++ [g]) l).getD (l.length + gs.length) false
      = g.op.eval (g.inputs.map fun i => (wr gs l).getD i false) := by
  have hle : (wr gs l).length ≤ l.length + gs.length := by rw [wr_length]
  rw [wr_snoc, List.getD_append_right _ _ _ _ hle, wr_length]
  simp

def chain (r s : ℕ) : List Gate :=
  (List.range s).map (fun t => ⟨GateOp.and, [r + t - 1, t]⟩)

def outN (r s j : ℕ) : ℕ := if j < r then j else if j = r then r + s - 1 else r - 1

theorem chain_len (r s : ℕ) : (chain r s).length = s := by
  simp [chain]

theorem chain_succ (r s : ℕ) :
    chain r (s + 1) = chain r s ++ [⟨GateOp.and, [r + s - 1, s]⟩] := by
  simp [chain, List.range_succ]

theorem outN_lt (r s j : ℕ) (hsr : s < r) : outN r s j < r + s := by
  unfold outN
  split_ifs <;> omega

theorem ev_and : ∀ p q : Bool, GateOp.and.eval [p, q] = (p && q) := by decide

theorem inp_wire (r s : ℕ) (x : Fin r → ZMod 2) (i : ℕ) (hi : i < r) :
    (wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD i false
      = decide (x ⟨i, hi⟩ = 1) := by
  have h := wr_app_getD [] (chain r s) (List.ofFn (fun i => decide (x i = 1))) i
    (by simpa using hi)
  rw [List.nil_append] at h
  rw [h]
  show (List.ofFn (fun i => decide (x i = 1))).getD i false = _
  exact ofFn_getD_lt r _ false i hi

theorem top (r : ℕ) (x : Fin r → ZMod 2) (hr : 0 < r) : ∀ s : ℕ, s < r →
    ((wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD (r + s - 1) false = true ↔
      (x ⟨r - 1, by omega⟩ = 1 ∧ ∀ t : Fin r, t.val < s → x t = 1)) := by
  intro s
  induction s with
  | zero =>
    intro _
    rw [Nat.add_zero, inp_wire r 0 x (r - 1) (by omega)]
    simp
  | succ s ih =>
    intro hs
    have hidx : r + (s + 1) - 1
        = (List.ofFn (fun i => decide (x i = 1))).length + (chain r s).length := by
      rw [chain_len, List.length_ofFn]
      omega
    rw [chain_succ, hidx, wr_snoc_new]
    simp only [List.map_cons, List.map_nil]
    rw [ev_and, inp_wire r s x s (by omega), Bool.and_eq_true, ih (by omega), decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
      · exact h2 t h
      · have e : t = ⟨s, by omega⟩ := Fin.ext h
        rw [e]
        exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun t ht => h2 t (by omega)⟩, h2 ⟨s, by omega⟩ (by simp)⟩

theorem snd_lt (r k s : ℕ) (x : Fin r → ZMod 2) (j : Fin k) (hj : j.val < r) :
    snd r k (chain r s) (fun j => outN r s j.val) x j = x ⟨j.val, hj⟩ := by
  show bF ((wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD (outN r s j.val) false)
    = _
  have e : outN r s j.val = j.val := by
    unfold outN
    rw [if_pos hj]
  rw [e, inp_wire r s x j.val hj, bdec]

theorem snd_top (r k s : ℕ) (x : Fin r → ZMod 2) (j : Fin k) (hj : j.val = r) :
    snd r k (chain r s) (fun j => outN r s j.val) x j
      = bF ((wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD (r + s - 1) false) := by
  show bF ((wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD (outN r s j.val) false)
    = _
  have e : outN r s j.val = r + s - 1 := by
    unfold outN
    rw [if_neg (by omega), if_pos hj]
  rw [e]

theorem s0_ex (r k s : ℕ) (hsr : s < r) (hrk : r < k) :
    ∃ S0 : Finset (Fin k), (∀ j : Fin k, j ∈ S0 ↔ (j.val < s ∨ j.val = r - 1 ∨ r < j.val)) ∧
      k + s - r - 1 < S0.card := by
  refine ⟨Finset.univ.filter (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val),
    fun j => by simp, ?_⟩
  have hc : (Finset.univ.filter
      (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val))ᶜ.card ≤ r - s := by
    calc (Finset.univ.filter (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val))ᶜ.card
        ≤ (Finset.Ico s (r - 1) ∪ {r}).card := by
          apply Finset.card_le_card_of_injOn (fun j : Fin k => j.val)
          · intro j hj
            have hj' : ¬ (j.val < s ∨ j.val = r - 1 ∨ r < j.val) := by simpa using hj
            show j.val ∈ Finset.Ico s (r - 1) ∪ {r}
            rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
            omega
          · intro a _ b _ h
            exact Fin.ext h
      _ ≤ (Finset.Ico s (r - 1)).card + ({r} : Finset ℕ).card := Finset.card_union_le _ _
      _ = r - s := by
          rw [Nat.card_Ico, Finset.card_singleton]
          omega
  have h1 := Finset.card_compl (Finset.univ.filter
    (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val))
  have h2 : (Finset.univ.filter
      (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val)).card ≤ k := by
    simpa using Finset.card_le_univ (Finset.univ.filter
      (fun j : Fin k => j.val < s ∨ j.val = r - 1 ∨ r < j.val))
  rw [Fintype.card_fin] at h1
  omega

theorem zne : ∀ a : ZMod 2, a + 1 ≠ a := by decide

theorem evenB (r s : ℕ) (hr : 0 < r) :
    ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
      ∀ i : Fin r, s ≤ i.val → i.val ≠ r - 1 → x i = 0)).card : ZMod 2) = 0 := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_involution
    (fun x _ => x + (fun i : Fin r => if i.val = r - 1 then (1 : ZMod 2) else 0)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Nat.cast_one]
    exact z2 1
  · intro x _ _ h
    have h1 := congrFun h ⟨r - 1, by omega⟩
    simp only [Pi.add_apply, if_true] at h1
    exact zne _ h1
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    intro i h1 h2
    simp only [Pi.add_apply, if_neg h2, add_zero]
    exact hx i h1 h2
  · intro x _
    funext i
    simp only [Pi.add_apply]
    rw [add_assoc, z2, add_zero]

theorem cntA (r k s : ℕ) (hsr : s < r) (hrk : r < k) (S0 : Finset (Fin k))
    (hmem : ∀ j : Fin k, j ∈ S0 ↔ (j.val < s ∨ j.val = r - 1 ∨ r < j.val)) :
    ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
      ∀ j, j ∉ S0 → snd r k (chain r s) (fun j => outN r s j.val) x j = 0)).card : ZMod 2)
      = 1 := by
  have hr : 0 < r := by omega
  have hA : Finset.univ.filter (fun x : Fin r → ZMod 2 =>
      ∀ j, j ∉ S0 → snd r k (chain r s) (fun j => outN r s j.val) x j = 0)
      = (Finset.univ.filter (fun x : Fin r → ZMod 2 =>
          ∀ i : Fin r, s ≤ i.val → i.val ≠ r - 1 → x i = 0)).filter
          (fun x => ¬ (x ⟨r - 1, by omega⟩ = 1 ∧ ∀ t : Fin r, t.val < s → x t = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun i hi hne => ?_, fun hq => ?_⟩
      · have h3 := h ⟨i.val, by omega⟩ (by rw [hmem]; simp only []; omega)
        rw [snd_lt r k s x ⟨i.val, by omega⟩ i.isLt] at h3
        exact h3
      · have h3 := h ⟨r, hrk⟩ (by rw [hmem]; simp only []; omega)
        rw [snd_top r k s x ⟨r, hrk⟩ rfl, ((top r x hr s hsr).mpr hq)] at h3
        exact h10 h3
    · rintro ⟨hB, hnq⟩ j hj
      rw [hmem] at hj
      by_cases hjr : j.val < r
      · rw [snd_lt r k s x j hjr]
        exact hB ⟨j.val, hjr⟩ (by simp only []; omega) (by simp only []; omega)
      · have hjr' : j.val = r := by omega
        rw [snd_top r k s x j hjr']
        by_contra hne
        apply hnq
        apply (top r x hr s hsr).mp
        cases hv : (wr (chain r s) (List.ofFn (fun i => decide (x i = 1)))).getD (r + s - 1) false
        · rw [hv] at hne
          exact absurd rfl hne
        · rfl
  have hQ : (Finset.univ.filter (fun x : Fin r → ZMod 2 =>
          ∀ i : Fin r, s ≤ i.val → i.val ≠ r - 1 → x i = 0)).filter
          (fun x => (x ⟨r - 1, by omega⟩ = 1 ∧ ∀ t : Fin r, t.val < s → x t = 1))
      = {fun i : Fin r => if i.val < s ∨ i.val = r - 1 then (1 : ZMod 2) else 0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hB, hq1, hq2⟩
      funext i
      by_cases hi : i.val < s ∨ i.val = r - 1
      · rw [if_pos hi]
        rcases hi with h | h
        · exact hq2 i h
        · have e : i = ⟨r - 1, by omega⟩ := Fin.ext h
          rw [e]
          exact hq1
      · rw [if_neg hi]
        exact hB i (by omega) (by omega)
    · rintro rfl
      refine ⟨fun i h1 h2 => ?_, ?_, fun t ht => ?_⟩
      · show (if i.val < s ∨ i.val = r - 1 then (1 : ZMod 2) else 0) = 0
        rw [if_neg (by omega)]
      · show (if r - 1 < s ∨ r - 1 = r - 1 then (1 : ZMod 2) else 0) = 1
        rw [if_pos (Or.inr rfl)]
      · show (if t.val < s ∨ t.val = r - 1 then (1 : ZMod 2) else 0) = 1
        rw [if_pos (Or.inl ht)]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun x : Fin r → ZMod 2 =>
          ∀ i : Fin r, s ≤ i.val → i.val ≠ r - 1 → x i = 0))
    (fun x => (x ⟨r - 1, by omega⟩ = 1 ∧ ∀ t : Fin r, t.val < s → x t = 1))
  rw [hQ, Finset.card_singleton, ← hA] at hsplit
  have hB := evenB r s hr
  rw [← hsplit] at hB
  push_cast at hB
  exact (z11 _).mp hB

theorem nodeg (r k s : ℕ) (hsr : s < r) (hrk : r < k) :
    ¬ ∃ coeff : Finset (Fin k) → ZMod 2, ∀ y : Fin k → ZMod 2,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ k + s - r - 1),
        coeff S * ∏ j ∈ S, y j) = fib r k (chain r s) (fun j => outN r s j.val) y := by
  intro hdeg
  obtain ⟨S0, hmem, hcard⟩ := s0_ex r k s hsr hrk
  have h0 := deg_low k (k + s - r - 1) (fib r k (chain r s) (fun j => outN r s j.val)) hdeg S0 hcard
  have h1 : ((Finset.univ.filter (fun x : Fin r → ZMod 2 =>
      ∀ j, j ∉ S0 → snd r k (chain r s) (fun j => outN r s j.val) x j = 0)).card : ZMod 2) = 0 :=
    (fiber r k (snd r k (chain r s) (fun j => outN r s j.val)) S0).symm.trans h0
  rw [cntA r k s hsr hrk S0 hmem] at h1
  exact h10 h1

theorem chain_valid (r s : ℕ) : ∀ g ∈ chain r s,
    ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
      (g.op = GateOp.mod 2 ∧ g.inputs.length ≤ 2) ∨
      (g.op = GateOp.not ∧ g.inputs.length = 1) := by
  intro g hg
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
  exact Or.inl ⟨Or.inl rfl, rfl⟩

theorem chain_cost (r s : ℕ) :
    (chain r s).countP (fun g =>
      @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (Classical.propDecidable _)) = s := by
  refine (List.countP_eq_length.mpr (fun g hg => ?_)).trans (chain_len r s)
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg
  exact @decide_eq_true _ (Classical.propDecidable _) (Or.inl rfl)

theorem chain_rb (r s : ℕ) (hr : 0 < r) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack r ⟨chain r s, 0⟩ := by
  intro j hj i hi
  have hj' : j < s := by simpa [chain_len] using hj
  have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨chain r s, 0⟩ j
      = ⟨GateOp.and, [r + j - 1, j]⟩ := by
    show (chain r s).getD j _ = _
    rw [List.getD_eq_getElem _ _ (by rw [chain_len]; exact hj')]
    simp [chain]
  rw [e] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

theorem snd_inj (r k s : ℕ) (hrk : r < k) (x x' : Fin r → ZMod 2)
    (h : snd r k (chain r s) (fun j => outN r s j.val) x
      = snd r k (chain r s) (fun j => outN r s j.val) x') : x = x' := by
  funext i
  have h1 := congrFun h ⟨i.val, by omega⟩
  rw [snd_lt r k s x ⟨i.val, by omega⟩ i.isLt, snd_lt r k s x' ⟨i.val, by omega⟩ i.isLt] at h1
  exact h1

theorem out_lt (r k s : ℕ) (hsr : s < r) (j : Fin k) :
    outN r s j.val < r + (Circuit.mk (chain r s) 0).size := by
  show _ < r + (chain r s).length
  rw [chain_len]
  exact outN_lt r s j.val hsr

end PEqualNP.Outside.L_lib_623

theorem PEqualNP.Outside.L_lib_623 :
  let F := ZMod 2
  let wireMap := fun (r k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit)
      (out : Fin k → Fin (r+C.size)) (x : Fin r → F) (j : Fin k) =>
    if (C.wires (List.ofFn (fun i => decide (x i = 1)))).getD (out j).val false then (1 : F) else 0
  let valid := fun (r : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack r C ∧
    ∀ g ∈ C.gates, ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨
      (g.op = .mod 2 ∧ g.inputs.length ≤ 2) ∨ (g.op = .not ∧ g.inputs.length = 1)
  let cost := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    C.gates.countP (fun g => @decide (g.op = .and ∨ g.op = .or) (Classical.propDecidable _))
  let parity := fun (r k : ℕ) (send : (Fin r → F) → (Fin k → F)) (y : Fin k → F) =>
    (((Finset.univ.filter (fun x => send x = y)).card : ℕ) : F)
  let degreeLE := fun (k d : ℕ) (f : (Fin k → F) → F) =>
    ∃ coeff : Finset (Fin k) → F, ∀ y,
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card ≤ d), coeff S * ∏ j ∈ S, y j) = f y
  (∀ (r k : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin k → Fin (r+C.size)),
    valid r C →
    let f := parity r k (wireMap r k C out)
    degreeLE k (k+cost C-r) f ∧ (k+cost C < r → ∀ y, f y = 0)) ∧
  ∀ r k s : ℕ, s < r → r < k →
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin k → Fin (r+C.size)),
      valid r C ∧ cost C = s ∧ Function.Injective (wireMap r k C out) ∧
      ¬degreeLE k (k+s-r-1) (parity r k (wireMap r k C out)) := by
  intro F wireMap valid cost parity degreeLE
  refine ⟨?_, ?_⟩
  · intro r k C out hv
    exact PEqualNP.Outside.L_lib_623.part1g r k C.gates (fun j => (out j).val) hv.2
  · intro r k s hsr hrk
    exact ⟨⟨PEqualNP.Outside.L_lib_623.chain r s, 0⟩, fun j => ⟨PEqualNP.Outside.L_lib_623.outN r s j.val,
      PEqualNP.Outside.L_lib_623.out_lt r k s hsr j⟩,
      ⟨PEqualNP.Outside.L_lib_623.chain_rb r s (by omega), PEqualNP.Outside.L_lib_623.chain_valid r s⟩,
      PEqualNP.Outside.L_lib_623.chain_cost r s,
      fun x x' h => PEqualNP.Outside.L_lib_623.snd_inj r k s hrk x x' h,
      PEqualNP.Outside.L_lib_623.nodeg r k s hsr hrk⟩
