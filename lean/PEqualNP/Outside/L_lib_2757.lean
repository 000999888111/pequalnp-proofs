import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2757

private abbrev Vertex (k : Nat) :=
  Bool ⊕ (Fin 7 × Fin k) ⊕ ((Fin k → Bool) × Fin k) ⊕ ((Fin k → Bool) × Fin (k+1))

private abbrev Edge (k : Nat) :=
  Unit ⊕ (Fin 10 × Fin k) ⊕ ((Fin k → Bool) × Fin k) ⊕ ((Fin k → Bool) × Fin k) ⊕
    ((Fin k → Bool) × Fin k) ⊕ ((Fin k → Bool) × Fin (k+1)) ⊕ (Fin k → Bool) ⊕ (Fin k → Bool)

private def vs {k : Nat} : Vertex k := .inl false
private def vm {k : Nat} : Vertex k := .inl true
private def loc {k : Nat} (r : Fin 7) (i : Fin k) : Vertex k := .inr (.inl (r, i))
private def vz {k : Nat} (w : Fin k → Bool) (j : Fin k) : Vertex k := .inr (.inr (.inl (w, j)))
private def vt {k : Nat} (w : Fin k → Bool) (j : Fin (k+1)) : Vertex k := .inr (.inr (.inr (w, j)))

private def ed {k : Nat} : Edge k → Vertex k × Vertex k × Fin 4 × Option (Fin k → Bool)
  | .inl _ => (vs, vm, 3, none)
  | .inr (.inl (r, i)) =>
      (![vs, loc 0 i, loc 1 i, loc 2 i, vs, loc 4 i, loc 0 i, loc 5 i, loc 1 i, loc 6 i] r,
       ![loc 0 i, loc 1 i, loc 2 i, loc 3 i, loc 4 i, loc 1 i, loc 5 i, loc 2 i, loc 6 i, loc 3 i] r,
       ![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] r, none)
  | .inr (.inr (.inl (w, j))) => (vz w j, if w j then loc 0 j else loc 5 j, 2, none)
  | .inr (.inr (.inr (.inl (w, j)))) => (vt w j.castSucc, vz w j, 0, none)
  | .inr (.inr (.inr (.inr (.inl (w, j))))) => (vz w j, vt w j.succ, 0, none)
  | .inr (.inr (.inr (.inr (.inr (.inl (w, j)))))) => (vm, vt w j, 2, none)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl w)))))) => (vt w 0, vm, 3, none)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr w)))))) => (vm, vt w (Fin.last k), 3, some w)

private def grp {k : Nat} : Vertex k → Fin (k+1)
  | .inl _ => 0
  | .inr (.inl (r, i)) => if ![true, false, true, false, false, true, false] r = true then i.succ else 0
  | .inr (.inr (.inl (_, j))) => j.succ
  | .inr (.inr (.inr _)) => 0

private def con (kd : Fin 4) (b : Bool) (x : Int) : Prop :=
  if kd = 0 then x.natAbs ≤ 1 else if kd = 1 then x = 0 ∨ x = 1 else
  if kd = 2 then x.natAbs = 1 else x = 1 ∨ (x = -1 ∧ b = true)

private instance conDec (kd : Fin 4) (b : Bool) (x : Int) : Decidable (con kd b x) := by
  unfold con
  split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

private theorem c0 {b : Bool} {x : Int} (h : con 0 b x) : -1 ≤ x ∧ x ≤ 1 := by
  have h' : x.natAbs ≤ 1 := h
  omega

private theorem c1 {b : Bool} {x : Int} (h : con 1 b x) : x = 0 ∨ x = 1 := h

private theorem c2 {b : Bool} {x : Int} (h : con 2 b x) : x = 1 ∨ x = -1 := by
  have h' : x.natAbs = 1 := h
  omega

private theorem c3 {b : Bool} {x : Int} (h : con 3 b x) : x = 1 ∨ (x = -1 ∧ b = true) := h

private theorem c3f {x : Int} (h : con 3 false x) : x = 1 := by
  rcases c3 h with h | ⟨_, h⟩
  · exact h
  · exact absurd h (by decide)

private theorem mk0 {b : Bool} {x : Int} (h : -1 ≤ x ∧ x ≤ 1) : con 0 b x := by
  show x.natAbs ≤ 1
  omega

private theorem mk2 {b : Bool} {x : Int} (h : x = 1 ∨ x = -1) : con 2 b x := by
  show x.natAbs = 1
  omega

private theorem mk3 {b : Bool} {x : Int} (h : x = 1 ∨ (x = -1 ∧ b = true)) : con 3 b x := h

private def windingColor (r : Fin 5) (i : Nat) : Fin 3 :=
  ⟨(if i ≤ 3 * r.val then i else 12 - i) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
private theorem windingFive (r : Fin 5) :
    windingColor r 0 = 0 ∧ windingColor r 12 = 0 ∧
    (∀ i : Fin 12, windingColor r i.val ≠ windingColor r (i.val+1)) ∧
    (∑ i ∈ Finset.range 12, if ((windingColor r i).val+1) % 3 =
      (windingColor r (i+1)).val then (1 : Int) else -1) = 6 * ((r.val : Int) - 2) := by
  fin_cases r <;> decide +kernel

private theorem part2 {k : Nat} (release : (Fin k → Bool) → Bool) (physical : (Fin k → Int) → Prop)
    (hp : ∀ d, physical d ↔ ∃ w : Fin k → Bool, release w = true ∧ ∀ i, d i = (if w i then 4 else 0))
    (B : Nat) :
    (∃ piece : Fin B → (Fin k → Int) → Prop,
      (∀ j x y z, piece j x → piece j y → (∀ i, 2*z i=x i+y i) → piece j z) ∧
      ∀ z, physical (fun i => 2*z i) ↔ ∃ j, piece j z) ↔
    (Finset.univ.filter (fun w : Fin k → Bool => release w = true)).card ≤ B := by
  have key : ∀ z : Fin k → Int, physical (fun i => 2*z i) ↔
      ∃ w : Fin k → Bool, release w = true ∧ ∀ i, z i = (if w i then 2 else 0) := by
    intro z
    rw [hp]
    constructor
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, fun i => ?_⟩
      have h1 : 2 * z i = (if w i then 4 else 0) := h i
      split_ifs at h1 ⊢ <;> omega
    · rintro ⟨w, hw, h⟩
      refine ⟨w, hw, fun i => ?_⟩
      show 2 * z i = (if w i then 4 else 0)
      have h1 := h i
      split_ifs at h1 ⊢ <;> omega
  constructor
  · rintro ⟨piece, hcl, hcov⟩
    have ex : ∀ w : {w : Fin k → Bool // release w = true},
        ∃ j, piece j (fun i => if w.1 i then 2 else 0) :=
      fun w => (hcov _).1 ((key _).2 ⟨w.1, w.2, fun _ => rfl⟩)
    choose g hg using ex
    have inj : Function.Injective g := by
      intro a b hab
      by_contra hne
      have hne' : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
      obtain ⟨i, hi⟩ : ∃ i, a.1 i ≠ b.1 i := by
        by_contra hall
        push Not at hall
        exact hne' (funext hall)
      have pa := hg a
      have pb := hg b
      rw [← hab] at pb
      have pz := hcl (g a) _ _ (fun i => (if a.1 i then 1 else 0) + (if b.1 i then 1 else 0)) pa pb
        (by intro i; split_ifs <;> rfl)
      obtain ⟨w, _, hw⟩ := (key _).1 ((hcov _).2 ⟨_, pz⟩)
      have h1 := hw i
      cases ha : a.1 i <;> cases hb : b.1 i <;> rw [ha, hb] at hi h1
      · exact hi rfl
      · rcases Bool.eq_false_or_eq_true (w i) with hw' | hw' <;> rw [hw'] at h1 <;> simp at h1
      · rcases Bool.eq_false_or_eq_true (w i) with hw' | hw' <;> rw [hw'] at h1 <;> simp at h1
      · exact hi rfl
    have hc := Fintype.card_le_of_injective g inj
    rw [Fintype.card_subtype, Fintype.card_fin] at hc
    exact hc
  · intro hc
    let S := Finset.univ.filter (fun w : Fin k → Bool => release w = true)
    refine ⟨fun j z => ∃ w, ∃ hw : w ∈ S, Fin.castLE hc (S.equivFin ⟨w, hw⟩) = j ∧
      ∀ i, z i = (if w i then 2 else 0), ?_, ?_⟩
    · rintro j x y z ⟨w, hw, hj, hx⟩ ⟨w', hw', hj', hy⟩ hz
      have e1 := Fin.castLE_injective hc (hj.trans hj'.symm)
      have e2 : w = w' := congrArg Subtype.val (S.equivFin.injective e1)
      subst e2
      refine ⟨w, hw, hj, fun i => ?_⟩
      have h1 := hz i
      have h2 := hx i
      have h3 := hy i
      omega
    · intro z
      rw [key]
      constructor
      · rintro ⟨w, hw, hz⟩
        exact ⟨_, w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, rfl, hz⟩
      · rintro ⟨j, w, hw, _, hz⟩
        exact ⟨w, (Finset.mem_filter.1 hw).2, hz⟩

private def Join {k : Nat} (a b : Vertex k) : Prop :=
  ∃ x : Edge k, 2 ≤ (ed x).2.2.1.val ∧
    (((ed x).1 = a ∧ (ed x).2.1 = b) ∨ ((ed x).1 = b ∧ (ed x).2.1 = a))

private abbrev Path {k : Nat} : Vertex k → Vertex k → Prop := Relation.ReflTransGen Join

private theorem pathSymm {k : Nat} {a b : Vertex k} (h : Path a b) : Path b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨x, hk, hx⟩ := h
    exact ih.head ⟨x, hk, hx.symm⟩

private theorem link {k : Nat} (x : Edge k) (a b : Vertex k) (h1 : (ed x).1 = a) (h2 : (ed x).2.1 = b)
    (hk : 2 ≤ (ed x).2.2.1.val) : Path a b :=
  Relation.ReflTransGen.single ⟨x, hk, Or.inl ⟨h1, h2⟩⟩

private theorem kv4 : ∀ r : Fin 10, 2 ≤ ((![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] : Fin 10 → Fin 4) r).val → 4 ≤ r.val := by
  decide

private theorem edgeGroup {k : Nat} (x : Edge k) (hk : 2 ≤ (ed x).2.2.1.val) :
    grp (ed x).1 = grp (ed x).2.1 := by
  rcases x with _ | ⟨r, i⟩ | ⟨w, j⟩ | ⟨w, j⟩ | ⟨w, j⟩ | ⟨w, j⟩ | w | w
  · rfl
  · have h4 : 4 ≤ r.val := kv4 r hk
    fin_cases r
    · exact absurd h4 (by decide)
    · exact absurd h4 (by decide)
    · exact absurd h4 (by decide)
    · exact absurd h4 (by decide)
    · exact (rfl : grp (vs : Vertex k) = grp (loc 4 i))
    · exact (rfl : grp (loc 4 i) = grp (loc 1 i))
    · exact (rfl : grp (loc 0 i) = grp (loc 5 i))
    · exact (rfl : grp (loc 5 i) = grp (loc 2 i))
    · exact (rfl : grp (loc 1 i) = grp (loc 6 i))
    · exact (rfl : grp (loc 6 i) = grp (loc 3 i))
  · change grp (vz w j) = grp (if w j = true then loc 0 j else loc 5 j)
    split_ifs <;> rfl
  · exact absurd hk (Nat.not_succ_le_zero 1)
  · exact absurd hk (Nat.not_succ_le_zero 1)
  · rfl
  · rfl
  · rfl

private theorem p_m {k : Nat} : Path (vm : Vertex k) vs :=
  pathSymm (link (.inl ()) vs vm rfl rfl (Nat.le_succ 2))

private theorem p_b1 {k : Nat} (i : Fin k) : Path (loc 4 i) vs :=
  pathSymm (link (.inr (.inl (4, i))) vs (loc 4 i) rfl rfl (Nat.le_refl 2))

private theorem p_a2 {k : Nat} (i : Fin k) : Path (loc 1 i) vs :=
  (pathSymm (link (.inr (.inl (5, i))) (loc 4 i) (loc 1 i) rfl rfl (Nat.le_refl 2))).trans (p_b1 i)

private theorem p_b2 {k : Nat} (i : Fin k) : Path (loc 6 i) vs :=
  (pathSymm (link (.inr (.inl (8, i))) (loc 1 i) (loc 6 i) rfl rfl (Nat.le_refl 2))).trans (p_a2 i)

private theorem p_a4 {k : Nat} (i : Fin k) : Path (loc 3 i) vs :=
  (pathSymm (link (.inr (.inl (9, i))) (loc 6 i) (loc 3 i) rfl rfl (Nat.le_refl 2))).trans (p_b2 i)

private theorem p_c {k : Nat} (i : Fin k) : Path (loc 5 i) (loc 0 i) :=
  pathSymm (link (.inr (.inl (6, i))) (loc 0 i) (loc 5 i) rfl rfl (Nat.le_refl 2))

private theorem p_a3 {k : Nat} (i : Fin k) : Path (loc 2 i) (loc 0 i) :=
  (pathSymm (link (.inr (.inl (7, i))) (loc 5 i) (loc 2 i) rfl rfl (Nat.le_refl 2))).trans (p_c i)

private theorem p_z {k : Nat} (w : Fin k → Bool) (j : Fin k) : Path (vz w j) (loc 0 j) := by
  have h := link (.inr (.inr (.inl (w, j)))) (vz w j) (if w j = true then loc 0 j else loc 5 j)
    rfl rfl (Nat.le_refl 2)
  by_cases hw : w j = true
  · rw [if_pos hw] at h
    exact h
  · rw [if_neg hw] at h
    exact h.trans (p_c j)

private theorem p_t {k : Nat} (w : Fin k → Bool) (j : Fin (k+1)) : Path (vt w j) vs :=
  (pathSymm (link (.inr (.inr (.inr (.inr (.inr (.inl (w, j))))))) vm (vt w j) rfl rfl
    (Nat.le_refl 2))).trans p_m

private theorem toRoot {k : Nat} (a : Vertex k) :
    (grp a = 0 ∧ Path a vs) ∨ (∃ i : Fin k, grp a = i.succ ∧ Path a (loc 0 i)) := by
  rcases a with b | ⟨r, i⟩ | ⟨w, j⟩ | ⟨w, j⟩
  · cases b
    · exact Or.inl ⟨rfl, .refl⟩
    · exact Or.inl ⟨rfl, p_m⟩
  · fin_cases r
    · exact Or.inr ⟨i, rfl, .refl⟩
    · exact Or.inl ⟨rfl, p_a2 i⟩
    · exact Or.inr ⟨i, rfl, p_a3 i⟩
    · exact Or.inl ⟨rfl, p_a4 i⟩
    · exact Or.inl ⟨rfl, p_b1 i⟩
    · exact Or.inr ⟨i, rfl, p_c i⟩
    · exact Or.inl ⟨rfl, p_b2 i⟩
  · exact Or.inr ⟨j, rfl, p_z w j⟩
  · exact Or.inl ⟨rfl, p_t w j⟩

private theorem connectedExactly {k : Nat} (a b : Vertex k) : Path a b ↔ grp a = grp b := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨x, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := e
      · rw [ih, ← h1, ← h2]
        exact edgeGroup x hk
      · rw [ih, ← h1, ← h2]
        exact (edgeGroup x hk).symm
  · intro same
    rcases toRoot a with ⟨ga, pa⟩ | ⟨i, ga, pa⟩ <;> rcases toRoot b with ⟨gb, pb⟩ | ⟨i', gb, pb⟩
    · exact pa.trans (pathSymm pb)
    · rw [ga, gb] at same
      exact absurd same.symm (Fin.succ_ne_zero i')
    · rw [ga, gb] at same
      exact absurd same (Fin.succ_ne_zero i)
    · rw [ga, gb] at same
      have e : i = i' := Fin.succ_inj.1 same
      subst e
      exact pa.trans (pathSymm pb)

private theorem sound {k : Nat} (release : (Fin k → Bool) → Bool) (H : Vertex k → Int)
    (L : ∀ x : Edge k, con (ed x).2.2.1 ((ed x).2.2.2.elim false release)
      (H (ed x).2.1 - H (ed x).1)) :
    ∃ w : Fin k → Bool, release w = true ∧ ∀ i, H (loc 3 i) - H vs = (if w i then 4 else 0) := by
  have fsm : H vm - H vs = 1 := c3f (L (.inl ()))
  have bit : ∀ i : Fin k, (H (loc 0 i) - H vs = 0 ∧ H (loc 3 i) - H vs = 0) ∨
      (H (loc 0 i) - H vs = 1 ∧ H (loc 3 i) - H vs = 4) := by
    intro i
    have e0 : H (loc 0 i) - H vs = 0 ∨ H (loc 0 i) - H vs = 1 := c1 (L (.inr (.inl (0, i))))
    have e1 : H (loc 1 i) - H (loc 0 i) = 0 ∨ H (loc 1 i) - H (loc 0 i) = 1 :=
      c1 (L (.inr (.inl (1, i))))
    have e2 : H (loc 2 i) - H (loc 1 i) = 0 ∨ H (loc 2 i) - H (loc 1 i) = 1 :=
      c1 (L (.inr (.inl (2, i))))
    have e3 : H (loc 3 i) - H (loc 2 i) = 0 ∨ H (loc 3 i) - H (loc 2 i) = 1 :=
      c1 (L (.inr (.inl (3, i))))
    have e4 : H (loc 4 i) - H vs = 1 ∨ H (loc 4 i) - H vs = -1 := c2 (L (.inr (.inl (4, i))))
    have e5 : H (loc 1 i) - H (loc 4 i) = 1 ∨ H (loc 1 i) - H (loc 4 i) = -1 :=
      c2 (L (.inr (.inl (5, i))))
    have e6 : H (loc 5 i) - H (loc 0 i) = 1 ∨ H (loc 5 i) - H (loc 0 i) = -1 :=
      c2 (L (.inr (.inl (6, i))))
    have e7 : H (loc 2 i) - H (loc 5 i) = 1 ∨ H (loc 2 i) - H (loc 5 i) = -1 :=
      c2 (L (.inr (.inl (7, i))))
    have e8 : H (loc 6 i) - H (loc 1 i) = 1 ∨ H (loc 6 i) - H (loc 1 i) = -1 :=
      c2 (L (.inr (.inl (8, i))))
    have e9 : H (loc 3 i) - H (loc 6 i) = 1 ∨ H (loc 3 i) - H (loc 6 i) = -1 :=
      c2 (L (.inr (.inl (9, i))))
    omega
  have cc : ∀ i : Fin k, H (loc 5 i) - H (loc 0 i) = 1 ∨ H (loc 5 i) - H (loc 0 i) = -1 :=
    fun i => c2 (L (.inr (.inl (6, i))))
  obtain ⟨w, hw⟩ : ∃ w : Fin k → Bool, ∀ i, w i = true ↔ H (loc 0 i) - H vs = 1 :=
    ⟨fun i => decide (H (loc 0 i) - H vs = 1), fun i => decide_eq_true_iff⟩
  refine ⟨w, ?_, ?_⟩
  · by_contra hr
    have htag : H (vt w (Fin.last k)) - H vm = 1 := by
      rcases c3 (L (.inr (.inr (.inr (.inr (.inr (.inr (.inr w)))))))) with h | ⟨_, h⟩
      · exact h
      · exact absurd h hr
    have h0 : H vm - H (vt w 0) = 1 := c3f (L (.inr (.inr (.inr (.inr (.inr (.inr (.inl w))))))))
    have hall : ∀ j : Fin (k+1), H (vt w j) = H vs := by
      intro j
      induction j using Fin.induction with
      | zero => omega
      | succ j ih =>
        have hza : H (if w j = true then loc 0 j else loc 5 j) - H (vz w j) = 1 ∨
            H (if w j = true then loc 0 j else loc 5 j) - H (vz w j) = -1 :=
          c2 (L (.inr (.inr (.inl (w, j)))))
        have htz : -1 ≤ H (vz w j) - H (vt w j.castSucc) ∧ H (vz w j) - H (vt w j.castSucc) ≤ 1 :=
          c0 (L (.inr (.inr (.inr (.inl (w, j))))))
        have hzt : -1 ≤ H (vt w j.succ) - H (vz w j) ∧ H (vt w j.succ) - H (vz w j) ≤ 1 :=
          c0 (L (.inr (.inr (.inr (.inr (.inl (w, j)))))))
        have hmt : H (vt w j.succ) - H vm = 1 ∨ H (vt w j.succ) - H vm = -1 :=
          c2 (L (.inr (.inr (.inr (.inr (.inr (.inl (w, j.succ))))))))
        have hb := bit j
        have hc := cc j
        by_cases hj : w j = true
        · rw [if_pos hj] at hza
          have h1 := (hw j).1 hj
          omega
        · rw [if_neg hj] at hza
          have h1 : ¬ (H (loc 0 j) - H vs = 1) := fun h => hj ((hw j).2 h)
          omega
    have hl := hall (Fin.last k)
    omega
  · intro i
    rcases bit i with ⟨h0, h3⟩ | ⟨h0, h3⟩
    · have hwi : ¬ (w i = true) := fun h => by
        have := (hw i).1 h
        omega
      rw [if_neg hwi]
      exact h3
    · rw [if_pos ((hw i).2 h0)]
      exact h3

private def th {k : Nat} (w w' : Fin k → Bool) (j : Nat) : Int :=
  if ∃ i : Fin k, i.val < j ∧ w' i ≠ w i then 2 else 0

private def zh {k : Nat} (w w' : Fin k → Bool) (j : Fin k) : Int :=
  if w' j ≠ w j then 1 else th w w' j.val

private def lh (b : Bool) (r : Fin 7) : Int :=
  if b then ![1, 2, 3, 4, 1, 2, 3] r else ![0, 0, 0, 0, 1, 1, 1] r

private def G {k : Nat} (w : Fin k → Bool) : Vertex k → Int
  | .inl b => if b then 1 else 0
  | .inr (.inl (r, i)) => lh (w i) r
  | .inr (.inr (.inl (w', j))) => zh w w' j
  | .inr (.inr (.inr (w', j))) => th w w' j.val

private theorem th_range {k : Nat} (w w' : Fin k → Bool) (j : Nat) : th w w' j = 0 ∨ th w w' j = 2 := by
  unfold th
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem th_zero {k : Nat} (w w' : Fin k → Bool) : th w w' 0 = 0 :=
  if_neg (by rintro ⟨i, hi, _⟩; omega)

private theorem th_succ_mis {k : Nat} (w w' : Fin k → Bool) (j : Fin k) (h : w' j ≠ w j) :
    th w w' (j.val+1) = 2 :=
  if_pos ⟨j, by omega, h⟩

private theorem th_succ_eq {k : Nat} (w w' : Fin k → Bool) (j : Fin k) (h : w' j = w j) :
    th w w' (j.val+1) = th w w' j.val := by
  have e : (∃ i : Fin k, i.val < j.val + 1 ∧ w' i ≠ w i) ↔ (∃ i : Fin k, i.val < j.val ∧ w' i ≠ w i) := by
    constructor
    · rintro ⟨i, hi, hne⟩
      refine ⟨i, ?_, hne⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
      · exact h1
      · have e2 : i = j := Fin.ext h1
        rw [e2] at hne
        exact absurd h hne
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, by omega, hne⟩
  unfold th
  by_cases hx : ∃ i : Fin k, i.val < j.val ∧ w' i ≠ w i
  · rw [if_pos hx, if_pos (e.2 hx)]
  · rw [if_neg hx, if_neg (fun h' => hx (e.1 h'))]

private theorem th_same {k : Nat} (w : Fin k → Bool) (j : Nat) : th w w j = 0 :=
  if_neg (by rintro ⟨i, _, h⟩; exact h rfl)

private theorem th_last {k : Nat} (w w' : Fin k → Bool) (h : w' ≠ w) : th w w' k = 2 := by
  obtain ⟨i, hi⟩ : ∃ i, w' i ≠ w i := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  exact if_pos ⟨i, i.isLt, hi⟩

private def sH (b : Bool) : Fin 10 → Int :=
  ![0, lh b 0, lh b 1, lh b 2, 0, lh b 4, lh b 0, lh b 5, lh b 1, lh b 6]

private def dH (b : Bool) : Fin 10 → Int :=
  ![lh b 0, lh b 1, lh b 2, lh b 3, lh b 4, lh b 1, lh b 5, lh b 2, lh b 6, lh b 3]

set_option maxRecDepth 100000 in
private theorem localOK : ∀ (b : Bool) (r : Fin 10),
    con ((![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] : Fin 10 → Fin 4) r) false (dH b r - sH b r) := by
  decide +kernel

private theorem lhRange : ∀ (b : Bool) (r : Fin 7), 0 ≤ lh b r ∧ lh b r ≤ 4 := by
  decide +kernel

private theorem gm {k : Nat} (w : Fin k → Bool) : G w vm = 1 := rfl

private theorem legalG {k : Nat} (release : (Fin k → Bool) → Bool) (w : Fin k → Bool)
    (hw : release w = true) (x : Edge k) :
    con (ed x).2.2.1 ((ed x).2.2.2.elim false release) (G w (ed x).2.1 - G w (ed x).1) := by
  rcases x with _ | ⟨r, i⟩ | ⟨w', j⟩ | ⟨w', j⟩ | ⟨w', j⟩ | ⟨w', j⟩ | w' | w'
  · exact mk3 (Or.inl (by show (1 : Int) - 0 = 1; rfl))
  · have hs : G w ((![vs, loc 0 i, loc 1 i, loc 2 i, vs, loc 4 i, loc 0 i, loc 5 i, loc 1 i,
        loc 6 i] : Fin 10 → Vertex k) r) = sH (w i) r := by
      fin_cases r <;> rfl
    have hd : G w ((![loc 0 i, loc 1 i, loc 2 i, loc 3 i, loc 4 i, loc 1 i, loc 5 i, loc 2 i,
        loc 6 i, loc 3 i] : Fin 10 → Vertex k) r) = dH (w i) r := by
      fin_cases r <;> rfl
    show con ((![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] : Fin 10 → Fin 4) r) false
      (G w ((![loc 0 i, loc 1 i, loc 2 i, loc 3 i, loc 4 i, loc 1 i, loc 5 i, loc 2 i,
        loc 6 i, loc 3 i] : Fin 10 → Vertex k) r) -
       G w ((![vs, loc 0 i, loc 1 i, loc 2 i, vs, loc 4 i, loc 0 i, loc 5 i, loc 1 i,
        loc 6 i] : Fin 10 → Vertex k) r))
    rw [hs, hd]
    exact localOK (w i) r
  · apply mk2
    show G w (if w' j = true then loc 0 j else loc 5 j) - zh w w' j = 1 ∨
      G w (if w' j = true then loc 0 j else loc 5 j) - zh w w' j = -1
    have ht := th_range w w' j.val
    have g0 : G w (loc 0 j) = if w j = true then 1 else 0 := by
      show lh (w j) 0 = _
      cases w j <;> rfl
    have g5 : G w (loc 5 j) = if w j = true then 2 else 1 := by
      show lh (w j) 5 = _
      cases w j <;> rfl
    unfold zh
    by_cases h1 : w' j = true <;> by_cases h2 : w j = true
    · rw [if_pos h1, g0, if_pos h2, if_neg (by rw [h1, h2]; exact fun h => h rfl)]
      omega
    · rw [if_pos h1, g0, if_neg h2, if_pos (by rw [h1]; exact fun h => h2 h.symm)]
      omega
    · rw [if_neg h1, g5, if_pos h2, if_pos (by rw [h2]; exact h1)]
      omega
    · rw [if_neg h1, g5, if_neg h2, if_neg (by
        rw [Bool.not_eq_true] at h1 h2
        rw [h1, h2]; exact fun h => h rfl)]
      omega
  · apply mk0
    show -1 ≤ zh w w' j - th w w' j.val ∧ zh w w' j - th w w' j.val ≤ 1
    have ht := th_range w w' j.val
    unfold zh
    split_ifs <;> omega
  · apply mk0
    show -1 ≤ th w w' (j.val+1) - zh w w' j ∧ th w w' (j.val+1) - zh w w' j ≤ 1
    have ht := th_range w w' j.val
    unfold zh
    by_cases h : w' j = w j
    · rw [th_succ_eq w w' j h, if_neg (not_not.2 h)]
      omega
    · rw [th_succ_mis w w' j h, if_pos h]
      omega
  · apply mk2
    show th w w' j.val - G w vm = 1 ∨ th w w' j.val - G w vm = -1
    have ht := th_range w w' j.val
    rw [gm]
    omega
  · apply mk3
    left
    show G w vm - th w w' 0 = 1
    rw [gm, th_zero]
    rfl
  · apply mk3
    show th w w' k - G w vm = 1 ∨ (th w w' k - G w vm = -1 ∧ release w' = true)
    rw [gm]
    by_cases h : w' = w
    · right
      rw [h, th_same]
      exact ⟨rfl, hw⟩
    · left
      rw [th_last w w' h]
      rfl

private theorem rangeG {k : Nat} (w : Fin k → Bool) (a : Vertex k) : 0 ≤ G w a ∧ G w a ≤ 4 := by
  rcases a with b | ⟨r, i⟩ | ⟨w', j⟩ | ⟨w', j⟩
  · cases b
    · exact (by decide : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 4)
    · exact (by decide : (0 : Int) ≤ 1 ∧ (1 : Int) ≤ 4)
  · exact lhRange (w i) r
  · show 0 ≤ zh w w' j ∧ zh w w' j ≤ 4
    have ht := th_range w w' j.val
    unfold zh
    split_ifs <;> omega
  · show 0 ≤ th w w' j.val ∧ th w w' j.val ≤ 4
    have ht := th_range w w' j.val
    omega

private theorem complete {k : Nat} (release : (Fin k → Bool) → Bool) (w : Fin k → Bool)
    (hw : release w = true) :
    ∃ H : Vertex k → Int,
      (∀ x : Edge k, con (ed x).2.2.1 ((ed x).2.2.2.elim false release)
        (H (ed x).2.1 - H (ed x).1)) ∧
      (∀ a, -2 ≤ H a ∧ H a ≤ 2) ∧ ∀ i, H (loc 3 i) - H vs = (if w i then 4 else 0) := by
  refine ⟨fun a => G w a - 2, fun x => ?_, fun a => ?_, fun i => ?_⟩
  · have h := legalG release w hw x
    have e : (G w (ed x).2.1 - 2) - (G w (ed x).1 - 2) = G w (ed x).2.1 - G w (ed x).1 := by ring
    show con _ _ ((G w (ed x).2.1 - 2) - (G w (ed x).1 - 2))
    rw [e]
    exact h
  · have h := rangeG w a
    show -2 ≤ G w a - 2 ∧ G w a - 2 ≤ 2
    omega
  · show (G w (loc 3 i) - 2) - (G w vs - 2) = _
    have g3 : G w (loc 3 i) = if w i = true then 4 else 0 := by
      show lh (w i) 3 = _
      cases w i <;> rfl
    have g0 : G w vs = 0 := rfl
    rw [g3, g0]
    ring

private theorem rtg_transport {V : Type} {n : Nat} (eV : V ≃ Fin n) (J : V → V → Prop)
    (j : Fin n → Fin n → Prop) (h : ∀ a b, j (eV a) (eV b) ↔ J a b) (a b : Fin n) :
    Relation.ReflTransGen j a b ↔ Relation.ReflTransGen J (eV.symm a) (eV.symm b) := by
  constructor
  · intro p
    induction p with
    | refl => exact .refl
    | tail _ hbc ih =>
      refine ih.tail ((h _ _).1 ?_)
      rw [eV.apply_symm_apply, eV.apply_symm_apply]
      exact hbc
  · intro p
    have gen : ∀ x y, Relation.ReflTransGen J x y → Relation.ReflTransGen j (eV x) (eV y) := by
      intro x y q
      induction q with
      | refl => exact .refl
      | tail _ hbc ih => exact ih.tail ((h _ _).2 hbc)
    have h2 := gen _ _ p
    rwa [eV.apply_symm_apply, eV.apply_symm_apply] at h2

private theorem cardV (k : Nat) : Fintype.card (Vertex k) ≤ 64*(k+1)*(2^k+1) := by
  have e : Fintype.card (Vertex k) = 2 + (7 * k + (2^k * k + 2^k * (k+1))) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  rw [e]
  generalize 2^k = P
  nlinarith [Nat.zero_le (k * P), Nat.zero_le k, Nat.zero_le P]

private theorem cardE (k : Nat) : Fintype.card (Edge k) ≤ 64*(k+1)*(2^k+1) := by
  have e : Fintype.card (Edge k) = 1 + (10 * k + (2^k * k + (2^k * k + (2^k * k +
      (2^k * (k+1) + (2^k + 2^k)))))) := by
    simp [Fintype.card_sum, Fintype.card_prod]
  rw [e]
  generalize 2^k = P
  nlinarith [Nat.zero_le (k * P), Nat.zero_le k, Nat.zero_le P]

private theorem tagExact {k : Nat} (x : Edge k) (w : Fin k → Bool) :
    (ed x).2.2.2 = some w ↔ x = .inr (.inr (.inr (.inr (.inr (.inr (.inr w)))))) := by
  constructor
  · intro h
    rcases x with _ | ⟨r, i⟩ | ⟨w', j⟩ | ⟨w', j⟩ | ⟨w', j⟩ | ⟨w', j⟩ | w' | w'
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · exact (Option.some_ne_none w h.symm).elim
    · have e := Option.some.inj h
      rw [e]
  · intro h
    rw [h]
    rfl

private def Phys {k : Nat} (n q : Nat) (s : Fin n) (port : Fin k → Fin n) (u v : Fin q → Fin n)
    (kind : Fin q → Fin 4) (tag : Fin q → Option (Fin k → Bool)) (release : (Fin k → Bool) → Bool)
    (d : Fin k → Int) : Prop :=
  ∃ (h : Fin n → Int) (f : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
    (∀ a, f a 0 = 0 ∧ f a 12 = 0 ∧ (∀ j < 12, f a j ≠ f a (j+1)) ∧
      (∑ j ∈ Finset.range 12, if ((f a j).val+1) % 3 = (f a (j+1)).val then (1 : Int) else -1) =
        6*h a) ∧ (∀ i, h (port i)-h s = d i) ∧
    ∀ e, mid e ≠ f (u e) 12 ∧ mid e ≠ f (v e) 12 ∧
      let x := h (v e)-h (u e)
      if kind e = 0 then x.natAbs ≤ 1 else if kind e = 1 then x=0 ∨ x=1 else
      if kind e = 2 then x.natAbs=1 else x=1 ∨ (x = -1 ∧ (tag e).elim false release = true)

private theorem physIff {k n q : Nat} (eV : Vertex k ≃ Fin n) (eE : Edge k ≃ Fin q)
    (release : (Fin k → Bool) → Bool) (d : Fin k → Int) :
    Phys n q (eV vs) (fun i => eV (loc 3 i)) (fun e => eV (ed (eE.symm e)).1)
      (fun e => eV (ed (eE.symm e)).2.1) (fun e => (ed (eE.symm e)).2.2.1)
      (fun e => (ed (eE.symm e)).2.2.2) release d ↔
    ∃ w : Fin k → Bool, release w = true ∧ ∀ i, d i = (if w i then 4 else 0) := by
  unfold Phys
  constructor
  · rintro ⟨h, f, mid, _, hport, hedge⟩
    obtain ⟨w, hw, hd⟩ := sound release (fun a => h (eV a)) (fun x => by
      have h1 := (hedge (eE x)).2.2
      simp only [Equiv.symm_apply_apply] at h1
      exact h1)
    refine ⟨w, hw, fun i => ?_⟩
    rw [← hport i]
    exact hd i
  · rintro ⟨w, hw, hd⟩
    obtain ⟨H, hL, hR, hP⟩ := complete release w hw
    have lev : ∀ a : Fin n, ∃ r : Fin 5, (r.val : Int) - 2 = H (eV.symm a) := fun a =>
      ⟨⟨(H (eV.symm a) + 2).toNat, by have h1 := hR (eV.symm a); omega⟩, by
        have h1 := hR (eV.symm a)
        show ((H (eV.symm a) + 2).toNat : Int) - 2 = _
        omega⟩
    choose lv hlv using lev
    have e12 : ∀ a, windingColor (lv a) 12 = 0 := fun a => (windingFive (lv a)).2.1
    have ne1 : (1 : Fin 3) ≠ 0 := by decide
    refine ⟨fun a => H (eV.symm a), fun a => windingColor (lv a), fun _ => 1, fun a => ?_,
      fun i => ?_, fun e => ⟨?_, ?_, ?_⟩⟩
    · obtain ⟨s0, s12, adj, sum⟩ := windingFive (lv a)
      exact ⟨s0, s12, fun j hj => adj ⟨j, hj⟩, sum.trans (congrArg (fun t => 6 * t) (hlv a))⟩
    · show H (eV.symm (eV (loc 3 i))) - H (eV.symm (eV vs)) = d i
      rw [eV.symm_apply_apply, eV.symm_apply_apply, hP i, hd i]
    · show (1 : Fin 3) ≠ windingColor (lv _) 12
      rw [e12]
      exact ne1
    · show (1 : Fin 3) ≠ windingColor (lv _) 12
      rw [e12]
      exact ne1
    · have h1 := hL (eE.symm e)
      simp only [Equiv.symm_apply_apply]
      exact h1

private theorem final : (∀ k : Nat, let V := Fin k
  let W := V → Bool
  let Z := V → Int
  ∃ n q : Nat, n ≤ 64*(k+1)*(2^k+1) ∧ q ≤ 64*(k+1)*(2^k+1) ∧
    ∃ (s : Fin n) (port hidden : V → Fin n) (u v : Fin q → Fin n)
        (kind : Fin q → Fin 4) (tag : Fin q → Option W) (group : Fin n → Fin (k+1)),
      Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
      (∀ i, group (port i) = 0 ∧ (group (hidden i)).val = i.val+1) ∧
      (∀ w, ∃! e, tag e = some w) ∧ (∀ e w, tag e = some w → kind e = 3) ∧
      let join := fun a b : Fin n => ∃ e, 2 ≤ (kind e).val ∧
        ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
      (∀ a b, Relation.ReflTransGen join a b ↔ group a = group b) ∧
      ∀ release : W → Bool,
        let physical := fun (d : Z) =>
          ∃ (h : Fin n → Int) (f : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
            (∀ a, f a 0 = 0 ∧ f a 12 = 0 ∧ (∀ j < 12, f a j ≠ f a (j+1)) ∧
              (∑ j ∈ Finset.range 12, if ((f a j).val+1) % 3 = (f a (j+1)).val then (1 : Int) else -1) =
                6*h a) ∧ (∀ i, h (port i)-h s = d i) ∧
            ∀ e, mid e ≠ f (u e) 12 ∧ mid e ≠ f (v e) 12 ∧
              let x := h (v e)-h (u e)
              if kind e = 0 then x.natAbs ≤ 1 else if kind e = 1 then x=0 ∨ x=1 else
              if kind e = 2 then x.natAbs=1 else x=1 ∨ (x = -1 ∧ (tag e).elim false release = true)
        (∀ d, physical d ↔ ∃ w : W, release w = true ∧ ∀ i, d i = (if w i then 4 else 0)) ∧
        ∀ B : Nat,
          (∃ piece : Fin B → Z → Prop,
            (∀ j x y z, piece j x → piece j y → (∀ i, 2*z i=x i+y i) → piece j z) ∧
            ∀ z, physical (fun i => 2*z i) ↔ ∃ j, piece j z) ↔
          (Finset.univ.filter (fun w : W => release w = true)).card ≤ B) := by
  intro k
  dsimp only
  obtain ⟨eV⟩ : Nonempty (Vertex k ≃ Fin (Fintype.card (Vertex k))) := ⟨Fintype.equivFin _⟩
  obtain ⟨eE⟩ : Nonempty (Edge k ≃ Fin (Fintype.card (Edge k))) := ⟨Fintype.equivFin _⟩
  refine ⟨Fintype.card (Vertex k), Fintype.card (Edge k), cardV k, cardE k,
    eV vs, fun i => eV (loc 3 i), fun i => eV (loc 0 i),
    fun e => eV (ed (eE.symm e)).1, fun e => eV (ed (eE.symm e)).2.1,
    fun e => (ed (eE.symm e)).2.2.1, fun e => (ed (eE.symm e)).2.2.2,
    fun a => grp (eV.symm a), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h1 := eV.injective h
    simpa [loc] using h1
  · intro i h
    have h1 := eV.injective h
    simp [loc, vs] at h1
  · show grp (eV.symm (eV vs)) = 0
    rw [eV.symm_apply_apply]
    rfl
  · intro i
    show grp (eV.symm (eV (loc 3 i))) = 0 ∧ (grp (eV.symm (eV (loc 0 i)))).val = i.val + 1
    rw [eV.symm_apply_apply, eV.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  · intro w
    refine ⟨eE (.inr (.inr (.inr (.inr (.inr (.inr (.inr w))))))), ?_, ?_⟩
    · show (ed (eE.symm (eE _))).2.2.2 = some w
      rw [eE.symm_apply_apply]
      rfl
    · intro e he
      have h1 := (tagExact _ w).1 he
      rw [← h1, eE.apply_symm_apply]
  · intro e w he
    have h1 := (tagExact _ w).1 he
    show (ed (eE.symm e)).2.2.1 = 3
    rw [h1]
    rfl
  · intro a b
    refine (rtg_transport eV Join _ (fun a b => ?_) a b).trans (connectedExactly _ _)
    constructor
    · rintro ⟨e, hk, h⟩
      refine ⟨eE.symm e, hk, ?_⟩
      simpa only [eV.apply_eq_iff_eq] using h
    · rintro ⟨x, hk, h⟩
      refine ⟨eE x, ?_, ?_⟩
      · beta_reduce
        rw [eE.symm_apply_apply]
        exact hk
      · beta_reduce
        rw [eE.symm_apply_apply]
        simpa only [eV.apply_eq_iff_eq] using h
  · intro release
    have phys := physIff eV eE release
    exact ⟨phys, fun B => part2 release _ phys B⟩

end PEqualNP.Outside.L_lib_2757

theorem PEqualNP.Outside.L_lib_2757 : (∀ k : Nat, let V := Fin k
  let W := V → Bool
  let Z := V → Int
  ∃ n q : Nat, n ≤ 64*(k+1)*(2^k+1) ∧ q ≤ 64*(k+1)*(2^k+1) ∧
    ∃ (s : Fin n) (port hidden : V → Fin n) (u v : Fin q → Fin n)
        (kind : Fin q → Fin 4) (tag : Fin q → Option W) (group : Fin n → Fin (k+1)),
      Function.Injective port ∧ (∀ i, port i ≠ s) ∧ group s = 0 ∧
      (∀ i, group (port i) = 0 ∧ (group (hidden i)).val = i.val+1) ∧
      (∀ w, ∃! e, tag e = some w) ∧ (∀ e w, tag e = some w → kind e = 3) ∧
      let join := fun a b : Fin n => ∃ e, 2 ≤ (kind e).val ∧
        ((u e=a ∧ v e=b) ∨ (u e=b ∧ v e=a))
      (∀ a b, Relation.ReflTransGen join a b ↔ group a = group b) ∧
      ∀ release : W → Bool,
        let physical := fun (d : Z) =>
          ∃ (h : Fin n → Int) (f : Fin n → Nat → Fin 3) (mid : Fin q → Fin 3),
            (∀ a, f a 0 = 0 ∧ f a 12 = 0 ∧ (∀ j < 12, f a j ≠ f a (j+1)) ∧
              (∑ j ∈ Finset.range 12, if ((f a j).val+1) % 3 = (f a (j+1)).val then (1 : Int) else -1) =
                6*h a) ∧ (∀ i, h (port i)-h s = d i) ∧
            ∀ e, mid e ≠ f (u e) 12 ∧ mid e ≠ f (v e) 12 ∧
              let x := h (v e)-h (u e)
              if kind e = 0 then x.natAbs ≤ 1 else if kind e = 1 then x=0 ∨ x=1 else
              if kind e = 2 then x.natAbs=1 else x=1 ∨ (x = -1 ∧ (tag e).elim false release = true)
        (∀ d, physical d ↔ ∃ w : W, release w = true ∧ ∀ i, d i = (if w i then 4 else 0)) ∧
        ∀ B : Nat,
          (∃ piece : Fin B → Z → Prop,
            (∀ j x y z, piece j x → piece j y → (∀ i, 2*z i=x i+y i) → piece j z) ∧
            ∀ z, physical (fun i => 2*z i) ↔ ∃ j, piece j z) ↔
          (Finset.univ.filter (fun w : W => release w = true)).card ≤ B) := by
  exact PEqualNP.Outside.L_lib_2757.final
