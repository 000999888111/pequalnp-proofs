import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61224

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

theorem maj_of (a b c t : Bool) (h : (a = t ∧ b = t) ∨ (a = t ∧ c = t) ∨ (b = t ∧ c = t)) :
    maj a b c = t := by
  revert h; cases a <;> cases b <;> cases c <;> cases t <;> decide

theorem pair2 (a1 b1 c1 a2 b2 c2 : Bool) :
    (a1 = maj a1 b1 c1 ∧ a2 = maj a2 b2 c2) ∨ (b1 = maj a1 b1 c1 ∧ b2 = maj a2 b2 c2) ∨
      (c1 = maj a1 b1 c1 ∧ c2 = maj a2 b2 c2) := by
  cases a1 <;> cases b1 <;> cases c1 <;> cases a2 <;> cases b2 <;> cases c2 <;> decide

theorem helly {n : Nat} (hn : 0 < n) (R : (Fin n → Bool) → Prop)
    (hm : ∀ x y z, R x → R y → R z → R (fun i => maj (x i) (y i) (z i)))
    (x : Fin n → Bool) (h2 : ∀ i j, ∃ y, R y ∧ y i = x i ∧ y j = x j) : R x := by
  have claim : ∀ J : Finset (Fin n), ∀ u v, ∃ y, R y ∧ (∀ j ∈ J, y j = x j) ∧
      y u = x u ∧ y v = x v := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro u v
      obtain ⟨y, hy, h1, h2⟩ := h2 u v
      exact ⟨y, hy, fun j hj => absurd hj (Finset.notMem_empty j), h1, h2⟩
    | insert a J _ ih =>
      intro u v
      obtain ⟨w1, hw1, hJ1, hu1, hv1⟩ := ih u v
      obtain ⟨w2, hw2, hJ2, ha2, hu2⟩ := ih a u
      obtain ⟨w3, hw3, hJ3, ha3, hv3⟩ := ih a v
      refine ⟨fun i => maj (w1 i) (w2 i) (w3 i), hm _ _ _ hw1 hw2 hw3, ?_, ?_, ?_⟩
      · intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with hj | hj
        · subst hj; exact maj_of _ _ _ _ (Or.inr (Or.inr ⟨ha2, ha3⟩))
        · exact maj_of _ _ _ _ (Or.inl ⟨hJ1 j hj, hJ2 j hj⟩)
      · exact maj_of _ _ _ _ (Or.inl ⟨hu1, hu2⟩)
      · exact maj_of _ _ _ _ (Or.inr (Or.inl ⟨hv1, hv3⟩))
  obtain ⟨y, hy, hJ, _, _⟩ := claim Finset.univ ⟨0, hn⟩ ⟨0, hn⟩
  have : y = x := funext fun j => hJ j (Finset.mem_univ j)
  rw [← this]; exact hy

theorem leaf3 : ∀ p0 p1 p2 : Fin 3, p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 → p0 ≠ 0 → p1 ≠ 1 → p2 ≠ 2 →
    (p1 = 1 + p0 ∧ p2 = 2 + p0) := by decide

theorem tri : ∀ st sf : Fin 3, st ≠ 0 → sf ≠ 0 → sf ≠ st →
    (st = 1 → sf = 2) ∧ (st ≠ 1 → st = 2 ∧ sf = 1) := by decide

theorem fin3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

theorem ne12 : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 := by decide

section Main

variable {n : Nat} (E : (Fin n → Bool) → Option (Fin n × Bool) × Fin 3 → Fin 3)
  (hE0 : ∀ x a, E x (none, a) = a)
  (hE1 : ∀ x i b a, x i = b → E x (some (i, b), a) = a + 1)
  (hE2 : ∀ x i b a, x i ≠ b → E x (some (i, b), a) = a + 2)

include hE0 hE1 hE2 in
theorem decode (G : SimpleGraph (Option (Fin n × Bool) × Fin 3))
    (hb1 : ∀ (i : Option (Fin n × Bool)) (a b : Fin 3), a ≠ b → G.Adj (i, a) (i, b))
    (hb2 : ∀ (u : Fin n × Bool) (a : Fin 3), G.Adj (none, a) (some u, a))
    (hb3 : ∀ i : Fin n, G.Adj (some (i, false), 0) (some (i, true), 0))
    (c : Option (Fin n × Bool) × Fin 3 → Fin 3) (hc0 : ∀ a, c (none, a) = a)
    (hc : ∀ p q, G.Adj p q → c p ≠ c q) : ∃ x, c = E x := by
  have fx : ∀ u a, c (some u, a) ≠ a := by
    intro u a h
    have := hc _ _ (hb2 u a)
    rw [hc0] at this
    exact this h.symm
  have shift : ∀ u a, c (some u, a) = a + c (some u, 0) := by
    intro u a
    obtain ⟨e1, e2⟩ := leaf3 _ _ _ (hc _ _ (hb1 (some u) 0 1 (by decide)))
      (hc _ _ (hb1 (some u) 0 2 (by decide))) (hc _ _ (hb1 (some u) 1 2 (by decide)))
      (fx u 0) (fx u 1) (fx u 2)
    rcases fin3 a with rfl | rfl | rfl
    · exact (zero_add _).symm
    · exact e1
    · exact e2
  obtain ⟨x, hx⟩ : ∃ x : Fin n → Bool, ∀ i, x i = decide (c (some (i, true), 0) = 1) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨x, ?_⟩
  funext v
  rcases v with ⟨_ | ⟨i, b⟩, a⟩
  · rw [hE0, hc0]
  · rw [shift (i, b) a]
    obtain ⟨t1, t2⟩ := tri _ _ (fx (i, true) 0) (fx (i, false) 0) (hc _ _ (hb3 i))
    by_cases h : x i = b
    · rw [hE1 _ _ _ _ h]
      congr 1
      cases b
      · by_cases h1 : c (some (i, true), 0) = 1
        · rw [hx, decide_eq_false_iff_not] at h; exact absurd h1 h
        · exact (t2 h1).2
      · rw [hx, decide_eq_true_iff] at h; exact h
    · rw [hE2 _ _ _ _ h]
      congr 1
      cases b
      · rw [hx, decide_eq_false_iff_not, not_not] at h; exact t1 h
      · rw [hx, decide_eq_true_iff] at h; exact (t2 h).1

include hE0 hE1 hE2 in
theorem enc_inj (x y : Fin n → Bool) (h : E x = E y) : x = y := by
  funext i
  by_contra hne
  have e := congrFun h (some (i, true), 0)
  by_cases hx : x i = true
  · have hy : y i ≠ true := fun hy => hne (hx.trans hy.symm)
    rw [hE1 _ _ _ _ hx, hE2 _ _ _ _ hy] at e
    exact absurd e (by decide)
  · have hy : y i = true := by
      cases hxi : x i <;> cases hyi : y i <;> simp_all
    rw [hE2 _ _ _ _ hx, hE1 _ _ _ _ hy] at e
    exact absurd e (by decide)

include hE0 hE1 hE2 in
theorem loc (hn : 0 < n) (w w' : Fin n → Bool) (p : Option (Fin n × Bool) × Fin 3)
    (h : w (p.1.elim ⟨0, hn⟩ (fun ib => ib.1)) = w' (p.1.elim ⟨0, hn⟩ (fun ib => ib.1))) :
    E w p = E w' p := by
  rcases p with ⟨_ | ⟨i, b⟩, a⟩
  · rw [hE0, hE0]
  · change w i = w' i at h
    by_cases hb : w i = b
    · rw [hE1 _ _ _ _ hb, hE1 _ _ _ _ (h ▸ hb)]
    · rw [hE2 _ _ _ _ hb, hE2 _ _ _ _ (h ▸ hb)]

include hE0 hE1 hE2 in
theorem enc_base (y : Fin n → Bool) :
    (∀ (i : Option (Fin n × Bool)) (a b : Fin 3), a ≠ b → E y (i, a) ≠ E y (i, b)) ∧
    (∀ (u : Fin n × Bool) (a : Fin 3), E y (none, a) ≠ E y (some u, a)) ∧
    (∀ i : Fin n, E y (some (i, false), 0) ≠ E y (some (i, true), 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i a b hab
    rcases i with _ | ⟨j, bb⟩
    · rw [hE0, hE0]; exact hab
    · by_cases h : y j = bb
      · rw [hE1 _ _ _ _ h, hE1 _ _ _ _ h]; exact fun e => hab (add_right_cancel e)
      · rw [hE2 _ _ _ _ h, hE2 _ _ _ _ h]; exact fun e => hab (add_right_cancel e)
  · intro ⟨j, bb⟩ a
    rw [hE0]
    by_cases h : y j = bb
    · rw [hE1 _ _ _ _ h]; exact (ne12 a).1
    · rw [hE2 _ _ _ _ h]; exact (ne12 a).2
  · intro i
    cases hyi : y i
    · rw [hE1 _ _ _ _ hyi, hE2 _ _ _ _ (by rw [hyi]; decide)]; decide
    · rw [hE2 _ _ _ _ (by rw [hyi]; decide), hE1 _ _ _ _ hyi]; decide

end Main

section Main2

variable {n : Nat} (E : (Fin n → Bool) → Option (Fin n × Bool) × Fin 3 → Fin 3)
  (hE0 : ∀ x a, E x (none, a) = a)
  (hE1 : ∀ x i b a, x i = b → E x (some (i, b), a) = a + 1)
  (hE2 : ∀ x i b a, x i ≠ b → E x (some (i, b), a) = a + 2)

include hE0 hE1 hE2 in
theorem main (hn : 0 < n) (R : (Fin n → Bool) → Prop) :
    (∀ x y z, R x → R y → R z → R (fun i => maj (x i) (y i) (z i))) ↔
    ∃ G : SimpleGraph (Option (Fin n × Bool) × Fin 3),
      ((∀ (i : Option (Fin n × Bool)) (a b : Fin 3), a ≠ b → G.Adj (i, a) (i, b)) ∧
      (∀ (u : Fin n × Bool) (a : Fin 3), G.Adj (none, a) (some u, a)) ∧
      (∀ i : Fin n, G.Adj (some (i, false), 0) (some (i, true), 0))) ∧
      (∀ x, R x ↔ ((∀ a : Fin 3, E x (none, a) = a) ∧ ∀ p q, G.Adj p q → E x p ≠ E x q)) ∧
      (∀ c, ((∀ a : Fin 3, c (none, a) = a) ∧ ∀ p q, G.Adj p q → c p ≠ c q) →
        ∃! x, R x ∧ c = E x) := by
  constructor
  · intro hm
    let G : SimpleGraph (Option (Fin n × Bool) × Fin 3) :=
      SimpleGraph.fromRel (fun p q => ∀ y, R y → E y p ≠ E y q)
    have hG : ∀ p q, G.Adj p q ↔ p ≠ q ∧ ∀ y, R y → E y p ≠ E y q := by
      intro p q
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hne, h | h⟩
        · exact ⟨hne, h⟩
        · exact ⟨hne, fun y hy e => h y hy e.symm⟩
      · rintro ⟨hne, h⟩
        exact ⟨hne, Or.inl h⟩
    have hb1 : ∀ (i : Option (Fin n × Bool)) (a b : Fin 3), a ≠ b → G.Adj (i, a) (i, b) := by
      intro i a b hab
      rw [hG]
      exact ⟨fun e => hab (congrArg Prod.snd e),
        fun y _ => (enc_base E hE0 hE1 hE2 y).1 i a b hab⟩
    have hb2 : ∀ (u : Fin n × Bool) (a : Fin 3), G.Adj (none, a) (some u, a) := by
      intro u a
      rw [hG]
      exact ⟨fun e => by simp at e,
        fun y _ => (enc_base E hE0 hE1 hE2 y).2.1 u a⟩
    have hb3 : ∀ i : Fin n, G.Adj (some (i, false), 0) (some (i, true), 0) := by
      intro i
      rw [hG]
      refine ⟨fun e => ?_, fun y _ => (enc_base E hE0 hE1 hE2 y).2.2 i⟩
      have := congrArg (fun p => p.1.elim false (fun ib => ib.2)) e
      exact Bool.false_ne_true this
    have h2 : ∀ x, R x ↔ ((∀ a : Fin 3, E x (none, a) = a) ∧
        ∀ p q, G.Adj p q → E x p ≠ E x q) := by
      intro x
      constructor
      · intro hx
        exact ⟨hE0 x, fun p q hpq => ((hG p q).1 hpq).2 x hx⟩
      · rintro ⟨_, hx⟩
        by_contra hnx
        have hnot : ¬ ∀ i j, ∃ y, R y ∧ y i = x i ∧ y j = x j :=
          fun h => hnx (helly hn R hm x h)
        push Not at hnot
        obtain ⟨i, j, hij⟩ := hnot
        have hadj : G.Adj (some (i, x i), 0) (some (j, !x j), 2) := by
          rw [hG]
          refine ⟨fun e => absurd (congrArg Prod.snd e) (by decide : (0 : Fin 3) ≠ 2), ?_⟩
          intro y hy
          by_cases hyi : y i = x i
          · have hyj : y j = !x j := by
              have := hij y hy hyi
              revert this; cases y j <;> cases x j <;> decide
            rw [hE1 _ _ _ _ hyi, hE1 _ _ _ _ hyj]; decide
          · rw [hE2 _ _ _ _ hyi]
            by_cases hyj : y j = !x j
            · rw [hE1 _ _ _ _ hyj]; decide
            · rw [hE2 _ _ _ _ hyj]; decide
        have hxj : x j ≠ !x j := by cases x j <;> decide
        have := hx _ _ hadj
        rw [hE1 _ _ _ _ rfl, hE2 _ _ _ _ hxj] at this
        exact this (by decide)
    refine ⟨G, ⟨hb1, hb2, hb3⟩, h2, ?_⟩
    rintro c ⟨hc0, hc⟩
    obtain ⟨x, rfl⟩ := decode E hE0 hE1 hE2 G hb1 hb2 hb3 c hc0 hc
    refine ⟨x, ⟨(h2 x).2 ⟨hc0, hc⟩, rfl⟩, ?_⟩
    rintro y ⟨_, hy⟩
    exact (enc_inj E hE0 hE1 hE2 _ _ hy).symm
  · rintro ⟨G, _, h2, _⟩ x y z hx hy hz
    rw [h2] at hx hy hz ⊢
    refine ⟨hE0 _, ?_⟩
    intro p q hpq
    have key := pair2 (x (p.1.elim ⟨0, hn⟩ (fun ib => ib.1))) (y (p.1.elim ⟨0, hn⟩ (fun ib => ib.1)))
      (z (p.1.elim ⟨0, hn⟩ (fun ib => ib.1))) (x (q.1.elim ⟨0, hn⟩ (fun ib => ib.1)))
      (y (q.1.elim ⟨0, hn⟩ (fun ib => ib.1))) (z (q.1.elim ⟨0, hn⟩ (fun ib => ib.1)))
    rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [loc E hE0 hE1 hE2 hn _ x p k1.symm, loc E hE0 hE1 hE2 hn _ x q k2.symm]
      exact hx.2 p q hpq
    · rw [loc E hE0 hE1 hE2 hn _ y p k1.symm, loc E hE0 hE1 hE2 hn _ y q k2.symm]
      exact hy.2 p q hpq
    · rw [loc E hE0 hE1 hE2 hn _ z p k1.symm, loc E hE0 hE1 hE2 hn _ z q k2.symm]
      exact hz.2 p q hpq

end Main2

end PEqualNP.Outside.L_meta_61224

theorem PEqualNP.Outside.L_meta_61224 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n → ∀ R : (Fin n → Bool) → Prop,
  let T := Option (Fin n × Bool)
  let V := T × Fin 3
  let enc := fun (x : Fin n → Bool) (v : V) =>
    v.1.elim v.2 (fun ib => v.2 + (if x ib.1 = ib.2 then 1 else 2))
  let maj := fun (a b c : Bool) => (a && b) || (a && c) || (b && c)
  let base := fun (G : SimpleGraph V) =>
    (∀ (i : T) (a b : Fin 3), a ≠ b → G.Adj (i,a) (i,b)) ∧
    (∀ (u : Fin n × Bool) (a : Fin 3), G.Adj (none,a) (some u,a)) ∧
    (∀ i : Fin n, G.Adj (some (i,false),0) (some (i,true),0))
  let normal := fun (G : SimpleGraph V) (c : V → Fin 3) =>
    (∀ a : Fin 3, c (none,a) = a) ∧ ∀ x y, G.Adj x y → c x ≠ c y
  (∀ x y z, R x → R y → R z → R (fun i => maj (x i) (y i) (z i))) ↔
    ∃ G : SimpleGraph V, base G ∧
      (∀ x, R x ↔ normal G (enc x)) ∧
      (∀ c, normal G c → ∃! x, R x ∧ c = enc x)) := by
  intro n hn R T V enc maj base normal
  exact PEqualNP.Outside.L_meta_61224.main enc (fun x a => rfl)
    (fun x i b a h => congrArg (a + ·) (if_pos h)) (fun x i b a h => congrArg (a + ·) (if_neg h)) hn R
