import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3216_aux

theorem p1_const_of_reachable {V : Type*} {G : SimpleGraph V} (D : V → Bool)
    (hD : ∀ a b, G.Adj a b → D a = D b) {a b : V} (hr : G.Reachable a b) : D a = D b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hD _ _ hadj).trans ih

theorem p1_order {n h : Nat} (J : SimpleGraph (Fin n ⊕ Fin h)) :
    ∃ pos : Fin n ≃ Fin n, ∀ (t : Nat) (u1 w1 u2 w2 : Fin n),
      (pos u1).val < t → t ≤ (pos w1).val → J.Reachable (Sum.inl u1) (Sum.inl w1) →
      (pos u2).val < t → t ≤ (pos w2).val → J.Reachable (Sum.inl u2) (Sum.inl w2) →
      J.Reachable (Sum.inl u1) (Sum.inl u2) := by
  classical
  let m : Fin n → Fin n := fun v =>
    (Finset.univ.filter (fun u => J.Reachable (Sum.inl u) (Sum.inl v))).min' ⟨v, by simp⟩
  have hm1 : ∀ v, J.Reachable (Sum.inl (m v)) (Sum.inl v) := by
    intro v
    have := Finset.min'_mem
      (Finset.univ.filter (fun u => J.Reachable (Sum.inl u) (Sum.inl v))) ⟨v, by simp⟩
    simpa using this
  have hm2 : ∀ u v, J.Reachable (Sum.inl u) (Sum.inl v) → m u ≤ m v := by
    intro u v huv
    apply Finset.min'_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hm1 v).trans huv.symm
  have hm3 : ∀ u v, J.Reachable (Sum.inl u) (Sum.inl v) → m u = m v :=
    fun u v huv => le_antisymm (hm2 u v huv) (hm2 v u huv.symm)
  have hmono : Monotone (m ∘ Tuple.sort m) := Tuple.monotone_sort m
  refine ⟨(Tuple.sort m).symm, ?_⟩
  intro t u1 w1 u2 w2 h1 h2 h3 h4 h5 h6
  have key : ∀ a b : Fin n, ((Tuple.sort m).symm a).val < ((Tuple.sort m).symm b).val →
      m a ≤ m b := by
    intro a b hab
    have := hmono (le_of_lt (show (Tuple.sort m).symm a < (Tuple.sort m).symm b from hab))
    simpa using this
  have e1 : m u1 ≤ m u2 := (key u1 w2 (by omega)).trans (hm3 _ _ h6).ge
  have e2 : m u2 ≤ m u1 := (key u2 w1 (by omega)).trans (hm3 _ _ h3).ge
  have e : m u1 = m u2 := le_antisymm e1 e2
  have r1 := hm1 u1
  have r2 := hm1 u2
  rw [e] at r1
  exact r1.symm.trans r2

theorem p1_center {n h : Nat} (hn : 0 < n) (J : SimpleGraph (Fin n ⊕ Fin h))
    (pos : Fin n ≃ Fin n) (t : Nat)
    (hpos : ∀ (u1 w1 u2 w2 : Fin n),
      (pos u1).val < t → t ≤ (pos w1).val → J.Reachable (Sum.inl u1) (Sum.inl w1) →
      (pos u2).val < t → t ≤ (pos w2).val → J.Reachable (Sum.inl u2) (Sum.inl w2) →
      J.Reachable (Sum.inl u1) (Sum.inl u2)) :
    ∃ c : Fin n ⊕ Fin h, ∀ u v : Fin n, (pos u).val < t → ¬ (pos v).val < t →
      J.Reachable (Sum.inl u) (Sum.inl v) → J.Reachable (Sum.inl v) c := by
  by_cases hex : ∃ u v : Fin n, (pos u).val < t ∧ ¬ (pos v).val < t ∧
      J.Reachable (Sum.inl u) (Sum.inl v)
  · obtain ⟨u0, v0, h1, h2, h3⟩ := hex
    refine ⟨Sum.inl v0, fun u v hu hv huv => ?_⟩
    have := hpos u v u0 v0 hu (Nat.le_of_not_lt hv) huv h1 (Nat.le_of_not_lt h2) h3
    exact huv.symm.trans (this.trans h3)
  · exact ⟨Sum.inl ⟨0, hn⟩, fun u v hu hv huv => absurd ⟨u, v, hu, hv, huv⟩ hex⟩

theorem p1_transfer {k n h : Nat} (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h))
    (P : Fin n → Prop) (c : Fin n ⊕ Fin h)
    (hc : ∀ u v : Fin n, P u → ¬ P v → J.Reachable (Sum.inl u) (Sum.inl v) →
      J.Reachable (Sum.inl v) c)
    (x x' y : Fin n → Bool) (φ : Fin k → Bool)
    (f1 : Fin n ⊕ Fin h → Bool) (hf1 : ∀ a b, J.Adj a b → f1 a ≠ f1 b)
    (hf1x : ∀ v, P v → f1 (Sum.inl v) = Bool.xor (x v) (φ (g v))) (hf1c : f1 c = false)
    (f1' : Fin n ⊕ Fin h → Bool) (hf1' : ∀ a b, J.Adj a b → f1' a ≠ f1' b)
    (hf1'x : ∀ v, P v → f1' (Sum.inl v) = Bool.xor (x' v) (φ (g v))) (hf1'c : f1' c = false)
    (ψ : Fin k → Bool) (f2 : Fin n ⊕ Fin h → Bool) (hf2 : ∀ a b, J.Adj a b → f2 a ≠ f2 b)
    (hf2P : ∀ v, P v → f2 (Sum.inl v) = Bool.xor (x v) (ψ (g v)))
    (hf2N : ∀ v, ¬ P v → f2 (Sum.inl v) = Bool.xor (y v) (ψ (g v))) :
    ∃ F : Fin n ⊕ Fin h → Bool,
      (∀ v, P v → F (Sum.inl v) = Bool.xor (x' v) (ψ (g v))) ∧
      (∀ v, ¬ P v → F (Sum.inl v) = Bool.xor (y v) (ψ (g v))) ∧
      ∀ a b, J.Adj a b → F a ≠ F b := by
  classical
  let Q : Fin n ⊕ Fin h → Prop := fun w => ∃ u, P u ∧ J.Reachable (Sum.inl u) w
  let D : Fin n ⊕ Fin h → Bool := fun w => Bool.xor (f1 w) (f1' w)
  have hD : ∀ a b, J.Adj a b → D a = D b := by
    intro a b hab
    have e1 := hf1 a b hab
    have e2 := hf1' a b hab
    simp only [D]
    revert e1 e2
    cases f1 a <;> cases f1 b <;> cases f1' a <;> cases f1' b <;> simp
  have hDc : D c = false := by simp [D, hf1c, hf1'c]
  refine ⟨fun w => if Q w then Bool.xor (D w) (f2 w) else f2 w, ?_, ?_, ?_⟩
  · intro v hv
    have hq : Q (Sum.inl v) := ⟨v, hv, SimpleGraph.Reachable.refl _⟩
    simp only [ite_eq_left hq, D, hf1x v hv, hf1'x v hv, hf2P v hv]
    cases x v <;> cases x' v <;> cases φ (g v) <;> cases ψ (g v) <;> rfl
  · intro v hv
    by_cases hq : Q (Sum.inl v)
    · have hq' := hq
      obtain ⟨u, hu, hr⟩ := hq'
      have hrc := hc u v hu hv hr
      have hDv : D (Sum.inl v) = false := (p1_const_of_reachable D hD hrc).trans hDc
      simp only [ite_eq_left hq, hDv, hf2N v hv]
      cases y v <;> cases ψ (g v) <;> rfl
    · simp only [ite_eq_right hq, hf2N v hv]
  · intro a b hab
    have hQ : Q a ↔ Q b :=
      ⟨fun ⟨u, hu, hr⟩ => ⟨u, hu, hr.trans hab.reachable⟩,
       fun ⟨u, hu, hr⟩ => ⟨u, hu, hr.trans hab.symm.reachable⟩⟩
    have e := hD a b hab
    have e2 := hf2 a b hab
    by_cases hqa : Q a
    · have hqb := hQ.mp hqa
      simp only [ite_eq_left hqa, ite_eq_left hqb]
      rw [e]
      revert e2
      cases D b <;> cases f2 a <;> cases f2 b <;> simp
    · have hqb : ¬ Q b := fun hb => hqa (hQ.mpr hb)
      simp only [ite_eq_right hqa, ite_eq_right hqb]
      exact e2

theorem p1_card {k : Nat} {α β : Type*} [Nonempty α] (R : α → β)
    (Rep : α → Option (Fin k → Bool) → Prop)
    (hex : ∀ x, ∃ o, Rep x o) (hwd : ∀ x x' o, Rep x o → Rep x' o → R x = R x') :
    (Set.range R).ncard ≤ 2 ^ k + 1 := by
  classical
  choose O hO using hex
  let Φ : Option (Fin k → Bool) → β := fun o =>
    if hx : ∃ x, O x = o then R hx.choose else R (Classical.arbitrary α)
  have hsub : Set.range R ⊆ Set.range Φ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨O x, ?_⟩
    have hx : ∃ x', O x' = O x := ⟨x, rfl⟩
    simp only [Φ, dite_eq_left hx]
    have h1 := hO hx.choose
    rw [hx.choose_spec] at h1
    exact hwd _ _ (O x) h1 (hO x)
  calc (Set.range R).ncard ≤ (Set.range Φ).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range Φ)
    _ = (Φ '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Option (Fin k → Bool))).ncard := Set.ncard_image_le Set.finite_univ
    _ = 2 ^ k + 1 := by simp [Nat.card_eq_fintype_card]

theorem part1 (k : Nat) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ n h : Nat, ∀ (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h)),
    let accept := fun x : Fin n → Bool =>
      ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
        (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
        ∀ u v, J.Adj u v → f u ≠ f v
    ∃ pos : Fin n ≃ Fin n, ∀ t : Nat,
      (Set.range (fun x : Fin n → Bool => fun y : Fin n → Bool =>
        decide (accept (fun v => if (pos v).val < t then x v else y v)))).ncard ≤ 2^k + 1) := by
  intro n h g J accept
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  obtain ⟨pos, hpos⟩ := p1_order J
  refine ⟨pos, fun t => ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    apply p1_card (Rep := fun _ o => o = none)
    · intro x
      exact ⟨none, rfl⟩
    · intro x x' o _ _
      rw [Subsingleton.elim x x']
  · obtain ⟨c, hc⟩ := p1_center hn J pos t (hpos t)
    let InS : (Fin n → Bool) → (Fin k → Bool) → Prop := fun x φ =>
      ∃ f : Fin n ⊕ Fin h → Bool, (∀ a b, J.Adj a b → f a ≠ f b) ∧
        (∀ v, (pos v).val < t → f (Sum.inl v) = Bool.xor (x v) (φ (g v))) ∧ f c = false
    have hnorm : ∀ x y : Fin n → Bool,
        accept (fun v => if (pos v).val < t then x v else y v) → ∃ φ, InS x φ := by
      intro x y hacc
      obtain ⟨ψ, f2, hf2x, hf2⟩ := hacc
      by_cases hc2 : f2 c = false
      · exact ⟨ψ, f2, hf2, fun v hv => by simp only [hf2x v, ite_eq_left hv], hc2⟩
      · refine ⟨fun i => !ψ i, fun w => !f2 w, ?_, ?_, ?_⟩
        · intro a b hab hEq
          exact hf2 a b hab (by simpa using congrArg (fun z => !z) hEq)
        · intro v hv
          simp only [hf2x v, ite_eq_left hv]
          cases x v <;> cases ψ (g v) <;> rfl
        · simpa using hc2
    have htr : ∀ (x x' y : Fin n → Bool) (φ : Fin k → Bool), InS x φ → InS x' φ →
        accept (fun v => if (pos v).val < t then x v else y v) →
        accept (fun v => if (pos v).val < t then x' v else y v) := by
      intro x x' y φ hx hx' hacc
      obtain ⟨f1, hf1, hf1x, hf1c⟩ := hx
      obtain ⟨f1', hf1', hf1'x, hf1'c⟩ := hx'
      obtain ⟨ψ, f2, hf2x, hf2⟩ := hacc
      obtain ⟨F, hFP, hFN, hF⟩ := p1_transfer g J (fun v => (pos v).val < t) c hc
        x x' y φ f1 hf1 hf1x hf1c f1' hf1' hf1'x hf1'c ψ f2 hf2
        (fun v hv => by simp only [hf2x v, ite_eq_left hv])
        (fun v hv => by simp only [hf2x v, ite_eq_right hv])
      refine ⟨ψ, F, fun v => ?_, hF⟩
      by_cases hv : (pos v).val < t
      · simp only [ite_eq_left hv]
        exact hFP v hv
      · simp only [ite_eq_right hv]
        exact hFN v hv
    apply p1_card (Rep := fun x o => o.elim (∀ φ, ¬ InS x φ) (fun φ => InS x φ))
    · intro x
      by_cases hx : ∃ φ, InS x φ
      · obtain ⟨φ, hφ⟩ := hx
        exact ⟨some φ, hφ⟩
      · exact ⟨none, fun φ hφ => hx ⟨φ, hφ⟩⟩
    · intro x x' o hx hx'
      funext y
      rw [decide_eq_decide]
      cases o with
      | none =>
        exact ⟨fun ha => absurd (hnorm x y ha) (fun ⟨φ, hφ⟩ => hx φ hφ),
          fun ha => absurd (hnorm x' y ha) (fun ⟨φ, hφ⟩ => hx' φ hφ)⟩
      | some φ =>
        exact ⟨htr x x' y φ hx hx', htr x' x y φ hx' hx⟩

open Finset

def p2_ev {k q : ℕ} (Q : Fin k ⊕ Fin q → Bool) (c : Fin k × Fin q) : Bool :=
  Bool.xor (Q (Sum.inl c.1)) (Q (Sum.inr c.2))

def p2_D {W : Type*} (Q P : W → Bool) (u v : W) : Prop :=
  Bool.xor (Q u) (Q v) = Bool.xor (P u) (P v)

theorem p2_D_symm {W : Type*} {Q P : W → Bool} {u v : W} (h : p2_D Q P u v) :
    p2_D Q P v u := by
  have key : ∀ a b c d : Bool, Bool.xor a b = Bool.xor c d → Bool.xor b a = Bool.xor d c := by
    decide
  exact key _ _ _ _ h

theorem p2_D_trans {W : Type*} {Q P : W → Bool} {u v w : W} (h1 : p2_D Q P u v)
    (h2 : p2_D Q P v w) : p2_D Q P u w := by
  have key : ∀ a b c d e f : Bool, Bool.xor a b = Bool.xor d e → Bool.xor b c = Bool.xor e f →
      Bool.xor a c = Bool.xor d f := by decide
  exact key _ _ _ _ _ _ h1 h2

theorem p2_D_final {W : Type*} {Q P P' : W → Bool} {u w : W} (h1 : p2_D Q P' u w)
    (h2 : p2_D Q P u w) : Bool.xor (P u) (P' u) = Bool.xor (P w) (P' w) := by
  have key : ∀ a b c d e f : Bool, Bool.xor a b = Bool.xor c d → Bool.xor a b = Bool.xor e f →
      Bool.xor e c = Bool.xor f d := by decide
  exact key _ _ _ _ _ _ h1 h2

def p2_conn {k q : ℕ} (S : Fin k × Fin q → Prop) (u w : Fin k ⊕ Fin q) : Prop :=
  ∀ Q P : Fin k ⊕ Fin q → Bool,
    (∀ c, S c → p2_D Q P (Sum.inl c.1) (Sum.inr c.2)) → p2_D Q P u w

theorem p2_conn_cell {k q : ℕ} {S : Fin k × Fin q → Prop} {i : Fin k} {j : Fin q}
    (h : S (i, j)) : p2_conn S (Sum.inl i) (Sum.inr j) :=
  fun _ _ hS => hS (i, j) h

theorem p2_conn_symm {k q : ℕ} {S : Fin k × Fin q → Prop} {u w : Fin k ⊕ Fin q}
    (h : p2_conn S u w) : p2_conn S w u :=
  fun Q P hS => p2_D_symm (h Q P hS)

theorem p2_conn_trans {k q : ℕ} {S : Fin k × Fin q → Prop} {u v w : Fin k ⊕ Fin q}
    (h1 : p2_conn S u v) (h2 : p2_conn S v w) : p2_conn S u w :=
  fun Q P hS => p2_D_trans (h1 Q P hS) (h2 Q P hS)

theorem p2_acc (k q : ℕ) (hk : 0 < k) (z : Fin k × Fin q → Bool) :
    (∃ flip : Fin k → Bool, ∀ u v : Fin k × Fin q, u.2 = v.2 → u.1.val + 1 = v.1.val →
        Bool.xor (z u) (flip u.1) ≠ Bool.xor (z v) (flip v.1)) ↔
      ∃ Q : Fin k ⊕ Fin q → Bool, ∀ c, z c = p2_ev Q c := by
  constructor
  · rintro ⟨flip, h⟩
    let w : Fin k × Fin q → Bool := fun c => Bool.xor (z c) (flip c.1)
    let r0 : Fin k := ⟨0, hk⟩
    have claim : ∀ (m : ℕ) (hm : m < k) (j : Fin q),
        w (⟨m, hm⟩, j) = Bool.xor (w (r0, j)) (Nat.bodd m) := by
      intro m
      induction m with
      | zero =>
        intro hm j
        simp only [Nat.bodd_zero, Bool.xor_false]
        rfl
      | succ m ih =>
        intro hm j
        have hne := h (⟨m, by omega⟩, j) (⟨m + 1, hm⟩, j) rfl rfl
        have e1 := ih (by omega) j
        have hw : w (⟨m + 1, hm⟩, j) = !(w (⟨m, by omega⟩, j)) := by
          have key : ∀ a b : Bool, a ≠ b → b = !a := by decide
          exact key _ _ hne
        rw [hw, e1, Nat.bodd_succ]
        have key : ∀ a b : Bool, (!(Bool.xor a b)) = Bool.xor a (!b) := by decide
        exact key _ _
    refine ⟨Sum.elim (fun i => Bool.xor (flip i) (Nat.bodd i.val)) (fun j => w (r0, j)), ?_⟩
    rintro ⟨i, j⟩
    have e := claim i.val i.isLt j
    simp only [p2_ev, Sum.elim_inl, Sum.elim_inr]
    have hzw : z (i, j) = Bool.xor (w (i, j)) (flip i) := by
      show z (i, j) = Bool.xor (Bool.xor (z (i, j)) (flip i)) (flip i)
      have key : ∀ a b : Bool, a = Bool.xor (Bool.xor a b) b := by decide
      exact key _ _
    have e' : w (i, j) = Bool.xor (w (r0, j)) (Nat.bodd i.val) := e
    rw [hzw, e']
    have key : ∀ a b c : Bool, Bool.xor (Bool.xor a b) c = Bool.xor (Bool.xor c b) a := by
      decide
    exact key _ _ _
  · rintro ⟨Q, hQ⟩
    refine ⟨fun i => Bool.xor (Q (Sum.inl i)) (Nat.bodd i.val), ?_⟩
    intro u v huv hv
    rw [hQ u, hQ v]
    simp only [p2_ev]
    rw [← huv, ← hv, Nat.bodd_succ]
    have key : ∀ a b c d : Bool, Bool.xor (Bool.xor a b) (Bool.xor a c) ≠
        Bool.xor (Bool.xor d b) (Bool.xor d (!c)) := by decide
    exact key _ _ _ _

theorem p2_count {X Y ι : Type*} [Fintype ι] [Finite X] (F : X → Y → Bool) (xb : X)
    (xs : ι → X) (ys : ι → Y) (hacc : ∀ i, F (xs i) (ys i) = true)
    (hrej : ∀ i j, i ≠ j → F (xs j) (ys i) = false) (hbad : ∀ y, F xb y = false) :
    Fintype.card ι + 1 ≤ (Set.range F).ncard := by
  classical
  have hinj : Function.Injective fun i => F (xs i) := by
    intro i j hij
    by_contra hne
    have h1 := hrej i j hne
    have h2 := hacc i
    have : F (xs j) (ys i) = F (xs i) (ys i) := by
      have := congrFun hij (ys i)
      exact this.symm
    rw [this, h2] at h1
    exact Bool.noConfusion h1
  have hnot : F xb ∉ univ.image fun i => F (xs i) := by
    intro h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    have := congrFun hi (ys i)
    rw [hacc i, hbad (ys i)] at this
    exact Bool.noConfusion this
  have hsub : (↑(insert (F xb) (univ.image fun i => F (xs i))) : Set (Y → Bool)) ⊆
      Set.range F := by
    intro f hf
    rw [coe_insert, Set.mem_insert_iff] at hf
    rcases hf with rfl | hf
    · exact ⟨xb, rfl⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hf)
      exact ⟨xs i, rfl⟩
  have := Set.ncard_le_ncard hsub (Set.finite_range F)
  rw [Set.ncard_coe_finset, card_insert_of_notMem hnot, card_image_of_injective _ hinj,
    card_univ] at this
  exact this

theorem p2_bad (k q : ℕ) (inA : Fin k × Fin q → Prop) [DecidablePred inA]
    (ht : k + q < Fintype.card {c // inA c})
    (F : (Fin k × Fin q → Bool) → (Fin k × Fin q → Bool) → Bool)
    (hF1 : ∀ x y, F x y = true → ∃ Q : Fin k ⊕ Fin q → Bool,
      ∀ c, (inA c → x c = p2_ev Q c) ∧ (¬ inA c → y c = p2_ev Q c)) :
    ∃ xb, ∀ y, F xb y = false := by
  classical
  by_contra hno
  push Not at hno
  have hsurj : Function.Surjective
      (fun (Q : Fin k ⊕ Fin q → Bool) (c : {c // inA c}) => p2_ev Q c.1) := by
    intro wv
    obtain ⟨y, hy⟩ := hno (fun c => if h : inA c then wv ⟨c, h⟩ else false)
    have hy' : F (fun c => if h : inA c then wv ⟨c, h⟩ else false) y = true := by
      cases h : F (fun c => if h : inA c then wv ⟨c, h⟩ else false) y
      · exact absurd h hy
      · rfl
    obtain ⟨Q, hQ⟩ := hF1 _ _ hy'
    refine ⟨Q, funext fun c => ?_⟩
    have := (hQ c.1).1 c.2
    rw [dif_pos c.2] at this
    exact this.symm
  have hle := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) ht
  exact absurd (lt_of_lt_of_le this hle) (lt_irrefl _)

theorem p2_arith3 (k s g h S1 S2 : ℕ) (hk : 2 ≤ k) (hsum : S1 + S2 = k * s + 1)
    (h1 : S1 ≤ g * (k - 1)) (h2 : 2 * S2 ≤ h * k) (hgh : g + h = s + 2 * k) (hs : 4 * k ≤ s)
    (hg : g ≤ 2 * k) : False := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  have e : k1 + 1 - 1 = k1 := by omega
  rw [e] at h1
  have hh : h = s + 2 * (k1 + 1) - g := by omega
  nlinarith [Nat.mul_le_mul hg (le_refl (k1 + 1)), Nat.mul_le_mul_left (k1 + 1) hs,
    Nat.mul_le_mul_left (k1 + 1) hg]

theorem p2_of_dec {p : Prop} (d : Decidable p) (h : @decide p d = true) : p :=
  of_decide_eq_true h

theorem p2_dec_of {p : Prop} (d : Decidable p) (h : p) : @decide p d = true :=
  decide_eq_true h

theorem p2_comb (k q : ℕ) (hk : 2 ≤ k) (hq : 6 * k ≤ q) (inA : Fin k × Fin q → Prop)
    [DecidablePred inA] (hcard : (univ.filter inA).card = k * (q - 2 * k) + 1) :
    ∃ (U : Finset (Fin k ⊕ Fin q)) (β : Fin k ⊕ Fin q → Fin k ⊕ Fin q),
      k ≤ U.card ∧ (∀ u ∈ U, β u ∉ U) ∧
      ∀ u ∈ U, p2_conn inA u (β u) ∧ p2_conn (fun c => ¬ inA c) u (β u) := by
  classical
  let colA : Fin q → ℕ := fun j => (univ.filter fun i => inA (i, j)).card
  have hsum : ∑ j, colA j = k * (q - 2 * k) + 1 := by
    rw [← hcard, card_filter, Fintype.sum_prod_type_right]
    simp only [colA, card_filter]
  have hcolle : ∀ j, colA j ≤ k := fun j =>
    (card_le_univ _).trans (by rw [Fintype.card_fin])
  have hcolk : ∀ j, colA j = k ↔ ∀ i, inA (i, j) := by
    intro j
    constructor
    · intro h i
      have : (univ.filter fun i => inA (i, j)) = univ :=
        eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h)
      have hi : i ∈ (univ.filter fun i => inA (i, j)) := by rw [this]; exact mem_univ _
      exact (mem_filter.1 hi).2
    · intro h
      show (univ.filter fun i => inA (i, j)).card = k
      rw [filter_true_of_mem (fun i _ => h i), card_univ, Fintype.card_fin]
  have hcol0 : ∀ j, colA j = 0 ↔ ∀ i, ¬ inA (i, j) := by
    intro j
    show (univ.filter fun i => inA (i, j)).card = 0 ↔ _
    rw [card_eq_zero, filter_eq_empty_iff]
    simp
  obtain ⟨s, hs⟩ : ∃ s, q = s + 2 * k := ⟨q - 2 * k, by omega⟩
  have hqs : q - 2 * k = s := by omega
  rw [hqs] at hsum
  have hk0 : 0 < k := by omega
  let r0 : Fin k := ⟨0, hk0⟩
  by_cases hFA : ∃ ja, ∀ i, inA (i, ja)
  · obtain ⟨ja, hja⟩ := hFA
    by_cases hFB : ∃ jb, ∀ i, ¬ inA (i, jb)
    ·
      obtain ⟨jb, hjb⟩ := hFB
      obtain ⟨js, i1, i2, h1, h2⟩ : ∃ js i1 i2, inA (i1, js) ∧ ¬ inA (i2, js) := by
        by_contra hno
        push Not at hno
        have hdvd : k ∣ ∑ j, colA j := by
          apply Finset.dvd_sum
          intro j _
          by_cases hj : ∃ i, inA (i, j)
          · obtain ⟨i1, hi1⟩ := hj
            rw [(hcolk j).2 (fun i2 => hno j i1 i2 hi1)]
          · push Not at hj
            rw [(hcol0 j).2 hj]
            exact dvd_zero k
        rw [hsum] at hdvd
        have h1 : k ∣ 1 := (Nat.dvd_add_right (dvd_mul_right k s)).1 hdvd
        have := Nat.le_of_dvd one_pos h1
        omega
      refine ⟨insert (Sum.inr js) ((univ.erase r0).map Function.Embedding.inl),
        fun _ => Sum.inl r0, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem (by simp), card_map, card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
        omega
      · intro u _ hmem
        rw [mem_insert, mem_map] at hmem
        rcases hmem with h | ⟨i, hi, he⟩
        · exact Sum.inl_ne_inr h
        · have : i = r0 := Sum.inl_injective he
          rw [this] at hi
          exact (mem_erase.1 hi).1 rfl
      · intro u hu
        rw [mem_insert, mem_map] at hu
        rcases hu with rfl | ⟨i, -, rfl⟩
        · refine ⟨?_, ?_⟩
          · exact p2_conn_trans (p2_conn_symm (p2_conn_cell (S := inA) h1))
              (p2_conn_trans (p2_conn_cell (S := inA) (hja i1))
                (p2_conn_symm (p2_conn_cell (S := inA) (hja r0))))
          · exact p2_conn_trans (p2_conn_symm (p2_conn_cell (S := fun c => ¬ inA c) h2))
              (p2_conn_trans (p2_conn_cell (S := fun c => ¬ inA c) (hjb i2))
                (p2_conn_symm (p2_conn_cell (S := fun c => ¬ inA c) (hjb r0))))
        · refine ⟨?_, ?_⟩
          · exact p2_conn_trans (p2_conn_cell (S := inA) (hja i))
              (p2_conn_symm (p2_conn_cell (S := inA) (hja r0)))
          · exact p2_conn_trans (p2_conn_cell (S := fun c => ¬ inA c) (hjb i))
              (p2_conn_symm (p2_conn_cell (S := fun c => ¬ inA c) (hjb r0)))
    ·
      push Not at hFB
      let SB := univ.filter fun j : Fin q => ∃ i, ¬ inA (i, j)
      have hSB : k ≤ SB.card := by
        by_contra hlt
        push Not at hlt
        have hsplit := (sum_filter_add_sum_filter_not univ (fun j : Fin q => ∃ i, ¬ inA (i, j))
          colA).symm
        have hrest : ∑ j ∈ univ.filter (fun j : Fin q => ¬ ∃ i, ¬ inA (i, j)), colA j =
            (univ.filter (fun j : Fin q => ¬ ∃ i, ¬ inA (i, j))).card * k := by
          rw [sum_const_nat]
          intro j hj
          have hj' := (mem_filter.1 hj).2
          push Not at hj'
          exact (hcolk j).2 hj'
        have hcards := card_filter_add_card_filter_not
          (s := (univ : Finset (Fin q))) (fun j : Fin q => ∃ i, ¬ inA (i, j))
        rw [card_univ, Fintype.card_fin] at hcards
        rw [hrest] at hsplit
        have hSBc : SB.card = (univ.filter fun j : Fin q => ∃ i, ¬ inA (i, j)).card := rfl
        rw [hsum] at hsplit
        have : (univ.filter (fun j : Fin q => ¬ ∃ i, ¬ inA (i, j))).card * k ≤ k * s + 1 := by
          omega
        have hc : q - SB.card ≤ (univ.filter (fun j : Fin q => ¬ ∃ i, ¬ inA (i, j))).card := by
          omega
        have : (q - SB.card) * k ≤ k * s + 1 := (Nat.mul_le_mul_right k hc).trans this
        have hq' : q - SB.card ≥ s + k + 1 := by omega
        have : (s + k + 1) * k ≤ k * s + 1 := (Nat.mul_le_mul_right k hq').trans this
        nlinarith
      let β : Fin k ⊕ Fin q → Fin k ⊕ Fin q := Sum.elim Sum.inl fun j =>
        if h : ∃ i, ¬ inA (i, j) then Sum.inl (Classical.choose h) else Sum.inr j
      refine ⟨SB.map Function.Embedding.inr, β, by rw [card_map]; exact hSB, ?_, ?_⟩
      · intro u hu hmem
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hu
        have hj' := (mem_filter.1 hj).2
        obtain ⟨j', -, he⟩ := mem_map.1 hmem
        have hβ : β (Sum.inr j) = Sum.inl (Classical.choose hj') := by
          simp only [β, Sum.elim_inr, dif_pos hj']
        rw [Function.Embedding.inr_apply, Function.Embedding.inr_apply, hβ] at he
        exact Sum.inr_ne_inl he
      · intro u hu
        obtain ⟨j, hj, rfl⟩ := mem_map.1 hu
        have hj' := (mem_filter.1 hj).2
        have hib := Classical.choose_spec hj'
        obtain ⟨ia, hia⟩ := hFB j
        have hβ : β (Sum.inr j) = Sum.inl (Classical.choose hj') := by
          simp only [β, Sum.elim_inr, dif_pos hj']
        rw [Function.Embedding.inr_apply, hβ]
        refine ⟨?_, ?_⟩
        · exact p2_conn_trans (p2_conn_symm (p2_conn_cell (S := inA) hia))
            (p2_conn_trans (p2_conn_cell (S := inA) (hja ia))
              (p2_conn_symm (p2_conn_cell (S := inA) (hja _))))
        · exact p2_conn_symm (p2_conn_cell (S := fun c => ¬ inA c) hib)
  ·
    push Not at hFA
    have hcolB : ∀ j, (univ.filter fun i => ¬ inA (i, j)).Nonempty := by
      intro j
      obtain ⟨i, hi⟩ := hFA j
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    have hcollt : ∀ j, colA j ≤ k - 1 := by
      intro j
      have h1 := hcolle j
      have h2 : colA j ≠ k := fun h => by
        obtain ⟨i, hi⟩ := hFA j
        exact hi ((hcolk j).1 h i)
      omega
    let G := univ.filter fun j : Fin q => k < 2 * colA j
    have hG : 2 * k + 1 ≤ G.card := by
      by_contra hlt
      push Not at hlt
      have hsplit := (sum_filter_add_sum_filter_not univ (fun j : Fin q => k < 2 * colA j)
        colA).symm
      have hcards := card_filter_add_card_filter_not
        (s := (univ : Finset (Fin q))) (fun j : Fin q => k < 2 * colA j)
      rw [card_univ, Fintype.card_fin] at hcards
      have hA1 : ∑ j ∈ G, colA j ≤ G.card * (k - 1) := by
        have := sum_le_card_nsmul G colA (k - 1) (fun j _ => hcollt j)
        simpa using this
      have hA2 : 2 * ∑ j ∈ univ.filter (fun j : Fin q => ¬ k < 2 * colA j), colA j ≤
          (univ.filter (fun j : Fin q => ¬ k < 2 * colA j)).card * k := by
        rw [mul_sum]
        have := sum_le_card_nsmul (univ.filter (fun j : Fin q => ¬ k < 2 * colA j))
          (fun j => 2 * colA j) k (fun j hj => by
            have := (mem_filter.1 hj).2
            omega)
        simpa using this
      rw [hsum] at hsplit
      have hs4 : 4 * k ≤ s := by omega
      exact p2_arith3 k s G.card
        (univ.filter (fun j : Fin q => ¬ k < 2 * colA j)).card _ _ hk hsplit.symm hA1 hA2
        (by rw [← hs]; exact hcards) hs4 (by omega)
    let rB : Fin q → Fin k := fun j => (univ.filter fun i => ¬ inA (i, j)).min' (hcolB j)
    have hrB : ∀ j, ¬ inA (rB j, j) := fun j =>
      (mem_filter.1 (min'_mem _ (hcolB j))).2
    let Sj : Fin q → Finset (Fin q) := fun j => G.filter fun j' => rB j' = rB j
    let base : Fin q → Fin q := fun j => if h : (Sj j).Nonempty then (Sj j).min' h else j
    have hbaseS : ∀ j ∈ G, base j ∈ Sj j := by
      intro j hj
      have hne : (Sj j).Nonempty := ⟨j, mem_filter.2 ⟨hj, rfl⟩⟩
      simp only [base, dif_pos hne]
      exact min'_mem _ hne
    have hbaseG : ∀ j ∈ G, base j ∈ G := fun j hj => (mem_filter.1 (hbaseS j hj)).1
    have hbaserB : ∀ j ∈ G, rB (base j) = rB j := fun j hj => (mem_filter.1 (hbaseS j hj)).2
    have hSeq : ∀ j ∈ G, Sj (base j) = Sj j := by
      intro j hj
      simp only [Sj, hbaserB j hj]
    have hbb : ∀ j ∈ G, base (base j) = base j := by
      intro j hj
      have h1 : base (base j) = if h : (Sj (base j)).Nonempty then (Sj (base j)).min' h
          else base j := rfl
      have hne : (Sj j).Nonempty := ⟨j, mem_filter.2 ⟨hj, rfl⟩⟩
      have hne' : (Sj (base j)).Nonempty := by rw [hSeq j hj]; exact hne
      rw [h1, dif_pos hne']
      have h2 : base j = (Sj j).min' hne := by simp only [base, dif_pos hne]
      simp only [hSeq j hj]
      exact h2.symm
    let UG := G.filter fun j => base j ≠ j
    let B0 := G.filter fun j => base j = j
    have hB0 : B0.card ≤ k := by
      have := card_le_card_of_injOn rB (s := B0) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
        (by
          intro j1 hj1 j2 hj2 he
          have hj1' := mem_filter.1 (mem_coe.1 hj1)
          have hj2' := mem_filter.1 (mem_coe.1 hj2)
          have hS : Sj j1 = Sj j2 := by
            simp only [Sj]
            rw [he]
          have hne1 : (Sj j1).Nonempty := ⟨j1, mem_filter.2 ⟨hj1'.1, rfl⟩⟩
          have hne2 : (Sj j2).Nonempty := ⟨j2, mem_filter.2 ⟨hj2'.1, rfl⟩⟩
          have : base j1 = base j2 := by
            simp only [base, dif_pos hne1, dif_pos hne2]
            simp only [hS]
          rw [hj1'.2, hj2'.2] at this
          exact this)
      rw [card_univ, Fintype.card_fin] at this
      exact this
    have hUG : k ≤ UG.card := by
      have := card_filter_add_card_filter_not (s := G) (fun j => base j = j)
      have hUGc : UG.card = (G.filter fun j => ¬ base j = j).card := rfl
      have hB0c : B0.card = (G.filter fun j => base j = j).card := rfl
      omega
    let β : Fin k ⊕ Fin q → Fin k ⊕ Fin q := Sum.elim Sum.inl fun j => Sum.inr (base j)
    refine ⟨UG.map Function.Embedding.inr, β, by rw [card_map]; exact hUG, ?_, ?_⟩
    · intro u hu hmem
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hu
      have hj' := mem_filter.1 hj
      obtain ⟨j', hj'', he⟩ := mem_map.1 hmem
      simp only [β, Function.Embedding.inr_apply, Sum.elim_inr] at he
      have he' : j' = base j := Sum.inr_injective he
      rw [he'] at hj''
      exact (mem_filter.1 hj'').2 (hbb j hj'.1)
    · intro u hu
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hu
      have hjG := (mem_filter.1 hj).1
      have hbG := hbaseG j hjG
      simp only [β, Function.Embedding.inr_apply, Sum.elim_inr]
      have hjG' := (mem_filter.1 hjG).2
      have hbG' := (mem_filter.1 hbG).2
      obtain ⟨i, hi⟩ : ((univ.filter fun i => inA (i, j)) ∩
          (univ.filter fun i => inA (i, base j))).Nonempty := by
        apply inter_nonempty_of_card_lt_card_add_card (subset_univ _) (subset_univ _)
        rw [card_univ, Fintype.card_fin]
        show k < colA j + colA (base j)
        omega
      have hi1 := (mem_filter.1 (mem_inter.1 hi).1).2
      have hi2 := (mem_filter.1 (mem_inter.1 hi).2).2
      refine ⟨?_, ?_⟩
      · exact p2_conn_trans (p2_conn_symm (p2_conn_cell (S := inA) hi1))
          (p2_conn_cell (S := inA) hi2)
      · have hr2 : ¬ inA (rB j, base j) := by
          have := hrB (base j)
          rw [hbaserB j hjG] at this
          exact this
        exact p2_conn_trans (p2_conn_symm (p2_conn_cell (S := fun c => ¬ inA c) (hrB j)))
          (p2_conn_cell (S := fun c => ¬ inA c) hr2)

theorem p2_final (k q : ℕ) (hk : 2 ≤ k) (hq : 6 * k ≤ q) (inA : Fin k × Fin q → Prop)
    [DecidablePred inA] (hcard : (univ.filter inA).card = k * (q - 2 * k) + 1)
    (F : (Fin k × Fin q → Bool) → (Fin k × Fin q → Bool) → Bool)
    (hF1 : ∀ x y, F x y = true → ∃ Q : Fin k ⊕ Fin q → Bool,
      ∀ c, (inA c → x c = p2_ev Q c) ∧ (¬ inA c → y c = p2_ev Q c))
    (hF2 : ∀ Q : Fin k ⊕ Fin q → Bool, F (fun c => p2_ev Q c) (fun c => p2_ev Q c) = true) :
    2 ^ k + 1 ≤ (Set.range F).ncard := by
  classical
  obtain ⟨U, β, hU, hβ, hc⟩ := p2_comb k q hk hq inA hcard
  have ht : k + q < Fintype.card {c // inA c} := by
    rw [Fintype.card_subtype, hcard]
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 2 * k := ⟨q - 2 * k, by omega⟩
    have : s + 2 * k - 2 * k = s := by omega
    rw [this]
    nlinarith
  obtain ⟨xb, hxb⟩ := p2_bad k q inA ht F hF1
  let Pd : (U → Bool) → (Fin k ⊕ Fin q → Bool) := fun d w =>
    if h : w ∈ U then d ⟨w, h⟩ else false
  have hcount := p2_count F xb (fun d => fun c => p2_ev (Pd d) c) (fun d => fun c => p2_ev (Pd d) c)
    (fun d => hF2 (Pd d)) (by
      intro d d' hdd
      by_contra hne
      have htrue : F (fun c => p2_ev (Pd d') c) (fun c => p2_ev (Pd d) c) = true := by
        cases h : F (fun c => p2_ev (Pd d') c) (fun c => p2_ev (Pd d) c)
        · exact absurd h hne
        · rfl
      obtain ⟨Q, hQ⟩ := hF1 _ _ htrue
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hdd
      have hu := a.2
      have hconnA := (hc a.1 hu).1 Q (Pd d') (fun c hcA => by
        have := (hQ c).1 hcA
        exact this.symm)
      have hconnB := (hc a.1 hu).2 Q (Pd d) (fun c hcB => by
        have := (hQ c).2 hcB
        exact this.symm)
      have hfin := p2_D_final hconnA hconnB
      have hβU := hβ a.1 hu
      simp only [Pd, dif_pos hu, dif_neg hβU] at hfin
      have hd : d ⟨a.1, hu⟩ = d a := rfl
      have hd' : d' ⟨a.1, hu⟩ = d' a := rfl
      rw [hd, hd'] at hfin
      have key : ∀ x y : Bool, Bool.xor x y = Bool.xor false false → x = y := by decide
      exact ha (key _ _ hfin)) hxb
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hcount
  have : 2 ^ k ≤ 2 ^ U.card := Nat.pow_le_pow_right (by norm_num) hU
  omega

theorem part2 (k : Nat) (hk : 2 ≤ k) : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ q : Nat, 6*k ≤ q →
    let V := Fin k × Fin q
    let accept := fun x : V → Bool => ∃ flip : Fin k → Bool,
      ∀ u v : V, u.2 = v.2 → u.1.val + 1 = v.1.val →
        Bool.xor (x u) (flip u.1) ≠ Bool.xor (x v) (flip v.1)
    ∀ pos : V ≃ Fin (k*q),
      2^k + 1 ≤ (Set.range (fun x : V → Bool => fun y : V → Bool =>
        decide (accept (fun v => if (pos v).val < k*(q-2*k)+1 then x v else y v)))).ncard) := by
  intro q hq V accept pos
  classical
  let inA : Fin k × Fin q → Prop := fun c => (pos c).val < k * (q - 2 * k) + 1
  have hle : k * (q - 2 * k) + 1 ≤ k * q := by
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 2 * k := ⟨q - 2 * k, by omega⟩
    have : s + 2 * k - 2 * k = s := by omega
    rw [this]
    nlinarith
  have hcard : (univ.filter inA).card = k * (q - 2 * k) + 1 := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (pos.subtypeEquiv (p := inA)
      (q := fun i : Fin (k * q) => (i : ℕ) < k * (q - 2 * k) + 1) (fun c => Iff.rfl))]
    exact Fintype.card_fin_lt_of_le hle
  refine p2_final k q hk hq inA hcard _ ?_ ?_
  · intro x y h
    have h' := p2_of_dec _ h
    obtain ⟨Q, hQ⟩ := (p2_acc k q (by omega) _).1 h'
    refine ⟨Q, fun c => ⟨fun hc => ?_, fun hc => ?_⟩⟩
    · have := hQ c
      rw [if_pos hc] at this
      exact this
    · have := hQ c
      rw [if_neg hc] at this
      exact this
  · intro Q
    refine p2_dec_of _ ?_
    show accept _
    simp only [ite_self]
    exact (p2_acc k q (by omega) _).2 ⟨Q, fun c => rfl⟩

end PEqualNP.Outside.L_lib_3216_aux

theorem PEqualNP.Outside.L_lib_3216 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
let width := fun {V : Type} {n : Nat} (accept : (V → Bool) → Prop)
    (pos : V ≃ Fin n) (t : Nat) =>
  (Set.range (fun x : V → Bool => fun y : V → Bool =>
    decide (accept (fun v => if (pos v).val < t then x v else y v)))).ncard
∀ k : Nat, 2 ≤ k →
  (∀ n h : Nat, ∀ (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h)),
    let accept := fun x : Fin n → Bool =>
      ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
        (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
        ∀ u v, J.Adj u v → f u ≠ f v
    ∃ pos : Fin n ≃ Fin n, ∀ t : Nat, width accept pos t ≤ 2^k + 1) ∧
  (∀ q : Nat, 6*k ≤ q →
    let V := Fin k × Fin q
    let accept := fun x : V → Bool => ∃ flip : Fin k → Bool,
      ∀ u v : V, u.2 = v.2 → u.1.val + 1 = v.1.val →
        Bool.xor (x u) (flip u.1) ≠ Bool.xor (x v) (flip v.1)
    ∀ pos : V ≃ Fin (k*q),
      2^k + 1 ≤ width accept pos (k*(q-2*k)+1))) := by
  intro width k hk
  exact ⟨L_lib_3216_aux.part1 k, L_lib_3216_aux.part2 k hk⟩
