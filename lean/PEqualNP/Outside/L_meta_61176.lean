import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_meta_61176_aux

open PEqualNP.CircuitLowerBounds

section CSP

open scoped Classical

variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]

def step (T : P → P → J → J → Prop) : P → P → J → J → Prop :=
  fun i j a b => T i j a b ∧ ∀ k, ∃ c, T i k a c ∧ T k j c b

def iter (R : P → P → J → J → Prop) : ℕ → P → P → J → J → Prop
  | 0 => R
  | t + 1 => step (iter R t)

def Symm (T : P → P → J → J → Prop) : Prop := ∀ i j a b, T i j a b → T j i b a

def MajC (m : P → J → J → J → J) (T : P → P → J → J → Prop) : Prop :=
  ∀ i j a b c x y z, T i j a x → T i j b y → T i j c z → T i j (m i a b c) (m j x y z)

def Sol (R : P → P → J → J → Prop) (h : P → J) : Prop := ∀ i j, R i j (h i) (h j)

theorem step_symm {T : P → P → J → J → Prop} (hT : Symm T) : Symm (step T) := by
  intro i j a b h
  refine ⟨hT _ _ _ _ h.1, fun k => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := h.2 k
  exact ⟨c, hT _ _ _ _ hc2, hT _ _ _ _ hc1⟩

theorem step_maj {T : P → P → J → J → Prop} {m : P → J → J → J → J} (hT : MajC m T) :
    MajC m (step T) := by
  intro i j a b c x y z h1 h2 h3
  refine ⟨hT _ _ _ _ _ _ _ _ h1.1 h2.1 h3.1, fun k => ?_⟩
  obtain ⟨c1, d1, e1⟩ := h1.2 k
  obtain ⟨c2, d2, e2⟩ := h2.2 k
  obtain ⟨c3, d3, e3⟩ := h3.2 k
  exact ⟨m k c1 c2 c3, hT _ _ _ _ _ _ _ _ d1 d2 d3, hT _ _ _ _ _ _ _ _ e1 e2 e3⟩

theorem iter_symm {R : P → P → J → J → Prop} (hR : Symm R) : ∀ t, Symm (iter R t)
  | 0 => hR
  | t + 1 => step_symm (iter_symm hR t)

theorem iter_maj {R : P → P → J → J → Prop} {m : P → J → J → J → J} (hR : MajC m R) :
    ∀ t, MajC m (iter R t)
  | 0 => hR
  | t + 1 => step_maj (iter_maj hR t)

theorem iter_le (R : P → P → J → J → Prop) :
    ∀ t i j a b, iter R t i j a b → R i j a b
  | 0, _, _, _, _, h => h
  | t + 1, i, j, a, b, h => iter_le R t i j a b h.1

theorem iter_sol (R : P → P → J → J → Prop) (h : P → J) (hs : Sol R h) :
    ∀ t i j, iter R t i j (h i) (h j)
  | 0, i, j => hs i j
  | t + 1, i, j => ⟨iter_sol R h hs t i j, fun k => ⟨h k, iter_sol R h hs t i k,
      iter_sol R h hs t k j⟩⟩

theorem iter_stable_of (R : P → P → J → J → Prop) (s : ℕ) (hs : iter R (s + 1) = iter R s) :
    ∀ u, iter R (s + u) = iter R s := by
  intro u
  induction u with
  | zero => rfl
  | succ u ih =>
    show step (iter R (s + u)) = iter R s
    rw [ih]
    exact hs

noncomputable def F (R : P → P → J → J → Prop) (t : ℕ) : Finset (P × P × J × J) :=
  Finset.univ.filter (fun x => iter R t x.1 x.2.1 x.2.2.1 x.2.2.2)

theorem F_sub (R : P → P → J → J → Prop) (t : ℕ) : F R (t + 1) ⊆ F R t := by
  intro x hx
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact hx.1

theorem F_ne (R : P → P → J → J → Prop) (t : ℕ) (h : iter R (t + 1) ≠ iter R t) :
    F R (t + 1) ≠ F R t := by
  intro hF
  apply h
  funext i j a b
  apply propext
  have := congrArg (fun S => (i, j, a, b) ∈ S) hF
  simpa [F] using this

theorem exists_stable (R : P → P → J → J → Prop) :
    ∃ s ≤ Fintype.card (P × P × J × J), iter R (s + 1) = iter R s := by
  by_contra hno
  push_neg at hno
  have key : ∀ t ≤ Fintype.card (P × P × J × J) + 1, (F R t).card + t ≤ (F R 0).card := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have h2 : (F R (t + 1)).card < (F R t).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨F_sub R t, F_ne R t (hno t (by omega))⟩)
      omega
  have h3 := key _ le_rfl
  have h4 : (F R 0).card ≤ Fintype.card (P × P × J × J) := Finset.card_le_univ _
  omega

theorem iter_fix (R : P → P → J → J → Prop) :
    step (iter R (Fintype.card (P × P × J × J))) = iter R (Fintype.card (P × P × J × J)) := by
  obtain ⟨s, hs, hst⟩ := exists_stable R
  have e1 := iter_stable_of R s hst (Fintype.card (P × P × J × J) - s)
  have e2 := iter_stable_of R s hst (Fintype.card (P × P × J × J) + 1 - s)
  rw [Nat.add_sub_cancel' hs] at e1
  rw [show s + (Fintype.card (P × P × J × J) + 1 - s) = Fintype.card (P × P × J × J) + 1 by omega] at e2
  show iter R (Fintype.card (P × P × J × J) + 1) = _
  rw [e1, e2]

section Ext

variable (T : P → P → J → J → Prop) (m : P → J → J → J → J)
  (hfix : step T = T) (hsym : Symm T)
  (hm : ∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a) (hmaj : MajC m T)
  (hdiag : ∀ i a c, T i i a c → a = c)

include hfix in
theorem pc : ∀ i j a b, T i j a b → ∀ k, ∃ c, T i k a c ∧ T k j c b := by
  intro i j a b h k
  rw [← hfix] at h
  exact h.2 k

include hfix hsym hm hmaj in
theorem extend : ∀ (n : ℕ) (S : Finset P), S.card = n → S.Nonempty → ∀ (a : P → J),
    (∀ i ∈ S, ∀ j ∈ S, T i j (a i) (a j)) → ∀ k, ∃ c, ∀ s ∈ S, T s k (a s) c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS hne a ha k
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · exact absurd (Finset.card_eq_zero.1 hS) hne.ne_empty
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.1 hS
      obtain ⟨c, hc, -⟩ := pc T hfix s s (a s) (a s) (ha s (by simp) s (by simp)) k
      exact ⟨c, fun s' hs' => by rw [Finset.mem_singleton.1 hs']; exact hc⟩
    · obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 hS
      obtain ⟨c, hc1, hc2⟩ := pc T hfix s t (a s) (a t) (ha s (by simp) t (by simp)) k
      refine ⟨c, fun s' hs' => ?_⟩
      rcases Finset.mem_insert.1 hs' with h | h
      · rw [h]; exact hc1
      · rw [Finset.mem_singleton.1 h]; exact hsym _ _ _ _ hc2
  · obtain ⟨s1, s2, s3, h1, h2, h3, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.1 (by omega : 2 < S.card)
    have sub : ∀ r ∈ S, ∀ x ∈ S, x ≠ r → ∃ c, ∀ s ∈ S.erase r, T s k (a s) c := by
      intro r hr x hx hxr
      refine ih (n - 1) (by omega) (S.erase r) (by rw [Finset.card_erase_of_mem hr, hS])
        ⟨x, Finset.mem_erase.2 ⟨hxr, hx⟩⟩ a ?_ k
      intro i hi j hj
      exact ha i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    obtain ⟨c1, hc1⟩ := sub s1 h1 s2 h2 (Ne.symm h12)
    obtain ⟨c2, hc2⟩ := sub s2 h2 s3 h3 (Ne.symm h23)
    obtain ⟨c3, hc3⟩ := sub s3 h3 s1 h1 h13
    have wit : ∀ r ∈ S, ∀ x ∈ S, x ≠ r → ∀ cr, (∀ s ∈ S.erase r, T s k (a s) cr) →
        ∃ y, T r k y cr := by
      intro r hr x hx hxr cr hcr
      have hx' := hsym _ _ _ _ (hcr x (Finset.mem_erase.2 ⟨hxr, hx⟩))
      obtain ⟨y, hy, -⟩ := pc T hfix k x cr (a x) hx' r
      exact ⟨y, hsym _ _ _ _ hy⟩
    refine ⟨m k c1 c2 c3, fun s hs => ?_⟩
    by_cases e1 : s = s1
    · subst e1
      obtain ⟨y, hy⟩ := wit s h1 s2 h2 (Ne.symm h12) c1 hc1
      have := hmaj _ _ _ _ _ _ _ _ hy (hc2 s (Finset.mem_erase.2 ⟨h12, hs⟩))
        (hc3 s (Finset.mem_erase.2 ⟨h13, hs⟩))
      rwa [(hm s (a s) y).2.2] at this
    by_cases e2 : s = s2
    · subst e2
      obtain ⟨y, hy⟩ := wit s h2 s3 h3 (Ne.symm h23) c2 hc2
      have := hmaj _ _ _ _ _ _ _ _ (hc1 s (Finset.mem_erase.2 ⟨e1, hs⟩)) hy
        (hc3 s (Finset.mem_erase.2 ⟨h23, hs⟩))
      rwa [(hm s (a s) y).2.1] at this
    by_cases e3 : s = s3
    · subst e3
      obtain ⟨y, hy⟩ := wit s h3 s1 h1 h13 c3 hc3
      have := hmaj _ _ _ _ _ _ _ _ (hc1 s (Finset.mem_erase.2 ⟨e1, hs⟩))
        (hc2 s (Finset.mem_erase.2 ⟨e2, hs⟩)) hy
      rwa [(hm s (a s) y).1] at this
    have := hmaj _ _ _ _ _ _ _ _ (hc1 s (Finset.mem_erase.2 ⟨e1, hs⟩))
      (hc2 s (Finset.mem_erase.2 ⟨e2, hs⟩)) (hc3 s (Finset.mem_erase.2 ⟨e3, hs⟩))
    rwa [(hm s (a s) (a s)).1] at this

include hfix hsym hm hmaj hdiag in
theorem extend_all (S : Finset P) (hne : S.Nonempty) (a : P → J)
    (ha : ∀ i ∈ S, ∀ j ∈ S, T i j (a i) (a j)) :
    ∃ h : P → J, (∀ s ∈ S, h s = a s) ∧ ∀ i j, T i j (h i) (h j) := by
  have key : ∀ V : Finset P, ∃ h : P → J, (∀ s ∈ S, h s = a s) ∧
      ∀ i ∈ S ∪ V, ∀ j ∈ S ∪ V, T i j (h i) (h j) := by
    intro V
    induction V using Finset.induction_on with
    | empty => exact ⟨a, fun _ _ => rfl, by simpa using ha⟩
    | insert k V hk ih =>
      obtain ⟨h, hS, hT⟩ := ih
      by_cases hin : k ∈ S ∪ V
      · refine ⟨h, hS, ?_⟩
        have e : S ∪ insert k V = S ∪ V := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (h1 | rfl | h1)
            · exact Or.inl h1
            · exact Finset.mem_union.1 hin
            · exact Or.inr h1
          · rintro (h1 | h1)
            · exact Or.inl h1
            · exact Or.inr (Or.inr h1)
        rw [e]; exact hT
      · obtain ⟨c, hc⟩ := extend T m hfix hsym hm hmaj _ (S ∪ V) rfl
          (hne.mono Finset.subset_union_left) h hT k
        obtain ⟨s0, hs0⟩ := hne
        have hs0' : s0 ∈ S ∪ V := Finset.mem_union_left _ hs0
        have hkk : T k k c c := by
          obtain ⟨c', h1, h2⟩ := pc T hfix s0 k (h s0) c (hc s0 hs0') k
          rw [hdiag k c' c h2] at h2
          exact h2
        refine ⟨Function.update h k c, fun s hs => ?_, ?_⟩
        · have : s ≠ k := fun e => hin (e ▸ Finset.mem_union_left _ hs)
          rw [Function.update_of_ne this]; exact hS s hs
        · intro i hi j hj
          have mi : i = k ∨ i ∈ S ∪ V := by
            rcases Finset.mem_union.1 hi with h1 | h1
            · exact Or.inr (Finset.mem_union_left _ h1)
            · rcases Finset.mem_insert.1 h1 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Finset.mem_union_right _ h2)
          have mj : j = k ∨ j ∈ S ∪ V := by
            rcases Finset.mem_union.1 hj with h1 | h1
            · exact Or.inr (Finset.mem_union_left _ h1)
            · rcases Finset.mem_insert.1 h1 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Finset.mem_union_right _ h2)
          rcases mi with rfl | mi <;> rcases mj with rfl | mj
          · simpa using hkk
          · have : j ≠ i := fun e => hin (e ▸ mj)
            simp only [Function.update_self, Function.update_of_ne this]
            exact hsym _ _ _ _ (hc j mj)
          · have : i ≠ j := fun e => hin (e ▸ mi)
            simp only [Function.update_self, Function.update_of_ne this]
            exact hc i mi
          · have h1 : i ≠ k := fun e => hin (e ▸ mi)
            have h2 : j ≠ k := fun e => hin (e ▸ mj)
            simp only [Function.update_of_ne h1, Function.update_of_ne h2]
            exact hT i mi j mj
  obtain ⟨h, hS, hT⟩ := key Finset.univ
  exact ⟨h, hS, fun i j => hT i (by simp) j (by simp)⟩

end Ext

end CSP

section Proj

variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
  (R : P → P → J → J → Prop) (m : P → J → J → J → J) (hsym : Symm R)
  (hm : ∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a) (hmaj : MajC m R)
  (hdiag : ∀ i a c, R i i a c → a = c)

include hsym hm hmaj hdiag in
theorem proj (i j : P) (a b : J) :
    iter R (Fintype.card (P × P × J × J)) i j a b ↔ ∃ h, Sol R h ∧ h i = a ∧ h j = b := by
  set N := Fintype.card (P × P × J × J)
  have hfix := iter_fix R
  have hsT := iter_symm hsym N
  have hmT := iter_maj hmaj N
  have hdT : ∀ i a c, iter R N i i a c → a = c := fun i a c h => hdiag i a c (iter_le R N i i a c h)
  constructor
  · intro h
    have tii : iter R N i i a a := by
      obtain ⟨c, h1, -⟩ := pc _ hfix i j a b h i
      rw [← hdT _ _ _ h1] at h1; exact h1
    have tjj : iter R N j j b b := by
      obtain ⟨c, h1, -⟩ := pc _ hfix j i b a (hsT _ _ _ _ h) j
      rw [← hdT _ _ _ h1] at h1; exact h1
    by_cases hij : i = j
    · subst hij
      have hab := hdT _ _ _ h
      subst hab
      obtain ⟨g, hg, hT⟩ := extend_all _ m hfix hsT hm hmT hdT {i} (by simp) (fun _ => a)
        (by intro x hx y hy; rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]; exact tii)
      exact ⟨g, fun x y => iter_le R N _ _ _ _ (hT x y), hg i (by simp), hg i (by simp)⟩
    · obtain ⟨g, hg, hT⟩ := extend_all _ m hfix hsT hm hmT hdT {i, j} (by simp)
        (fun x => if x = i then a else b) (by
          intro x hx y hy
          have hx' : x = i ∨ x = j := by simpa using hx
          have hy' : y = i ∨ y = j := by simpa using hy
          rcases hx' with ex | ex <;> rcases hy' with ey | ey <;> rw [ex, ey] <;>
            simp only [eq_self_iff_true, if_true, if_neg (Ne.symm hij)] <;>
            first | exact tii | exact h | exact hsT _ _ _ _ h | exact tjj)
      refine ⟨g, fun x y => iter_le R N _ _ _ _ (hT x y), ?_, ?_⟩
      · simpa using hg i (by simp)
      · simpa [Ne.symm hij] using hg j (by simp)
  · rintro ⟨g, hg, rfl, rfl⟩
    exact iter_sol R g hg N i j

include hsym hm hmaj hdiag in
theorem part (S : Finset P) (a : P → J) :
    (∃ h, Sol R h ∧ ∀ i ∈ S, h i = a i) ↔
      (∃ h, Sol R h) ∧ ∀ i ∈ S, ∀ j ∈ S, iter R (Fintype.card (P × P × J × J)) i j (a i) (a j) := by
  set N := Fintype.card (P × P × J × J)
  have hfix := iter_fix R
  have hsT := iter_symm hsym N
  have hmT := iter_maj hmaj N
  have hdT : ∀ i a c, iter R N i i a c → a = c := fun i a c h => hdiag i a c (iter_le R N i i a c h)
  constructor
  · rintro ⟨h, hs, hS⟩
    refine ⟨⟨h, hs⟩, fun i hi j hj => ?_⟩
    rw [← hS i hi, ← hS j hj]
    exact iter_sol R h hs N i j
  · rintro ⟨⟨h0, h0s⟩, hT⟩
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨h0, h0s, by simp⟩
    · obtain ⟨g, hg, hgT⟩ := extend_all _ m hfix hsT hm hmT hdT S hne a hT
      exact ⟨g, fun x y => iter_le R N _ _ _ _ (hgT x y), hg⟩

end Proj

section Graph

variable {n : ℕ} (G : SimpleGraph (Fin n)) (side : Fin n → Bool)

theorem walk_parity (hb : ∀ x y, G.Adj x y → side x ≠ side y) :
    ∀ {x y : Fin n} (w : G.Walk x y), (side x = side y ↔ Even w.length) := by
  intro x y w
  induction w with
  | nil => simp
  | @cons u v w' h p ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    have := hb _ _ h
    revert this
    cases side u <;> cases side v <;> cases side w' <;> simp

theorem walk_lip (H : Fin n → ℤ) (hH : ∀ x y, G.Adj x y → |H x - H y| = 1) :
    ∀ {x y : Fin n} (w : G.Walk x y), |H x - H y| ≤ (w.length : ℤ) := by
  intro x y w
  induction w with
  | nil => simp
  | @cons u v w' h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    have h1 := hH _ _ h
    have h2 : |H u - H w'| ≤ |H u - H v| + |H v - H w'| := abs_sub_le _ _ _
    push_cast
    linarith

theorem dist_lip (hc : G.Connected) (H : Fin n → ℤ) (hH : ∀ x y, G.Adj x y → |H x - H y| = 1)
    (x y : Fin n) : |H x - H y| ≤ (G.dist x y : ℤ) := by
  obtain ⟨p, hp⟩ := (hc.preconnected x y).exists_walk_length_eq_dist
  rw [← hp]
  exact walk_lip G H hH p

theorem dist_parity (hc : G.Connected) (hb : ∀ x y, G.Adj x y → side x ≠ side y)
    (s x : Fin n) (hs : side s = false) : ((G.dist s x : ℤ) % 2 = 0 ↔ side x = false) := by
  obtain ⟨p, hp⟩ := (hc.preconnected s x).exists_walk_length_eq_dist
  have := walk_parity G side hb p
  rw [hp, hs, Nat.even_iff] at this
  constructor
  · intro h
    exact (this.2 (by omega)).symm
  · intro h
    have := this.1 h.symm
    omega

theorem graph_equiv (hc : G.Connected) (hb : ∀ x y, G.Adj x y → side x ≠ side y)
    (root : Fin n) (hroot : side root = false)
    {P : Type} [Fintype P] (tip : P → Fin n) (htip : ∀ i, side (tip i) = false)
    (val : P → ℤ) (hval : ∀ i, val i % 2 = 0) :
    (∃ H : Fin n → ℤ, H root = 0 ∧ (∀ x y, G.Adj x y → |H x - H y| = 1) ∧
      ∀ i, H (tip i) = val i) ↔
    (∀ i, |val i| ≤ (G.dist root (tip i) : ℤ)) ∧
      ∀ i j, |val i - val j| ≤ (G.dist (tip i) (tip j) : ℤ) := by
  constructor
  · rintro ⟨H, h0, hH, ht⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have := dist_lip G hc H hH root (tip i)
      rw [h0, ht] at this
      simpa using this
    · have := dist_lip G hc H hH (tip i) (tip j)
      rw [ht, ht] at this
      exact this
  · rintro ⟨hr, ht⟩
    let so : Option P → Fin n := fun o => o.elim root tip
    let vo : Option P → ℤ := fun o => o.elim 0 val
    have hso : ∀ o, side (so o) = false := by
      intro o; cases o with
      | none => exact hroot
      | some i => exact htip i
    have hvo : ∀ o, vo o % 2 = 0 := by
      intro o; cases o with
      | none => rfl
      | some i => exact hval i
    have env : ∀ o o', vo o - (G.dist (so o) (so o') : ℤ) ≤ vo o' := by
      intro o o'
      cases o with
      | none =>
        cases o' with
        | none => simp [so, vo]
        | some j =>
          have := hr j
          have := neg_abs_le (val j)
          simp only [so, vo, Option.elim]
          linarith
      | some i =>
        cases o' with
        | none =>
          have := hr i
          have := le_abs_self (val i)
          simp only [so, vo, Option.elim]
          rw [SimpleGraph.dist_comm]
          linarith
        | some j =>
          have := ht i j
          have := le_abs_self (val i - val j)
          simp only [so, vo, Option.elim]
          linarith
    let H : Fin n → ℤ := fun x =>
      Finset.univ.sup' Finset.univ_nonempty (fun o : Option P => vo o - (G.dist (so o) x : ℤ))
    have hle : ∀ o x, vo o - (G.dist (so o) x : ℤ) ≤ H x := fun o x =>
      Finset.le_sup' (fun o : Option P => vo o - (G.dist (so o) x : ℤ)) (Finset.mem_univ o)
    have hex : ∀ x, ∃ o, H x = vo o - (G.dist (so o) x : ℤ) := by
      intro x
      obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun o : Option P => vo o - (G.dist (so o) x : ℤ))
      exact ⟨o, ho⟩
    have hat : ∀ o', H (so o') = vo o' := by
      intro o'
      apply le_antisymm
      · obtain ⟨o, ho⟩ := hex (so o')
        rw [ho]; exact env o o'
      · have := hle o' (so o')
        simpa using this
    refine ⟨H, hat none, fun x y hxy => ?_, fun i => hat (some i)⟩
    have d1 : ∀ s, (G.dist s y : ℤ) ≤ G.dist s x + 1 := by
      intro s
      have := hc.dist_triangle (u := s) (v := x) (w := y)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy] at this
      exact_mod_cast this
    have d2 : ∀ s, (G.dist s x : ℤ) ≤ G.dist s y + 1 := by
      intro s
      have := hc.dist_triangle (u := s) (v := y) (w := x)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hxy.symm] at this
      exact_mod_cast this
    obtain ⟨ox, hox⟩ := hex x
    obtain ⟨oy, hoy⟩ := hex y
    have l1 := hle ox y
    have l2 := hle oy x
    have e1 := d1 (so ox)
    have e2 := d2 (so oy)
    have px := dist_parity G side hc hb (so ox) x (hso ox)
    have py := dist_parity G side hc hb (so oy) y (hso oy)
    have hvx := hvo ox
    have hvy := hvo oy
    have hs := hb x y hxy
    have hne : H x ≠ H y := by
      intro heq
      rw [hox, hoy] at heq
      cases hsx : side x <;> cases hsy : side y
      · exact hs (hsx.trans hsy.symm)
      · have a1 := px.2 hsx
        have a2 : ¬ ((G.dist (so oy) y : ℤ) % 2 = 0) := fun h => by
          have := py.1 h
          rw [hsy] at this
          exact absurd this (by decide)
        omega
      · have a1 : ¬ ((G.dist (so ox) x : ℤ) % 2 = 0) := fun h => by
          have := px.1 h
          rw [hsx] at this
          exact absurd this (by decide)
        have a2 := py.2 hsy
        omega
      · exact hs (hsx.trans hsy.symm)
    rw [abs_eq (by norm_num)]
    omega

end Graph

section Circ

def wl (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wl C.gates x := rfl

theorem wl_append (gs hs : List Gate) (x : List Bool) : wl (gs ++ hs) x = wl hs (wl gs x) :=
  List.foldl_append

theorem wl_prefix (gs : List Gate) : ∀ x, ∃ t, wl gs x = x ++ t := by
  induction gs with
  | nil => intro x; exact ⟨[], by simp [wl]⟩
  | cons g gs ih =>
    intro x
    obtain ⟨t, ht⟩ := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    refine ⟨[g.op.eval (g.inputs.map fun i => x.getD i false)] ++ t, ?_⟩
    show wl gs _ = _
    rw [ht, List.append_assoc]

theorem wl_length (gs : List Gate) : ∀ x, (wl gs x).length = x.length + gs.length := by
  induction gs with
  | nil => intro x; simp [wl]
  | cons g gs ih =>
    intro x
    show (wl gs _).length = _
    rw [ih]
    simp
    omega

def ev (gs : List Gate) (x : List Bool) (w : ℕ) : Bool := (wl gs x).getD w false

def Ext (gs gs' : List Gate) : Prop := ∃ hs, gs' = gs ++ hs

theorem Ext.refl' (gs : List Gate) : Ext gs gs := ⟨[], by simp⟩

theorem Ext.trans' {a b c : List Gate} (h1 : Ext a b) (h2 : Ext b c) : Ext a c := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  exact ⟨u ++ v, by simp⟩

theorem Ext.len {a b : List Gate} (h : Ext a b) : a.length ≤ b.length := by
  obtain ⟨u, rfl⟩ := h
  simp

theorem ev_ext {gs gs' : List Gate} {x : List Bool} {w : ℕ} (h : Ext gs gs')
    (hw : w < x.length + gs.length) : ev gs' x w = ev gs x w := by
  obtain ⟨hs, rfl⟩ := h
  unfold ev
  rw [wl_append]
  obtain ⟨t, ht⟩ := wl_prefix hs (wl gs x)
  rw [ht, List.getD_append _ _ _ _ (by rw [wl_length]; exact hw)]

theorem ev_input (gs : List Gate) {x : List Bool} {w : ℕ} (hw : w < x.length) :
    ev gs x w = x.getD w false := by
  unfold ev
  obtain ⟨t, ht⟩ := wl_prefix gs x
  rw [ht, List.getD_append _ _ _ _ hw]

theorem ev_new (gs : List Gate) (g : Gate) (x : List Bool) :
    ev (gs ++ [g]) x (x.length + gs.length) = g.op.eval (g.inputs.map (ev gs x)) := by
  unfold ev
  rw [wl_append]
  show (wl gs x ++ [g.op.eval (g.inputs.map fun i => (wl gs x).getD i false)]).getD _ false = _
  rw [List.getD_append_right _ _ _ _ (by rw [wl_length])]
  simp [wl_length]

variable (N : ℕ)

def Inv (gs : List Gate) : Prop :=
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j) ∧
    ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem Inv.nil : Inv N [] := ⟨by simp, by simp⟩

theorem Inv.snoc {gs : List Gate} {g : Gate} (h : Inv N gs) (hi : ∀ i ∈ g.inputs, i < N + gs.length)
    (hop : g.op = GateOp.and ∨ g.op = GateOp.or) (hl : g.inputs.length ≤ 2) : Inv N (gs ++ [g]) := by
  refine ⟨fun j hj i hij => ?_, fun g' hg' => ?_⟩
  · rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getD_append _ _ _ _ hj] at hij
      exact h.1 j hj i hij
    · rw [List.getD_append_right _ _ _ _ le_rfl] at hij
      simp at hij
      exact hi i hij
  · rcases List.mem_append.1 hg' with hg' | hg'
    · exact h.2 g' hg'
    · rw [List.mem_singleton.1 hg']
      refine ⟨?_, hl⟩
      rcases hop with e | e <;> simp [e]

def chain (op : GateOp) : List Gate → List ℕ → List Gate × ℕ
  | gs, [] => (gs ++ [⟨op, []⟩], N + gs.length)
  | gs, w :: ws => ((chain op gs ws).1 ++ [⟨op, [(chain op gs ws).2, w]⟩],
      N + (chain op gs ws).1.length)

theorem chain_spec (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (x : List Bool)
    (hx : x.length = N) : ∀ (ws : List ℕ) (gs : List Gate), Inv N gs →
    (∀ w ∈ ws, w < N + gs.length) →
    Ext gs (chain N op gs ws).1 ∧ Inv N (chain N op gs ws).1 ∧
      (chain N op gs ws).1.length = gs.length + ws.length + 1 ∧
      (chain N op gs ws).2 < N + (chain N op gs ws).1.length ∧
      ev (chain N op gs ws).1 x (chain N op gs ws).2 = op.eval (ws.map (ev gs x)) := by
  intro ws
  induction ws with
  | nil =>
    intro gs hI _
    refine ⟨⟨_, rfl⟩, Inv.snoc N hI (by simp) hop (by simp), by simp [chain], by simp [chain], ?_⟩
    show ev (gs ++ [⟨op, []⟩]) x (N + gs.length) = _
    rw [← hx, ev_new]
  | cons w ws ih =>
    intro gs hI hw
    obtain ⟨e1, i1, l1, w1, v1⟩ := ih gs hI (fun w' hw' => hw w' (List.mem_cons_of_mem _ hw'))
    have hwl : w < N + gs.length := hw w (List.mem_cons_self ..)
    have hwl' : w < N + (chain N op gs ws).1.length := by have := e1.len; omega
    refine ⟨e1.trans' ⟨_, rfl⟩, Inv.snoc N i1 ?_ hop (by simp), ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact w1
      · exact hwl'
    · simp [chain, l1]; omega
    · simp [chain]
    · show ev ((chain N op gs ws).1 ++ [⟨op, [(chain N op gs ws).2, w]⟩]) x
          (N + (chain N op gs ws).1.length) = _
      have hn := ev_new (chain N op gs ws).1 ⟨op, [(chain N op gs ws).2, w]⟩ x
      rw [hx] at hn
      rw [hn]
      simp only [List.map_cons, List.map_nil]
      rw [v1, ev_ext e1 (by omega)]
      rcases hop with rfl | rfl
      · simp [GateOp.eval, Bool.and_comm]
      · simp [GateOp.eval, Bool.or_comm]

theorem chain_and (x : List Bool) (hx : x.length = N) (ws : List ℕ) (gs : List Gate) (hI : Inv N gs)
    (hw : ∀ w ∈ ws, w < N + gs.length) :
    (ev (chain N GateOp.and gs ws).1 x (chain N GateOp.and gs ws).2 = true ↔
      ∀ w ∈ ws, ev gs x w = true) := by
  rw [(chain_spec N _ (Or.inl rfl) x hx ws gs hI hw).2.2.2.2]
  simp [GateOp.eval]

theorem chain_or (x : List Bool) (hx : x.length = N) (ws : List ℕ) (gs : List Gate) (hI : Inv N gs)
    (hw : ∀ w ∈ ws, w < N + gs.length) :
    (ev (chain N GateOp.or gs ws).1 x (chain N GateOp.or gs ws).2 = true ↔
      ∃ w ∈ ws, ev gs x w = true) := by
  rw [(chain_spec N _ (Or.inr rfl) x hx ws gs hI hw).2.2.2.2]
  simp [GateOp.eval]

def buildAll {α : Type} [DecidableEq α] (f : List Gate → α → List Gate × ℕ) :
    List Gate → List α → List Gate × (α → ℕ)
  | gs, [] => (gs, fun _ => 0)
  | gs, a :: as => ((buildAll f (f gs a).1 as).1,
      fun b => if b = a then (f gs a).2 else (buildAll f (f gs a).1 as).2 b)

theorem buildAll_spec {α : Type} [DecidableEq α] (f : List Gate → α → List Gate × ℕ)
    (x : List Bool) (hx : x.length = N) (gs0 : List Gate) (sem : α → Prop) (c : ℕ)
    (hf : ∀ a gs, Ext gs0 gs → Inv N gs → Ext gs (f gs a).1 ∧ Inv N (f gs a).1 ∧
      (f gs a).1.length ≤ gs.length + c ∧ (f gs a).2 < N + (f gs a).1.length ∧
      (ev (f gs a).1 x (f gs a).2 = true ↔ sem a)) :
    ∀ (as : List α) (gs : List Gate), Ext gs0 gs → Inv N gs →
      Ext gs (buildAll f gs as).1 ∧ Inv N (buildAll f gs as).1 ∧
      (buildAll f gs as).1.length ≤ gs.length + c * as.length ∧
      ∀ b ∈ as, (buildAll f gs as).2 b < N + (buildAll f gs as).1.length ∧
        (ev (buildAll f gs as).1 x ((buildAll f gs as).2 b) = true ↔ sem b) := by
  intro as
  induction as with
  | nil => intro gs _ hI; exact ⟨Ext.refl' gs, hI, by simp [buildAll], by simp⟩
  | cons a as ih =>
    intro gs h0 hI
    obtain ⟨e1, i1, l1, w1, v1⟩ := hf a gs h0 hI
    obtain ⟨e2, i2, l2, r2⟩ := ih (f gs a).1 (h0.trans' e1) i1
    refine ⟨e1.trans' e2, i2, ?_, ?_⟩
    · simp only [buildAll, List.length_cons]
      rw [Nat.mul_succ]
      omega
    · intro b hb
      simp only [buildAll]
      by_cases hba : b = a
      · subst hba
        simp only [if_true]
        refine ⟨by have := e2.len; omega, ?_⟩
        rw [ev_ext e2 (by omega)]
        exact v1
      · simp only [hba, if_false]
        exact r2 b (List.mem_of_ne_of_mem hba hb)

end Circ

section Layers

noncomputable def ul (α : Type) [Fintype α] : List α := (Finset.univ : Finset α).toList

theorem mem_ul {α : Type} [Fintype α] (a : α) : a ∈ ul α := Finset.mem_toList.2 (Finset.mem_univ a)

theorem ul_length (α : Type) [Fintype α] : (ul α).length = Fintype.card α := Finset.length_toList _

variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] (N : ℕ)

noncomputable def pairStep (W : P × P × J × J → ℕ) (τ : P × P × J × J) :
    List Gate → P × J → List Gate × ℕ :=
  fun gs kc => chain N GateOp.and gs [W (τ.1, kc.1, τ.2.2.1, kc.2), W (kc.1, τ.2.1, kc.2, τ.2.2.2)]

noncomputable def orStep (V : P × J → ℕ) : List Gate → P → List Gate × ℕ :=
  fun gs k => chain N GateOp.or gs ((ul J).map fun c => V (k, c))

noncomputable def r1 (W : P × P × J × J → ℕ) (τ : P × P × J × J) (gs : List Gate) :=
  buildAll (pairStep N W τ) gs (ul (P × J))

noncomputable def r2 (W : P × P × J × J → ℕ) (τ : P × P × J × J) (gs : List Gate) :=
  buildAll (orStep N (r1 N W τ gs).2) (r1 N W τ gs).1 (ul P)

noncomputable def node (W : P × P × J × J → ℕ) (τ : P × P × J × J) (gs : List Gate) :
    List Gate × ℕ :=
  chain N GateOp.and (r2 N W τ gs).1 (W τ :: (ul P).map (r2 N W τ gs).2)

def cn (P J : Type) [Fintype P] [Fintype J] : ℕ :=
  3 * Fintype.card (P × J) + (Fintype.card J + 1) * Fintype.card P + (Fintype.card P + 2)

theorem node_spec (x : List Bool) (hx : x.length = N) (gs0 : List Gate) (W : P × P × J × J → ℕ)
    (hW : ∀ τ, W τ < N + gs0.length) (Tb : P → P → J → J → Prop)
    (hT : ∀ τ, ev gs0 x (W τ) = true ↔ Tb τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) :
    ∀ τ gs, Ext gs0 gs → Inv N gs → Ext gs (node N W τ gs).1 ∧ Inv N (node N W τ gs).1 ∧
      (node N W τ gs).1.length ≤ gs.length + cn P J ∧
      (node N W τ gs).2 < N + (node N W τ gs).1.length ∧
      (ev (node N W τ gs).1 x (node N W τ gs).2 = true ↔
        step Tb τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) := by
  intro τ gs h0 hI
  obtain ⟨i, j, a, b⟩ := τ
  have s1 := buildAll_spec N (pairStep N W (i, j, a, b)) x hx gs0
    (fun kc => Tb i kc.1 a kc.2 ∧ Tb kc.1 j kc.2 b) 3 (by
      intro kc gs' e' hI'
      have hw : ∀ w ∈ [W (i, kc.1, a, kc.2), W (kc.1, j, kc.2, b)], w < N + gs'.length := by
        intro w hw
        have := e'.len
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := hW (i, kc.1, a, kc.2); omega
        · have := hW (kc.1, j, kc.2, b); omega
      obtain ⟨e1, i1, l1, w1, -⟩ := chain_spec N GateOp.and (Or.inl rfl) x hx _ gs' hI' hw
      refine ⟨e1, i1, by simp only [pairStep] at l1 ⊢; rw [l1]; simp, w1, ?_⟩
      show ev (chain N GateOp.and gs' _).1 x (chain N GateOp.and gs' _).2 = true ↔ _
      rw [chain_and N x hx _ gs' hI' hw]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      rw [ev_ext e' (by have := hW (i, kc.1, a, kc.2); omega),
        ev_ext e' (by have := hW (kc.1, j, kc.2, b); omega), hT, hT])
    (ul (P × J)) gs h0 hI
  obtain ⟨e1, i1, l1, r1s⟩ := s1
  have s2 := buildAll_spec N (orStep N (r1 N W (i, j, a, b) gs).2) x hx (r1 N W (i, j, a, b) gs).1
    (fun k => ∃ c, Tb i k a c ∧ Tb k j c b) (Fintype.card J + 1) (by
      intro k gs' e' hI'
      have hw : ∀ w ∈ (ul J).map (fun c => (r1 N W (i, j, a, b) gs).2 (k, c)),
          w < N + gs'.length := by
        intro w hw
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw
        have := (r1s (k, c) (mem_ul _)).1
        have := e'.len
        unfold r1 at *
        omega
      obtain ⟨e2, i2, l2, w2, -⟩ := chain_spec N GateOp.or (Or.inr rfl) x hx _ gs' hI' hw
      refine ⟨e2, i2, by simp only [orStep] at l2 ⊢; rw [l2]; simp [ul_length], w2, ?_⟩
      show ev (chain N GateOp.or gs' _).1 x (chain N GateOp.or gs' _).2 = true ↔ _
      rw [chain_or N x hx _ gs' hI' hw]
      constructor
      · rintro ⟨w, hw', hv⟩
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw'
        have hr := r1s (k, c) (mem_ul _)
        unfold r1 at *
        rw [ev_ext e' (by omega)] at hv
        exact ⟨c, hr.2.1 hv⟩
      · rintro ⟨c, hc⟩
        have hr := r1s (k, c) (mem_ul _)
        unfold r1 at *
        refine ⟨_, List.mem_map.2 ⟨c, mem_ul c, rfl⟩, ?_⟩
        rw [ev_ext e' (by omega)]
        exact hr.2.2 hc)
    (ul P) (r1 N W (i, j, a, b) gs).1 (Ext.refl' _) (by unfold r1; exact i1)
  obtain ⟨e2, i2, l2, r2s⟩ := s2
  have hw : ∀ w ∈ W (i, j, a, b) :: (ul P).map (r2 N W (i, j, a, b) gs).2,
      w < N + (r2 N W (i, j, a, b) gs).1.length := by
    intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have := hW (i, j, a, b); have := h0.len; have := e1.len; have := e2.len
      unfold r2 r1 at *
      omega
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hw
      have := (r2s k (mem_ul _)).1
      unfold r2 at *
      omega
  have i2' : Inv N (r2 N W (i, j, a, b) gs).1 := by unfold r2; exact i2
  obtain ⟨e3, i3, l3, w3, -⟩ := chain_spec N GateOp.and (Or.inl rfl) x hx _ _ i2' hw
  refine ⟨?_, i3, ?_, w3, ?_⟩
  · unfold node
    have : Ext gs (r2 N W (i, j, a, b) gs).1 := by unfold r2 r1 at *; exact e1.trans' e2
    exact this.trans' e3
  · unfold node
    rw [l3]
    simp only [List.length_cons, List.length_map, ul_length]
    unfold r2 r1 at *
    simp only [ul_length] at l1 l2
    unfold cn
    omega
  · unfold node
    rw [chain_and N x hx _ _ i2' hw]
    simp only [List.mem_cons, forall_eq_or_imp, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    have eW : ev (r2 N W (i, j, a, b) gs).1 x (W (i, j, a, b)) = ev gs0 x (W (i, j, a, b)) := by
      have : Ext gs0 (r2 N W (i, j, a, b) gs).1 := by unfold r2 r1 at *; exact (h0.trans' e1).trans' e2
      exact ev_ext this (by have := hW (i, j, a, b); omega)
    rw [eW, hT]
    unfold step
    apply and_congr Iff.rfl
    constructor
    · intro h k
      exact ((r2s k (mem_ul _)).2.1 (h k (mem_ul _)))
    · intro h k _
      have := (r2s k (mem_ul _)).2.2 (h k)
      unfold r2 at *
      exact this

end Layers

section Machine

variable {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J] (N : ℕ)

noncomputable def layers (base : List Gate × (P × P × J × J → ℕ)) :
    ℕ → List Gate × (P × P × J × J → ℕ)
  | 0 => base
  | t + 1 => buildAll (fun gs τ => node N (layers base t).2 τ gs) (layers base t).1
      (ul (P × P × J × J))

theorem layers_spec (x : List Bool) (hx : x.length = N) (R : P → P → J → J → Prop)
    (base : List Gate × (P × P × J × J → ℕ)) (hI : Inv N base.1)
    (hw : ∀ τ, base.2 τ < N + base.1.length)
    (hv : ∀ τ, ev base.1 x (base.2 τ) = true ↔ R τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) :
    ∀ t, Inv N (layers N base t).1 ∧
      (layers N base t).1.length ≤ base.1.length + t * (Fintype.card (P × P × J × J) * cn P J) ∧
      ∀ τ, (layers N base t).2 τ < N + (layers N base t).1.length ∧
        (ev (layers N base t).1 x ((layers N base t).2 τ) = true ↔
          iter R t τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) := by
  intro t
  induction t with
  | zero => exact ⟨hI, by simp [layers], fun τ => ⟨hw τ, hv τ⟩⟩
  | succ t ih =>
    obtain ⟨i0, l0, r0⟩ := ih
    have s := buildAll_spec N (fun gs τ => node N (layers N base t).2 τ gs) x hx
      (layers N base t).1 (fun τ => iter R (t + 1) τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) (cn P J)
      (fun τ gs e hI' => node_spec N x hx (layers N base t).1 (layers N base t).2
        (fun τ => (r0 τ).1) (iter R t) (fun τ => (r0 τ).2) τ gs e hI')
      (ul (P × P × J × J)) (layers N base t).1 (Ext.refl' _) i0
    obtain ⟨-, i1, l1, r1'⟩ := s
    refine ⟨i1, ?_, fun τ => r1' τ (mem_ul τ)⟩
    show (buildAll _ _ _).1.length ≤ _
    rw [ul_length] at l1
    have : (t + 1) * (Fintype.card (P × P × J × J) * cn P J) =
        t * (Fintype.card (P × P × J × J) * cn P J) + cn P J * Fintype.card (P × P × J × J) := by
      ring
    omega

noncomputable def base0 (L : P × P × J × J → List ℕ) : List Gate × (P × P × J × J → ℕ) :=
  buildAll (fun gs τ => chain N GateOp.and gs (L τ)) [] (ul (P × P × J × J))

theorem base0_spec (x : List Bool) (hx : x.length = N) (L : P × P × J × J → List ℕ) (ℓ : ℕ)
    (hL : ∀ τ, ∀ w ∈ L τ, w < N) (hℓ : ∀ τ, (L τ).length ≤ ℓ) :
    Inv N (base0 N L).1 ∧ (base0 N L).1.length ≤ (ℓ + 1) * Fintype.card (P × P × J × J) ∧
      ∀ τ, (base0 N L).2 τ < N + (base0 N L).1.length ∧
        (ev (base0 N L).1 x ((base0 N L).2 τ) = true ↔ ∀ w ∈ L τ, x.getD w false = true) := by
  have s := buildAll_spec N (fun gs τ => chain N GateOp.and gs (L τ)) x hx [] (fun τ => ∀ w ∈ L τ,
      x.getD w false = true) (ℓ + 1) (by
      intro τ gs _ hI
      have hw : ∀ w ∈ L τ, w < N + gs.length := fun w hw => by have := hL τ w hw; omega
      obtain ⟨e1, i1, l1, w1, -⟩ := chain_spec N GateOp.and (Or.inl rfl) x hx (L τ) gs hI hw
      refine ⟨e1, i1, by have := hℓ τ; omega, w1, ?_⟩
      rw [chain_and N x hx _ gs hI hw]
      apply forall₂_congr
      intro w hw
      rw [ev_input gs (by rw [hx]; exact hL τ w hw)])
    (ul (P × P × J × J)) [] (Ext.refl' _) (Inv.nil N)
  obtain ⟨-, i1, l1, r1'⟩ := s
  refine ⟨i1, ?_, fun τ => r1' τ (mem_ul τ)⟩
  rw [ul_length] at l1
  simp only [List.length_nil, zero_add] at l1
  exact l1

noncomputable def M (P J : Type) [Fintype P] [Fintype J] : ℕ := Fintype.card (P × P × J × J)

noncomputable def lastL (L : P × P × J × J → List ℕ) := layers N (base0 N L) (M P J)

noncomputable def fin (L : P × P × J × J → List ℕ) (p0 : P) : List Gate × ℕ :=
  chain N GateOp.or (lastL N L).1 ((ul J).map fun a => (lastL N L).2 (p0, p0, a, a))

theorem machine (L : P × P × J × J → List ℕ) (ℓ : ℕ) (p0 : P)
    (hL : ∀ τ, ∀ w ∈ L τ, w < N) (hℓ : ∀ τ, (L τ).length ≤ ℓ) (x : List Bool) (hx : x.length = N) :
    Inv N (fin N L p0).1 ∧
    (fin N L p0).1.length ≤ (ℓ + 1) * M P J + M P J * (M P J * cn P J) + Fintype.card J + 1 ∧
    (fin N L p0).2 < N + (fin N L p0).1.length ∧
    (∀ τ, (lastL N L).2 τ < N + (fin N L p0).1.length ∧
      (ev (fin N L p0).1 x ((lastL N L).2 τ) = true ↔
        iter (fun i j a b => ∀ w ∈ L (i, j, a, b), x.getD w false = true) (M P J)
          τ.1 τ.2.1 τ.2.2.1 τ.2.2.2)) ∧
    (ev (fin N L p0).1 x (fin N L p0).2 = true ↔
      ∃ a, iter (fun i j a b => ∀ w ∈ L (i, j, a, b), x.getD w false = true) (M P J) p0 p0 a a) := by
  obtain ⟨bi, bl, br⟩ := base0_spec N x hx L ℓ hL hℓ
  obtain ⟨li, ll, lr⟩ := layers_spec N x hx (fun i j a b => ∀ w ∈ L (i, j, a, b), x.getD w false = true)
    (base0 N L) bi (fun τ => (br τ).1) (fun τ => (br τ).2) (M P J)
  replace li : Inv N (lastL N L).1 := li
  replace lr : ∀ τ, (lastL N L).2 τ < N + (lastL N L).1.length ∧
      (ev (lastL N L).1 x ((lastL N L).2 τ) = true ↔
        iter (fun i j a b => ∀ w ∈ L (i, j, a, b), x.getD w false = true) (M P J)
          τ.1 τ.2.1 τ.2.2.1 τ.2.2.2) := lr
  replace ll : (lastL N L).1.length ≤ (base0 N L).1.length +
      M P J * (Fintype.card (P × P × J × J) * cn P J) := ll
  have hw : ∀ w ∈ (ul J).map (fun a => (lastL N L).2 (p0, p0, a, a)), w < N + (lastL N L).1.length := by
    intro w hw
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw
    exact (lr _).1
  obtain ⟨e1, i1, l1, w1, -⟩ := chain_spec N GateOp.or (Or.inr rfl) x hx _ (lastL N L).1 li hw
  refine ⟨i1, ?_, w1, fun τ => ⟨?_, ?_⟩, ?_⟩
  · unfold fin
    rw [l1]
    simp only [List.length_map, ul_length]
    unfold lastL M at *
    omega
  · have := (lr τ).1; have := e1.len; unfold fin lastL at *; omega
  · unfold fin
    rw [ev_ext e1 (by rw [hx]; exact (lr τ).1)]
    exact (lr τ).2
  · unfold fin
    rw [chain_or N x hx _ _ li hw]
    constructor
    · rintro ⟨w, hw', hv⟩
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hw'
      exact ⟨a, ((lr _).2).1 hv⟩
    · rintro ⟨a, ha⟩
      exact ⟨_, List.mem_map.2 ⟨a, mem_ul a, rfl⟩, ((lr _).2).2 ha⟩

theorem inv_rb (gs : List Gate) (o : ℕ) (h : Inv N gs) :
    PEqualNP.MetaComplexity.NestedCover.ReadsBack N ⟨gs, o⟩ := fun j hj i hi => h.1 j hj i hi

theorem inv_mono (gs : List Gate) (o : ℕ) (h : Inv N gs) :
    PEqualNP.MetaComplexity.Monotone2 ⟨gs, o⟩ := h.2

end Machine

section Inst

theorem flat_length (r : ℕ) : ∀ (m : ℕ) (f : Fin m → Fin r → Bool),
    ((List.ofFn fun i => List.ofFn (f i)).flatten).length = m * r := by
  intro m
  induction m with
  | zero => intro f; simp
  | succ m ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_getD (r : ℕ) : ∀ (m : ℕ) (f : Fin m → Fin r → Bool) (i : Fin m) (a : Fin r),
    ((List.ofFn fun i => List.ofFn (f i)).flatten).getD (i.val * r + a.val) false = f i a := by
  intro m
  induction m with
  | zero => intro f i; exact i.elim0
  | succ m ih =>
    intro f i a
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, zero_mul, zero_add]
      rw [List.getD_append _ _ _ _ (by simp)]
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
    | succ i' =>
      have e : (i'.succ.val * r + a.val) = (List.ofFn (f 0)).length + (i'.val * r + a.val) := by
        simp [Fin.val_succ]; ring
      rw [e, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact ih (fun i => f i.succ) i' a

variable (p d q K : ℕ)

def NN : ℕ := (p + 1) * (d + 1) + q * (2 * K + 1) + 2

def bitsOf (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) : List Bool :=
  (List.ofFn (fun i => List.ofFn (A i))).flatten ++
    (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false, true]

theorem bits_length (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf p d q K A M).length = NN p d q K := by
  simp only [bitsOf, List.length_append, flat_length, NN]
  simp

theorem bits_A (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (i : Fin (p + 1)) (a : Fin (d + 1)) :
    (bitsOf p d q K A M).getD (i.val * (d + 1) + a.val) false = A i a := by
  have hi := i.isLt
  have ha := a.isLt
  have hlt : i.val * (d + 1) + a.val < (p + 1) * (d + 1) := by nlinarith
  unfold bitsOf
  rw [List.append_assoc, List.getD_append _ _ _ _ (by rw [flat_length]; exact hlt)]
  exact flat_getD (d + 1) (p + 1) A i a

theorem bits_M (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (e : Fin q) (k : Fin (2 * K + 1)) :
    (bitsOf p d q K A M).getD ((p + 1) * (d + 1) + (e.val * (2 * K + 1) + k.val)) false = M e k := by
  have he := e.isLt
  have hk := k.isLt
  have hlt : e.val * (2 * K + 1) + k.val < q * (2 * K + 1) := by nlinarith
  unfold bitsOf
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by rw [flat_length]; omega), flat_length,
    Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by rw [flat_length]; exact hlt)]
  exact flat_getD (2 * K + 1) q M e k

theorem bits_F (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf p d q K A M).getD ((p + 1) * (d + 1) + q * (2 * K + 1)) false = false := by
  have h1 := flat_length (d + 1) (p + 1) A
  have h2 := flat_length (2 * K + 1) q M
  unfold bitsOf
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, h1, h2] <;> omega)]
  rw [List.length_append, h1, h2, Nat.sub_self]
  rfl

theorem bits_T (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    (bitsOf p d q K A M).getD ((p + 1) * (d + 1) + q * (2 * K + 1) + 1) false = true := by
  have h1 := flat_length (d + 1) (p + 1) A
  have h2 := flat_length (2 * K + 1) q M
  unfold bitsOf
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append, h1, h2] <;> omega)]
  rw [List.length_append, h1, h2, Nat.add_sub_cancel_left]
  rfl

def fw : ℕ := (p + 1) * (d + 1) + q * (2 * K + 1)

def tw : ℕ := (p + 1) * (d + 1) + q * (2 * K + 1) + 1

open scoped Classical in
noncomputable def mwz (e : Fin q) (z : ℤ) : ℕ :=
  if 0 ≤ z + K ∧ z + K ≤ 2 * K then (p + 1) * (d + 1) + (e.val * (2 * K + 1) + (z + K).toNat)
  else fw p d q K

theorem mwz_lt (e : Fin q) (z : ℤ) : mwz p d q K e z < NN p d q K := by
  unfold mwz NN fw
  have he := e.isLt
  split_ifs with h
  · have : (z + K).toNat ≤ 2 * K := by omega
    have : e.val * (2 * K + 1) + (2 * K + 1) ≤ q * (2 * K + 1) := by nlinarith
    omega
  · omega

theorem mwz_sem (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (e : Fin q) (z : ℤ) :
    ((bitsOf p d q K A M).getD (mwz p d q K e z) false = true ↔
      ∃ k : Fin (2 * K + 1), z = (k.val : ℤ) - K ∧ M e k = true) := by
  unfold mwz
  split_ifs with h
  · have hk : (z + K).toNat < 2 * K + 1 := by omega
    have := bits_M p d q K A M e ⟨(z + K).toNat, hk⟩
    simp only at this
    rw [this]
    constructor
    · intro hm
      exact ⟨⟨(z + K).toNat, hk⟩, by simp; omega, hm⟩
    · rintro ⟨k, hz, hm⟩
      have : (⟨(z + K).toNat, hk⟩ : Fin (2 * K + 1)) = k := by
        ext; simp; omega
      rw [this]; exact hm
  · rw [show fw p d q K = (p + 1) * (d + 1) + q * (2 * K + 1) from rfl, bits_F]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro k hz
    have := k.isLt
    omega

end Inst

section Main

variable (n p d q K : ℕ) (G : SimpleGraph (Fin n)) (root : Fin n) (tip : Fin (p + 1) → Fin n)
  (u v : Fin q → Fin (p + 1)) (lev : Fin (p + 1) → Fin (d + 1) → ℤ)

def menuP (M : Fin q → Fin (2 * K + 1) → Bool) (e : Fin q) (z : ℤ) : Prop :=
  ∃ k : Fin (2 * K + 1), z = (k.val : ℤ) - K ∧ M e k = true

def RP (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (i j : Fin (p + 1)) (a b : Fin (d + 1)) : Prop :=
  (A i a = true ∧ |6 * (lev i a)| ≤ (G.dist root (tip i) : ℤ)) ∧
    (A j b = true ∧ |6 * (lev j b)| ≤ (G.dist root (tip j) : ℤ)) ∧ (i = j → a = b) ∧
    |6 * (lev i a - lev j b)| ≤ (G.dist (tip i) (tip j) : ℤ) ∧
    (∀ e, u e = i → v e = j → menuP q K M e (lev j b - lev i a)) ∧
    (∀ e, u e = j → v e = i → menuP q K M e (lev i a - lev j b))

def stat (i j : Fin (p + 1)) (a b : Fin (d + 1)) : Prop :=
  |6 * (lev i a)| ≤ (G.dist root (tip i) : ℤ) ∧ |6 * (lev j b)| ≤ (G.dist root (tip j) : ℤ) ∧
    (i = j → a = b) ∧ |6 * (lev i a - lev j b)| ≤ (G.dist (tip i) (tip j) : ℤ)

open scoped Classical in
noncomputable def LL (τ : Fin (p + 1) × Fin (p + 1) × Fin (d + 1) × Fin (d + 1)) : List ℕ :=
  [τ.1.val * (d + 1) + τ.2.2.1.val, τ.2.1.val * (d + 1) + τ.2.2.2.val,
    if stat n p d G root tip lev τ.1 τ.2.1 τ.2.2.1 τ.2.2.2 then tw p d q K else fw p d q K] ++
  (ul (Fin q)).map (fun e => if u e = τ.1 ∧ v e = τ.2.1 then
    mwz p d q K e (lev τ.2.1 τ.2.2.2 - lev τ.1 τ.2.2.1) else tw p d q K) ++
  (ul (Fin q)).map (fun e => if u e = τ.2.1 ∧ v e = τ.1 then
    mwz p d q K e (lev τ.1 τ.2.2.1 - lev τ.2.1 τ.2.2.2) else tw p d q K)

theorem LL_lt (τ : Fin (p + 1) × Fin (p + 1) × Fin (d + 1) × Fin (d + 1)) :
    ∀ w ∈ LL n p d q K G root tip u v lev τ, w < NN p d q K := by
  obtain ⟨i, j, a, b⟩ := τ
  have hA : ∀ (i : Fin (p + 1)) (a : Fin (d + 1)), i.val * (d + 1) + a.val < NN p d q K := by
    intro i a
    have := i.isLt; have := a.isLt
    have : i.val * (d + 1) + a.val < (p + 1) * (d + 1) := by nlinarith
    unfold NN; omega
  have hT : tw p d q K < NN p d q K := by unfold tw NN; omega
  have hF : fw p d q K < NN p d q K := by unfold fw NN; omega
  intro w hw
  simp only [LL, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | rfl | rfl) | ⟨e, -, rfl⟩) | ⟨e, -, rfl⟩
  · exact hA i a
  · exact hA j b
  · split_ifs <;> assumption
  · split_ifs
    · exact mwz_lt p d q K e _
    · exact hT
  · split_ifs
    · exact mwz_lt p d q K e _
    · exact hT

theorem LL_len (τ : Fin (p + 1) × Fin (p + 1) × Fin (d + 1) × Fin (d + 1)) :
    (LL n p d q K G root tip u v lev τ).length ≤ 3 + 2 * q := by
  simp [LL, ul_length]
  omega

open scoped Classical in
theorem LL_sem (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool)
    (i j : Fin (p + 1)) (a b : Fin (d + 1)) :
    (∀ w ∈ LL n p d q K G root tip u v lev (i, j, a, b), (bitsOf p d q K A M).getD w false = true) ↔
      RP n p d q K G root tip u v lev A M i j a b := by
  have hT : (bitsOf p d q K A M).getD (tw p d q K) false = true := bits_T p d q K A M
  have hF : (bitsOf p d q K A M).getD (fw p d q K) false = false := bits_F p d q K A M
  have hst : ((bitsOf p d q K A M).getD (if stat n p d G root tip lev i j a b then tw p d q K
      else fw p d q K) false = true) ↔ stat n p d G root tip lev i j a b := by
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => hT⟩
    · exact ⟨fun e => by rw [hF] at e; exact absurd e (by decide), fun e => absurd e h⟩
  have he1 : ∀ e, ((bitsOf p d q K A M).getD (if u e = i ∧ v e = j then
      mwz p d q K e (lev j b - lev i a) else tw p d q K) false = true) ↔
      (u e = i → v e = j → menuP q K M e (lev j b - lev i a)) := by
    intro e
    split_ifs with h
    · rw [mwz_sem]; unfold menuP; exact ⟨fun h' _ _ => h', fun h' => h' h.1 h.2⟩
    · simp only [hT, true_iff]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
  have he2 : ∀ e, ((bitsOf p d q K A M).getD (if u e = j ∧ v e = i then
      mwz p d q K e (lev i a - lev j b) else tw p d q K) false = true) ↔
      (u e = j → v e = i → menuP q K M e (lev i a - lev j b)) := by
    intro e
    split_ifs with h
    · rw [mwz_sem]; unfold menuP; exact ⟨fun h' _ _ => h', fun h' => h' h.1 h.2⟩
    · simp only [hT, true_iff]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
  simp only [LL, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  rw [bits_A, bits_A, hst]
  have m1 : (∀ e ∈ ul (Fin q), (bitsOf p d q K A M).getD (if u e = i ∧ v e = j then
      mwz p d q K e (lev j b - lev i a) else tw p d q K) false = true) ↔
      ∀ e, u e = i → v e = j → menuP q K M e (lev j b - lev i a) :=
    ⟨fun h e => (he1 e).1 (h e (mem_ul e)), fun h e _ => (he1 e).2 (h e)⟩
  have m2 : (∀ e ∈ ul (Fin q), (bitsOf p d q K A M).getD (if u e = j ∧ v e = i then
      mwz p d q K e (lev i a - lev j b) else tw p d q K) false = true) ↔
      ∀ e, u e = j → v e = i → menuP q K M e (lev i a - lev j b) :=
    ⟨fun h e => (he2 e).1 (h e (mem_ul e)), fun h e _ => (he2 e).2 (h e)⟩
  rw [m1, m2]
  unfold RP stat
  tauto

theorem RP_symm (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) :
    Symm (RP n p d q K G root tip u v lev A M) := by
  intro i j a b ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h2, h1, fun e => (h3 e.symm).symm, ?_, h6, h5⟩
  rw [SimpleGraph.dist_comm, show lev j b - lev i a = -(lev i a - lev j b) by ring, mul_neg, abs_neg]
  exact h4

theorem good_iff (side : Fin n → Bool) (hc : G.Connected) (hroot : side root = false)
    (hb : ∀ x y, G.Adj x y → side x ≠ side y) (htip : ∀ i, side (tip i) = false)
    (A : Fin (p + 1) → Fin (d + 1) → Bool) (M : Fin q → Fin (2 * K + 1) → Bool) (h : Fin (p + 1) → Fin (d + 1)) :
    ((∀ i, A i (h i) = true) ∧ ∃ (H : Fin n → ℤ) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
      H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : ℤ)) ∧
      (∀ x y, G.Adj x y → |H x - H y| = 1) ∧ (∀ i, H (tip i) = 6 * lev i (h i)) ∧
      ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
        menuP q K M e (lev (v e) (h (v e)) - lev (u e) (h (u e)))) ↔
    Sol (RP n p d q K G root tip u v lev A M) h := by
  have ge := graph_equiv G side hc hb root hroot tip htip (fun i => 6 * lev i (h i))
    (fun i => by omega)
  constructor
  · rintro ⟨hA, H, f, mid, h0, -, hH, ht, he⟩
    obtain ⟨b1, b2⟩ := ge.1 ⟨H, h0, hH, ht⟩
    intro i j
    refine ⟨⟨hA i, b1 i⟩, ⟨hA j, b1 j⟩, fun e => by rw [e], ?_, ?_, ?_⟩
    · rw [mul_sub]; exact b2 i j
    · intro e h1 h2
      have := (he e).2.2
      rw [h1, h2] at this
      exact this
    · intro e h1 h2
      have := (he e).2.2
      rw [h1, h2] at this
      exact this
  · intro hs
    have b1 : ∀ i, |6 * lev i (h i)| ≤ (G.dist root (tip i) : ℤ) := fun i => (hs i i).1.2
    have b2 : ∀ i j, |6 * lev i (h i) - 6 * lev j (h j)| ≤ (G.dist (tip i) (tip j) : ℤ) := by
      intro i j; rw [← mul_sub]; exact (hs i j).2.2.2.1
    obtain ⟨H, h0, hH, ht⟩ := ge.2 ⟨b1, b2⟩
    refine ⟨fun i => (hs i i).1.1, H, fun x => ⟨(H x % 3).toNat, by omega⟩, fun _ => ⟨1, by omega⟩,
      h0, fun x => ?_, hH, ht, fun e => ?_⟩
    · simp only
      have : 0 ≤ H x % 3 := Int.emod_nonneg _ (by norm_num)
      omega
    · have z : ∀ i, (H (tip i) % 3).toNat = 0 := by
        intro i; rw [ht i]; omega
      refine ⟨?_, ?_, (hs (u e) (v e)).2.2.2.2.1 e rfl rfl⟩
      · intro hh
        have := congrArg Fin.val hh
        simp only at this
        rw [z] at this
        omega
      · intro hh
        have := congrArg Fin.val hh
        simp only at this
        rw [z] at this
        omega

theorem size_ok' (s p d q : ℕ) (hp : p + 1 ≤ s) (hd : d + 1 ≤ s) (hqs : q + 2 ≤ s) :
    (3 + 2 * q + 1) * ((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) +
      ((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) *
        (((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) *
          (3 * ((p + 1) * (d + 1)) + (d + 1 + 1) * (p + 1) + (p + 1 + 2))) + (d + 1) + 1 ≤
    (32 * s) ^ 16 := by
  have hq : 3 + 2 * q + 1 ≤ 4 * s := by omega
  have hs1 : 1 ≤ s := by omega
  have hcn : 3 * ((p + 1) * (d + 1)) + (d + 1 + 1) * (p + 1) + (p + 1 + 2) ≤ 8 * (s * s) := by
    have h1 : (p + 1) * (d + 1) ≤ s * s := Nat.mul_le_mul hp hd
    have h2 : (d + 1 + 1) * (p + 1) ≤ (s + s) * s := Nat.mul_le_mul (by omega) hp
    have h3 : s ≤ s * s := Nat.le_mul_of_pos_left s hs1
    nlinarith
  have hM : (p + 1) * ((p + 1) * ((d + 1) * (d + 1))) ≤ s * (s * (s * s)) :=
    Nat.mul_le_mul hp (Nat.mul_le_mul hp (Nat.mul_le_mul hd hd))
  have step1 : (3 + 2 * q + 1) * ((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) +
      ((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) *
        (((p + 1) * ((p + 1) * ((d + 1) * (d + 1)))) *
          (3 * ((p + 1) * (d + 1)) + (d + 1 + 1) * (p + 1) + (p + 1 + 2))) + (d + 1) + 1 ≤
      (4 * s) * (s * (s * (s * s))) + (s * (s * (s * s))) * ((s * (s * (s * s))) * (8 * (s * s)))
        + s + 1 := by
    have a1 := Nat.mul_le_mul hq hM
    have a2 := Nat.mul_le_mul hM (Nat.mul_le_mul hM hcn)
    omega
  have e2 : (4 * s) * (s * (s * (s * s))) + (s * (s * (s * s))) * ((s * (s * (s * s))) * (8 * (s * s)))
      + s + 1 = 4 * s ^ 5 + 8 * s ^ 10 + s + 1 := by ring
  have h5 : s ^ 5 ≤ s ^ 10 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h1 : s ≤ s ^ 10 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 10 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 10 := Nat.one_le_pow _ _ hs1
  have h16 : s ^ 10 ≤ s ^ 16 := Nat.pow_le_pow_right hs1 (by norm_num)
  have e3 : (32 * s) ^ 16 = 32 ^ 16 * s ^ 16 := by rw [mul_pow]
  rw [e3]
  have h14 : 14 * s ^ 10 ≤ 32 ^ 16 * s ^ 16 := Nat.mul_le_mul (by norm_num) h16
  omega

end Main


end PEqualNP.Outside.L_meta_61176_aux

open PEqualNP.Outside.L_meta_61176_aux PEqualNP.CircuitLowerBounds in
theorem PEqualNP.Outside.L_meta_61176 :
letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n p d q K : Nat, let P := Fin (p+1)
  let J := Fin (d+1)
  let W := Fin (2*K+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (root : Fin n)
      (tip : P → Fin n) (u v : Fin q → P) (lev : P → J → Int),
    G.Connected → side root = false → (∀ x y, G.Adj x y → side x ≠ side y) →
    (∀ i, side (tip i) = false) →
    let inputs := (p+1)*(d+1)+q*(2*K+1)+2
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : P → J → P → J → Nat),
      PEqualNP.MetaComplexity.Monotone2 C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ (32*(n+p+d+q+K+2))^16 ∧ C.output < inputs+C.size ∧
      (∀ i a j b, tap i a j b < inputs+C.size) ∧
      ∀ (A : P → J → Bool) (M : Fin q → W → Bool),
        let bits := (List.ofFn (fun i => List.ofFn (A i))).flatten ++
          (List.ofFn (fun e => List.ofFn (M e))).flatten ++ [false,true]
        let unary := fun i a => A i a = true ∧
          |6*(lev i a)| ≤ (G.dist root (tip i) : Int)
        let menu := fun e (z : Int) => ∃ k : W, z = (k.val : Int)-K ∧ M e k = true
        let R := fun i j a b => unary i a ∧ unary j b ∧ (i = j → a = b) ∧
          |6*(lev i a-lev j b)| ≤ (G.dist (tip i) (tip j) : Int) ∧
          (∀ e, u e = i → v e = j → menu e (lev j b-lev i a)) ∧
          (∀ e, u e = j → v e = i → menu e (lev i a-lev j b))
        (∃ m : P → J → J → J → J,
          (∀ i a b, m i a a b = a ∧ m i a b a = a ∧ m i b a a = a) ∧
          ∀ i j a b c x y z, R i j a x → R i j b y → R i j c z →
            R i j (m i a b c) (m j x y z)) →
        let good := fun (a : P → J) => (∀ i, A i (a i) = true) ∧
          ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
            H root = 0 ∧ (∀ x, H x % 3 = ((f x).val : Int)) ∧
            (∀ x y, G.Adj x y → |H x-H y|=1) ∧ (∀ i, H (tip i)=6*lev i (a i)) ∧
            ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
              menu e (lev (v e) (a (v e))-lev (u e) (a (u e)))
        let val := fun k => (C.wires bits).getD k false = true
        (val C.output ↔ ∃ h, good h) ∧
        (∀ i a j b, val (tap i a j b) ↔ ∃ h, good h ∧ h i = a ∧ h j = b) ∧
        (∀ (S : Finset P) (a : P → J),
          (∃ h, good h ∧ ∀ i ∈ S, h i = a i) ↔
            val C.output ∧ ∀ i ∈ S, ∀ j ∈ S, val (tap i (a i) j (a j))) := by
  intro n p d q K P J W G side root tip u v lev hc hroot hb htip inputs
  have hLt := LL_lt n p d q K G root tip u v lev
  have hLl := LL_len n p d q K G root tip u v lev
  obtain ⟨hI, hlen, hout, htap, -⟩ := machine (NN p d q K) (LL n p d q K G root tip u v lev)
    (3 + 2 * q) (0 : Fin (p + 1)) hLt hLl (bitsOf p d q K (fun _ _ => false) (fun _ _ => false))
    (bits_length p d q K _ _)
  let Cc : Circuit := ⟨(fin (NN p d q K) (LL n p d q K G root tip u v lev) 0).1,
    (fin (NN p d q K) (LL n p d q K G root tip u v lev) 0).2⟩
  let tp : Fin (p + 1) → Fin (d + 1) → Fin (p + 1) → Fin (d + 1) → ℕ :=
    fun i a j b => (lastL (NN p d q K) (LL n p d q K G root tip u v lev)).2 (i, j, a, b)
  refine ⟨Cc, tp, inv_mono _ _ _ hI, inv_rb _ _ _ hI, ?_, hout, fun i a j b => (htap (i, j, a, b)).1, ?_⟩
  · show (fin _ _ _).1.length ≤ _
    refine le_trans hlen ?_
    have e1 : PEqualNP.Outside.L_meta_61176_aux.M (Fin (p + 1)) (Fin (d + 1)) =
        (p + 1) * ((p + 1) * ((d + 1) * (d + 1))) := by
      simp [PEqualNP.Outside.L_meta_61176_aux.M, Fintype.card_prod, Fintype.card_fin]
    have e2 : cn (Fin (p + 1)) (Fin (d + 1)) =
        3 * ((p + 1) * (d + 1)) + (d + 1 + 1) * (p + 1) + (p + 1 + 2) := by
      simp [cn, Fintype.card_prod, Fintype.card_fin]
    rw [e1, e2, Fintype.card_fin]
    exact size_ok' _ p d q (by omega) (by omega) (by omega)
  · intro A M bits unary menu R hpoly good val
    have hx : (bitsOf p d q K A M).length = NN p d q K := bits_length p d q K A M
    obtain ⟨-, -, -, htap', hout'⟩ := machine (NN p d q K) (LL n p d q K G root tip u v lev)
      (3 + 2 * q) (0 : Fin (p + 1)) hLt hLl (bitsOf p d q K A M) hx
    have hRL : (fun i j a b => ∀ w ∈ LL n p d q K G root tip u v lev (i, j, a, b),
        (bitsOf p d q K A M).getD w false = true) = RP n p d q K G root tip u v lev A M := by
      funext i j a b
      exact propext (LL_sem n p d q K G root tip u v lev A M i j a b)
    rw [hRL] at htap' hout'
    obtain ⟨m, hm, hmaj⟩ := hpoly
    have hsym := RP_symm n p d q K G root tip u v lev A M
    have hdiag : ∀ i a c, RP n p d q K G root tip u v lev A M i i a c → a = c :=
      fun i a c h => h.2.2.1 rfl
    have hmaj' : MajC m (RP n p d q K G root tip u v lev A M) := hmaj
    have hgood : ∀ h, good h ↔ Sol (RP n p d q K G root tip u v lev A M) h :=
      fun h => good_iff n p d q K G root tip u v lev side hc hroot hb htip A M h
    have hO : val Cc.output ↔ ∃ h, Sol (RP n p d q K G root tip u v lev A M) h := by
      refine hout'.trans ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        obtain ⟨h, hs, -, -⟩ := (proj _ m hsym hm hmaj' hdiag 0 0 a a).1 ha
        exact ⟨h, hs⟩
      · rintro ⟨h, hs⟩
        exact ⟨h 0, (proj _ m hsym hm hmaj' hdiag 0 0 (h 0) (h 0)).2 ⟨h, hs, rfl, rfl⟩⟩
    have hT : ∀ i a j b, val (tp i a j b) ↔
        iter (RP n p d q K G root tip u v lev A M) (Fintype.card (P × P × J × J)) i j a b :=
      fun i a j b => (htap' (i, j, a, b)).2
    refine ⟨?_, ?_, ?_⟩
    · rw [hO]
      exact ⟨fun ⟨h, hs⟩ => ⟨h, (hgood h).2 hs⟩, fun ⟨h, hg⟩ => ⟨h, (hgood h).1 hg⟩⟩
    · intro i a j b
      rw [hT, proj _ m hsym hm hmaj' hdiag i j a b]
      exact ⟨fun ⟨h, hs, h1, h2⟩ => ⟨h, (hgood h).2 hs, h1, h2⟩,
        fun ⟨h, hg, h1, h2⟩ => ⟨h, (hgood h).1 hg, h1, h2⟩⟩
    · intro S a
      simp only [hO, hT]
      rw [← part _ m hsym hm hmaj' hdiag S a]
      exact ⟨fun ⟨h, hg, hS⟩ => ⟨h, (hgood h).1 hg, hS⟩, fun ⟨h, hs, hS⟩ => ⟨h, (hgood h).2 hs, hS⟩⟩
