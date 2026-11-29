import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace PEqualNP.Outside.L_lib_2844_aux

open Classical in
def step (m : Nat) (wrap : Bool) (a b : Fin m) : Prop :=
  a.val + 1 = b.val ∨ (wrap = true ∧ a.val + 1 = m ∧ b.val = 0)

def forward (m : Nat) (wrap brick : Bool) (u v : Fin m × Fin m) : Prop :=
  (u.1 = v.1 ∧ step m wrap u.2 v.2) ∨
  (u.2 = v.2 ∧ step m wrap u.1 v.1 ∧ (brick = false ∨ (u.1.val + u.2.val) % 2 = 0))

def link (m : Nat) (wrap brick : Bool) (u v : Fin m × Fin m) : Prop :=
  forward m wrap brick u v ∨ forward m wrap brick v u

def realizes {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (cap : V → Nat) (budget : Nat) : Prop :=
  ∃ k : Nat, ∃ L R : Fin k → Finset V,
    (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i)) ∧
    (∀ u v, A u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ∧
    (∀ v, (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card ≤ cap v) ∧
    Finset.univ.sum (fun i => (L i).card + (R i).card) ≤ budget

lemma realizes_of_finset {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (A : V → V → Prop) (cap : V → Nat)
    (S : Finset α) (L0 R0 : α → Finset V)
    (hvalid : ∀ x ∈ S, (L0 x).Nonempty ∧ (R0 x).Nonempty ∧ Disjoint (L0 x) (R0 x))
    (hcov : ∀ u v, A u v ↔ ∃ x ∈ S, (u ∈ L0 x ∧ v ∈ R0 x) ∨ (v ∈ L0 x ∧ u ∈ R0 x))
    (hcap : ∀ v, (S.filter (fun x => v ∈ L0 x ∨ v ∈ R0 x)).card ≤ cap v) :
    ∃ B, realizes A cap B := by
  let e : S ≃ Fin S.card := S.equivFin
  let L : Fin S.card → Finset V := fun i => L0 (e.symm i).1
  let R : Fin S.card → Finset V := fun i => R0 (e.symm i).1
  refine ⟨Finset.univ.sum (fun i => (L i).card + (R i).card), S.card, L, R, ?_, ?_, ?_, le_rfl⟩
  · intro i
    exact hvalid (e.symm i).1 (e.symm i).2
  · intro u v
    rw [hcov u v]
    constructor
    · rintro ⟨x, hx, h⟩
      refine ⟨e ⟨x, hx⟩, ?_⟩
      simpa [L, R] using h
    · rintro ⟨i, h⟩
      exact ⟨(e.symm i).1, (e.symm i).2, h⟩
  · intro v
    have hle : (Finset.univ.filter (fun i : Fin S.card => v ∈ L i ∨ v ∈ R i)).card ≤
        (S.filter (fun x => v ∈ L0 x ∨ v ∈ R0 x)).card := by
      apply Finset.card_le_card_of_injOn (fun i => (e.symm i).1)
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(e.symm i).2, hi⟩
      · intro i _ j _ hij
        have : e.symm i = e.symm j := Subtype.ext hij
        exact e.symm.injective this
    exact le_trans hle (hcap v)

lemma grid_part {n : Nat} (U : Finset (Fin (2 * n + 2) × Fin (2 * n + 2))) :
    ∃ B, realizes (fun u v => u ∈ U ∧ v ∈ U ∧ link (2 * n + 2) false false u v) (fun _ => 2) B := by
  let m := 2 * n + 2
  let V := Fin m × Fin m
  let Q := Fin (m + 1) × Fin (m + 1)
  let L0 : Q → Finset V := fun q =>
    U.filter (fun u =>
      (u.1.val + 1 = q.1.val ∧ u.2.val + 1 = q.2.val) ∨
      (u.1.val = q.1.val ∧ u.2.val = q.2.val))
  let R0 : Q → Finset V := fun q =>
    U.filter (fun u =>
      (u.1.val + 1 = q.1.val ∧ u.2.val = q.2.val) ∨
      (u.1.val = q.1.val ∧ u.2.val + 1 = q.2.val))
  let S : Finset Q := Finset.univ.filter (fun q =>
    (q.1.val + q.2.val) % 2 = 0 ∧ (L0 q).Nonempty ∧ (R0 q).Nonempty)
  apply realizes_of_finset _ _ S L0 R0
  · intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨hq.2.1, hq.2.2, ?_⟩
    rw [Finset.disjoint_left]
    intro u huL huR
    simp only [L0, R0, Finset.mem_filter] at huL huR
    omega
  · intro u v
    constructor
    · rintro ⟨huU, hvU, hlink⟩
      have hdir : ∀ a b : V, a ∈ U → b ∈ U → forward m false false a b →
          ∃ q ∈ S, (a ∈ L0 q ∧ b ∈ R0 q) ∨ (b ∈ L0 q ∧ a ∈ R0 q) := by
        intro a b haU hbU hf
        rcases hf with ⟨h1, hs⟩ | ⟨h2, hs, _⟩
        · rcases hs with hs | ⟨hc, _, _⟩
          · by_cases hp : (a.1.val + b.2.val) % 2 = 0
            · let q : Q := (⟨a.1.val, by omega⟩, ⟨b.2.val, by omega⟩)
              have haR : a ∈ R0 q := by
                rw [Finset.mem_filter]; exact ⟨haU, Or.inr ⟨rfl, hs⟩⟩
              have hbL : b ∈ L0 q := by
                rw [Finset.mem_filter]; exact ⟨hbU, Or.inr ⟨congrArg Fin.val h1.symm, rfl⟩⟩
              have hqS : q ∈ S := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp, ⟨b, hbL⟩, ⟨a, haR⟩⟩
              exact ⟨q, hqS, Or.inr ⟨hbL, haR⟩⟩
            · let q : Q := (⟨a.1.val + 1, by omega⟩, ⟨b.2.val, by omega⟩)
              have haL : a ∈ L0 q := by
                rw [Finset.mem_filter]; exact ⟨haU, Or.inl ⟨rfl, hs⟩⟩
              have hbR : b ∈ R0 q := by
                rw [Finset.mem_filter]; exact ⟨hbU, Or.inl ⟨by rw [← h1], rfl⟩⟩
              have hqS : q ∈ S := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [q]; omega, ⟨a, haL⟩, ⟨b, hbR⟩⟩
              exact ⟨q, hqS, Or.inl ⟨haL, hbR⟩⟩
          · cases hc
        · rcases hs with hs | ⟨hc, _, _⟩
          · by_cases hp : (b.1.val + a.2.val) % 2 = 0
            · let q : Q := (⟨b.1.val, by omega⟩, ⟨a.2.val, by omega⟩)
              have haR : a ∈ R0 q := by
                rw [Finset.mem_filter]; exact ⟨haU, Or.inl ⟨hs, rfl⟩⟩
              have hbL : b ∈ L0 q := by
                rw [Finset.mem_filter]; exact ⟨hbU, Or.inr ⟨rfl, congrArg Fin.val h2.symm⟩⟩
              have hqS : q ∈ S := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp, ⟨b, hbL⟩, ⟨a, haR⟩⟩
              exact ⟨q, hqS, Or.inr ⟨hbL, haR⟩⟩
            · let q : Q := (⟨b.1.val, by omega⟩, ⟨a.2.val + 1, by omega⟩)
              have haL : a ∈ L0 q := by
                rw [Finset.mem_filter]; exact ⟨haU, Or.inl ⟨hs, rfl⟩⟩
              have hbR : b ∈ R0 q := by
                rw [Finset.mem_filter]; exact ⟨hbU, Or.inr ⟨rfl, by rw [← h2]⟩⟩
              have hqS : q ∈ S := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [q]; omega, ⟨a, haL⟩, ⟨b, hbR⟩⟩
              exact ⟨q, hqS, Or.inl ⟨haL, hbR⟩⟩
          · cases hc
      rcases hlink with hf | hf
      · exact hdir u v huU hvU hf
      · obtain ⟨q, hq, h⟩ := hdir v u hvU huU hf
        exact ⟨q, hq, h.symm⟩
    · rintro ⟨q, _, h⟩
      have hback : ∀ a b : V, a ∈ L0 q → b ∈ R0 q → a ∈ U ∧ b ∈ U ∧ link m false false a b := by
        intro a b ha hb
        simp only [L0, R0, Finset.mem_filter] at ha hb
        refine ⟨ha.1, hb.1, ?_⟩
        rcases ha.2 with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases hb.2 with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · exact Or.inl (Or.inl ⟨Fin.ext (by omega), Or.inl (by omega)⟩)
        · exact Or.inl (Or.inr ⟨Fin.ext (by omega), Or.inl (by omega), Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨Fin.ext (by omega), Or.inl (by omega), Or.inl rfl⟩)
        · exact Or.inr (Or.inl ⟨Fin.ext (by omega), Or.inl (by omega)⟩)
      rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hback u v hu hv
      · obtain ⟨hvU, huU, hl⟩ := hback v u hv hu
        exact ⟨huU, hvU, hl.symm⟩
  · intro v
    by_cases hp : (v.1.val + v.2.val) % 2 = 0
    · let q1 : Q := (⟨v.1.val, by omega⟩, ⟨v.2.val, by omega⟩)
      let q2 : Q := (⟨v.1.val + 1, by omega⟩, ⟨v.2.val + 1, by omega⟩)
      have hsub : S.filter (fun q => v ∈ L0 q ∨ v ∈ R0 q) ⊆ {q1, q2} := by
        intro q hq
        simp only [S, L0, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hq.2 with hL | hR
        · rcases hL.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr (Prod.ext (Fin.ext (by dsimp [q2]; omega)) (Fin.ext (by dsimp [q2]; omega)))
          · exact Or.inl (Prod.ext (Fin.ext (by dsimp [q1]; omega)) (Fin.ext (by dsimp [q1]; omega)))
        · rcases hR.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
    · let q1 : Q := (⟨v.1.val + 1, by omega⟩, ⟨v.2.val, by omega⟩)
      let q2 : Q := (⟨v.1.val, by omega⟩, ⟨v.2.val + 1, by omega⟩)
      have hsub : S.filter (fun q => v ∈ L0 q ∨ v ∈ R0 q) ⊆ {q1, q2} := by
        intro q hq
        simp only [S, L0, R0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hq.2 with hL | hR
        · rcases hL.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        · rcases hR.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Prod.ext (Fin.ext (by dsimp [q1]; omega)) (Fin.ext (by dsimp [q1]; omega)))
          · exact Or.inr (Prod.ext (Fin.ext (by dsimp [q2]; omega)) (Fin.ext (by dsimp [q2]; omega)))
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

def nextFin {m : Nat} (hm : 0 < m) (a : Fin m) : Fin m :=
  ⟨if a.val + 1 = m then 0 else a.val + 1, by split_ifs <;> omega⟩

def prevFin {m : Nat} (hm : 0 < m) (a : Fin m) : Fin m :=
  ⟨if a.val = 0 then m - 1 else a.val - 1, by split_ifs <;> omega⟩

lemma step_next {m : Nat} (hm : 0 < m) {wrap : Bool} {a b : Fin m}
    (h : step m wrap a b) : b = nextFin hm a ∧ a = prevFin hm b := by
  rcases h with h1 | ⟨_, h1, h2⟩
  · constructor
    · apply Fin.ext; dsimp [nextFin]; split_ifs <;> omega
    · apply Fin.ext; dsimp [prevFin]; split_ifs <;> omega
  · constructor
    · apply Fin.ext; dsimp [nextFin]; split_ifs <;> omega
    · apply Fin.ext; dsimp [prevFin]; split_ifs <;> omega

lemma step_parity {n : Nat} {wrap : Bool} {a b : Fin (2 * n + 2)}
    (h : step (2 * n + 2) wrap a b) : (a.val + b.val) % 2 = 1 := by
  rcases h with h1 | ⟨_, h1, h2⟩ <;> omega

lemma step_ne {n : Nat} {wrap : Bool} {a b : Fin (2 * n + 2)}
    (h : step (2 * n + 2) wrap a b) : a ≠ b := by
  intro heq; subst heq
  rcases h with h1 | ⟨_, h1, h2⟩ <;> omega

def outEdge (m : Nat) (wrap : Bool) (c v : Fin m × Fin m) : Prop :=
  (c.1.val % 2 = 0 ∧ c.2.val % 2 = 1 ∧ c.1 = v.1 ∧ (step m wrap v.2 c.2 ∨ step m wrap c.2 v.2)) ∨
  (c.1.val % 2 = 1 ∧ c.2.val % 2 = 0 ∧ ((c.1 = v.1 ∧ step m wrap c.2 v.2) ∨ (c.2 = v.2 ∧ step m wrap v.1 c.1))) ∨
  (c.1.val % 2 = 1 ∧ c.2.val % 2 = 1 ∧ ((c.1 = v.1 ∧ step m wrap c.2 v.2) ∨ (c.2 = v.2 ∧ step m wrap c.1 v.1)))

lemma brick_upper {n : Nat} (wrap : Bool) :
    ∃ D : Finset (Fin (2 * n + 2) × Fin (2 * n + 2)),
      D.card ≤ (n + 1) ^ 2 ∧
      ∃ B, realizes (link (2 * n + 2) wrap true) (fun v => if v ∈ D then 3 else 2) B := by
  classical
  let m := 2 * n + 2
  have hm : 0 < m := by omega
  let V := Fin m × Fin m
  let D : Finset V := Finset.univ.filter (fun v => v.1.val % 2 = 0 ∧ v.2.val % 2 = 0)
  have hDcard : D.card = (n + 1) ^ 2 := by
    have hbij : D.card = (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).card := by
      symm
      apply Finset.card_bij (fun p _ => (⟨2 * p.1.val, by omega⟩, ⟨2 * p.2.val, by omega⟩))
      · intro p _
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro p1 _ p2 _ h
        have h1 : 2 * p1.1.val = 2 * p2.1.val := congrArg (fun x : V => x.1.val) h
        have h2 : 2 * p1.2.val = 2 * p2.2.val := congrArg (fun x : V => x.2.val) h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro v hv
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨(⟨v.1.val / 2, by omega⟩, ⟨v.2.val / 2, by omega⟩), Finset.mem_univ _, ?_⟩
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  refine ⟨D, le_of_eq hDcard, ?_⟩
  let L0 : V → Finset V := fun c => {c}
  let R0 : V → Finset V := fun c => Finset.univ.filter (fun v => outEdge m wrap c v)
  let S : Finset V := Finset.univ.filter (fun c => (R0 c).Nonempty)
  apply realizes_of_finset _ _ S L0 R0
  · intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    refine ⟨Finset.singleton_nonempty c, hc, ?_⟩
    rw [Finset.disjoint_singleton_left]
    intro hmem
    simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨_, _, _, hs | hs⟩ | ⟨_, _, ⟨_, hs⟩ | ⟨_, hs⟩⟩ | ⟨_, _, ⟨_, hs⟩ | ⟨_, hs⟩⟩ <;>
      exact step_ne hs rfl
  · intro u v
    have hout_link : ∀ c w, outEdge m wrap c w → link m wrap true c w := by
      intro c w ho
      rcases ho with ⟨_, _, h1, hs | hs⟩ | ⟨hc1, hc2, ⟨h1, hs⟩ | ⟨h2, hs⟩⟩ | ⟨hc1, hc2, ⟨h1, hs⟩ | ⟨h2, hs⟩⟩
      · exact Or.inr (Or.inl ⟨h1.symm, hs⟩)
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
      · have hp := step_parity hs
        exact Or.inr (Or.inr ⟨h2.symm, hs, Or.inr (by omega)⟩)
      · exact Or.inl (Or.inl ⟨h1, hs⟩)
      · exact Or.inl (Or.inr ⟨h2, hs, Or.inr (by omega)⟩)
    have hfwd_out : ∀ a b, forward m wrap true a b → outEdge m wrap a b ∨ outEdge m wrap b a := by
      intro a b hf
      rcases hf with ⟨h1, hs⟩ | ⟨h2, hs, hb⟩
      · have hp := step_parity hs
        by_cases ha1 : a.1.val % 2 = 0
        · by_cases ha2 : a.2.val % 2 = 1
          · exact Or.inl (Or.inl ⟨ha1, ha2, h1, Or.inr hs⟩)
          · exact Or.inr (Or.inl ⟨by rw [← h1]; exact ha1, by omega, h1.symm, Or.inl hs⟩)
        · by_cases ha2 : a.2.val % 2 = 0
          · exact Or.inl (Or.inr (Or.inl ⟨by omega, ha2, Or.inl ⟨h1, hs⟩⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, Or.inl ⟨h1, hs⟩⟩))
      · rcases hb with hfalse | hp
        · cases hfalse
        · have hsp := step_parity hs
          by_cases ha1 : a.1.val % 2 = 0
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by rw [← h2]; omega, Or.inr ⟨h2.symm, hs⟩⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, Or.inr ⟨h2, hs⟩⟩))
    constructor
    · intro hl
      have ho : outEdge m wrap u v ∨ outEdge m wrap v u := by
        rcases hl with hf | hf
        · exact hfwd_out u v hf
        · exact (hfwd_out v u hf).symm
      rcases ho with huv | hvu
      · have hvR : v ∈ R0 u := by simp [R0, huv]
        exact ⟨u, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hvR⟩,
          Or.inl ⟨Finset.mem_singleton_self u, hvR⟩⟩
      · have huR : u ∈ R0 v := by simp [R0, hvu]
        exact ⟨v, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨u, huR⟩,
          Or.inr ⟨Finset.mem_singleton_self v, huR⟩⟩
    · rintro ⟨c, _, ⟨hcu, hcv⟩ | ⟨hcv, hcu⟩⟩
      · simp only [L0, Finset.mem_singleton] at hcu
        simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at hcv
        subst hcu; exact hout_link u v hcv
      · simp only [L0, Finset.mem_singleton] at hcv
        simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at hcu
        subst hcv; exact (hout_link v u hcu).symm
  · intro v
    by_cases hvD : v ∈ D
    · simp only [hvD, ↓reduceIte]
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hvD
      let c1 : V := (v.1, prevFin hm v.2)
      let c2 : V := (v.1, nextFin hm v.2)
      let c3 : V := (nextFin hm v.1, v.2)
      have hsub : S.filter (fun c => v ∈ L0 c ∨ v ∈ R0 c) ⊆ {c1, c2, c3} := by
        intro c hc
        simp only [S, L0, R0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc
        rcases hc.2 with rfl | ho
        · obtain ⟨w, hw⟩ := hc.1
          simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rcases hw with ⟨_, h2, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases ho with ⟨_, _, h1, hs | hs⟩ | ⟨_, _, ⟨_, hs⟩ | ⟨h2, hs⟩⟩ | ⟨_, _, ⟨_, hs⟩ | ⟨h2, hs⟩⟩
          · exact Or.inr (Or.inl (Prod.ext h1 (step_next hm hs).1))
          · exact Or.inl (Prod.ext h1 (step_next hm hs).2)
          · have hp := step_parity hs; omega
          · exact Or.inr (Or.inr (Prod.ext (step_next hm hs).1 h2))
          · have hp := step_parity hs; omega
          · have hp := step_parity hs; omega
      exact le_trans (Finset.card_le_card hsub) (by
        calc ({c1, c2, c3} : Finset V).card ≤ ({c2, c3} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)
    · simp only [hvD, ↓reduceIte]
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hvD
      by_cases hv1 : v.1.val % 2 = 0
      · have hv2 : v.2.val % 2 = 1 := by omega
        let c1 : V := (prevFin hm v.1, v.2)
        have hsub : S.filter (fun c => v ∈ L0 c ∨ v ∈ R0 c) ⊆ {v, c1} := by
          intro c hc
          simp only [S, L0, R0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hc.2 with rfl | ho
          · exact Or.inl rfl
          · rcases ho with ⟨_, _, _, hs | hs⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨_, hs⟩⟩ | ⟨_, _, ⟨h1, _⟩ | ⟨h2, hs⟩⟩
            · have := step_parity hs; omega
            · have := step_parity hs; omega
            · omega
            · have := step_parity hs; omega
            · omega
            · exact Or.inr (Prod.ext (step_next hm hs).2 h2)
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · let c1 : V := (v.1, prevFin hm v.2)
        have hsub : S.filter (fun c => v ∈ L0 c ∨ v ∈ R0 c) ⊆ {v, c1} := by
          intro c hc
          simp only [S, L0, R0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hc.2 with rfl | ho
          · exact Or.inl rfl
          · rcases ho with ⟨hc1, _, h1, _⟩ | ⟨_, _, ⟨h1, hs⟩ | ⟨_, hs⟩⟩ | ⟨_, _, ⟨h1, hs⟩ | ⟨_, hs⟩⟩
            · omega
            · exact Or.inr (Prod.ext h1 (step_next hm hs).2)
            · have := step_parity hs; omega
            · exact Or.inr (Prod.ext h1 (step_next hm hs).2)
            · have := step_parity hs; omega
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

lemma link_symm {m : Nat} {wrap brick : Bool} {u v : Fin m × Fin m}
    (h : link m wrap brick u v) : link m wrap brick v u := h.symm

lemma link_irrefl {n : Nat} {wrap brick : Bool} (u : Fin (2 * n + 2) × Fin (2 * n + 2)) :
    ¬ link (2 * n + 2) wrap brick u u := by
  intro h
  rcases h with (⟨_, hs⟩ | ⟨_, hs, _⟩) | (⟨_, hs⟩ | ⟨_, hs, _⟩) <;> exact step_ne hs rfl

def vertRow {n : Nat} (u : Fin (2 * n + 2) × Fin (2 * n + 2)) : Fin (2 * n + 2) :=
  if (u.1.val + u.2.val) % 2 = 0 then nextFin (by omega) u.1 else prevFin (by omega) u.1

lemma next_ne_prev {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) :
    nextFin (by omega) a ≠ prevFin (by omega) a := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextFin, prevFin] at hv; split_ifs at hv <;> omega

lemma next_prev {m : Nat} (hm : 0 < m) (a : Fin m) : nextFin hm (prevFin hm a) = a := by
  apply Fin.ext; dsimp [nextFin, prevFin]; split_ifs <;> omega

lemma prev_next {m : Nat} (hm : 0 < m) (a : Fin m) : prevFin hm (nextFin hm a) = a := by
  apply Fin.ext
  by_cases h : a.val + 1 = m
  · simp [nextFin, prevFin, h]; omega
  · simp [nextFin, prevFin, h]

lemma next_ne_self {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) : nextFin (by omega) a ≠ a := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv; split_ifs at hv <;> omega

lemma prev_ne_self {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) : prevFin (by omega) a ≠ a := by
  intro h; have hv := congrArg Fin.val h; dsimp [prevFin] at hv; split_ifs at hv <;> omega

lemma next_parity {n : Nat} (a : Fin (2 * n + 2)) : (nextFin (by omega) a).val % 2 ≠ a.val % 2 := by
  dsimp [nextFin]; split_ifs <;> omega

lemma prev_parity {n : Nat} (a : Fin (2 * n + 2)) : (prevFin (by omega) a).val % 2 ≠ a.val % 2 := by
  dsimp [prevFin]; split_ifs <;> omega

lemma next_next_ne_self {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) :
    nextFin (by omega) (nextFin (by omega) a) ≠ a := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextFin] at hv; split_ifs at hv <;> omega

lemma prev_prev_ne_self {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) :
    prevFin (by omega) (prevFin (by omega) a) ≠ a := by
  intro h; have hv := congrArg Fin.val h; dsimp [prevFin] at hv; split_ifs at hv <;> omega

lemma next_next_ne_prev_prev {n : Nat} (hn : 2 ≤ n) (a : Fin (2 * n + 2)) :
    nextFin (by omega) (nextFin (by omega) a) ≠ prevFin (by omega) (prevFin (by omega) a) := by
  intro h; have hv := congrArg Fin.val h; dsimp [nextFin, prevFin] at hv; split_ifs at hv <;> omega

lemma vertRow_ne {n : Nat} (hn : 2 ≤ n) (u : Fin (2 * n + 2) × Fin (2 * n + 2)) :
    vertRow u ≠ u.1 := by
  dsimp [vertRow]; split_ifs
  · exact next_ne_self hn u.1
  · exact prev_ne_self hn u.1

lemma vertRow_invol {n : Nat} (u : Fin (2 * n + 2) × Fin (2 * n + 2)) :
    vertRow (vertRow u, u.2) = u.1 := by
  dsimp [vertRow]
  split_ifs with h1 h2 h3
  · have := next_parity u.1; omega
  · exact prev_next _ u.1
  · exact next_prev _ u.1
  · have := prev_parity u.1; omega

def isHoriz {n : Nat} (u v : Fin (2 * n + 2) × Fin (2 * n + 2)) : Prop :=
  u.1 = v.1 ∧ (v.2 = nextFin (by omega) u.2 ∨ v.2 = prevFin (by omega) u.2)

def isVert {n : Nat} (u v : Fin (2 * n + 2) × Fin (2 * n + 2)) : Prop :=
  u.2 = v.2 ∧ v.1 = vertRow u

lemma brick_neighbor_hv {n : Nat} {wrap : Bool}
    {u v : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (h : link (2 * n + 2) wrap true u v) : isHoriz u v ∨ isVert u v := by
  have hm : 0 < 2 * n + 2 := by omega
  rcases h with (⟨h1, hs⟩ | ⟨h2, hs, hb⟩) | (⟨h1, hs⟩ | ⟨h2, hs, hb⟩)
  · exact Or.inl ⟨h1, Or.inl (step_next hm hs).1⟩
  · rcases hb with hc | hp
    · cases hc
    · exact Or.inr ⟨h2, by dsimp [vertRow]; rw [if_pos hp]; exact (step_next hm hs).1⟩
  · exact Or.inl ⟨h1.symm, Or.inr (step_next hm hs).2⟩
  · rcases hb with hc | hp
    · cases hc
    · have hsp := step_parity hs
      have hup : (u.1.val + u.2.val) % 2 ≠ 0 := by rw [← h2]; omega
      exact Or.inr ⟨h2.symm, by dsimp [vertRow]; rw [if_neg hup]; exact (step_next hm hs).2⟩

lemma isHoriz_symm {n : Nat} {u v : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (h : isHoriz u v) : isHoriz v u := by
  refine ⟨h.1.symm, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inr (by rw [h2, prev_next])
  · exact Or.inl (by rw [h2, next_prev])

lemma isVert_symm {n : Nat} {u v : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (h : isVert u v) : isVert v u := by
  refine ⟨h.1.symm, ?_⟩
  have hv : v = (vertRow u, u.2) := Prod.ext h.2 h.1.symm
  rw [hv, vertRow_invol]

lemma horiz_col_ne {n : Nat} (hn : 2 ≤ n) {u v : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (h : isHoriz u v) : v.2 ≠ u.2 := by
  rcases h.2 with h2 | h2
  · rw [h2]; exact next_ne_self hn u.2
  · rw [h2]; exact prev_ne_self hn u.2

lemma brick_no_c4_aux {n : Nat} (hn : 2 ≤ n)
    {u1 u2 v1 v2 : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (hu : u1 ≠ u2) (hv : v1 ≠ v2)
    (h11 : isVert u1 v1) (h12 : isHoriz u1 v2)
    (h21 : isHoriz u2 v1 ∨ isVert u2 v1) (h22 : isHoriz u2 v2 ∨ isVert u2 v2) : False := by
  have hrow_ne : v1.1 ≠ v2.1 := by rw [h11.2, ← h12.1]; exact vertRow_ne hn u1
  have hcol_ne : v1.2 ≠ v2.2 := by rw [← h11.1]; exact (horiz_col_ne hn h12).symm
  rcases h21 with hh21 | hv21 <;> rcases h22 with hh22 | hv22
  · exact hrow_ne (hh21.1.symm.trans hh22.1)
  · have hveq : vertRow u1 = vertRow v2 := by
      have hv2u := isVert_symm hv22
      rw [← h11.2, ← hh21.1, hv2u.2]
    have hp : (v2.1.val + v2.2.val) % 2 ≠ (u1.1.val + u1.2.val) % 2 := by
      rw [← h12.1]
      rcases h12.2 with h | h <;> rw [h]
      · have := next_parity u1.2; omega
      · have := prev_parity u1.2; omega
    dsimp [vertRow] at hveq
    rw [← h12.1] at hveq hp
    split_ifs at hveq with h1 h2
    · omega
    · exact next_ne_prev hn u1.1 hveq
    · exact next_ne_prev hn u1.1 hveq.symm
    · omega
  · have hv1u := isVert_symm hv21
    have h11s := isVert_symm h11
    exact hu (Prod.ext (h11s.2.trans hv1u.2.symm) (h11s.1.symm.trans hv1u.1))
  · exact hcol_ne (hv21.1.symm.trans hv22.1)

lemma brick_no_c4 {n : Nat} (hn : 2 ≤ n) {wrap : Bool}
    {u1 u2 v1 v2 : Fin (2 * n + 2) × Fin (2 * n + 2)}
    (hu : u1 ≠ u2) (hv : v1 ≠ v2)
    (h11 : link (2 * n + 2) wrap true u1 v1)
    (h12 : link (2 * n + 2) wrap true u1 v2)
    (h21 : link (2 * n + 2) wrap true u2 v1)
    (h22 : link (2 * n + 2) wrap true u2 v2) : False := by
  have c11 := brick_neighbor_hv h11
  have c12 := brick_neighbor_hv h12
  have c21 := brick_neighbor_hv h21
  have c22 := brick_neighbor_hv h22
  rcases c11 with hh11 | hv11 <;> rcases c12 with hh12 | hv12
  · have hv12_col : v1.2 ≠ v2.2 := fun h => hv (Prod.ext (hh11.1.symm.trans hh12.1) h)
    have hrow_eq : v1.1 = v2.1 := hh11.1.symm.trans hh12.1
    rcases c21 with hh21 | hv21
    · rcases c22 with hh22 | hv22
      · have hcol : u2.2 = u1.2 := by
          have hh21s := isHoriz_symm hh21
          have hh22s := isHoriz_symm hh22
          rcases hh11.2 with a1 | a1 <;> rcases hh12.2 with a2 | a2
          · exact absurd (a1.trans a2.symm) hv12_col
          · rcases hh21s.2 with b1 | b1 <;> rcases hh22s.2 with b2 | b2
            · rw [a1] at b1; rw [a2, next_prev] at b2
              exact absurd (b1.symm.trans b2) (next_next_ne_self hn u1.2)
            · rw [a1] at b1; rw [a2] at b2
              exact absurd (b1.symm.trans b2) (next_next_ne_prev_prev hn u1.2)
            · rw [a1, prev_next] at b1; exact b1
            · rw [a1, prev_next] at b1; exact b1
          · rcases hh21s.2 with b1 | b1 <;> rcases hh22s.2 with b2 | b2
            · rw [a1, next_prev] at b1; exact b1
            · rw [a1, next_prev] at b1; exact b1
            · rw [a1] at b1; rw [a2] at b2
              exact absurd (b2.symm.trans b1) (next_next_ne_prev_prev hn u1.2)
            · rw [a1] at b1; rw [a2, prev_next] at b2
              exact absurd (b1.symm.trans b2) (prev_prev_ne_self hn u1.2)
          · exact absurd (a1.trans a2.symm) hv12_col
        exact hu (Prod.ext (hh11.1.trans hh21.1.symm) hcol.symm)
      · have hv22s := isVert_symm hv22
        exact vertRow_ne hn v2 (by rw [← hv22s.2, hh21.1, hrow_eq])
    · rcases c22 with hh22 | hv22
      · have hv21s := isVert_symm hv21
        exact vertRow_ne hn v1 (by rw [← hv21s.2, hh22.1, ← hrow_eq])
      · exact hv12_col (hv21.1.symm.trans hv22.1)
  · exact brick_no_c4_aux hn hu hv.symm hv12 hh11 c22 c21
  · exact brick_no_c4_aux hn hu hv hv11 hh12 c21 c22
  · exact hv (Prod.ext (hv11.2.trans hv12.2.symm) (hv11.1.symm.trans hv12.1))

open Classical in
lemma brick_deg_le_three {n : Nat} (wrap : Bool)
    (u : Fin (2 * n + 2) × Fin (2 * n + 2)) :
    (Finset.univ.filter (fun v => link (2 * n + 2) wrap true u v)).card ≤ 3 := by
  have hm : 0 < 2 * n + 2 := by omega
  let v1 := (u.1, nextFin hm u.2)
  let v2 := (u.1, prevFin hm u.2)
  let v3 := (vertRow u, u.2)
  have hsub : Finset.univ.filter (fun v => link (2 * n + 2) wrap true u v) ⊆ {v1, v2, v3} := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases brick_neighbor_hv hv with ⟨h1, h2 | h2⟩ | ⟨h2, h1⟩
    · exact Or.inl (Prod.ext h1.symm h2)
    · exact Or.inr (Or.inl (Prod.ext h1.symm h2))
    · exact Or.inr (Or.inr (Prod.ext h1 h2.symm))
  exact le_trans (Finset.card_le_card hsub) (by
    calc ({v1, v2, v3} : Finset _).card ≤ ({v2, v3} : Finset _).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1)

open Classical in
lemma brick_double_count {n : Nat} (hn : 2 ≤ n) (wrap : Bool)
    (D W : Finset (Fin (2 * n + 2) × Fin (2 * n + 2)))
    (B : Nat)
    (hreal : realizes (link (2 * n + 2) wrap true) (fun v => if v ∈ D then 3 else 2) B)
    (hdeg : ∀ v ∈ W, 3 ≤ (Finset.univ.filter (fun u => link (2 * n + 2) wrap true u v)).card) :
    ((W ×ˢ W).filter (fun p => link (2 * n + 2) wrap true p.1 p.2)).card ≤
      2 * W.card + 4 * (W ∩ D).card := by
  let m := 2 * n + 2
  let V := Fin m × Fin m
  rcases hreal with ⟨k, L, R, hvalid, hcov, hcap, _⟩
  have hstar : ∀ i : Fin k, (L i).card = 1 ∨ (R i).card = 1 := by
    intro i
    by_contra h
    push Not at h
    have hL1 : 1 < (L i).card := by
      have := (hvalid i).1.card_pos; omega
    have hR1 : 1 < (R i).card := by
      have := (hvalid i).2.1.card_pos; omega
    obtain ⟨u1, hu1, u2, hu2, hu⟩ := Finset.one_lt_card.mp hL1
    obtain ⟨v1, hv1, v2, hv2, hv⟩ := Finset.one_lt_card.mp hR1
    exact brick_no_c4 hn hu hv
      ((hcov u1 v1).mpr ⟨i, Or.inl ⟨hu1, hv1⟩⟩)
      ((hcov u1 v2).mpr ⟨i, Or.inl ⟨hu1, hv2⟩⟩)
      ((hcov u2 v1).mpr ⟨i, Or.inl ⟨hu2, hv1⟩⟩)
      ((hcov u2 v2).mpr ⟨i, Or.inl ⟨hu2, hv2⟩⟩)
  let center : Fin k → V := fun i =>
    if (L i).card = 1 then (hvalid i).1.choose else (hvalid i).2.1.choose
  have hcenter_mem : ∀ i u v, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i) →
      u = center i ∨ v = center i := by
    intro i u v h
    dsimp [center]
    split_ifs with hL
    · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hL
      have hch : (hvalid i).1.choose = c := by
        have hspec : (hvalid i).1.choose ∈ L i := (hvalid i).1.choose_spec
        have hmem : (hvalid i).1.choose ∈ ({c} : Finset V) := hc ▸ hspec
        exact Finset.mem_singleton.mp hmem
      rw [hch]
      rcases h with ⟨hu, _⟩ | ⟨hv, _⟩
      · exact Or.inl (Finset.mem_singleton.mp (hc ▸ hu))
      · exact Or.inr (Finset.mem_singleton.mp (hc ▸ hv))
    · have hR : (R i).card = 1 := (hstar i).resolve_left hL
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hR
      have hch : (hvalid i).2.1.choose = c := by
        have hspec : (hvalid i).2.1.choose ∈ R i := (hvalid i).2.1.choose_spec
        have hmem : (hvalid i).2.1.choose ∈ ({c} : Finset V) := hc ▸ hspec
        exact Finset.mem_singleton.mp hmem
      rw [hch]
      rcases h with ⟨_, hv⟩ | ⟨_, hu⟩
      · exact Or.inr (Finset.mem_singleton.mp (hc ▸ hv))
      · exact Or.inl (Finset.mem_singleton.mp (hc ▸ hu))
  let isLeafAt : V → V → Prop := fun v u =>
    link m wrap true u v ∧ ∃ i : Fin k, center i = u ∧ (v ∈ L i ∨ v ∈ R i)
  have hedge_orient : ∀ u v, link m wrap true u v → isLeafAt v u ∨ isLeafAt u v := by
    intro u v hl
    obtain ⟨i, hi⟩ := (hcov u v).mp hl
    have hmemU : u ∈ L i ∨ u ∈ R i := by rcases hi with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
    have hmemV : v ∈ L i ∨ v ∈ R i := by rcases hi with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
    rcases hcenter_mem i u v hi with hu | hv
    · exact Or.inl ⟨hl, i, hu.symm, hmemV⟩
    · exact Or.inr ⟨hl.symm, i, hv.symm, hmemU⟩
  have hindeg : ∀ v ∈ W \ D, (Finset.univ.filter (fun u => isLeafAt v u)).card ≤ 1 := by
    intro v hv
    rw [Finset.mem_sdiff] at hv
    have hcapV : (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card ≤ 2 := by
      have := hcap v
      simp only [hv.2, ↓reduceIte] at this
      convert this
    let IC := Finset.univ.filter (fun i => (v ∈ L i ∨ v ∈ R i) ∧ center i = v)
    let IN := Finset.univ.filter (fun i => (v ∈ L i ∨ v ∈ R i) ∧ center i ≠ v)
    have hsplit : IC.card + IN.card = (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card := by
      have hdisj : Disjoint IC IN := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [IC, IN, Finset.mem_filter] at hi1 hi2
        exact hi2.2.2 hi1.2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp only [IC, IN, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hleaf_le : (Finset.univ.filter (fun u => isLeafAt v u)).card ≤ IN.card := by
      have hsurj : Finset.univ.filter (fun u => isLeafAt v u) ⊆ IN.image center := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        obtain ⟨hl, i, hci, hvi⟩ := hu
        have hne : u ≠ v := fun heq => link_irrefl v (heq ▸ hl)
        refine Finset.mem_image.mpr ⟨i, ?_, hci⟩
        simp only [IN, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hvi, by rw [hci]; exact hne⟩
      exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    have hIC_pos : 1 ≤ IC.card := by
      by_contra h0
      have hIC0 : IC.card = 0 := by omega
      have hICempty : IC = ∅ := Finset.card_eq_zero.mp hIC0
      have hsub : Finset.univ.filter (fun u => link m wrap true u v) ⊆
          Finset.univ.filter (fun u => isLeafAt v u) := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        obtain ⟨i, hi⟩ := (hcov u v).mp hu
        have hmemV : v ∈ L i ∨ v ∈ R i := by rcases hi with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
        rcases hcenter_mem i u v hi with hcu | hcv
        · exact ⟨hu, i, hcu.symm, hmemV⟩
        · exfalso
          have hiIC : i ∈ IC := by
            simp only [IC, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hmemV, hcv.symm⟩
          rw [hICempty] at hiIC
          exact Finset.notMem_empty i hiIC
      have h3 : 3 ≤ (Finset.univ.filter (fun u => link m wrap true u v)).card := by
        convert hdeg v hv.1
      have hle1 : (Finset.univ.filter (fun u => link m wrap true u v)).card ≤
          (Finset.univ.filter (fun u => isLeafAt v u)).card := Finset.card_le_card hsub
      have hleaf_le' : (Finset.univ.filter (fun u => isLeafAt v u)).card ≤ IN.card := by
        convert hleaf_le
      omega
    omega
  let W0 := W \ D
  let WD := W ∩ D
  let EW := (W ×ˢ W).filter (fun p => link m wrap true p.1 p.2)
  let E0 := (W0 ×ˢ W0).filter (fun p => link m wrap true p.1 p.2)
  have hE0_ub : E0.card ≤ 2 * W0.card := by
    let A := E0.filter (fun p => isLeafAt p.2 p.1)
    let B' := E0.filter (fun p => isLeafAt p.1 p.2)
    have hcovE : E0 ⊆ A ∪ B' := by
      intro p hp
      simp only [A, B', Finset.mem_union, Finset.mem_filter]
      have hl : link m wrap true p.1 p.2 := (Finset.mem_filter.mp hp).2
      rcases hedge_orient p.1 p.2 hl with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    have hA_le : A.card ≤ W0.card := by
      have hsubA : A ⊆ W0.biUnion (fun v => (Finset.univ.filter (fun u => isLeafAt v u)).image (fun u => (u, v))) := by
        intro p hp
        simp only [A, E0, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.2, hp.1.1.2, p.1, hp.2, Prod.ext rfl rfl⟩
      calc A.card
          ≤ (W0.biUnion (fun v => (Finset.univ.filter (fun u => isLeafAt v u)).image (fun u => (u, v)))).card :=
            Finset.card_le_card hsubA
        _ ≤ W0.sum (fun v => ((Finset.univ.filter (fun u => isLeafAt v u)).image (fun u => (u, v))).card) :=
            Finset.card_biUnion_le
        _ ≤ W0.sum (fun _ => 1) := by
            apply Finset.sum_le_sum
            intro v hv
            exact le_trans Finset.card_image_le (hindeg v hv)
        _ = W0.card := by simp
    have hB_eq : B'.card = A.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [A, B', E0, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [A, B', E0, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩, rfl⟩
    have hu := le_trans (Finset.card_le_card hcovE) (Finset.card_union_le A B')
    omega
  have hEW_ub : EW.card ≤ E0.card + 6 * WD.card := by
    let D1 := EW.filter (fun p => p.1 ∈ WD)
    let D2 := EW.filter (fun p => p.2 ∈ WD)
    have hcovW : EW ⊆ E0 ∪ (D1 ∪ D2) := by
      intro p hp
      simp only [EW, E0, D1, D2, W0, WD, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_sdiff, Finset.mem_inter] at hp ⊢
      by_cases h1 : p.1 ∈ D
      · exact Or.inr (Or.inl ⟨hp, hp.1.1, h1⟩)
      · by_cases h2 : p.2 ∈ D
        · exact Or.inr (Or.inr ⟨hp, hp.1.2, h2⟩)
        · exact Or.inl ⟨⟨⟨hp.1.1, h1⟩, ⟨hp.1.2, h2⟩⟩, hp.2⟩
    have hD1_le : D1.card ≤ 3 * WD.card := by
      have hsub1 : D1 ⊆ WD.biUnion (fun u => (Finset.univ.filter (fun v => link m wrap true u v)).image (fun v => (u, v))) := by
        intro p hp
        simp only [D1, EW, Finset.mem_filter, Finset.mem_product] at hp
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.1, hp.2, p.2, hp.1.2, Prod.ext rfl rfl⟩
      calc D1.card
          ≤ (WD.biUnion (fun u => (Finset.univ.filter (fun v => link m wrap true u v)).image (fun v => (u, v)))).card :=
            Finset.card_le_card hsub1
        _ ≤ WD.sum (fun u => ((Finset.univ.filter (fun v => link m wrap true u v)).image (fun v => (u, v))).card) :=
            Finset.card_biUnion_le
        _ ≤ WD.sum (fun _ => 3) := by
            apply Finset.sum_le_sum
            intro u _
            exact le_trans Finset.card_image_le (by convert brick_deg_le_three wrap u)
        _ = 3 * WD.card := by simp [Nat.mul_comm]
    have hD2_eq : D2.card = D1.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp
        simp only [D1, D2, EW, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        simp only [D1, D2, EW, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩, rfl⟩
    have hu1 := le_trans (Finset.card_le_card hcovW) (Finset.card_union_le E0 (D1 ∪ D2))
    have hu2 := Finset.card_union_le D1 D2
    omega
  have hW_split : W0.card + WD.card = W.card := Finset.card_sdiff_add_card_inter W D
  have hEW_eq : EW.card = ((W ×ˢ W).filter (fun p => link (2 * n + 2) wrap true p.1 p.2)).card := rfl
  have hWD_eq : WD.card = (W ∩ D).card := rfl
  omega

open Classical in
lemma torus_deg_eq_three {n : Nat} (hn : 2 ≤ n)
    (u : Fin (2 * n + 2) × Fin (2 * n + 2)) :
    (Finset.univ.filter (fun v => link (2 * n + 2) true true u v)).card = 3 := by
  have hm : 0 < 2 * n + 2 := by omega
  let v1 := (u.1, nextFin hm u.2)
  let v2 := (u.1, prevFin hm u.2)
  let v3 := (vertRow u, u.2)
  have hstep_next : ∀ a : Fin (2 * n + 2), step (2 * n + 2) true a (nextFin hm a) := by
    intro a; dsimp [step, nextFin]; split_ifs with h
    · exact Or.inr ⟨rfl, h, rfl⟩
    · exact Or.inl rfl
  have hstep_prev : ∀ a : Fin (2 * n + 2), step (2 * n + 2) true (prevFin hm a) a := by
    intro a; dsimp [step, prevFin]; split_ifs with h
    · exact Or.inr ⟨rfl, by omega, h⟩
    · exact Or.inl (by omega)
  have heq : Finset.univ.filter (fun v => link (2 * n + 2) true true u v) = {v1, v2, v3} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hv
      rcases brick_neighbor_hv hv with ⟨h1, h2 | h2⟩ | ⟨h2, h1⟩
      · exact Or.inl (Prod.ext h1.symm h2)
      · exact Or.inr (Or.inl (Prod.ext h1.symm h2))
      · exact Or.inr (Or.inr (Prod.ext h1 h2.symm))
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨rfl, hstep_next u.2⟩)
      · exact Or.inr (Or.inl ⟨rfl, hstep_prev u.2⟩)
      · dsimp [v3, vertRow]
        split_ifs with hp
        · exact Or.inl (Or.inr ⟨rfl, hstep_next u.1, Or.inr hp⟩)
        · have hpp := prev_parity u.1
          exact Or.inr (Or.inr ⟨rfl, hstep_prev u.1, Or.inr (by dsimp; omega)⟩)
  rw [heq]
  have h12 : v1 ≠ v2 := fun h => next_ne_prev hn u.2 (congrArg Prod.snd h)
  have h13 : v1 ≠ v3 := fun h => next_ne_self hn u.2 (congrArg Prod.snd h)
  have h23 : v2 ≠ v3 := fun h => prev_ne_self hn u.2 (congrArg Prod.snd h)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

lemma brick_lower_true {n : Nat} (hn : 2 ≤ n) (t : Nat)
    (D : Finset (Fin (2 * n + 2) × Fin (2 * n + 2))) (hDt : D.card ≤ t)
    (B : Nat) (hreal : realizes (link (2 * n + 2) true true) (fun v => if v ∈ D then 3 else 2) B) :
    (n + 1) ^ 2 ≤ t := by
  classical
  let m := 2 * n + 2
  let V := Fin m × Fin m
  have hdc := brick_double_count hn true D Finset.univ B hreal (fun v _ => by
    have hdeg := torus_deg_eq_three hn v
    have hsym : Finset.univ.filter (fun u => link m true true u v) =
        Finset.univ.filter (fun u => link m true true v u) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨link_symm, link_symm⟩
    have h3 : (Finset.univ.filter (fun u => link (2 * n + 2) true true u v)).card = 3 := by
      convert hdeg using 1
      dsimp [m] at hsym
      rw [← hsym]
    omega)
  have hE : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => link m true true p.1 p.2)).card =
      3 * m * m := by
    have hcard : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => link m true true p.1 p.2)).card =
        (Finset.univ : Finset V).sum (fun u => (Finset.univ.filter (fun v => link m true true u v)).card) := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1; ext u; rw [Finset.card_filter]
    rw [hcard]
    have hsum : (Finset.univ : Finset V).sum (fun u => (Finset.univ.filter (fun v => link m true true u v)).card) =
        (Finset.univ : Finset V).sum (fun _ => 3) := by
      congr 1; ext u; convert torus_deg_eq_three hn u
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    change (m * m) * 3 = 3 * m * m
    ring
  have hWcard : (Finset.univ : Finset V).card = m * m := by
    simp [V, Fintype.card_prod, Fintype.card_fin]
  have hWD : (Finset.univ ∩ D).card = D.card := by simp
  have hE' : ((Finset.univ ×ˢ Finset.univ).filter (fun p : V × V => link m true true p.1 p.2)).card = 3 * m * m := hE
  rw [hWcard, hWD] at hdc
  have hdc2 : 3 * m * m ≤ 2 * (m * m) + 4 * D.card := by
    rw [← hE']; convert hdc
  have hm_eq : m = 2 * (n + 1) := by omega
  rw [hm_eq] at hdc2
  nlinarith

lemma brick_lower_false {n : Nat} (hn : 2 ≤ n) (t : Nat)
    (D : Finset (Fin (2 * n + 2) × Fin (2 * n + 2))) (hDt : D.card ≤ t)
    (B : Nat) (hreal : realizes (link (2 * n + 2) false true) (fun v => if v ∈ D then 3 else 2) B) :
    2 * n ^ 2 ≤ 2 * t + 3 * n := by
  classical
  let m := 2 * n + 2
  let V := Fin m × Fin m
  let W : Finset V := Finset.univ.filter (fun u =>
    1 ≤ u.1.val ∧ u.1.val ≤ 2 * n ∧ 1 ≤ u.2.val ∧ u.2.val ≤ 2 * n)
  have hWdeg : ∀ u ∈ W, 3 ≤ (Finset.univ.filter (fun v => link m false true v u)).card := by
    intro u hu
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let v1 : V := (u.1, ⟨u.2.val + 1, by omega⟩)
    let v2 : V := (u.1, ⟨u.2.val - 1, by omega⟩)
    let v3 : V := (if (u.1.val + u.2.val) % 2 = 0 then ⟨u.1.val + 1, by omega⟩ else ⟨u.1.val - 1, by omega⟩, u.2)
    have hsub : ({v1, v2, v3} : Finset V) ⊆ Finset.univ.filter (fun v => link m false true v u) := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact Or.inl (Or.inl ⟨rfl, Or.inl (by dsimp [v2]; omega)⟩)
      · dsimp [v3]
        split_ifs with hp
        · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl, Or.inr hp⟩)
        · exact Or.inl (Or.inr ⟨rfl, Or.inl (by dsimp; omega), Or.inr (by dsimp; omega)⟩)
    have h12 : v1 ≠ v2 := fun h => by have := congrArg (fun x : V => x.2.val) h; dsimp [v1, v2] at this; omega
    have h13 : v1 ≠ v3 := fun h => by have := congrArg (fun x : V => x.2.val) h; dsimp [v1, v3] at this; omega
    have h23 : v2 ≠ v3 := fun h => by have := congrArg (fun x : V => x.2.val) h; dsimp [v2, v3] at this; omega
    have hcard3 : ({v1, v2, v3} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
    rw [← hcard3]
    exact Finset.card_le_card hsub
  have hdc := brick_double_count hn false D W B hreal (fun v hv => by convert hWdeg v hv)
  have hWcard : W.card = 4 * n ^ 2 := by
    have hbij : W.card = (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).card := by
      symm
      apply Finset.card_bij (fun p _ => (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩))
      · intro p _; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro p1 _ p2 _ h
        have h1 : p1.1.val + 1 = p2.1.val + 1 := congrArg (fun x : V => x.1.val) h
        have h2 : p1.2.val + 1 = p2.2.val + 1 := congrArg (fun x : V => x.2.val) h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro u hu
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨(⟨u.1.val - 1, by omega⟩, ⟨u.2.val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hEW_lb : 12 * n ^ 2 - 6 * n ≤
      ((W ×ˢ W).filter (fun p => link m false true p.1 p.2)).card := by
    let H1 := (W ×ˢ W).filter (fun p => p.1.1 = p.2.1 ∧ p.1.2.val + 1 = p.2.2.val)
    let H2 := (W ×ˢ W).filter (fun p => p.1.1 = p.2.1 ∧ p.2.2.val + 1 = p.1.2.val)
    let V1 := (W ×ˢ W).filter (fun p => p.1.2 = p.2.2 ∧ p.1.1.val + 1 = p.2.1.val ∧ (p.1.1.val + p.1.2.val) % 2 = 0)
    let V2 := (W ×ˢ W).filter (fun p => p.1.2 = p.2.2 ∧ p.2.1.val + 1 = p.1.1.val ∧ (p.2.1.val + p.2.2.val) % 2 = 0)
    have hsub : H1 ∪ H2 ∪ V1 ∪ V2 ⊆ (W ×ˢ W).filter (fun p => link m false true p.1 p.2) := by
      intro p hp
      simp only [H1, H2, V1, V2, Finset.mem_union, Finset.mem_filter] at hp ⊢
      rcases hp with ((⟨hpW, h1, h2⟩ | ⟨hpW, h1, h2⟩) | ⟨hpW, h1, h2, h3⟩) | ⟨hpW, h1, h2, h3⟩
      · exact ⟨hpW, Or.inl (Or.inl ⟨h1, Or.inl h2⟩)⟩
      · exact ⟨hpW, Or.inr (Or.inl ⟨h1.symm, Or.inl h2⟩)⟩
      · exact ⟨hpW, Or.inl (Or.inr ⟨h1, Or.inl h2, Or.inr h3⟩)⟩
      · exact ⟨hpW, Or.inr (Or.inr ⟨h1.symm, Or.inl h2, Or.inr h3⟩)⟩
    have hdH12 : Disjoint H1 H2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [H1, H2, Finset.mem_filter] at h1 h2; omega
    have hdHV1 : Disjoint (H1 ∪ H2) V1 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [H1, H2, V1, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨_, hr, _⟩ | ⟨_, hr, _⟩
      · have := congrArg Fin.val hr; omega
      · have := congrArg Fin.val hr; omega
    have hdHV2 : Disjoint (H1 ∪ H2 ∪ V1) V2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [H1, H2, V1, V2, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with (⟨_, hr, _⟩ | ⟨_, hr, _⟩) | ⟨_, _, hr, _⟩
      · have := congrArg Fin.val hr; omega
      · have := congrArg Fin.val hr; omega
      · omega
    have hH1c : H1.card = 2 * n * (2 * n - 1) := by
      have hbij : H1.card = (Finset.univ : Finset (Fin (2 * n) × Fin (2 * n - 1))).card := by
        symm
        apply Finset.card_bij (fun q _ =>
          ((⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩),
           (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 2, by omega⟩)))
        · intro q _
          simp [H1, W]
          omega
        · intro q1 _ q2 _ h
          have h1 : q1.1.val + 1 = q2.1.val + 1 := congrArg (fun x : V × V => x.1.1.val) h
          have h2 : q1.2.val + 1 = q2.2.val + 1 := congrArg (fun x : V × V => x.1.2.val) h
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro p hp
          simp only [H1, W, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          refine ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨p.1.2.val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
          have hr : p.1.1 = p.2.1 := hp.2.1
          apply Prod.ext
          · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
          · apply Prod.ext
            · apply Fin.ext; dsimp; rw [← hr]; omega
            · apply Fin.ext; dsimp; omega
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hH2c : H2.card = H1.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [H1, H2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2⟩
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; simp only [H1, H2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2⟩, rfl⟩
    have hV1c : V1.card = (2 * n - 1) * n := by
      have hbij : V1.card = (Finset.univ : Finset (Fin (2 * n - 1) × Fin n)).card := by
        symm
        apply Finset.card_bij (fun q _ =>
          let r := q.1.val + 1
          let c := 2 * q.2.val + (if r % 2 = 0 then 2 else 1)
          ((⟨r, by omega⟩, ⟨c, by dsimp [c]; split_ifs <;> omega⟩),
           (⟨r + 1, by omega⟩, ⟨c, by dsimp [c]; split_ifs <;> omega⟩)))
        · intro q _
          simp only [V1, W, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          split_ifs <;> omega
        · intro q1 _ q2 _ h
          have h1 : q1.1.val + 1 = q2.1.val + 1 := congrArg (fun x : V × V => x.1.1.val) h
          have h2 : 2 * q1.2.val + (if (q1.1.val + 1) % 2 = 0 then 2 else 1) =
              2 * q2.2.val + (if (q2.1.val + 1) % 2 = 0 then 2 else 1) :=
            congrArg (fun x : V × V => x.1.2.val) h
          split_ifs at h2 <;> exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        · intro p hp
          simp only [V1, W, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
          refine ⟨(⟨p.1.1.val - 1, by omega⟩, ⟨(p.1.2.val - 1) / 2, by omega⟩), Finset.mem_univ _, ?_⟩
          have hc : p.1.2 = p.2.2 := hp.2.1
          dsimp
          split_ifs with hr
          · apply Prod.ext
            · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
            · apply Prod.ext
              · apply Fin.ext; dsimp; omega
              · apply Fin.ext; dsimp; rw [← hc]; omega
          · apply Prod.ext
            · apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
            · apply Prod.ext
              · apply Fin.ext; dsimp; omega
              · apply Fin.ext; dsimp; rw [← hc]; omega
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hV2c : V2.card = V1.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [V1, V2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2.1, hp.2.2.2⟩
      · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; simp only [V1, V2, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, hp.2.2.1, hp.2.2.2⟩, rfl⟩
    have hunion : (H1 ∪ H2 ∪ V1 ∪ V2).card = H1.card + H2.card + V1.card + V2.card := by
      rw [Finset.card_union_of_disjoint hdHV2, Finset.card_union_of_disjoint hdHV1,
          Finset.card_union_of_disjoint hdH12]
    have hle := Finset.card_le_card hsub
    rw [hunion, hH2c, hV2c, hH1c, hV1c] at hle
    have hcalc : 2 * n * (2 * n - 1) + 2 * n * (2 * n - 1) + (2 * n - 1) * n + (2 * n - 1) * n =
        12 * n ^ 2 - 6 * n := by
      zify [show 1 ≤ 2 * n by omega, show 6 * n ≤ 12 * n ^ 2 by nlinarith]
      ring
    omega
  have hWD_le : (W ∩ D).card ≤ t := le_trans (Finset.card_le_card Finset.inter_subset_right) hDt
  have hdc' : 12 * n ^ 2 - 6 * n ≤ 2 * W.card + 4 * (W ∩ D).card := by
    have h1 : ((W ×ˢ W).filter (fun p => link m false true p.1 p.2)).card ≤
        2 * W.card + 4 * (W ∩ D).card := by convert hdc
    exact le_trans hEW_lb h1
  rw [hWcard] at hdc'
  have h6 : 6 * n ≤ 12 * n ^ 2 := by nlinarith
  omega

end PEqualNP.Outside.L_lib_2844_aux

theorem PEqualNP.Outside.L_lib_2844 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 2 ≤ n →
  let m := 2*n+2
  let V := Fin m × Fin m
  let realizes := fun (A : V → V → Prop) (cap : V → Nat) (budget : Nat) =>
    ∃ k : Nat, ∃ L R : Fin k → Finset V,
      (∀ i, (L i).Nonempty ∧ (R i).Nonempty ∧ Disjoint (L i) (R i)) ∧
      (∀ u v, A u v ↔ ∃ i, (u ∈ L i ∧ v ∈ R i) ∨ (v ∈ L i ∧ u ∈ R i)) ∧
      (∀ v, (Finset.univ.filter (fun i => v ∈ L i ∨ v ∈ R i)).card ≤ cap v) ∧
      Finset.univ.sum (fun i => (L i).card + (R i).card) ≤ budget
  let step := fun (wrap : Bool) (a b : Fin m) =>
    a.val+1=b.val ∨ (wrap=true ∧ a.val+1=m ∧ b.val=0)
  let forward := fun (wrap brick : Bool) (u v : V) =>
    (u.1=v.1 ∧ step wrap u.2 v.2) ∨
    (u.2=v.2 ∧ step wrap u.1 v.1 ∧ (brick=false ∨ (u.1.val+u.2.val)%2=0))
  let link := fun (wrap brick : Bool) (u v : V) => forward wrap brick u v ∨ forward wrap brick v u
  let brickBudget := fun (wrap : Bool) (t : Nat) =>
    ∃ D : Finset V, D.card ≤ t ∧ ∃ B, realizes (link wrap true) (fun v => if v ∈ D then 3 else 2) B
  (∀ U : Finset V, ∃ B, realizes (fun u v => u ∈ U ∧ v ∈ U ∧ link false false u v)
      (fun _ => 2) B) ∧
    (∀ t, brickBudget true t ↔ (n+1)^2 ≤ t) ∧
    brickBudget false ((n+1)^2) ∧ (∀ t, brickBudget false t → 2*n^2 ≤ 2*t+3*n)) := by
  intro n hn m V realizes step forward link brickBudget
  have hreal_iff : ∀ (A : V → V → Prop) (cap1 cap2 : V → Nat) (B : Nat),
      (∀ v, cap1 v = cap2 v) →
      (realizes A cap1 B ↔ PEqualNP.Outside.L_lib_2844_aux.realizes A cap2 B) := by
    intro A cap1 cap2 B hcap
    dsimp [realizes, PEqualNP.Outside.L_lib_2844_aux.realizes]
    constructor
    · rintro ⟨k, L, R, h1, h2, h3, h4⟩
      refine ⟨k, L, R, h1, h2, ?_, h4⟩
      intro v; rw [← hcap v]; convert h3 v
    · rintro ⟨k, L, R, h1, h2, h3, h4⟩
      refine ⟨k, L, R, h1, h2, ?_, h4⟩
      intro v; rw [hcap v]; convert h3 v
  have hite_eq : ∀ (D : Finset V) (v : V),
      (@ite Nat (v ∈ D) (Classical.propDecidable (v ∈ D)) 3 2) =
      (if v ∈ D then 3 else 2) := by
    intro D v; by_cases hv : v ∈ D <;> simp [hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    obtain ⟨B, hB⟩ := PEqualNP.Outside.L_lib_2844_aux.grid_part U
    exact ⟨B, (hreal_iff _ _ _ _ (fun _ => rfl)).mpr hB⟩
  · intro t
    constructor
    · rintro ⟨D, hDt, B, hreal⟩
      exact PEqualNP.Outside.L_lib_2844_aux.brick_lower_true hn t D hDt B
        ((hreal_iff _ _ _ _ (hite_eq D)).mp hreal)
    · intro ht
      obtain ⟨D, hD, B, hreal⟩ := PEqualNP.Outside.L_lib_2844_aux.brick_upper (n := n) true
      exact ⟨D, le_trans hD ht, B, (hreal_iff _ _ _ _ (hite_eq D)).mpr hreal⟩
  · obtain ⟨D, hD, B, hreal⟩ := PEqualNP.Outside.L_lib_2844_aux.brick_upper (n := n) false
    exact ⟨D, hD, B, (hreal_iff _ _ _ _ (hite_eq D)).mpr hreal⟩
  · intro t ⟨D, hDt, B, hreal⟩
    exact PEqualNP.Outside.L_lib_2844_aux.brick_lower_false hn t D hDt B
      ((hreal_iff _ _ _ _ (hite_eq D)).mp hreal)
