import Mathlib

namespace PEqualNP.Outside.L_lib_7359

def addF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (p.1 + q.1, p.2 + q.2)
def mulF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
def colF4 (c : ZMod 3) : ZMod 2 × ZMod 2 :=
  if c = 0 then (1, 0) else if c = 1 then (0, 1) else (1, 1)
def edgeInd (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  mulF4 (mulF4 (mulF4 p p) (mulF4 q q))
    (addF4 (addF4 (mulF4 p p) (mulF4 p q)) (mulF4 q q))
def cycPar {n m : ℕ} (src dst : Fin m → Fin n) (C : Finset (Fin m))
    (c : Fin n → ZMod 3) : ZMod 2 × ZMod 2 :=
  ∑ k ∈ C, edgeInd (colF4 (c (src k))) (colF4 (c (dst k)))
def confCard {n m : ℕ} (src dst : Fin m → Fin n) (C : Finset (Fin m))
    (c : Fin n → ZMod 3) : ℕ := (C.filter (fun k => c (src k) = c (dst k))).card

lemma edgeInd_col : ∀ a b : ZMod 3,
    edgeInd (colF4 a) (colF4 b) = if a = b then (1, 0) else (0, 0) := by decide

lemma conf_sum {n m : ℕ} (src dst : Fin m → Fin n) (C : Finset (Fin m))
    (c : Fin n → ZMod 3) :
    (confCard src dst C c : ZMod 2) =
      ∑ k ∈ C, if c (src k) = c (dst k) then (1 : ZMod 2) else 0 := by
  classical
  exact Finset.natCast_card_filter _ _

lemma parity_identity {n m : ℕ} (src dst : Fin m → Fin n) (C : Finset (Fin m))
    (c : Fin n → ZMod 3) : cycPar src dst C c = ((confCard src dst C c : ZMod 2), 0) := by
  classical
  rw [conf_sum]
  unfold cycPar
  simp_rw [edgeInd_col]
  apply Prod.ext
  · simp only [Prod.fst_sum]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> rfl
  · simp only [Prod.snd_sum]
    apply Finset.sum_eq_zero
    intro k hk
    split_ifs <;> rfl

lemma recolor_table : ∀ (a b : ZMod 3) (z t : ZMod 2),
    (if a = b then (1 : ZMod 2) else 0) = z + t →
    a + (if z = 0 then 0 else 1) ≠ b + (if t = 0 then 0 else 1) := by decide

lemma cut_recolor {n m : ℕ} (src dst : Fin m → Fin n) (c : Fin n → ZMod 3)
    (z : Fin n → ZMod 2)
    (hz : ∀ k, (if c (src k) = c (dst k) then (1 : ZMod 2) else 0) = z (src k) + z (dst k)) :
    ∃ d : Fin n → ZMod 3, ∀ k, d (src k) ≠ d (dst k) := by
  refine ⟨fun i => c i + if z i = 0 then 0 else 1, ?_⟩
  intro k
  exact recolor_table _ _ _ _ (hz k)

lemma zmod_two_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma obstruction {n m b : ℕ} (src dst : Fin m → Fin n)
    (B : Fin b → Finset (Fin m))
    (hB : ∀ w : Fin m → ZMod 2,
      (∀ r, ∑ k ∈ B r, w k = 0) →
      ∃ z : Fin n → ZMod 2, ∀ k, w k = z (src k) + z (dst k)) :
    (¬ ∃ c : Fin n → ZMod 3, ∀ k, c (src k) ≠ c (dst k)) ↔
      ∀ c : Fin n → ZMod 3, ∃ r, cycPar src dst (B r) c = (1, 0) := by
  classical
  constructor
  · intro h c
    by_contra hn
    have hz : ∀ r, ∑ k ∈ B r,
        (if c (src k) = c (dst k) then (1 : ZMod 2) else 0) = 0 := by
      intro r
      rw [← conf_sum]
      rcases zmod_two_cases (confCard src dst (B r) c) with h0 | h1
      · exact h0
      · exact False.elim (hn ⟨r, by rw [parity_identity, h1]⟩)
    obtain ⟨z, hz⟩ := hB _ hz
    exact h (cut_recolor src dst c z hz)
  · intro h ⟨c, hc⟩
    obtain ⟨r, hr⟩ := h c
    have hzero : confCard src dst (B r) c = 0 := by
      simp [confCard, hc]
    rw [parity_identity, hzero] at hr
    exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg Prod.fst hr)

lemma coloring_table {α : Type*} [DecidableEq α] (a b x y : α) (hab : a ≠ b)
    (hxy : x ≠ y) :
    (if (if x = a then (1 : ZMod 3) else if x = b then 2 else 0) =
        (if y = a then (1 : ZMod 3) else if y = b then 2 else 0)
      then (1 : ZMod 2) else 0) =
      1 + (if x = a ∨ y = a then 1 else 0) +
      (if x = b ∨ y = b then 1 else 0) +
      (if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0) := by
  by_cases hxa : x = a <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> by_cases hyb : y = b <;>
    simp_all <;> decide

lemma euler_conf_even {n m : ℕ} (src dst : Fin m → Fin n)
    (hloop : ∀ k, src k ≠ dst k)
    (huniq : ∀ k₁ k₂, (src k₁ = src k₂ ∧ dst k₁ = dst k₂) ∨
      (src k₁ = dst k₂ ∧ dst k₁ = src k₂) → k₁ = k₂)
    (C : Finset (Fin m))
    (heul : ∀ i, (C.filter (fun k => src k = i ∨ dst k = i)).card % 2 = 0) :
    ∃ c : Fin n → ZMod 3, (confCard src dst C c : ZMod 2) = 0 := by
  classical
  have hcast (s : ℕ) (hs : s % 2 = 0) : (s : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_zero_iff s 2).2 (Nat.dvd_of_mod_eq_zero hs)
  by_cases hC : C.card % 2 = 0
  · refine ⟨fun _ => 0, ?_⟩
    simpa [confCard] using hcast C.card hC
  · have hn : C.Nonempty := by
      by_contra h
      have : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [this] at hC
    obtain ⟨e, he⟩ := hn
    let a := src e
    let b := dst e
    let c : Fin n → ZMod 3 := fun i => if i = a then 1 else if i = b then 2 else 0
    refine ⟨c, ?_⟩
    have hpoint (k : Fin m) :
        (if c (src k) = c (dst k) then (1 : ZMod 2) else 0) =
          1 + (if src k = a ∨ dst k = a then 1 else 0) +
          (if src k = b ∨ dst k = b then 1 else 0) + (if k = e then 1 else 0) := by
      have hiff : ((src k = a ∧ dst k = b) ∨ (src k = b ∧ dst k = a)) ↔ k = e := by
        constructor
        · exact huniq k e
        · intro h; subst k; exact Or.inl ⟨rfl, rfl⟩
      simpa only [c, hiff] using coloring_table a b (src k) (dst k) (hloop e) (hloop k)
    rw [conf_sum]
    simp_rw [hpoint, Finset.sum_add_distrib]
    have ha : (∑ k ∈ C, if src k = a ∨ dst k = a then (1 : ZMod 2) else 0) = 0 := by
      rw [← Finset.natCast_card_filter]
      exact hcast _ (heul a)
    have hb : (∑ k ∈ C, if src k = b ∨ dst k = b then (1 : ZMod 2) else 0) = 0 := by
      rw [← Finset.natCast_card_filter]
      exact hcast _ (heul b)
    have hc : (C.card : ZMod 2) = 1 := by
      rcases zmod_two_cases (C.card : ZMod 2) with h0 | h1
      · have hdiv := (ZMod.natCast_eq_zero_iff C.card 2).1 h0
        exact False.elim (hC (Nat.mod_eq_zero_of_dvd hdiv))
      · exact h1
    simp only [ha, hb, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hc]
    have hs : (∑ k ∈ C, if k = e then (1 : ZMod 2) else 0) = 1 := by simp [he]
    rw [hs]
    decide

end PEqualNP.Outside.L_lib_7359

theorem PEqualNP.Outside.L_lib_7359 : ∀ (n m b : ℕ) (src dst : Fin m → Fin n),
  let addF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (p.1 + q.1, p.2 + q.2)
  let mulF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
    (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
  let colF4 (c : ZMod 3) : ZMod 2 × ZMod 2 :=
    if c = (0 : ZMod 3) then ((1 : ZMod 2), (0 : ZMod 2))
    else if c = (1 : ZMod 3) then ((0 : ZMod 2), (1 : ZMod 2))
    else ((1 : ZMod 2), (1 : ZMod 2))
  let edgeInd (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
    mulF4 (mulF4 (mulF4 p p) (mulF4 q q)) (addF4 (addF4 (mulF4 p p) (mulF4 p q)) (mulF4 q q))
  let cycPar (C : Finset (Fin m)) (c : Fin n → ZMod 3) : ZMod 2 × ZMod 2 :=
    Finset.sum C (fun k => edgeInd (colF4 (c (src k))) (colF4 (c (dst k))))
  let confCard (C : Finset (Fin m)) (c : Fin n → ZMod 3) : ℕ :=
    (C.filter (fun k => c (src k) = c (dst k))).card
  let isThreeCol (c : Fin n → ZMod 3) : Prop := ∀ k : Fin m, c (src k) ≠ c (dst k)
  let isCutVec (w : Fin m → ZMod 2) : Prop :=
    ∃ z : Fin n → ZMod 2, ∀ k : Fin m, w k = z (src k) + z (dst k)
  let isEulerian (C : Finset (Fin m)) : Prop :=
    ∀ i : Fin n, (C.filter (fun k => src k = i ∨ dst k = i)).card % 2 = 0
  (∀ (C : Finset (Fin m)) (c : Fin n → ZMod 3),
    cycPar C c = ((confCard C c : ZMod 2), (0 : ZMod 2))) ∧
  (∀ (B : Fin b → Finset (Fin m)),
    (∀ w : Fin m → ZMod 2,
      (∀ r : Fin b, Finset.sum (B r) (fun k => w k) = (0 : ZMod 2)) → isCutVec w) →
    ((¬ ∃ c : Fin n → ZMod 3, isThreeCol c) ↔
      ∀ c : Fin n → ZMod 3, ∃ r : Fin b, cycPar (B r) c = ((1 : ZMod 2), (0 : ZMod 2)))) ∧
  ((∀ k : Fin m, src k ≠ dst k) →
    (∀ k₁ k₂ : Fin m,
      (src k₁ = src k₂ ∧ dst k₁ = dst k₂) ∨ (src k₁ = dst k₂ ∧ dst k₁ = src k₂) → k₁ = k₂) →
    ∀ C : Finset (Fin m), isEulerian C →
      ∃ c : Fin n → ZMod 3, cycPar C c = ((0 : ZMod 2), (0 : ZMod 2))) := by
  intro n m b src dst
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro C c
    exact PEqualNP.Outside.L_lib_7359.parity_identity src dst C c
  · intro B hB
    exact PEqualNP.Outside.L_lib_7359.obstruction src dst B hB
  · intro hloop huniq C heul
    obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_7359.euler_conf_even src dst hloop huniq C heul
    refine ⟨c, ?_⟩
    exact (PEqualNP.Outside.L_lib_7359.parity_identity src dst C c).trans (by rw [hc])
