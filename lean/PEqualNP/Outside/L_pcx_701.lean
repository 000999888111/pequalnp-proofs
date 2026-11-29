import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_701

open Finset

theorem B1 : ∀ x y z : Bool, (xor x z).toNat ≤ (xor x y).toNat + (xor y z).toNat := by
  decide

theorem B2 : ∀ a b c d p q : Bool, xor a c ≠ xor b d →
    (xor (xor a p) (xor c q)).toNat + (xor (xor b p) (xor d q)).toNat = 1 := by
  decide

theorem B3 : ∀ e x1 x2 x3 x4 : Bool,
    (xor x1 x2).toNat + (xor x1 x3).toNat + (xor x1 x4).toNat + (xor x2 x3).toNat +
      (xor x2 x4).toNat + (xor x3 x4).toNat ≤
    2 * ((xor e x1).toNat + (xor e x2).toNat + (xor e x3).toNat + (xor e x4).toNat) + 1 := by
  decide

theorem B4 : ∀ a b p : Bool, a ≠ b → (xor (xor a p) (xor b p)).toNat = 1 := by
  decide

theorem B5 : ∀ x y p q : Bool,
    (xor x y).toNat + 2 * ((xor x (xor p q)).toNat * (xor y (xor p q)).toNat) =
      (xor x (xor p q)).toNat + (xor y (xor p q)).toNat := by
  decide

theorem B6 : ∀ x y p q : Bool,
    (xor x y).toNat + ((xor x (xor p q)).toNat + (xor y (xor (!p) q)).toNat) =
      1 + 2 * ((xor x (xor p q)).toNat * (xor y (xor (!p) q)).toNat) := by
  decide

theorem B7 : ∀ x y : Bool, (xor x y).toNat + (xor x (!y)).toNat = 1 := by
  decide

theorem A1 (x e1 e2 n : ℕ) (h : x ≤ e1 + e2) (h1 : 4 * e1 ≤ n) (h2 : 4 * e2 ≤ n) :
    2 * x ≤ n := by omega

theorem A2 (x y n : ℕ) (h1 : 2 * x ≤ n) (h2 : 2 * y ≤ n) (h : x + y = n) : 2 * x = n := by
  omega

theorem A3 (n p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 : ℕ) (h1 : 2 * p1 = n) (h2 : 2 * p2 = n)
    (h3 : 2 * p3 = n) (h4 : 2 * p4 = n) (h5 : 2 * p5 = n) (h6 : 2 * p6 = n)
    (g1 : 4 * e1 ≤ n) (g2 : 4 * e2 ≤ n) (g3 : 4 * e3 ≤ n) (g4 : 4 * e4 ≤ n)
    (h : p1 + p2 + p3 + p4 + p5 + p6 < 2 * (e1 + e2 + e3 + e4) + n) : False := by omega

theorem A4 (n x e1 e2 : ℕ) (h : x ≤ e1 + e2) (h1 : 4 * e1 ≤ n) (h2 : 4 * e2 ≤ n)
    (hx : 2 * x ≠ n) : 2 * x < n := by omega

theorem A5 (n x e1 e2 : ℕ) (h : n ≤ e1 + x + e2) (h1 : 4 * e1 ≤ n) (h2 : 4 * e2 ≤ n) :
    ¬ 2 * x < n := by omega

theorem A6 (n x a b s : ℕ) (h : x + 2 * s = a + b) (hx : 2 * x = n) (ha : 4 * a ≤ n)
    (hb : 4 * b ≤ n) : s = 0 ∧ 4 * a = n := by omega

theorem A7 (n x a b s : ℕ) (h : x + (a + b) = n + 2 * s) (hx : 2 * x = n) (ha : 4 * a ≤ n)
    (hb : 4 * b ≤ n) : s = 0 ∧ 4 * a = n := by omega

theorem A8 (n p c : ℕ) (hn : 0 < n) (hc : 4 * c = n) (h : p * c ≤ n) : p ≤ 4 := by
  rcases Nat.lt_or_ge p 5 with h5 | h5
  · omega
  · have : 5 * c ≤ p * c := Nat.mul_le_mul_right c h5
    omega

theorem A9 (a : ℕ) (h : 7 ≤ a) : 5 ≤ a - 2 := by omega
theorem A10 (a : ℕ) (h : 5 ≤ a) : 3 ≤ a - 2 := by omega
theorem A11 (a : ℕ) (h : 3 ≤ a) : 0 < a - 2 := by omega
theorem A13 (a : ℕ) (h : a < 2) : a ≤ 4 := by omega
theorem A14 (c n : ℕ) (h : 4 * c = n) : c = n / 4 := by omega
theorem A15 (c n : ℕ) (h : 4 * c = n) : 4 * (n / 4) = n := by omega
theorem A16 (a k : ℕ) (h : k + 1 ≤ a) : 0 < a := by omega
theorem A17 (a : ℕ) (h : ¬ a ≤ 6) : 7 ≤ a := by omega

variable {n : ℕ} [inst : ∀ P : Prop, Decidable P]

def hd (a b : Fin n → Bool) : ℕ := (univ.filter (fun j => a j ≠ b j)).card

def R (f : Fin n → Bool) (v : Fin n) : Fin n → Bool := fun j => xor (f v) (f j)

theorem hd_sum (a b : Fin n → Bool) : hd a b = ∑ j, (xor (a j) (b j)).toNat := by
  unfold hd
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases a j <;> cases b j <;> simp

theorem hd_comm (a b : Fin n → Bool) : hd a b = hd b a := by
  rw [hd_sum, hd_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Bool.xor_comm]

theorem hd_tri (a b c : Fin n → Bool) : hd a c ≤ hd a b + hd b c := by
  rw [hd_sum, hd_sum, hd_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  exact B1 _ _ _

theorem sum_one : ∑ _j : Fin n, (1 : ℕ) = n := by simp

theorem row_conv (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (v : Fin n) :
    (univ.filter (fun j => E v j ≠ decide (f v ≠ f j))).card = hd (E v) (R f v) := by
  unfold hd R
  congr 1
  apply Finset.filter_congr
  intro j _
  cases f v <;> cases f j <;> cases E v j <;> simp

theorem ortho (E : Fin n → Fin n → Bool) (f g : Fin n → Bool)
    (hf : ∀ v, 4 * hd (E v) (R f v) ≤ n) (hg : ∀ v, 4 * hd (E v) (R g v) ≤ n)
    (h1 : g ≠ f) (h2 : g ≠ fun j => !f j) (v : Fin n) :
    2 * hd (R f v) (R g v) = n := by
  have le : ∀ w, 2 * hd (R f w) (R g w) ≤ n := by
    intro w
    have t := hd_tri (R f w) (E w) (R g w)
    rw [hd_comm (R f w) (E w)] at t
    exact A1 _ _ _ _ t (hf w) (hg w)
  have ex : ∃ w, xor (f v) (g v) ≠ xor (f w) (g w) := by
    by_contra H
    push Not at H
    cases hc : xor (f v) (g v)
    · apply h1
      funext w
      have := H w
      rw [hc] at this
      revert this
      cases f w <;> cases g w <;> simp
    · apply h2
      funext w
      have := H w
      rw [hc] at this
      revert this
      cases f w <;> cases g w <;> simp
  obtain ⟨w, hw⟩ := ex
  have sum : hd (R f v) (R g v) + hd (R f w) (R g w) = n := by
    rw [hd_sum, hd_sum, ← Finset.sum_add_distrib]
    refine Eq.trans ?_ (sum_one (n := n))
    apply Finset.sum_congr rfl
    intro j _
    exact B2 _ _ _ _ _ _ hw
  exact A2 _ _ _ (le v) (le w) sum

theorem four (E : Fin n → Fin n → Bool) (v : Fin n) (f1 f2 f3 f4 : Fin n → Bool)
    (g1 : 4 * hd (E v) (R f1 v) ≤ n) (g2 : 4 * hd (E v) (R f2 v) ≤ n)
    (g3 : 4 * hd (E v) (R f3 v) ≤ n) (g4 : 4 * hd (E v) (R f4 v) ≤ n)
    (o12 : 2 * hd (R f1 v) (R f2 v) = n) (o13 : 2 * hd (R f1 v) (R f3 v) = n)
    (o14 : 2 * hd (R f1 v) (R f4 v) = n) (o23 : 2 * hd (R f2 v) (R f3 v) = n)
    (o24 : 2 * hd (R f2 v) (R f4 v) = n) (o34 : 2 * hd (R f3 v) (R f4 v) = n) : False := by
  have lt : ∑ j, ((xor (R f1 v j) (R f2 v j)).toNat + (xor (R f1 v j) (R f3 v j)).toNat +
      (xor (R f1 v j) (R f4 v j)).toNat + (xor (R f2 v j) (R f3 v j)).toNat +
      (xor (R f2 v j) (R f4 v j)).toNat + (xor (R f3 v j) (R f4 v j)).toNat) <
      ∑ j, (2 * ((xor (E v j) (R f1 v j)).toNat + (xor (E v j) (R f2 v j)).toNat +
        (xor (E v j) (R f3 v j)).toNat + (xor (E v j) (R f4 v j)).toNat) + 1) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact B3 _ _ _ _ _
    · refine ⟨v, Finset.mem_univ _, ?_⟩
      unfold R
      simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_one, ← hd_sum] at lt
  exact A3 n _ _ _ _ _ _ _ _ _ _ o12 o13 o14 o23 o24 o34 g1 g2 g3 g4 lt

theorem pick (S : Finset (Fin n → Bool)) (h : 7 ≤ S.card) :
    ∃ f1 ∈ S, ∃ f2 ∈ S, ∃ f3 ∈ S, ∃ f4 ∈ S,
      (f2 ≠ f1 ∧ f2 ≠ fun j => !f1 j) ∧
      (f3 ≠ f1 ∧ f3 ≠ fun j => !f1 j) ∧ (f3 ≠ f2 ∧ f3 ≠ fun j => !f2 j) ∧
      (f4 ≠ f1 ∧ f4 ≠ fun j => !f1 j) ∧ (f4 ≠ f2 ∧ f4 ≠ fun j => !f2 j) ∧
      (f4 ≠ f3 ∧ f4 ≠ fun j => !f3 j) := by
  have c2 : ∀ g : Fin n → Bool, ({g, fun j => !g j} : Finset (Fin n → Bool)).card ≤ 2 :=
    fun g => Finset.card_le_two
  have step : ∀ (T : Finset (Fin n → Bool)) (g : Fin n → Bool),
      T.card - 2 ≤ (T \ {g, fun j => !g j}).card := fun T g =>
    le_trans (Nat.sub_le_sub_left (c2 g) _) (Finset.le_card_sdiff _ _)
  have mem : ∀ (T : Finset (Fin n → Bool)) (g x : Fin n → Bool),
      x ∈ T \ {g, fun j => !g j} → x ∈ T ∧ x ≠ g ∧ x ≠ fun j => !g j := by
    intro T g x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    push Not at hx
    exact ⟨hx.1, hx.2.1, hx.2.2⟩
  obtain ⟨f1, m1⟩ := Finset.card_pos.1 (A16 S.card 6 h)
  let S1 := S \ {f1, fun j => !f1 j}
  have s1 : 5 ≤ S1.card := le_trans (A9 _ h) (step S f1)
  obtain ⟨f2, m2⟩ := Finset.card_pos.1 (A16 _ 4 s1)
  let S2 := S1 \ {f2, fun j => !f2 j}
  have s2 : 3 ≤ S2.card := le_trans (A10 _ s1) (step S1 f2)
  obtain ⟨f3, m3⟩ := Finset.card_pos.1 (A16 _ 2 s2)
  let S3 := S2 \ {f3, fun j => !f3 j}
  have s3 : 0 < S3.card := lt_of_lt_of_le (A11 _ s2) (step S2 f3)
  obtain ⟨f4, m4⟩ := Finset.card_pos.1 s3
  obtain ⟨m4a, n43, n43'⟩ := mem _ _ _ m4
  obtain ⟨m4b, n42, n42'⟩ := mem _ _ _ m4a
  obtain ⟨m4c, n41, n41'⟩ := mem _ _ _ m4b
  obtain ⟨m3a, n32, n32'⟩ := mem _ _ _ m3
  obtain ⟨m3b, n31, n31'⟩ := mem _ _ _ m3a
  obtain ⟨m2a, n21, n21'⟩ := mem _ _ _ m2
  exact ⟨f1, m1, f2, m2a, f3, m3b, f4, m4c, ⟨n21, n21'⟩, ⟨n31, n31'⟩, ⟨n32, n32'⟩,
    ⟨n41, n41'⟩, ⟨n42, n42'⟩, ⟨n43, n43'⟩⟩

theorem sign (E : Fin n → Fin n → Bool) (f : Fin n → Bool)
    (hf : ∀ v, 4 * hd (E v) (R f v) ≤ n) (u v : Fin n) (h : 2 * hd (E u) (E v) ≠ n) :
    (f u = f v ↔ 2 * hd (E u) (E v) < n) := by
  by_cases he : f u = f v
  · have eqR : R f u = R f v := by
      funext j
      unfold R
      rw [he]
    have t := hd_tri (E u) (R f u) (E v)
    rw [eqR, hd_comm (R f v) (E v)] at t
    have hu' := hf u
    rw [eqR] at hu'
    exact iff_of_true he (A4 _ _ _ _ t hu' (hf v) h)
  · have full : hd (R f u) (R f v) = n := by
      rw [hd_sum]
      refine Eq.trans ?_ (sum_one (n := n))
      apply Finset.sum_congr rfl
      intro j _
      exact B4 _ _ _ he
    have t1 := hd_tri (R f u) (E u) (R f v)
    have t2 := hd_tri (E u) (E v) (R f v)
    rw [full, hd_comm (R f u) (E u)] at t1
    have t : n ≤ hd (E u) (R f u) + hd (E u) (E v) + hd (E v) (R f v) := by
      have := le_trans t1 (Nat.add_le_add_left t2 _)
      rw [← Nat.add_assoc] at this
      exact this
    exact iff_of_false he (A5 _ _ _ _ t (hf u) (hf v))

def D (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (u : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => E u j ≠ R f u j)

theorem D_card (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (u : Fin n) :
    (D E f u).card = hd (E u) (R f u) := rfl

theorem mem_D (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (u j : Fin n) :
    j ∈ D E f u ↔ (xor (E u j) (R f u j)).toNat = 1 := by
  unfold D
  rw [Finset.mem_filter]
  cases E u j <;> cases R f u j <;> simp

theorem pair (E : Fin n → Fin n → Bool) (f : Fin n → Bool)
    (hf : ∀ v, 4 * hd (E v) (R f v) ≤ n) (u w : Fin n) (h : 2 * hd (E u) (E w) = n) :
    Disjoint (D E f u) (D E f w) ∧ 4 * (D E f u).card = n := by
  have key : (∑ j, (xor (E u j) (R f u j)).toNat * (xor (E w j) (R f w j)).toNat) = 0 ∧
      4 * hd (E u) (R f u) = n := by
    by_cases he : f w = f u
    · have id : hd (E u) (E w) + 2 * (∑ j, (xor (E u j) (R f u j)).toNat *
          (xor (E w j) (R f w j)).toNat) = hd (E u) (R f u) + hd (E w) (R f w) := by
        rw [hd_sum, hd_sum, hd_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold R
        rw [he]
        exact B5 _ _ _ _
      exact A6 _ _ _ _ _ id h (hf u) (hf w)
    · have he' : f w = !f u := by
        revert he
        cases f w <;> cases f u <;> simp
      have id : hd (E u) (E w) + (hd (E u) (R f u) + hd (E w) (R f w)) =
          (∑ _j : Fin n, (1 : ℕ)) +
            2 * (∑ j, (xor (E u j) (R f u j)).toNat * (xor (E w j) (R f w j)).toNat) := by
        rw [hd_sum, hd_sum, hd_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        unfold R
        rw [he']
        exact B6 _ _ _ _
      rw [sum_one] at id
      exact A7 _ _ _ _ _ id h (hf u) (hf w)
  refine ⟨?_, key.2⟩
  rw [Finset.disjoint_left]
  intro j h1 h2
  rw [mem_D] at h1 h2
  have := (Finset.sum_eq_zero_iff.1 key.1) j (Finset.mem_univ _)
  rw [h1, h2] at this
  exact absurd this (by norm_num)

theorem P_le (E : Fin n → Fin n → Bool) (f : Fin n → Bool) (hn : 0 < n)
    (hf : ∀ v, 4 * hd (E v) (R f v) ≤ n) (P : Finset (Fin n))
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → 2 * hd (E u) (E v) = n) : P.card ≤ 4 := by
  rcases Nat.lt_or_ge P.card 2 with h2 | h2
  · exact A13 _ h2
  have each : ∀ u ∈ P, 4 * (D E f u).card = n := by
    intro u hu
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne h2 u
    exact (pair E f hf u w (hP u hu w hw (Ne.symm hne))).2
  have disj : ∀ u ∈ P, ∀ w ∈ P, u ≠ w → Disjoint (D E f u) (D E f w) := by
    intro u hu w hw hne
    exact (pair E f hf u w (hP u hu w hw hne)).1
  have cb := Finset.card_biUnion (s := P) (t := D E f) disj
  have le : (P.biUnion (D E f)).card ≤ n := by
    calc _ ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have cst : ∑ u ∈ P, (D E f u).card = ∑ _u ∈ P, n / 4 := by
    apply Finset.sum_congr rfl
    intro u hu
    exact A14 _ _ (each u hu)
  rw [cst, Finset.sum_const, smul_eq_mul] at cb
  rw [cb] at le
  obtain ⟨u0, hu0⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h2)
  exact A8 n P.card (n / 4) hn (A15 _ _ (each u0 hu0)) le

end PEqualNP.Outside.L_pcx_701

theorem PEqualNP.Outside.L_pcx_701 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ, 0 < n → ∀ E : Fin n → Fin n → Bool,
  let V : Finset (Fin n) := Finset.univ
  let C : Finset (Fin n → Bool) := Finset.univ
  let dist := fun (u v : Fin n) =>
    (V.filter (fun j => E u j ≠ E v j)).card
  let good := C.filter (fun f => ∀ v : Fin n,
    4*(V.filter (fun j => E v j ≠ decide (f v ≠ f j))).card ≤ n)
  good.card ≤ 6 ∧
  (good.Nonempty → ∀ P : Finset (Fin n),
    (∀ u ∈ P, ∀ v ∈ P, u ≠ v → 2*dist u v = n) →
    (∀ v : Fin n, ∃ u ∈ P, 2*dist u v ≠ n) →
    P.card ≤ 4 ∧
    ∀ f ∈ good, ∀ u ∈ P, ∀ v : Fin n, 2*dist u v ≠ n →
      (f u = f v ↔ 2*dist u v < n))) := by
  intro n hn E V C dist good
  let inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  have memg : ∀ f, f ∈ good ↔ ∀ v, 4 * L_pcx_701.hd (E v) (L_pcx_701.R f v) ≤ n := by
    intro f
    simp only [good, Finset.mem_filter, C, Finset.mem_univ, true_and]
    constructor
    · intro h v
      rw [← L_pcx_701.row_conv]
      exact h v
    · intro h v
      rw [L_pcx_701.row_conv]
      exact h v
  refine ⟨?_, ?_⟩
  · by_contra hc
    have h7 : 7 ≤ good.card := L_pcx_701.A17 _ hc
    obtain ⟨f1, m1, f2, m2, f3, m3, f4, m4, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩,
      ⟨k1, k2⟩⟩ := L_pcx_701.pick good h7
    rw [memg] at m1 m2 m3 m4
    let v : Fin n := ⟨0, hn⟩
    exact L_pcx_701.four E v f1 f2 f3 f4 (m1 v) (m2 v) (m3 v) (m4 v)
      (L_pcx_701.ortho E f1 f2 m1 m2 a1 a2 v) (L_pcx_701.ortho E f1 f3 m1 m3 b1 b2 v)
      (L_pcx_701.ortho E f1 f4 m1 m4 d1 d2 v) (L_pcx_701.ortho E f2 f3 m2 m3 c1 c2 v)
      (L_pcx_701.ortho E f2 f4 m2 m4 e1 e2 v) (L_pcx_701.ortho E f3 f4 m3 m4 k1 k2 v)
  · intro hne P hP _
    obtain ⟨f, hf⟩ := hne
    rw [memg] at hf
    refine ⟨L_pcx_701.P_le E f hn hf P hP, ?_⟩
    intro g hg u _ v huv
    rw [memg] at hg
    exact L_pcx_701.sign E g hg u v huv
