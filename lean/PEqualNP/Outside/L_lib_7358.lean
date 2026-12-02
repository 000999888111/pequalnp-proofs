import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7358

abbrev F := ZMod 2 × ZMod 2
abbrev add (p q : F) : F := (p.1 + q.1, p.2 + q.2)
abbrev mul (p q : F) : F := (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
abbrev col (c : ZMod 3) : F :=
  if c = (0 : ZMod 3) then ((1 : ZMod 2), (0 : ZMod 2))
  else if c = (1 : ZMod 3) then ((0 : ZMod 2), (1 : ZMod 2))
  else ((1 : ZMod 2), (1 : ZMod 2))
abbrev edge (p q : F) : F := add (add (mul p p) (mul p q)) (mul q q)

abbrev inv (p : F) : F :=
  if p = (1, 0) then (1, 0) else if p = (0, 1) then (1, 1) else if p = (1, 1) then (0, 1) else (0, 0)
abbrev jac (cs cd : ZMod 3) (zs zd lam : F) : Prop :=
  add (add (mul (col cd) zs) (mul (col cs) zd)) (mul lam (edge (col cs) (col cd))) = ((0 : ZMod 2), (0 : ZMod 2))

abbrev w (lam : F) (c : ZMod 3) (z : F) : F := mul (inv lam) (mul z (inv (col c)))
abbrev shift (lam : F) (c : ZMod 3) (z : F) : ZMod 3 := c + (if (w lam c z).1 = 1 then 1 else 0)

theorem part1_local : ∀ (cs cd : ZMod 3) (zs zd lam : F),
    lam ≠ ((0 : ZMod 2), (0 : ZMod 2)) → jac cs cd zs zd lam → shift lam cs zs ≠ shift lam cd zd := by
  decide

theorem part2_edge : ∀ (cs cd : ZMod 3) (zs zd : F),
    jac cs cd zs zd ((0 : ZMod 2), (0 : ZMod 2)) → w (1, 0) cs zs = w (1, 0) cd zd := by
  decide

theorem part2_zero : ∀ (c : ZMod 3) (z : F), w (1, 0) c z = ((0 : ZMod 2), (0 : ZMod 2)) → z = ((0 : ZMod 2), (0 : ZMod 2)) := by
  decide

theorem part2_w0 : ∀ c : ZMod 3, w (1, 0) c ((0 : ZMod 2), (0 : ZMod 2)) = ((0 : ZMod 2), (0 : ZMod 2)) := by
  decide

end PEqualNP.Outside.L_lib_7358

theorem PEqualNP.Outside.L_lib_7358 : (∀ (n m : ℕ) (src dst : Fin m → Fin n),
  let addF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 := (p.1 + q.1, p.2 + q.2)
  let mulF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
    (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
  let colF4 (c : ZMod 3) : ZMod 2 × ZMod 2 :=
    if c = (0 : ZMod 3) then ((1 : ZMod 2), (0 : ZMod 2))
    else if c = (1 : ZMod 3) then ((0 : ZMod 2), (1 : ZMod 2))
    else ((1 : ZMod 2), (1 : ZMod 2))
  let edgeF4 (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
    addF4 (addF4 (mulF4 p p) (mulF4 p q)) (mulF4 q q)
  let isThreeCol (c : Fin n → ZMod 3) : Prop := ∀ k : Fin m, c (src k) ≠ c (dst k)
  let jacZero (c : Fin n → ZMod 3) (z : Fin n → ZMod 2 × ZMod 2) (lam : ZMod 2 × ZMod 2) : Prop :=
    ∀ k : Fin m,
      addF4 (addF4 (mulF4 (colF4 (c (dst k))) (z (src k)))
                   (mulF4 (colF4 (c (src k))) (z (dst k))))
            (mulF4 lam (edgeF4 (colF4 (c (src k))) (colF4 (c (dst k))))) =
      ((0 : ZMod 2), (0 : ZMod 2))
  (∀ (c : Fin n → ZMod 3) (z : Fin n → ZMod 2 × ZMod 2) (lam : ZMod 2 × ZMod 2),
    lam ≠ ((0 : ZMod 2), (0 : ZMod 2)) → jacZero c z lam → ∃ c2 : Fin n → ZMod 3, isThreeCol c2) ∧
  ((¬ ∃ c2 : Fin n → ZMod 3, isThreeCol c2) →
    (∀ u v : Fin n, ∃ (len : ℕ) (p : Fin (len + 1) → Fin n),
      p ⟨0, Nat.succ_pos len⟩ = u ∧ p ⟨len, Nat.lt_succ_self len⟩ = v ∧
      ∀ t : Fin len, ∃ k : Fin m,
        (src k = p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ∧ dst k = p ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩) ∨
        (src k = p ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ ∧ dst k = p ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)) →
    ∀ (i0 : Fin n) (c : Fin n → ZMod 3) (z : Fin n → ZMod 2 × ZMod 2) (lam : ZMod 2 × ZMod 2),
      z i0 = ((0 : ZMod 2), (0 : ZMod 2)) → jacZero c z lam →
      lam = ((0 : ZMod 2), (0 : ZMod 2)) ∧ ∀ i : Fin n, z i = ((0 : ZMod 2), (0 : ZMod 2)))) := by
  intro n m src dst addF4 mulF4 colF4 edgeF4 isThreeCol jacZero
  have P1 : ∀ (c : Fin n → ZMod 3) (z : Fin n → ZMod 2 × ZMod 2) (lam : ZMod 2 × ZMod 2),
      lam ≠ ((0 : ZMod 2), (0 : ZMod 2)) → jacZero c z lam → ∃ c2 : Fin n → ZMod 3, isThreeCol c2 := by
    intro c z lam hlam hj
    refine ⟨fun i => PEqualNP.Outside.L_lib_7358.shift lam (c i) (z i), fun k => ?_⟩
    exact PEqualNP.Outside.L_lib_7358.part1_local (c (src k)) (c (dst k)) (z (src k)) (z (dst k)) lam hlam (hj k)
  refine ⟨P1, ?_⟩
  intro hnc hconn i0 c z lam hz0 hj
  have hlam : lam = ((0 : ZMod 2), (0 : ZMod 2)) := by
    by_contra h
    exact hnc (P1 c z lam h hj)
  refine ⟨hlam, fun i => ?_⟩
  subst hlam
  have hedge : ∀ k : Fin m, PEqualNP.Outside.L_lib_7358.w (1, 0) (c (src k)) (z (src k)) =
      PEqualNP.Outside.L_lib_7358.w (1, 0) (c (dst k)) (z (dst k)) := fun k =>
    PEqualNP.Outside.L_lib_7358.part2_edge (c (src k)) (c (dst k)) (z (src k)) (z (dst k)) (hj k)
  obtain ⟨len, p, hp0, hpl, hstep⟩ := hconn i0 i
  have key : ∀ t : ℕ, ∀ ht : t < len + 1,
      PEqualNP.Outside.L_lib_7358.w (1, 0) (c (p ⟨t, ht⟩)) (z (p ⟨t, ht⟩)) = ((0 : ZMod 2), (0 : ZMod 2)) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [show (⟨0, ht⟩ : Fin (len + 1)) = ⟨0, Nat.succ_pos len⟩ from rfl, hp0, hz0]
      exact PEqualNP.Outside.L_lib_7358.part2_w0 _
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      obtain ⟨k, hk⟩ := hstep ⟨t, by omega⟩
      rcases hk with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · have e := hedge k
        rw [hs, hd] at e
        exact e.symm.trans ih'
      · have e := hedge k
        rw [hs, hd] at e
        exact e.trans ih'
  have hlast := key len (Nat.lt_succ_self len)
  rw [hpl] at hlast
  exact PEqualNP.Outside.L_lib_7358.part2_zero _ _ hlast
