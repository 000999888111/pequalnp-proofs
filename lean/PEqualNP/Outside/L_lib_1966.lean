import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1966

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem gad_fwd : ∀ (w xb : Bool) (a b h0 h1 h2 h3 h4 : Fin 3),
    (a ≠ h0 ∧ h0 ≠ h1 ∧ h1 ≠ h2 ∧ h2 ≠ h3 ∧ h3 ≠ h4 ∧ h4 ≠ b ∧
      h0 ≠ (if w then (if xb then (1 : Fin 3) else 0) else 1) ∧ h1 ≠ (if w then 1 else 0) ∧
      h2 ≠ (if w then 1 else (if xb then (1 : Fin 3) else 0)) ∧ h3 ≠ 0 ∧ h4 ≠ 0) →
    a ≠ 1 → b ≠ 1 → xb = w → a = 0 → b = 0 := by
  intro w xb
  cases w <;> cases xb <;> decide

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem gad_bwd : ∀ (w xb : Bool) (a b : Fin 3), a ≠ 1 → b ≠ 1 →
    ¬ (xb = w ∧ a = 0 ∧ b ≠ 0) →
    ∃ h0 h1 h2 h3 h4 : Fin 3,
      a ≠ h0 ∧ h0 ≠ h1 ∧ h1 ≠ h2 ∧ h2 ≠ h3 ∧ h3 ≠ h4 ∧ h4 ≠ b ∧
      h0 ≠ (if w then (if xb then (1 : Fin 3) else 0) else 1) ∧ h1 ≠ (if w then 1 else 0) ∧
      h2 ≠ (if w then 1 else (if xb then (1 : Fin 3) else 0)) ∧ h3 ≠ 0 ∧ h4 ≠ 0 := by
  intro w xb
  cases w <;> cases xb <;> decide

end PEqualNP.Outside.L_lib_1966

theorem PEqualNP.Outside.L_lib_1966 : (∀ (n m k : Nat) (src dst : Fin m → Fin n) (idx : Fin m → Fin k)
    (pol : Fin m → Bool) (s t : Fin n) (x : Fin k → Bool),
  let bit := fun b : Bool => if b then (1 : Fin 3) else 0
  let arc := fun u v : Fin n => ∃ e, src e = u ∧ dst e = v ∧ x (idx e) = pol e
  (∃ (f : Fin n → Fin 3) (h : Fin m → Fin 5 → Fin 3),
    (∀ v, f v ≠ 1) ∧ f s = 0 ∧ f t = 2 ∧ ∀ e,
      let w := pol e
      let z := bit (x (idx e))
      f (src e) ≠ h e 0 ∧ h e 0 ≠ h e 1 ∧ h e 1 ≠ h e 2 ∧
      h e 2 ≠ h e 3 ∧ h e 3 ≠ h e 4 ∧ h e 4 ≠ f (dst e) ∧
      h e 0 ≠ (if w then z else 1) ∧ h e 1 ≠ (if w then 1 else 0) ∧
      h e 2 ≠ (if w then 1 else z) ∧ h e 3 ≠ 0 ∧ h e 4 ≠ 0) ↔
    ¬ Relation.ReflTransGen arc s t) := by
  intro n m k src dst idx pol s t x bit arc
  constructor
  · rintro ⟨f, h, hf1, hs, ht, he⟩ hreach
    have key : ∀ v, Relation.ReflTransGen arc s v → f v = 0 := by
      intro v hv
      induction hv with
      | refl => exact hs
      | tail _ hbc ih =>
        obtain ⟨e, h1, h2, h3⟩ := hbc
        have := PEqualNP.Outside.L_lib_1966.gad_fwd (pol e) (x (idx e)) (f (src e)) (f (dst e))
          (h e 0) (h e 1) (h e 2) (h e 3) (h e 4) (he e) (hf1 _) (hf1 _) h3 (by rw [h1]; exact ih)
        rw [h2] at this
        exact this
    have h0 := key t hreach
    rw [ht] at h0
    exact absurd h0 (by decide)
  · intro hn
    classical
    let f : Fin n → Fin 3 := fun v => if Relation.ReflTransGen arc s v then 0 else 2
    have hf1 : ∀ v, f v ≠ 1 := by
      intro v
      show (if Relation.ReflTransGen arc s v then (0 : Fin 3) else 2) ≠ 1
      split_ifs <;> decide
    have key : ∀ e, ∃ h0 h1 h2 h3 h4 : Fin 3,
        f (src e) ≠ h0 ∧ h0 ≠ h1 ∧ h1 ≠ h2 ∧ h2 ≠ h3 ∧ h3 ≠ h4 ∧ h4 ≠ f (dst e) ∧
        h0 ≠ (if pol e then (if x (idx e) then (1 : Fin 3) else 0) else 1) ∧
        h1 ≠ (if pol e then 1 else 0) ∧
        h2 ≠ (if pol e then 1 else (if x (idx e) then (1 : Fin 3) else 0)) ∧ h3 ≠ 0 ∧ h4 ≠ 0 := by
      intro e
      apply PEqualNP.Outside.L_lib_1966.gad_bwd (pol e) (x (idx e)) (f (src e)) (f (dst e))
        (hf1 _) (hf1 _)
      rintro ⟨hact, ha, hb⟩
      apply hb
      have hsrc : Relation.ReflTransGen arc s (src e) := by
        by_contra hc
        have : f (src e) = 2 := if_neg hc
        rw [this] at ha
        exact absurd ha (by decide)
      have hdst : Relation.ReflTransGen arc s (dst e) :=
        Relation.ReflTransGen.tail hsrc ⟨e, rfl, rfl, hact⟩
      exact if_pos hdst
    choose h0 h1 h2 h3 h4 hh using key
    refine ⟨f, fun e => ![h0 e, h1 e, h2 e, h3 e, h4 e], hf1, if_pos Relation.ReflTransGen.refl,
      if_neg hn, ?_⟩
    intro e
    exact hh e
