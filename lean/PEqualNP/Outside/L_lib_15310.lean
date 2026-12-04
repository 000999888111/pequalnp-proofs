import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_15310 : (∀ (n m : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
  (pi : Fin n → Fin m) (pot : Fin n → ZMod 3) (cq : Fin m → ZMod 3),
  let c : Fin n → ZMod 3 := fun u => cq (pi u) + pot u;
  let qMult : Fin m → Fin m → ZMod 3 → ℕ := fun a b s =>
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      adj p.1 p.2 = true ∧ pi p.1 = a ∧ pi p.2 = b ∧
      pot p.2 - pot p.1 + w p.1 p.2 = s)).card;
  let origBad : ℕ := (Finset.univ.filter (fun p : Fin n × Fin n =>
    adj p.1 p.2 = true ∧ c p.2 - c p.1 + w p.1 p.2 = 0)).card;
  let quotBad : ℕ := (Finset.univ : Finset (Fin m × Fin m)).sum (fun ab =>
    qMult ab.1 ab.2 (cq ab.1 - cq ab.2));
  origBad = quotBad ∧
  (origBad = 0 ↔ ∀ a b : Fin m, qMult a b (cq a - cq b) = 0) ∧
  (Finset.univ : Finset (Fin m)).sum (fun a => qMult a a 0) ≤ origBad) := by
  intro n m adj w pi pot cq c qMult origBad quotBad
  have hkey : ∀ u v : Fin n, (c v - c u + w u v = 0 ↔
      pot v - pot u + w u v = cq (pi u) - cq (pi v)) := by
    intro u v
    simp only [c]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have h1 : origBad = quotBad := by
    simp only [origBad, quotBad, qMult]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => (pi p.1, pi p.2))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ _
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr ?_
    rintro ⟨u, v⟩ _
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hadj, h0⟩, ha, hb⟩
      refine ⟨hadj, ha, hb, ?_⟩
      rw [← ha, ← hb]
      exact (hkey u v).1 h0
    · rintro ⟨hadj, ha, hb, h0⟩
      refine ⟨⟨hadj, (hkey u v).2 ?_⟩, ha, hb⟩
      rw [ha, hb]
      exact h0
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    simp only [quotBad]
    rw [Finset.sum_eq_zero_iff]
    constructor
    · intro h a b
      exact h (a, b) (Finset.mem_univ _)
    · rintro h ⟨a, b⟩ _
      exact h a b
  · rw [h1]
    simp only [quotBad]
    have hd : (Finset.univ : Finset (Fin m)).sum (fun a => qMult a a 0) =
        ((Finset.univ : Finset (Fin m)).map
          ⟨fun a => (a, a), fun x y hxy => (Prod.mk.inj hxy).1⟩).sum
          (fun ab => qMult ab.1 ab.2 (cq ab.1 - cq ab.2)) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl ?_
      intro a _
      show qMult a a 0 = qMult a a (cq a - cq a)
      rw [sub_self]
    rw [hd]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
