import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_3412 :
    ∀ (m : ℕ) (scope : Fin m → Fin 3 → ℕ) (S : Finset (Fin m)) (sgn : Fin m → Fin 3 → Bool),
      (∀ τ : Fin m → Fin 3 → Bool, (∀ c ∈ S, τ c = sgn c) →
        ¬ PEqualNP.Search.Satisfiable
          ((List.finRange m).map (fun c => (List.finRange 3).map (fun p => (scope c p, τ c p))))) ↔
      ¬ PEqualNP.Search.Satisfiable
        (((List.finRange m).filter (fun c => decide (c ∈ S))).map
          (fun c => (List.finRange 3).map (fun p => (scope c p, sgn c p)))) := by
  intro m scope S sgn
  let clause (signs : Fin m → Fin 3 → Bool) (c : Fin m) : PEqualNP.Search.Clause :=
    (List.finRange 3).map (fun p => (scope c p, signs c p))
  let read := (List.finRange m).filter (fun c => decide (c ∈ S))
  change (∀ τ, (∀ c ∈ S, τ c = sgn c) →
    ¬ PEqualNP.Search.Satisfiable ((List.finRange m).map (clause τ))) ↔
    ¬ PEqualNP.Search.Satisfiable (read.map (clause sgn))
  constructor
  · intro hall hsat
    obtain ⟨a, ha⟩ := hsat
    change (read.map (clause sgn)).all (PEqualNP.Search.Clause.eval a) = true at ha
    let τ (c : Fin m) (p : Fin 3) :=
      if c ∈ S then sgn c p else a (scope c p)
    have hτ : ∀ c ∈ S, τ c = sgn c := by
      intro c hc
      funext p
      simp [τ, hc]
    apply hall τ hτ
    refine ⟨a, ?_⟩
    change ((List.finRange m).map (clause τ)).all (PEqualNP.Search.Clause.eval a) = true
    apply List.all_eq_true.mpr
    intro C hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
    by_cases hs : c ∈ S
    · have hr : c ∈ read := List.mem_filter.mpr ⟨hc, decide_eq_true hs⟩
      have hcl : clause sgn c ∈ read.map (clause sgn) :=
        List.mem_map.mpr ⟨c, hr, rfl⟩
      have heval := List.all_eq_true.mp ha (clause sgn c) hcl
      simpa [clause, hτ c hs] using heval
    · change (clause τ c).any (PEqualNP.Search.Literal.eval a) = true
      apply List.any_eq_true.mpr
      refine ⟨(scope c 0, τ c 0), List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩, ?_⟩
      simp [τ, hs, PEqualNP.Search.Literal.eval]
  · intro hread τ hτ hsat
    obtain ⟨a, ha⟩ := hsat
    change ((List.finRange m).map (clause τ)).all (PEqualNP.Search.Clause.eval a) = true at ha
    apply hread
    refine ⟨a, ?_⟩
    change (read.map (clause sgn)).all (PEqualNP.Search.Clause.eval a) = true
    apply List.all_eq_true.mpr
    intro C hC
    obtain ⟨c, hr, rfl⟩ := List.mem_map.mp hC
    obtain ⟨hc, hcs⟩ := List.mem_filter.mp hr
    have hs : c ∈ S := of_decide_eq_true hcs
    have hcl : clause τ c ∈ (List.finRange m).map (clause τ) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    have heval := List.all_eq_true.mp ha (clause τ c) hcl
    simpa [clause, hτ c hs] using heval
