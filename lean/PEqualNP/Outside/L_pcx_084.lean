import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_084 : ((Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter (fun p => (p.1 || p.2.2.1) = true ∧ xor (p.1 && p.2.1) (p.2.2.1 && p.2.2.2) = false)).card = 6 ∧ ((Finset.univ : Finset (Bool × Bool × Bool × Bool)).filter (fun p => (p.1 || p.2.2.1) = true ∧ xor (p.1 && p.2.1) (p.2.2.1 && p.2.2.2) = true)).card = 6 ∧ ∀ (y0 y2 b : Bool), (y0 || y2) = true → ((Finset.univ : Finset (Bool × Bool)).filter (fun q => xor (y0 && q.1) (y2 && q.2) = b)).card = 2 := by
  decide +kernel
