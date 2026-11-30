import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_97493

def gs : List PEqualNP.CircuitLowerBounds.Gate := [
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 6]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 6]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 3]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [7, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 9]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 11]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 10]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 10]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 15]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 15]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 14]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 17]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 17]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 21]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [20, 21]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 24]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 26]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 26]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 27]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 27]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [23, 25]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [25, 29]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [30, 31]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 31]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [28, 32]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 28]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 12]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 22]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 40]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 40]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 42]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [39, 43]⟩,
  ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [41, 44]⟩]

def outs : List ℕ := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 45]

theorem ord_chk : ∀ k : Fin gs.length, ∀ a ∈ (gs.get k).inputs, a < 7 + k.val := by decide +kernel

theorem ord : ∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gs[k]? = some g → ∀ a ∈ g.inputs, a < 7 + k := by
  intro k g h a ha
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ord_chk ⟨k, hk⟩ a ha

def okOp : PEqualNP.CircuitLowerBounds.GateOp → Bool | PEqualNP.CircuitLowerBounds.GateOp.and => true | PEqualNP.CircuitLowerBounds.GateOp.or => true | _ => false

theorem ops_chk : ∀ g ∈ gs, okOp g.op = true ∧ g.inputs.length ≤ 2 := by decide +kernel

theorem ops : ∀ g ∈ gs, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨h1, h2⟩ := ops_chk g hg
  refine ⟨?_, h2⟩
  revert h1
  rcases g with ⟨op, ins⟩
  cases op <;> simp [okOp]

def L : List ℕ := [226854911280625642296618575572039106560, 340282366920938463457225692740531694250, 319019586840962221640188233472310046720, 340204481279619869170981983351330635760, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 212679724560641481081929431344260055040, 333194773560946382854877377700089098240, 272221739699263942923354031627337465856, 340281328461566756501538193852248935628, 340204481279619869164834476056452836000, 340282366920938463463373200035409494010, 170141183460469231731687303715884105728, 314760280799436192273596159255713415168, 333194773560945199127310167758161838080, 340282366920938438283568946818230251520, 340203443057936276578590170139806697600, 340282366683250349087782499768895074028, 309090292629915404923681486097266769920, 338864761730465986477224840916608483328, 340282366683250349087781092376831389416, 340282366920938463463374607427473178622, 338791052110858314210509164841768321024, 340277152677543948845305846214646859904, 340282366683250323926422175837002981376, 340282366920938463444927863358058659560, 309048105208036289130304947596971474944, 338833239532737430003885703342063616000, 340277152519085185895079246080856064000, 340282366841709086876648775970793777280, 340282366920938463444927863353763626728, 340282366920938463463374607431768211454, 340282366920938463408034375197754457280]

theorem ev0 : ∀ j : Fin 33, 0 ≤ j.val → j.val < 10 → ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD j.val 0⟩ [a0, a1, a2, a3, a4, a5, a6] = Nat.testBit (L.getD j.val 0) ((if a0 = true then 1 else 0) + (if a1 = true then 2 else 0) + (if a2 = true then 4 else 0) + (if a3 = true then 8 else 0) + (if a4 = true then 16 else 0) + (if a5 = true then 32 else 0) + (if a6 = true then 64 else 0)) := by decide +kernel

theorem ev1 : ∀ j : Fin 33, 10 ≤ j.val → j.val < 20 → ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD j.val 0⟩ [a0, a1, a2, a3, a4, a5, a6] = Nat.testBit (L.getD j.val 0) ((if a0 = true then 1 else 0) + (if a1 = true then 2 else 0) + (if a2 = true then 4 else 0) + (if a3 = true then 8 else 0) + (if a4 = true then 16 else 0) + (if a5 = true then 32 else 0) + (if a6 = true then 64 else 0)) := by decide +kernel

theorem ev2 : ∀ j : Fin 33, 20 ≤ j.val → j.val < 30 → ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD j.val 0⟩ [a0, a1, a2, a3, a4, a5, a6] = Nat.testBit (L.getD j.val 0) ((if a0 = true then 1 else 0) + (if a1 = true then 2 else 0) + (if a2 = true then 4 else 0) + (if a3 = true then 8 else 0) + (if a4 = true then 16 else 0) + (if a5 = true then 32 else 0) + (if a6 = true then 64 else 0)) := by decide +kernel

theorem ev3 : ∀ j : Fin 33, 30 ≤ j.val → j.val < 33 → ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD j.val 0⟩ [a0, a1, a2, a3, a4, a5, a6] = Nat.testBit (L.getD j.val 0) ((if a0 = true then 1 else 0) + (if a1 = true then 2 else 0) + (if a2 = true then 4 else 0) + (if a3 = true then 8 else 0) + (if a4 = true then 16 else 0) + (if a5 = true then 32 else 0) + (if a6 = true then 64 else 0)) := by decide +kernel

theorem ev (j : Fin 33) : ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gs, outs.getD j.val 0⟩ (List.ofFn x) = Nat.testBit (L.getD j.val 0) (Finset.sum Finset.univ (fun k : Fin 7 => if x k = true then 2 ^ (k : ℕ) else 0)) := by
  rcases Nat.lt_or_ge j.val 10 with h1 | h1
  · have hb := ev0 j (Nat.zero_le _) h1
    intro x
    have h := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_seven]
    convert h using 3 <;> rfl
  rcases Nat.lt_or_ge j.val 20 with h2 | h2
  · have hb := ev1 j h1 h2
    intro x
    have h := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_seven]
    convert h using 3 <;> rfl
  rcases Nat.lt_or_ge j.val 30 with h3 | h3
  · have hb := ev2 j h2 h3
    intro x
    have h := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_seven]
    convert h using 3 <;> rfl
  have hb := ev3 j h3 j.isLt
  intro x
  have h := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.sum_univ_seven]
  convert h using 3 <;> rfl

end PEqualNP.Outside.L_meta_97493

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_97493 : ∃ f : Fin 33 → (Fin 7 → Bool) → Bool, (∀ (j : Fin 33) (x : Fin 7 → Bool), f j x = Nat.testBit ([226854911280625642296618575572039106560, 340282366920938463457225692740531694250, 319019586840962221640188233472310046720, 340204481279619869170981983351330635760, 340277174624079928654192539534171832320, 340282366920937254556001736876302991360, 212679724560641481081929431344260055040, 333194773560946382854877377700089098240, 272221739699263942923354031627337465856, 340281328461566756501538193852248935628, 340204481279619869164834476056452836000, 340282366920938463463373200035409494010, 170141183460469231731687303715884105728, 314760280799436192273596159255713415168, 333194773560945199127310167758161838080, 340282366920938438283568946818230251520, 340203443057936276578590170139806697600, 340282366683250349087782499768895074028, 309090292629915404923681486097266769920, 338864761730465986477224840916608483328, 340282366683250349087781092376831389416, 340282366920938463463374607427473178622, 338791052110858314210509164841768321024, 340277152677543948845305846214646859904, 340282366683250323926422175837002981376, 340282366920938463444927863358058659560, 309048105208036289130304947596971474944, 338833239532737430003885703342063616000, 340277152519085185895079246080856064000, 340282366841709086876648775970793777280, 340282366920938463444927863353763626728, 340282366920938463463374607431768211454, 340282366920938463408034375197754457280].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 7 => if x i = true then 2 ^ (i : ℕ) else 0))) ∧ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 33 → ℕ), gates.length ≤ 39 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), gates[k]? = some g → ∀ a ∈ g.inputs, a < 7 + k) ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 33) (x : Fin 7 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) :=
  ⟨_, fun _ _ => rfl, PEqualNP.Outside.L_meta_97493.gs, fun j => PEqualNP.Outside.L_meta_97493.outs.getD j.val 0, by decide,
    PEqualNP.Outside.L_meta_97493.ord,
    PEqualNP.Outside.L_meta_97493.ops,
    fun j x => PEqualNP.Outside.L_meta_97493.ev j x⟩
