import PEqualNP.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_meta_138943_aux

open PEqualNP.AndCount AndCountCircuit

abbrev W := AndCountCircuit 8

def vars (C : W) (i : Fin C.size) (s : Bool) := if s then C.rightVars i else C.leftVars i
def deps (C : W) (i : Fin C.size) (s : Bool) := if s then C.rightGates i else C.leftGates i

def Cert (C : W) (U : Finset (Fin 8)) (s : Fin C.size → Bool) (A : Fin C.size → Prop) : Prop :=
  (∀ v ∈ C.outVars, v ∉ U) ∧ (∀ j ∈ C.outGates, A j) ∧
  ∀ i, A i → (∀ v ∈ vars C i (s i), v ∉ U) ∧ (∀ j ∈ deps C i (s i), j < i → A j)

theorem side_zero {k : ℕ} {U B : Finset (Fin 8)} {D : Finset (Fin k)} {i : Fin k} {f : Fin k → Bool} :
    sideTrue U B D i f = false ↔
    (∀ v ∈ B, v ∉ U) ∧ (∀ j ∈ D, j < i → f j = false) := by
  simp [sideTrue]

theorem cert_sound {C : W} {U s A} (h : Cert C U s A) : C.eval U = false := by
  have zero (d : ℕ) : ∀ i, A i → C.gateValFuel U d i = false := by
    induction d with
    | zero => intro i hi; rfl
    | succ d ih =>
      intro i hi
      obtain ⟨hb, hd⟩ := h.2.2 i hi
      have hz := (side_zero (U := U) (B := vars C i (s i)) (D := deps C i (s i))
        (f := C.gateValFuel U d) (i := i)).2 ⟨hb, fun j hj hji => ih j (hd j hj hji)⟩
      cases e : s i <;> simp [vars, deps, e] at hz <;> simp [gateValFuel, hz]
  simp only [eval, decide_eq_false_iff_not, not_or, not_exists, not_and]
  exact ⟨h.1, fun j hj => by simp [gateVal, zero _ j (h.2.1 j hj)]⟩

theorem side_congr {k : ℕ} (U B : Finset (Fin 8)) (D : Finset (Fin k)) (i : Fin k)
    {f g : Fin k → Bool} (eq : ∀ j, j < i → f j = g j) :
    sideTrue U B D i f = sideTrue U B D i g := by
  unfold sideTrue
  congr 1
  apply propext
  apply or_congr_right
  constructor <;> rintro ⟨j,hj,hji,hv⟩ <;> exact ⟨j,hj,hji,by simpa [eq j hji] using hv⟩

theorem stable (C : W) (U : Finset (Fin 8)) (i : Fin C.size) :
    ∀ a b : ℕ, i.val < a → i.val < b → C.gateValFuel U a i = C.gateValFuel U b i := by
  induction i using (measure (fun j : Fin C.size => j.val)).wf.induction with
  | h i ih =>
    intro a b ha hb
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have same (j : Fin C.size) (hj : j < i) := ih j hj a b (by omega) (by omega)
        simp only [gateValFuel]
        rw [side_congr _ _ _ _ same, side_congr U (C.rightVars i) _ _ same]

def pick (C : W) (U : Finset (Fin 8)) (i : Fin C.size) : Bool :=
  sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U)

theorem cert_of_false {C : W} {U : Finset (Fin 8)} (he : C.eval U = false) :
    Cert C U (pick C U) (fun i => C.gateVal U i = false) := by
  simp [eval] at he
  refine ⟨he.1, he.2, ?_⟩
  intro i hi
  have step := stable C U i C.size (C.size+1) i.isLt (by omega)
  change C.gateVal U i = (_ && _) at step
  rw [hi] at step
  cases h : pick C U i with
  | false => exact side_zero.1 (show sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) = false from h)
  | true =>
    have hl : sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) = true := h
    change false = (sideTrue U (C.leftVars i) (C.leftGates i) i (C.gateVal U) && sideTrue U (C.rightVars i) (C.rightGates i) i (C.gateVal U)) at step
    rw [hl, Bool.true_and] at step
    simpa [h, vars, deps] using (side_zero.1 step.symm)

theorem separated {C : W} {I J : Finset (Fin 8)} {s A B}
    (hi : Cert C I s A) (hj : Cert C J s B)
    (extend : ∀ v, v ∉ I → C.eval (insert v I) = true) : J ⊆ I := by
  intro v hv
  by_contra h
  have hcert : Cert C (insert v I) s (fun i => A i ∧ B i) := by
    refine ⟨?_, fun j hm => ⟨hi.2.1 j hm,hj.2.1 j hm⟩, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hj.1 x hx (e ▸ hv),hi.1 x hx⟩
    · intro i hab
      obtain ⟨hiV,hiD⟩ := hi.2.2 i hab.1
      obtain ⟨hjV,hjD⟩ := hj.2.2 i hab.2
      refine ⟨?_, fun j hD hji => ⟨hiD j hD hji,hjD j hD hji⟩⟩
      intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => hjV x hx (e ▸ hv),hiV x hx⟩
  have opposite := cert_sound hcert
  rw [extend v h] at opposite
  contradiction

def rows : Fin 7 → Finset (Fin 8) := ![{0, 2}, {1, 2, 3}, {0, 4, 5}, {1, 4, 5}, {0, 6}, {3, 6}, {2, 7}]

theorem antichain : ∀ a b, rows a ⊆ rows b → a = b := by decide

def demands (e : Fin 7) : Array (Fin 8 × Fin 7) :=
  (#[#[(0,6), (1,2), (1,5), (1,6), (2,3), (2,5), (3,0), (3,3), (3,4), (3,6), (5,0), (5,4), (6,0), (6,2), (7,0)], #[(0,6), (1,2), (1,5), (1,6), (2,2), (2,3), (2,4), (2,5), (3,3), (3,4), (3,6), (5,4), (6,2)], #[(1,2), (1,5), (2,3), (2,5), (3,0), (3,3), (3,4), (3,6), (5,1), (5,4), (5,6), (6,2), (7,0), (7,2)], #[(0,6), (1,5), (1,6), (2,3), (2,5), (3,0), (3,4), (3,6), (5,1), (5,5), (5,6), (6,2), (6,3)], #[(1,2), (1,5), (2,3), (2,4), (2,5), (3,0), (3,3), (3,4), (5,4), (7,0), (7,1)], #[(0,6), (1,2), (1,6), (2,3), (2,5), (3,0), (3,3), (3,6), (5,4), (5,5), (6,1), (6,3), (6,6)], #[(0,6), (1,6), (2,3), (2,5), (3,0), (3,4), (3,6), (5,1), (6,1), (6,2), (6,3), (6,6)]])[e.val]!

def weakChoices (e : Fin 7) : List Nat :=
  (#[[842, 960, 1037, 1425, 3120, 3912, 4135, 4801, 5169, 5705, 11276, 11408, 12336, 12874, 14372, 15040, 16397, 16423, 16433, 16707, 16849, 16905, 17025, 17162, 18304, 18480, 19208, 19776, 20494, 21568, 24624, 25098, 27684, 28288, 28738, 30732, 30928], [515, 594, 781, 878, 892, 1033, 1272, 1287, 1494, 1706, 1942, 2624, 3768, 4114, 5354, 6460, 7620], [1745, 2570, 2992, 3217, 3340, 5635, 5825, 7072, 7297, 8688, 8715, 9136, 9572, 9936, 9996, 12068, 12768, 12803, 12881, 13216, 13680, 14016, 14353, 15874, 16176], [996, 1252, 1306, 1543, 1864, 1889, 2586, 4358, 5253, 5284, 5379, 5394, 6674, 7076, 7686, 7944, 7968], [27, 28, 137, 204, 276, 282, 324, 392, 673, 736, 864, 928, 1185, 1248, 1376, 1440, 1539, 1665, 1728, 1794, 1856, 1920], [1760, 2392, 2888, 3238, 4004, 4262, 4741, 4772, 5208, 5704, 5729, 6337, 7136, 7186, 7203, 7952, 7968], [11, 13, 114, 177, 228, 240, 1802, 2115, 2433, 2444, 2642, 2828, 3141, 3329, 3780, 3792, 3848]])[e.val]!

def weakMasks (e : Fin 7) : Array Nat :=
  (#[#[842, 21568, 842, 21568, 12874, 28738, 11276, 28738, 1425, 30928, 20494, 20494, 11408, 30928, 11276, 30732, 3912, 19776, 3120, 19776, 16707, 16707, 1037, 16397, 1425, 16849, 20494, 20494, 1425, 16849, 1037, 16397, 4135, 27684, 960, 18304, 4135, 16423, 960, 18304, 3120, 16433, 842, 17162, 3120, 18480, 3912, 19208, 14372, 27684, 15040, 28288, 4135, 16423, 4801, 17025, 12336, 24624, 12874, 25098, 5169, 16433, 5705, 16905, 16905, 5705, 16433, 5169, 25098, 12874, 24624, 12336, 17025, 4801, 16423, 4135, 28288, 15040, 27684, 14372, 19208, 3912, 18480, 3120, 17162, 842, 16433, 3120, 18304, 960, 16423, 4135, 18304, 960, 27684, 4135, 16397, 1037, 16849, 1425, 20494, 20494, 16849, 1425, 16397, 1037, 16707, 16707, 19776, 3120, 19776, 3912, 30732, 11276, 30928, 11408, 20494, 20494, 30928, 1425, 28738, 11276, 28738, 12874, 21568, 842, 21568, 842], #[515, 515, 515, 515, 4114, 4114, 4114, 4114, 878, 878, 878, 878, 6460, 6460, 6460, 6460, 2624, 2624, 2624, 2624, 594, 515, 594, 515, 878, 878, 878, 878, 892, 781, 892, 781, 1942, 1942, 1942, 1942, 1942, 1942, 1942, 1942, 1706, 1706, 1706, 1706, 3768, 3768, 3768, 3768, 7620, 7620, 7620, 7620, 1494, 1287, 1494, 1287, 5354, 5354, 5354, 5354, 1272, 1033, 1272, 1033, 1033, 1272, 1033, 1272, 5354, 5354, 5354, 5354, 1287, 1494, 1287, 1494, 7620, 7620, 7620, 7620, 3768, 3768, 3768, 3768, 1706, 1706, 1706, 1706, 1942, 1942, 1942, 1942, 1942, 1942, 1942, 1942, 781, 892, 781, 892, 878, 878, 878, 878, 515, 594, 515, 594, 2624, 2624, 2624, 2624, 6460, 6460, 6460, 6460, 878, 878, 878, 878, 4114, 4114, 4114, 4114, 515, 515, 515, 515], #[1745, 12881, 2992, 7072, 14353, 14353, 12068, 16176, 12068, 16176, 5635, 5635, 12068, 16176, 15874, 15874, 1745, 12881, 2992, 7072, 12881, 12881, 9136, 13216, 9572, 13680, 5635, 5635, 9572, 13680, 15874, 15874, 2570, 5635, 8688, 12768, 8715, 12803, 8688, 12768, 9996, 16176, 1745, 5825, 9996, 16176, 9936, 14016, 2570, 15874, 2992, 7072, 8715, 12803, 9136, 13216, 3340, 16176, 3217, 7297, 9996, 13680, 9936, 14016, 14016, 9936, 13680, 9996, 7297, 3217, 16176, 3340, 13216, 9136, 12803, 8715, 7072, 2992, 15874, 2570, 14016, 9936, 16176, 9996, 5825, 1745, 16176, 9996, 12768, 8688, 12803, 8715, 12768, 8688, 5635, 2570, 15874, 15874, 13680, 9572, 5635, 5635, 13680, 9572, 13216, 9136, 12881, 12881, 7072, 2992, 12881, 1745, 15874, 15874, 16176, 12068, 5635, 5635, 16176, 12068, 16176, 12068, 14353, 14353, 7072, 2992, 12881, 1745], #[996, 996, 4358, 4358, 7944, 7968, 7686, 7686, 7944, 5284, 4358, 4358, 7944, 7968, 7686, 7686, 996, 996, 4358, 4358, 1864, 1889, 1543, 1543, 1864, 996, 4358, 4358, 1864, 1889, 1543, 1543, 2586, 1543, 996, 996, 1306, 1306, 1252, 1252, 2586, 1543, 996, 996, 1306, 1306, 1252, 1252, 6674, 6674, 7076, 7076, 5394, 5379, 5284, 5253, 2586, 2586, 7076, 7076, 1306, 5379, 1252, 5253, 5253, 1252, 5379, 1306, 7076, 7076, 2586, 2586, 5253, 5284, 5379, 5394, 7076, 7076, 6674, 6674, 1252, 1252, 1306, 1306, 996, 996, 1543, 2586, 1252, 1252, 1306, 1306, 996, 996, 1543, 2586, 1543, 1543, 1889, 1864, 4358, 4358, 996, 1864, 1543, 1543, 1889, 1864, 4358, 4358, 996, 996, 7686, 7686, 7968, 7944, 4358, 4358, 5284, 7944, 7686, 7686, 7968, 7944, 4358, 4358, 996, 996], #[27, 673, 1185, 1539, 27, 673, 1185, 1539, 204, 736, 1539, 1539, 324, 864, 1794, 1794, 392, 928, 1376, 1794, 137, 673, 1185, 1539, 204, 736, 1539, 1539, 204, 736, 1539, 1539, 27, 1539, 1248, 1728, 27, 1539, 1248, 1728, 28, 673, 1185, 1665, 276, 864, 1440, 1920, 282, 1794, 1376, 1856, 27, 1539, 1248, 1728, 28, 673, 1185, 1539, 28, 673, 1185, 1539, 1539, 1185, 673, 28, 1539, 1185, 673, 28, 1728, 1248, 1539, 27, 1856, 1376, 1794, 282, 1920, 1440, 864, 276, 1665, 1185, 673, 28, 1728, 1248, 1539, 27, 1728, 1248, 1539, 27, 1539, 1539, 736, 204, 1539, 1539, 736, 204, 1539, 1185, 673, 137, 1794, 1376, 928, 392, 1794, 1794, 864, 324, 1539, 1539, 736, 204, 1539, 1185, 673, 27, 1539, 1185, 673, 27], #[1760, 1760, 1760, 1760, 3238, 3238, 1760, 1760, 2392, 7136, 3238, 3238, 2888, 7136, 4004, 4004, 7952, 7968, 7136, 7136, 7186, 7203, 7136, 6337, 5208, 5729, 4262, 4262, 5704, 5729, 4772, 4741, 7952, 1760, 1760, 1760, 7186, 3238, 1760, 1760, 2392, 7136, 3238, 3238, 2392, 7136, 4004, 4004, 7952, 7968, 7136, 7136, 7186, 7203, 7136, 6337, 5208, 5729, 4262, 4262, 5208, 5729, 4262, 4741, 4741, 4262, 5729, 5208, 4262, 4262, 5729, 5208, 6337, 7136, 7203, 7186, 7136, 7136, 7968, 7952, 4004, 4004, 7136, 2392, 3238, 3238, 7136, 2392, 1760, 1760, 3238, 7186, 1760, 1760, 1760, 7952, 4741, 4772, 5729, 5704, 4262, 4262, 5729, 5208, 6337, 7136, 7203, 7186, 7136, 7136, 7968, 7952, 4004, 4004, 7136, 2888, 3238, 3238, 7136, 2392, 1760, 1760, 3238, 3238, 1760, 1760, 1760, 1760], #[11, 114, 2433, 2444, 1802, 2642, 1802, 2828, 3141, 3792, 1802, 1802, 3780, 3792, 1802, 1802, 114, 114, 177, 2444, 114, 177, 11, 13, 228, 114, 11, 11, 228, 177, 11, 11, 11, 11, 240, 228, 11, 11, 114, 228, 13, 11, 114, 114, 2444, 177, 114, 114, 3848, 3848, 3792, 3780, 3848, 3329, 3792, 3141, 2828, 2828, 2642, 2642, 2444, 2433, 2642, 2115, 2115, 2642, 2433, 2444, 2642, 2642, 2828, 2828, 3141, 3792, 3329, 3848, 3780, 3792, 3848, 3848, 114, 114, 177, 2444, 114, 114, 11, 13, 228, 114, 11, 11, 228, 240, 11, 11, 11, 11, 177, 228, 11, 11, 114, 228, 13, 11, 177, 114, 2444, 177, 114, 114, 1802, 1802, 3792, 3780, 1802, 1802, 3792, 3141, 2828, 1802, 2642, 1802, 2444, 2433, 114, 11]])[e.val]!

def strongChoices (e : Fin 7) : List Nat :=
  (#[[842, 960, 1424, 3120, 3912, 4134, 5168, 5704, 11276, 11408, 12336, 12874, 14372, 15040, 16391, 16397, 16707, 16833, 16905, 17025, 17162, 18304, 19208, 19776, 20494, 21568, 25098, 27652, 28288, 28738, 30732, 30912], [7, 13, 14, 214, 240, 515, 594, 769, 880, 1033, 1281, 1546, 1792, 2224, 2624, 3592, 4114, 4320, 5130, 6156, 6340, 6448, 7424], [209, 496, 2060, 2193, 2570, 2992, 4289, 4576, 4688, 6273, 7072, 8203, 8432, 9572, 9936, 9996, 12068, 12291, 12369, 12512, 13680, 14016, 14353, 15874, 16176], [992, 1157, 1252, 1304, 1543, 1864, 1889, 2072, 2212, 4099, 4225, 6674, 7072, 7686, 7944, 7968], [27, 28, 137, 204, 276, 282, 324, 392, 673, 736, 864, 928, 1185, 1248, 1376, 1440, 1539, 1665, 1728, 1794, 1856, 1920], [35, 280, 420, 517, 609, 2888, 3078, 3844, 4229, 4262, 5144, 6337, 7136, 7171, 7186, 7952], [114, 164, 177, 240, 1668, 1794, 2115, 2433, 2444, 2642, 2828, 3137, 3329, 3792, 3848]])[e.val]!

def strongMasks (e : Fin 7) : Array Nat :=
  (#[#[842, 21568, 842, 21568, 12874, 28738, 11276, 28738, 1424, 30912, 20494, 20494, 11408, 30912, 11276, 30732, 3912, 19776, 3120, 19776, 842, 16707, 842, 16391, 1424, 16833, 20494, 20494, 1424, 16833, 11276, 16397, 4134, 27652, 960, 18304, 4134, 16391, 960, 18304, 3120, 16391, 842, 17162, 3120, 19208, 3912, 19208, 14372, 27652, 15040, 28288, 4134, 16391, 15040, 17025, 12336, 25098, 12874, 25098, 5168, 16391, 5704, 16905, 16905, 5704, 16391, 5168, 25098, 12874, 25098, 12336, 17025, 15040, 16391, 4134, 28288, 15040, 27652, 14372, 19208, 3912, 19208, 3120, 17162, 842, 16391, 3120, 18304, 960, 16391, 4134, 18304, 960, 27652, 4134, 16397, 11276, 16833, 1424, 20494, 20494, 16833, 1424, 16391, 842, 16707, 842, 19776, 3120, 19776, 3912, 30732, 11276, 30912, 11408, 20494, 20494, 30912, 1424, 28738, 11276, 28738, 12874, 21568, 842, 21568, 842], #[7, 7, 7, 7, 4114, 4114, 4114, 4114, 880, 769, 14, 14, 6448, 6448, 6156, 6156, 2624, 2624, 2224, 2224, 594, 515, 7, 7, 880, 769, 14, 14, 880, 769, 13, 13, 214, 7, 1792, 1792, 214, 7, 1792, 1792, 240, 7, 1546, 1546, 2224, 2224, 3592, 3592, 6340, 6156, 7424, 7424, 214, 7, 1281, 1281, 4320, 4114, 5130, 5130, 240, 7, 1033, 1033, 1033, 1033, 7, 240, 5130, 5130, 4114, 4320, 1281, 1281, 7, 214, 7424, 7424, 6156, 6340, 3592, 3592, 2224, 2224, 1546, 1546, 7, 240, 1792, 1792, 7, 214, 1792, 1792, 7, 214, 13, 13, 769, 880, 14, 14, 769, 880, 7, 7, 515, 594, 2224, 2224, 2624, 2624, 6156, 6156, 6448, 6448, 14, 14, 769, 880, 4114, 4114, 4114, 4114, 7, 7, 7, 7], #[209, 4688, 496, 4576, 14353, 14353, 12068, 14353, 9572, 13680, 8203, 12291, 12068, 16176, 15874, 15874, 4688, 4688, 2992, 7072, 12369, 12369, 8203, 12291, 9572, 13680, 8203, 12291, 9572, 13680, 15874, 15874, 2570, 12291, 496, 4576, 8203, 12291, 8432, 12512, 2060, 4289, 209, 4289, 9996, 16176, 9936, 14016, 2570, 15874, 2992, 7072, 8203, 12291, 8432, 12512, 2060, 6273, 2193, 6273, 9996, 13680, 9936, 14016, 14016, 9936, 13680, 9996, 6273, 2193, 6273, 2060, 12512, 8432, 12291, 8203, 7072, 2992, 15874, 2570, 14016, 9936, 16176, 9996, 4289, 209, 4289, 2060, 12512, 8432, 12291, 8203, 4576, 496, 12291, 2570, 15874, 15874, 13680, 9572, 12291, 8203, 13680, 9572, 12291, 8203, 12369, 12369, 7072, 2992, 4688, 4688, 15874, 15874, 16176, 12068, 12291, 8203, 13680, 9572, 14353, 12068, 14353, 14353, 4576, 496, 4688, 209], #[992, 992, 992, 992, 2072, 2212, 2072, 2072, 7944, 7072, 7686, 7686, 7944, 7968, 7686, 7686, 992, 992, 992, 992, 992, 1889, 992, 1157, 1864, 992, 1543, 1543, 1864, 1889, 1543, 1543, 6674, 1543, 992, 992, 6674, 1543, 992, 992, 1304, 992, 1252, 1252, 1304, 1304, 1252, 1252, 6674, 6674, 7072, 7072, 6674, 4099, 7072, 4225, 2072, 2072, 2212, 2212, 1304, 1889, 1252, 1157, 1157, 1252, 1889, 1304, 2212, 2212, 2072, 2072, 4225, 7072, 4099, 6674, 7072, 7072, 6674, 6674, 1252, 1252, 1304, 1304, 1252, 1252, 992, 1304, 992, 992, 1543, 6674, 992, 992, 1543, 6674, 1543, 1543, 1889, 1864, 1543, 1543, 992, 1864, 1157, 992, 1889, 992, 992, 992, 992, 992, 7686, 7686, 7968, 7944, 7686, 7686, 7072, 7944, 2072, 2072, 2212, 2072, 992, 992, 992, 992], #[27, 673, 1185, 1539, 27, 673, 1185, 1539, 204, 736, 1539, 1539, 324, 864, 1794, 1794, 392, 928, 1376, 1794, 137, 673, 1185, 1539, 204, 736, 1539, 1539, 204, 736, 1539, 1539, 27, 1539, 1248, 1728, 27, 1539, 1248, 1728, 28, 673, 1185, 1665, 276, 864, 1440, 1920, 282, 1794, 1376, 1856, 27, 1539, 1248, 1728, 28, 673, 1185, 1539, 28, 673, 1185, 1539, 1539, 1185, 673, 28, 1539, 1185, 673, 28, 1728, 1248, 1539, 27, 1856, 1376, 1794, 282, 1920, 1440, 864, 276, 1665, 1185, 673, 28, 1728, 1248, 1539, 27, 1728, 1248, 1539, 27, 1539, 1539, 736, 204, 1539, 1539, 736, 204, 1539, 1185, 673, 137, 1794, 1376, 928, 392, 1794, 1794, 864, 324, 1539, 1539, 736, 204, 1539, 1185, 673, 27, 1539, 1185, 673, 27], #[35, 35, 3078, 3078, 35, 35, 3078, 3078, 2888, 7136, 3078, 3078, 2888, 7136, 3844, 3844, 280, 420, 280, 280, 35, 35, 35, 35, 2888, 609, 3078, 3078, 2888, 609, 517, 517, 7952, 517, 7136, 7136, 7186, 35, 7136, 6337, 280, 35, 4262, 4262, 280, 280, 420, 420, 7952, 7952, 7136, 7136, 7186, 7171, 7136, 6337, 5144, 5144, 4262, 4262, 5144, 7171, 4262, 4229, 4229, 4262, 7171, 5144, 4262, 4262, 5144, 5144, 6337, 7136, 7171, 7186, 7136, 7136, 7952, 7952, 420, 420, 280, 280, 4262, 4262, 35, 280, 6337, 7136, 35, 7186, 7136, 7136, 517, 7952, 517, 517, 609, 2888, 3078, 3078, 609, 2888, 35, 35, 35, 35, 280, 280, 420, 280, 3844, 3844, 7136, 2888, 3078, 3078, 7136, 2888, 3078, 3078, 35, 35, 3078, 3078, 35, 35], #[114, 114, 2433, 2433, 1668, 2642, 1794, 1794, 1668, 3792, 1794, 1794, 1668, 3792, 1794, 1794, 114, 114, 164, 164, 114, 177, 114, 177, 164, 114, 114, 114, 164, 177, 114, 2115, 2444, 114, 240, 240, 2444, 114, 114, 114, 2444, 114, 114, 114, 2444, 164, 114, 114, 3848, 3848, 3792, 3792, 3848, 3329, 3792, 3137, 2828, 2828, 2642, 2642, 2444, 2433, 2642, 2115, 2115, 2642, 2433, 2444, 2642, 2642, 2828, 2828, 3137, 3792, 3329, 3848, 3792, 3792, 3848, 3848, 114, 114, 164, 2444, 114, 114, 114, 2444, 114, 114, 114, 2444, 240, 240, 114, 2444, 2115, 114, 177, 164, 114, 114, 114, 164, 177, 114, 177, 114, 164, 164, 114, 114, 1794, 1794, 3792, 1668, 1794, 1794, 3792, 1668, 1794, 1794, 2642, 1668, 2433, 2433, 114, 114]])[e.val]!

def choices (e : Fin 7) (allRows : Bool) := if allRows then strongChoices e else weakChoices e

def mask (e : Fin 7) (allRows : Bool) (c : Fin 128) : Nat := ((if allRows then strongMasks e else weakMasks e)[c.val]!)

def required (e : Fin 7) := 2 ^ (demands e).size - 1

theorem coding (s : Fin 7 → Bool) : ∃ c : Fin 128, ∀ i : Fin 7, c.val.testBit i.val = s i := by
  let bits := BitVec.ofBoolListLE (List.ofFn s)
  refine ⟨⟨bits.toNat,by simpa [bits] using bits.isLt⟩, ?_⟩
  intro i
  change bits.getLsbD i.val = s i
  dsimp only [bits]
  rw [BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  fin_cases i <;> rfl

def demand (e : Fin 7) (d : Fin (demands e).size) := (demands e)[d.val]

set_option maxHeartbeats 10000000 in
theorem validDemands : ∀ (e : Fin 7) (d : Fin (demands e).size),
    (demand e d).1 ∉ rows (demand e d).2 ∧ ∃ i : Fin 7, (demand e d).1 ∈ rows i := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem maskMem : ∀ (e : Fin 7) (allRows : Bool) (c : Fin 128), mask e allRows c ∈ choices e allRows := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem maskSound : ∀ (e : Fin 7) (allRows : Bool) (c : Fin 128) (d : Fin (demands e).size),
    (∀ i : Fin 7, (i ≠ e ∨ allRows = true) → (demand e d).1 ∈ rows i →
      c.val.testBit i.val ≠ c.val.testBit (demand e d).2.val) →
    (mask e allRows c).testBit d.val = true := by decide

def testThree (e : Fin 7) := (choices e false).all fun a => (choices e true).all fun b =>
  (choices e true).all fun c => ((a ||| b ||| c) &&& required e) != required e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem tested : ∀ e : Fin 7, testThree e = true := by decide

theorem obstruction (e : Fin 7) (cols : Fin 3 → Fin 7 → Bool) (b : Fin 3)
    (sep : ∀ (j : Fin 7) (v : Fin 8), v ∉ rows j → (∃ i : Fin 7, v ∈ rows i) →
      ∃ k : Fin 3, ∀ i : Fin 7, (i ≠ e ∨ k ≠ b) → v ∈ rows i → cols k i ≠ cols k j) : False := by
  classical
  obtain ⟨x,y,hx,hy,three⟩ : ∃ x y : Fin 3, x ≠ b ∧ y ≠ b ∧ ∀ k : Fin 3, k = b ∨ k = x ∨ k = y := by
    fin_cases b <;> decide
  choose c hc using fun k => coding (cols k)
  let m (flag : Bool) (k : Fin 3) := mask e flag (c k)
  have allOk := tested e
  simp only [testThree,List.all_eq_true] at allOk
  have bad := allOk _ (maskMem e false (c b)) _ (maskMem e true (c x)) _ (maskMem e true (c y))
  have high (t : Nat) (ht : (demands e).size ≤ t) : (required e).testBit t = false := by
    apply Nat.testBit_lt_two_pow
    have pos : 0 < 2 ^ (demands e).size := Nat.two_pow_pos _
    have le : 2 ^ (demands e).size ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    unfold required
    omega
  have full : ((m false b ||| m true x ||| m true y) &&& required e) = required e := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < (demands e).size
    · let d : Fin (demands e).size := ⟨t,ht⟩
      obtain ⟨h1,h2⟩ := validDemands e d
      obtain ⟨k,hk⟩ := sep _ _ h1 h2
      have cover (flag : Bool) (hflag : flag = true → k ≠ b) : (m flag k).testBit t = true := by
        apply maskSound e flag (c k) d
        intro i h hi
        simpa only [hc] using hk i (h.imp_right hflag) hi
      rcases three k with eq|eq|eq
      · subst k
        have bit := cover false (by simp)
        simp [Nat.testBit_or,Nat.testBit_and,bit]
      · subst k
        have bit := cover true (fun _ => hx)
        simp [Nat.testBit_or,Nat.testBit_and,bit]
      · subst k
        have bit := cover true (fun _ => hy)
        simp [Nat.testBit_or,Nat.testBit_and,bit]
    · simp [Nat.testBit_and,high t (by omega)]
  change ((m false b ||| m true x ||| m true y) &&& required e != required e) = true at bad
  simp [full] at bad

theorem exceptional {C : W} (hk : C.size ≤ 3)
    (good : ∀ i, C.eval (rows i) = false ∧ ∀ v, v ∉ rows i → C.eval (insert v (rows i)) = true) :
    ∃ (e : Fin 7) (b : Fin 3), ∀ (i : Fin 7) (g : Fin C.size),
      (i ≠ e ∨ g.val ≠ b.val) → C.gateVal (rows i) g = false := by
  classical
  let F (i : Fin 7) := pick C (rows i)
  let A (i : Fin 7) (g : Fin C.size) := C.gateVal (rows i) g = false
  have hc (i : Fin 7) : Cert C (rows i) (F i) (A i) := cert_of_false (good i).1
  have same {a b : Fin 7} {s P Q} (ha : Cert C (rows a) s P) (hb : Cert C (rows b) s Q) : a = b :=
    antichain a b (separated hb ha (good b).2)
  by_cases ex : ∃ (i : Fin 7) (g : Fin C.size), ¬ A i g
  swap
  · push_neg at ex
    exact ⟨0,0,fun i g _ => ex i g⟩
  obtain ⟨i,g,hg⟩ := ex
  refine ⟨i,⟨g.val,lt_of_lt_of_le g.isLt hk⟩,?_⟩
  intro j k hne
  by_contra hkey
  let flip (r : Fin 7) (p : Fin C.size) (t : Fin C.size) := if t = p then !(F r t) else F r t
  have alt (r : Fin 7) (p : Fin C.size) (inactive : ¬ A r p) : Cert C (rows r) (flip r p) (A r) := by
    refine ⟨(hc r).1, (hc r).2.1, ?_⟩
    intro t ht
    have ne : t ≠ p := fun e => inactive (e ▸ ht)
    simpa [flip, ne] using (hc r).2.2 t ht
  have fresh (r : Fin 7) (p : Fin C.size) (hr : ¬ A r p) (n : Fin 7) : flip r p ≠ F n := by
    intro eq
    have h : r = n := same (alt r p hr) (eq.symm ▸ hc n)
    subst n
    have diff := congrFun eq p
    cases z : F r p <;> simp [flip,z] at diff
  have different : flip i g ≠ flip j k := by
    intro eq
    have hij : i = j := same (alt i g hg) (eq.symm ▸ alt j k hkey)
    subst j
    have hkg : g ≠ k := by
      rintro rfl
      simp at hne
    have diff := congrFun eq g
    cases z : F i g <;> simp [flip,hkg,z] at diff
  let allCodes : Fin 7 ⊕ Bool → (Fin C.size → Bool) := Sum.elim F (fun b => if b then flip i g else flip j k)
  have inj : Function.Injective allCodes := by
    intro x y eq
    rcases x with x|x <;> rcases y with y|y
    · change F x = F y at eq
      exact congrArg Sum.inl (same (hc x) (eq.symm ▸ hc y))
    · cases y
      · exact False.elim (fresh j k hkey x eq.symm)
      · exact False.elim (fresh i g hg x eq.symm)
    · cases x
      · exact False.elim (fresh j k hkey y eq)
      · exact False.elim (fresh i g hg y eq)
    · cases x <;> cases y
      · rfl
      · exact False.elim (different eq.symm)
      · exact False.elim (different eq)
      · rfl
  have bound := Fintype.card_le_of_injective allCodes inj
  have upper : 2 ^ C.size ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk
  simp at bound
  omega

theorem impossible (C : W) (hk : C.size ≤ 3)
    (good : ∀ i, C.eval (rows i) = false ∧ ∀ v, v ∉ rows i → C.eval (insert v (rows i)) = true) : False := by
  classical
  obtain ⟨e,b,active⟩ := exceptional hk good
  let F (i : Fin 7) := pick C (rows i)
  let A (i : Fin 7) (g : Fin C.size) := C.gateVal (rows i) g = false
  have hc (i : Fin 7) : Cert C (rows i) (F i) (A i) := cert_of_false (good i).1
  let cols (k : Fin 3) (i : Fin 7) := if h : k.val < C.size then F i ⟨k.val,h⟩ else false
  apply obstruction e cols b
  intro j v absent src
  suffices ex : ∃ g : Fin C.size, ∀ i, (i ≠ e ∨ g.val ≠ b.val) → v ∈ rows i → F i g ≠ F j g by
    obtain ⟨g,hg⟩ := ex
    let k : Fin 3 := ⟨g.val,lt_of_lt_of_le g.isLt hk⟩
    refine ⟨k,?_⟩
    intro i ne hv
    have h : i ≠ e ∨ g.val ≠ b.val := ne.imp_right fun nh same => nh (Fin.ext same)
    simpa [cols,k,g.isLt] using hg i h hv
  by_contra nh
  push_neg at nh
  obtain ⟨r,hv⟩ := src
  have extra : Cert C (insert v (rows j)) (F j) (A j) := by
    refine ⟨?_, (hc j).2.1, ?_⟩
    · intro x hx; simp only [Finset.mem_insert, not_or]
      exact ⟨fun eq => (hc r).1 x hx (eq ▸ hv), (hc j).1 x hx⟩
    · intro g ha
      obtain ⟨i,ne,hin,same⟩ := nh g
      refine ⟨?_, ((hc j).2.2 g ha).2⟩
      intro x hx; simp only [Finset.mem_insert, not_or]
      refine ⟨?_, ((hc j).2.2 g ha).1 x hx⟩
      rintro rfl
      rw [← same] at hx
      exact ((hc i).2.2 g (active i g ne)).1 x hx hin
  have bad := cert_sound extra
  rw [(good j).2 v absent] at bad
  contradiction

def adjacent (a b : Fin 8) : Bool :=
  ((a.val == 0) && (b.val == 1)) ||
    ((a.val == 1) && (b.val == 0)) ||
    ((a.val == 0) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 0)) ||
    ((a.val == 0) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 0)) ||
    ((a.val == 1) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 1)) ||
    ((a.val == 1) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 1)) ||
    ((a.val == 2) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 2)) ||
    ((a.val == 2) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 2)) ||
    ((a.val == 2) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 2)) ||
    ((a.val == 3) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 3)) ||
    ((a.val == 4) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 4)) ||
    ((a.val == 5) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 5)) ||
    ((a.val == 6) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 6))

theorem valid : ∀ i : Fin 7,
    (∀ a ∈ rows i, ∀ b ∈ rows i, ¬ (adjacent a b = true)) ∧
    (∀ u : Fin 8, u ∉ rows i → ∃ a ∈ rows i, adjacent u a = true) := by decide

end PEqualNP.Outside.L_meta_138943_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_138943 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, _, hk, h⟩
  apply PEqualNP.Outside.L_meta_138943_aux.impossible C hk
  intro i
  apply h
  simpa only [PEqualNP.Outside.L_meta_138943_aux.adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using PEqualNP.Outside.L_meta_138943_aux.valid i
