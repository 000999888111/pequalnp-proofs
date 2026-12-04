import PEqualNP.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_meta_137925_aux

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

def rows : Fin 7 → Finset (Fin 8) := ![{0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {3, 5}, {4, 5}, {1, 2, 6}, {0, 7}]

theorem antichain : ∀ a b, rows a ⊆ rows b → a = b := by decide

def demands (e : Fin 7) : Array (Fin 8 × Fin 7) :=
  (#[#[(0,5), (2,4), (3,0), (3,4), (4,0), (4,3), (4,5), (4,6), (5,0), (5,1), (5,2), (5,6), (6,0), (6,3), (7,0), (7,1)], #[(0,4), (2,1), (2,4), (2,6), (4,0), (4,1), (4,3), (4,6), (5,1), (6,0), (6,2), (7,1)], #[(0,3), (1,2), (1,3), (1,6), (3,0), (3,2), (3,4), (3,6), (5,2), (6,0), (6,1), (7,2)], #[(1,3), (1,6), (2,1), (2,3), (2,4), (2,6), (4,0), (4,3), (4,6), (6,0), (6,2), (7,3)], #[(1,3), (1,4), (1,6), (2,1), (2,4), (2,6), (3,4), (3,6), (4,0), (6,0), (6,2), (7,4)], #[(0,5), (1,6), (2,6), (3,0), (3,6), (4,0), (4,1), (4,6), (5,5), (5,6)], #[(1,3), (1,6), (2,1), (2,4), (2,6), (4,0), (4,3), (5,6), (6,0), (6,2)]])[e.val]!

def choices (e : Fin 7) : List Nat :=
  (#[[248, 4193, 7056, 7937, 11216, 12034, 12297, 12353, 12472, 16497, 19969, 20494, 20716, 20756, 21764, 24589, 24748, 24917, 25862, 31424, 32258, 33008, 36878, 36972, 39316, 40196, 41004, 43476, 44294, 45232, 45632, 46594, 49162, 49272, 53472, 54032, 55040, 57504, 58192, 59138, 61496, 63680, 64514], [14, 234, 261, 426, 752, 944, 1264, 1456, 1760, 1793, 1952, 2055, 2146, 2248, 2316, 2338, 2672, 2768, 2864, 3184, 3280, 3376, 3585, 3680, 3776, 3872], [14, 234, 261, 426, 752, 944, 1264, 1456, 1760, 1793, 1952, 2055, 2146, 2248, 2316, 2338, 2672, 2768, 2864, 3184, 3280, 3376, 3585, 3680, 3776, 3872], [59, 60, 427, 428, 960, 1091, 1472, 1920, 2073, 2076, 2098, 2100, 2185, 2188, 2338, 2340, 2752, 2880, 3266, 3393, 3712, 3840], [55, 56, 200, 246, 960, 1287, 1478, 1728, 2067, 2085, 2130, 2152, 2200, 2212, 2880, 2944, 3331, 3333, 3394, 3460, 3648, 3712], [88, 114, 204, 257, 268, 354, 513, 918, 952, 964, 992], [27, 28, 83, 84, 137, 140, 146, 148, 352, 416, 547, 610, 642, 673, 832, 896]])[e.val]!

def maskTable (e : Fin 7) : Array Nat :=
  (#[#[248, 20756, 45632, 54032, 7937, 21764, 46594, 55040, 12472, 61496, 41004, 61496, 11216, 31424, 41004, 61496, 20494, 20494, 36878, 64514, 248, 20716, 33008, 53472, 12034, 32258, 44294, 64514, 11216, 31424, 43476, 63680, 12353, 24917, 45632, 58192, 32258, 25862, 46594, 59138, 4193, 16497, 36972, 49272, 20494, 20494, 36878, 49162, 12297, 24589, 45232, 57504, 12472, 24748, 45232, 57504, 7937, 19969, 40196, 64514, 7056, 31424, 39316, 63680, 63680, 39316, 31424, 7056, 64514, 40196, 19969, 7937, 57504, 45232, 24748, 12472, 57504, 45232, 24589, 12297, 49162, 36878, 20494, 20494, 49272, 36972, 16497, 4193, 59138, 46594, 25862, 32258, 58192, 45632, 24917, 12353, 63680, 43476, 31424, 11216, 64514, 44294, 32258, 12034, 53472, 33008, 20716, 248, 64514, 36878, 20494, 20494, 61496, 41004, 31424, 11216, 61496, 41004, 61496, 12472, 55040, 46594, 21764, 7937, 54032, 45632, 20756, 248], #[14, 752, 2338, 2864, 1264, 1760, 3376, 3872, 234, 752, 2146, 2672, 1264, 1760, 3184, 3585, 261, 752, 2055, 2672, 1264, 1760, 3280, 3776, 261, 944, 2055, 2672, 1456, 1952, 3280, 3776, 1760, 1264, 3872, 3376, 752, 14, 2864, 2316, 1760, 1264, 3680, 3184, 752, 14, 2672, 2316, 1793, 1264, 3585, 3184, 752, 234, 2768, 2248, 1793, 1456, 3585, 3184, 944, 426, 2768, 2248, 2248, 2768, 426, 944, 3184, 3585, 1456, 1793, 2248, 2768, 234, 752, 3184, 3585, 1264, 1793, 2316, 2672, 14, 752, 3184, 3680, 1264, 1760, 2316, 2864, 14, 752, 3376, 3872, 1264, 1760, 3776, 3280, 1952, 1456, 2672, 2055, 944, 261, 3776, 3280, 1760, 1264, 2672, 2055, 752, 261, 3585, 3184, 1760, 1264, 2672, 2146, 752, 234, 3872, 3376, 1760, 1264, 2864, 2338, 752, 14], #[14, 752, 1264, 1760, 2338, 2864, 3376, 3872, 261, 752, 1264, 1760, 2055, 2672, 3280, 3776, 234, 752, 1264, 1760, 2146, 2672, 3184, 3585, 261, 944, 1456, 1952, 2055, 2672, 3280, 3776, 1760, 1264, 752, 14, 3872, 3376, 2864, 2316, 1793, 1264, 752, 234, 3585, 3184, 2768, 2248, 1760, 1264, 752, 14, 3680, 3184, 2672, 2316, 1793, 1456, 944, 426, 3585, 3184, 2768, 2248, 2248, 2768, 3184, 3585, 426, 944, 1456, 1793, 2316, 2672, 3184, 3680, 14, 752, 1264, 1760, 2248, 2768, 3184, 3585, 234, 752, 1264, 1793, 2316, 2864, 3376, 3872, 14, 752, 1264, 1760, 3776, 3280, 2672, 2055, 1952, 1456, 944, 261, 3585, 3184, 2672, 2146, 1760, 1264, 752, 234, 3776, 3280, 2672, 2055, 1760, 1264, 752, 261, 3872, 3376, 2864, 2338, 1760, 1264, 752, 14], #[59, 960, 60, 960, 1091, 1920, 1091, 1920, 2185, 2752, 2188, 2752, 3393, 3712, 3266, 3712, 59, 960, 60, 960, 1472, 1920, 1472, 1920, 2073, 2752, 2076, 2752, 3393, 3840, 3393, 3840, 1920, 1091, 1920, 1091, 960, 60, 960, 59, 3712, 3266, 3712, 3266, 2752, 2100, 2752, 2098, 1920, 1091, 1920, 1091, 960, 428, 960, 427, 3712, 3266, 3712, 3266, 2880, 2340, 2880, 2338, 2338, 2880, 2340, 2880, 3266, 3712, 3266, 3712, 427, 960, 428, 960, 1091, 1920, 1091, 1920, 2098, 2752, 2100, 2752, 3266, 3712, 3266, 3712, 59, 960, 60, 960, 1091, 1920, 1091, 1920, 3840, 3393, 3840, 3393, 2752, 2076, 2752, 2073, 1920, 1472, 1920, 1472, 960, 60, 960, 59, 3712, 3266, 3712, 3393, 2752, 2188, 2752, 2185, 1920, 1091, 1920, 1091, 960, 60, 960, 59], #[55, 960, 56, 960, 1287, 1728, 1287, 1728, 55, 960, 200, 960, 1287, 1728, 1478, 1728, 2130, 2880, 2200, 2880, 3394, 3648, 3331, 3648, 2067, 2880, 2200, 2944, 3331, 3648, 3460, 3712, 1728, 1287, 1728, 1287, 960, 56, 960, 55, 1728, 1287, 1728, 1478, 960, 56, 960, 246, 3648, 3394, 3648, 3333, 2880, 2152, 2880, 2085, 3648, 3331, 3712, 3460, 2880, 2152, 2944, 2212, 2212, 2944, 2152, 2880, 3460, 3712, 3331, 3648, 2085, 2880, 2152, 2880, 3333, 3648, 3394, 3648, 246, 960, 56, 960, 1478, 1728, 1287, 1728, 55, 960, 56, 960, 1287, 1728, 1287, 1728, 3712, 3460, 3648, 3331, 2944, 2200, 2880, 2067, 3648, 3331, 3648, 3394, 2880, 2200, 2880, 2130, 1728, 1478, 1728, 1287, 960, 200, 960, 55, 1728, 1287, 1728, 1287, 960, 56, 960, 55], #[88, 952, 88, 114, 88, 204, 88, 918, 88, 114, 88, 114, 88, 204, 88, 918, 88, 88, 88, 114, 992, 204, 952, 918, 918, 918, 952, 918, 992, 964, 952, 918, 257, 952, 354, 354, 257, 268, 257, 918, 257, 114, 88, 114, 88, 204, 88, 918, 257, 88, 88, 114, 992, 204, 952, 918, 513, 513, 952, 918, 992, 964, 952, 918, 918, 952, 964, 992, 918, 952, 513, 513, 918, 952, 204, 992, 114, 88, 88, 257, 918, 88, 204, 88, 114, 88, 114, 257, 918, 257, 268, 257, 354, 354, 952, 257, 918, 952, 964, 992, 918, 952, 918, 918, 918, 952, 204, 992, 114, 88, 88, 88, 918, 88, 204, 88, 114, 88, 114, 88, 918, 88, 204, 88, 114, 88, 952, 88], #[27, 352, 28, 352, 547, 832, 547, 832, 83, 352, 84, 352, 547, 832, 547, 832, 27, 352, 28, 352, 610, 832, 610, 832, 137, 416, 140, 416, 673, 896, 673, 896, 832, 547, 832, 547, 352, 28, 352, 27, 832, 610, 832, 610, 352, 28, 352, 27, 832, 547, 832, 547, 352, 84, 352, 83, 896, 642, 896, 642, 416, 148, 416, 146, 146, 416, 148, 416, 642, 896, 642, 896, 83, 352, 84, 352, 547, 832, 547, 832, 27, 352, 28, 352, 610, 832, 610, 832, 27, 352, 28, 352, 547, 832, 547, 832, 896, 673, 896, 673, 416, 140, 416, 137, 832, 610, 832, 610, 352, 28, 352, 27, 832, 547, 832, 547, 352, 84, 352, 83, 832, 547, 832, 547, 352, 28, 352, 27]])[e.val]!

def mask (e : Fin 7) (c : Fin 128) : Nat := (maskTable e)[c.val]!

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
    (demand e d).1 ∉ rows (demand e d).2 ∧ ∃ i : Fin 7, i ≠ e ∧ (demand e d).1 ∈ rows i := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem maskMem : ∀ (e : Fin 7) (c : Fin 128), mask e c ∈ choices e := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem maskSound : ∀ (e : Fin 7) (c : Fin 128) (d : Fin (demands e).size),
    (∀ i : Fin 7, i ≠ e → (demand e d).1 ∈ rows i →
      c.val.testBit i.val ≠ c.val.testBit (demand e d).2.val) →
    (mask e c).testBit d.val = true := by decide

def testThree (e : Fin 7) := (choices e).all fun a => (choices e).all fun b =>
  (choices e).all fun c => ((a ||| b ||| c) &&& required e) != required e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem tested : ∀ e : Fin 7, testThree e = true := by decide

theorem obstruction (e : Fin 7) (cols : Fin 3 → Fin 7 → Bool)
    (sep : ∀ (j : Fin 7) (v : Fin 8), v ∉ rows j → (∃ i : Fin 7, i ≠ e ∧ v ∈ rows i) →
      ∃ k : Fin 3, ∀ i : Fin 7, i ≠ e → v ∈ rows i → cols k i ≠ cols k j) : False := by
  classical
  choose c hc using fun k => coding (cols k)
  let m (k : Fin 3) := mask e (c k)
  have mem (k : Fin 3) : m k ∈ choices e := maskMem e (c k)
  have allOk := tested e
  simp only [testThree,List.all_eq_true] at allOk
  have bad := allOk (m 0) (mem 0) (m 1) (mem 1) (m 2) (mem 2)
  have high (t : Nat) (ht : (demands e).size ≤ t) : (required e).testBit t = false := by
    apply Nat.testBit_lt_two_pow
    have pos : 0 < 2 ^ (demands e).size := Nat.two_pow_pos _
    have le : 2 ^ (demands e).size ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    unfold required
    omega
  have full : ((m 0 ||| m 1 ||| m 2) &&& required e) = required e := by
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < (demands e).size
    · let d : Fin (demands e).size := ⟨t,ht⟩
      obtain ⟨h1,h2⟩ := validDemands e d
      obtain ⟨k,hk⟩ := sep _ _ h1 h2
      have bit := maskSound e (c k) d (by simpa only [hc] using hk)
      change (m k).testBit t = true at bit
      fin_cases k <;> simp_all [Nat.testBit_or,Nat.testBit_and]
    · simp [Nat.testBit_and, high t (by omega)]
  simpa [full] using bad

theorem exceptional {C : W} (hk : C.size ≤ 3)
    (good : ∀ i, C.eval (rows i) = false ∧ ∀ v, v ∉ rows i → C.eval (insert v (rows i)) = true) :
    ∃ e : Fin 7, ∀ i : Fin 7, i ≠ e → ∀ g, C.gateVal (rows i) g = false := by
  classical
  let F (i : Fin 7) := pick C (rows i)
  let A (i : Fin 7) (g : Fin C.size) := C.gateVal (rows i) g = false
  have hc (i : Fin 7) : Cert C (rows i) (F i) (A i) := cert_of_false (good i).1
  have same {a b : Fin 7} {s P Q} (ha : Cert C (rows a) s P) (hb : Cert C (rows b) s Q) : a = b :=
    antichain a b (separated hb ha (good b).2)
  by_contra nh
  push_neg at nh
  obtain ⟨i, _, g, hg⟩ := nh 0
  obtain ⟨j, hji, k, hkey⟩ := nh i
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
    exact hji (same (alt i g hg) (eq.symm ▸ alt j k hkey)).symm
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
  obtain ⟨e,active⟩ := exceptional hk good
  let F (i : Fin 7) := pick C (rows i)
  let A (i : Fin 7) (g : Fin C.size) := C.gateVal (rows i) g = false
  have hc (i : Fin 7) : Cert C (rows i) (F i) (A i) := cert_of_false (good i).1
  let cols (k : Fin 3) (i : Fin 7) := if h : k.val < C.size then F i ⟨k.val,h⟩ else false
  apply obstruction e cols
  intro j v absent src
  suffices ex : ∃ g : Fin C.size, ∀ i, i ≠ e → v ∈ rows i → F i g ≠ F j g by
    obtain ⟨g,hg⟩ := ex
    exact ⟨⟨g.val,lt_of_lt_of_le g.isLt hk⟩,by simpa [cols,g.isLt] using hg⟩
  by_contra nh
  push_neg at nh
  obtain ⟨r,_,hv⟩ := src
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
      exact ((hc i).2.2 g (active i ne g)).1 x hx hin
  have bad := cert_sound extra
  rw [(good j).2 v absent] at bad
  contradiction

def adjacent (a b : Fin 8) : Bool :=
  ((a.val == 0) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 0)) ||
    ((a.val == 0) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 0)) ||
    ((a.val == 1) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 1)) ||
    ((a.val == 1) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 1)) ||
    ((a.val == 1) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 1)) ||
    ((a.val == 2) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 2)) ||
    ((a.val == 2) && (b.val == 5)) ||
    ((a.val == 5) && (b.val == 2)) ||
    ((a.val == 2) && (b.val == 7)) ||
    ((a.val == 7) && (b.val == 2)) ||
    ((a.val == 3) && (b.val == 4)) ||
    ((a.val == 4) && (b.val == 3)) ||
    ((a.val == 3) && (b.val == 6)) ||
    ((a.val == 6) && (b.val == 3)) ||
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

end PEqualNP.Outside.L_meta_137925_aux

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_137925 : (¬ (let adj : Fin 8 → Fin 8 → Prop := fun a b => (a.val = 0 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 0) ∨ (a.val = 0 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 0) ∨ (a.val = 1 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 2) ∨ (a.val = 3 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 3) ∨ (a.val = 4 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 4) ∨ (a.val = 4 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 4) ∨ (a.val = 5 ∧ b.val = 6) ∨ (a.val = 6 ∧ b.val = 5) ∨ (a.val = 5 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 5) ∨ (a.val = 6 ∧ b.val = 7) ∨ (a.val = 7 ∧ b.val = 6); ∃ C : PEqualNP.AndCount.AndCountCircuit 8, C.WellFormed ∧ C.size ≤ 3 ∧ ∀ I : Finset (Fin 8), ((∀ a ∈ I, ∀ b ∈ I, ¬ adj a b) ∧ (∀ u : Fin 8, u ∉ I → ∃ a ∈ I, adj u a)) → C.eval I = false ∧ ∀ u : Fin 8, u ∉ I → C.eval (insert u I) = true)) := by
  rintro ⟨C, _, hk, h⟩
  apply PEqualNP.Outside.L_meta_137925_aux.impossible C hk
  intro i
  apply h
  simpa only [PEqualNP.Outside.L_meta_137925_aux.adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using PEqualNP.Outside.L_meta_137925_aux.valid i
