import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_20066_aux

def pathCountFn (m s d : Nat) : Nat :=
  ((List.range (2 ^ m)).filter fun w =>
    (s + ((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length

def pcTriple (d : Nat) : Nat → Nat × Nat × Nat
  | 0 => (if 0 == d then 1 else 0, if 1 == d then 1 else 0, if 2 == d then 1 else 0)
  | m + 1 =>
    let t := pcTriple d m
    (t.2.1 + t.2.2, t.2.2 + t.1, t.1 + t.2.1)

def pcFast (m s d : Nat) : Nat :=
  let t := pcTriple d m
  match s % 3 with
  | 0 => t.1
  | 1 => t.2.1
  | _ => t.2.2

private lemma pathCountFn_mod (m s d : Nat) :
    pathCountFn m s d = pathCountFn m (s % 3) d := by
  unfold pathCountFn
  congr 1
  apply List.filter_congr
  intro w _
  have h : (s + ((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 =
      (s % 3 + ((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 := by
    omega
  rw [h]

private lemma testBit_two_pow_add_lt {m w i : Nat} (hi : i < m) :
    (2 ^ m + w).testBit i = w.testBit i := by
  have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hdiv : (2 ^ m + w) / 2 ^ i = 2 ^ (m - i) + w / 2 ^ i := by
    rw [hpow, Nat.mul_add_div hpos]
  have heven : 2 ^ (m - i) % 2 = 0 := by
    cases h : m - i with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      omega
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  simp [Nat.add_mod, heven]

private lemma testBit_two_pow_add_self {m w : Nat} (hw : w < 2 ^ m) :
    (2 ^ m + w).testBit m = true := by
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdiv : (2 ^ m + w) / 2 ^ m = 1 := by
    rw [Nat.add_div_left w hpos, Nat.div_eq_of_lt hw]
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  decide

private lemma pathCountFn_succ (m s d : Nat) :
    pathCountFn (m + 1) s d = pathCountFn m (s + 1) d + pathCountFn m (s + 2) d := by
  unfold pathCountFn
  have hrange : List.range (2 ^ (m + 1)) =
      List.range (2 ^ m) ++ (List.range (2 ^ m)).map (2 ^ m + ·) := by
    rw [Nat.pow_succ, Nat.mul_two, List.range_add]
  rw [hrange, List.filter_append, List.length_append]
  congr 1
  · congr 1
    apply List.filter_congr
    intro w hw
    have hwlt : w < 2 ^ m := List.mem_range.mp hw
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hbit : w.testBit m = false := Nat.testBit_lt_two_pow hwlt
    rw [hbit]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have heq : s + (((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum + 1) =
        s + 1 + ((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum := by omega
    rw [heq]
  · rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro w hw
    have hwlt : w < 2 ^ m := List.mem_range.mp hw
    simp only [Function.comp_apply]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [testBit_two_pow_add_self hwlt]
    simp only [↓reduceIte]
    have hmap : (List.range m).map (fun i => if (2 ^ m + w).testBit i then 2 else 1) =
        (List.range m).map (fun i => if w.testBit i then 2 else 1) := by
      apply List.map_congr_left
      intro i hi
      rw [testBit_two_pow_add_lt (List.mem_range.mp hi)]
    rw [hmap]
    have heq : s + (((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum + 2) =
        s + 2 + ((List.range m).map (fun i => if w.testBit i then 2 else 1)).sum := by omega
    rw [heq]

private lemma pcTriple_spec (m d : Nat) :
    (pathCountFn m 0 d, pathCountFn m 1 d, pathCountFn m 2 d) = pcTriple d m := by
  induction m with
  | zero =>
    unfold pathCountFn pcTriple
    rcases d with _ | _ | _ | d <;> rfl
  | succ m ih =>
    have h0 : pathCountFn (m + 1) 0 d = pathCountFn m 1 d + pathCountFn m 2 d := by
      simpa using pathCountFn_succ m 0 d
    have h1 : pathCountFn (m + 1) 1 d = pathCountFn m 2 d + pathCountFn m 0 d := by
      rw [pathCountFn_succ, pathCountFn_mod m 3 d]
    have h2 : pathCountFn (m + 1) 2 d = pathCountFn m 0 d + pathCountFn m 1 d := by
      rw [pathCountFn_succ, pathCountFn_mod m 3 d, pathCountFn_mod m 4 d]
    rw [h0, h1, h2, pcTriple, ← ih]

lemma pathCountFn_eq_fast (m s d : Nat) : pathCountFn m s d = pcFast m s d := by
  rw [pathCountFn_mod m s d]
  unfold pcFast
  rw [← pcTriple_spec m d]
  have hlt : s % 3 < 3 := Nat.mod_lt s (by decide)
  match h : s % 3 with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => omega

end PEqualNP.Outside.L_lib_20066_aux

theorem PEqualNP.Outside.L_lib_20066 : (let blocks : List (List (Nat × Nat)) := [[(2,2),(6,2),(7,1),(8,1),(8,2),(8,2)]]; let colors := List.range 3; let pathCount := fun (e : Nat × Nat) (d : Nat) => ((List.range (2 ^ (e.1-1))).filter fun w => (e.2 + ((List.range (e.1-1)).map (fun i => if w.testBit i then 2 else 1)).sum) % 3 == d).length; let tab := blocks.map (fun b => colors.map (fun d => (b.map (fun e => pathCount e d)).prod)); tab.getD 0 [] = [18366117,18793236,0]) := by
  dsimp only
  change ([[(2,2),(6,2),(7,1),(8,1),(8,2),(8,2)]].map (fun b => (List.range 3).map (fun d => (b.map (fun e => PEqualNP.Outside.L_lib_20066_aux.pathCountFn (e.1 - 1) e.2 d)).prod))).getD 0 [] = [18366117,18793236,0]
  simp only [PEqualNP.Outside.L_lib_20066_aux.pathCountFn_eq_fast]
  decide
