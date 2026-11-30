import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98342_aux
open PEqualNP.CircuitLowerBounds

theorem wires_snoc (gs : List Gate) (g : Gate) (o : ℕ) (x : List Bool) :
    (⟨gs ++ [g], o⟩ : Circuit).wires x = (⟨gs, o⟩ : Circuit).wires x
      ++ [g.op.eval (g.inputs.map fun i => ((⟨gs, o⟩ : Circuit).wires x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

theorem wires_length (gs : List Gate) (o : ℕ) (x : List Bool) :
    ((⟨gs, o⟩ : Circuit).wires x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => rw [wires_snoc]; simp [ih]; omega

theorem wires_prefix (gs : List Gate) (o : ℕ) (x : List Bool) :
    ∃ r, (⟨gs, o⟩ : Circuit).wires x = x ++ r := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], by simp [Circuit.wires]⟩
  | append_singleton gs g ih =>
    obtain ⟨r, hr⟩ := ih
    rw [wires_snoc, hr]
    exact ⟨r ++ [_], by rw [List.append_assoc]⟩

theorem getD_snoc_lt (W : List Bool) (v : Bool) (i : ℕ) (h : i < W.length) :
    (W ++ [v]).getD i false = W.getD i false := by
  rw [List.getD_append _ _ _ _ h]

theorem getD_snoc_eq (W : List Bool) (v : Bool) (i : ℕ) (h : i = W.length) :
    (W ++ [v]).getD i false = v := by
  subst h
  simp

def gw (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | q + 1 => n + 3 * q + 2

def gateAt (n k : ℕ) : Gate :=
  if k = 0 then ⟨GateOp.and, [0, 2]⟩
  else if k % 3 = 1 then ⟨GateOp.and, [2 * (k / 3) + 4, gw n (k / 3)]⟩
  else if k % 3 = 2 then ⟨GateOp.or, [2 * (k / 3) + 3, n + 3 * (k / 3) + 1]⟩
  else ⟨GateOp.and, [n + k - 3, 2 * (k / 3) + 2]⟩

theorem gateAt_1 (n j : ℕ) : gateAt n (3 * j + 1) = ⟨GateOp.and, [2 * j + 4, gw n j]⟩ := by
  have h1 : (3 * j + 1) % 3 = 1 := by omega
  have h2 : (3 * j + 1) / 3 = j := by omega
  simp [gateAt, h1, h2]

theorem gateAt_2 (n j : ℕ) : gateAt n (3 * j + 2) = ⟨GateOp.or, [2 * j + 3, n + 3 * j + 1]⟩ := by
  have h1 : (3 * j + 2) % 3 = 2 := by omega
  have h2 : (3 * j + 2) / 3 = j := by omega
  simp [gateAt, h1, h2]

theorem gateAt_3 (n j : ℕ) : gateAt n (3 * j + 3) = ⟨GateOp.and, [n + 3 * j, 2 * j + 4]⟩ := by
  have h1 : (3 * j + 3) % 3 = 0 := by omega
  have h2 : (3 * j + 3) / 3 = j + 1 := by omega
  have h3 : n + (3 * j + 3) - 3 = n + 3 * j := by omega
  simp [gateAt, h1, h2, h3]
  omega

def gs (n j : ℕ) : List Gate := (List.range (3 * j + 1)).map (gateAt n)

theorem gs_succ (n j : ℕ) : gs n (j + 1) = gs n j ++ [gateAt n (3 * j + 1)]
    ++ [gateAt n (3 * j + 2)] ++ [gateAt n (3 * j + 3)] := by
  have : 3 * (j + 1) + 1 = 3 * j + 1 + 1 + 1 + 1 := by omega
  simp only [gs, this, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.append_assoc]

def A (j : ℕ) (y : List Bool) : Bool :=
  (List.range (j + 1)).foldl
    (fun acc j => y.getD (2 * j + 1) false || (y.getD (2 * j + 2) false && acc)) (y.getD 0 false)

theorem A_succ (j : ℕ) (y : List Bool) :
    A (j + 1) y = (y.getD (2 * j + 3) false || (y.getD (2 * j + 4) false && A j y)) := by
  unfold A
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  have e1 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  have e2 : 2 * (j + 1) + 2 = 2 * j + 4 := by omega
  rw [e1, e2]

theorem set0_getD (l : List Bool) (i : ℕ) (h : i ≠ 0) :
    (l.set 0 false).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem set0_getD0 (l : List Bool) : (l.set 0 false).getD 0 false = false := by
  cases l <;> simp

theorem main (n : ℕ) (l : List Bool) (hl : l.length = n) :
    ∀ j, 2 * j + 2 < n →
      ((⟨gs n j, 0⟩ : Circuit).wires l).getD (gw n j) false = A j (l.set 0 false) ∧
      A j l = (A j (l.set 0 false) || ((⟨gs n j, 0⟩ : Circuit).wires l).getD (n + 3 * j) false) := by
  have pre : ∀ j i, i < n → ((⟨gs n j, 0⟩ : Circuit).wires l).getD i false = l.getD i false := by
    intro j i hi
    obtain ⟨r, hr⟩ := wires_prefix (gs n j) 0 l
    rw [hr, List.getD_append _ _ _ _ (by omega)]
  have len : ∀ j, ((⟨gs n j, 0⟩ : Circuit).wires l).length = n + 3 * j + 1 := by
    intro j
    rw [wires_length]
    simp [gs, hl]
    omega
  intro j
  induction j with
  | zero =>
    intro hn
    have hg : gs n 0 = [] ++ [⟨GateOp.and, [0, 2]⟩] := by simp [gs, gateAt]
    have w0 : (⟨([] : List Gate), 0⟩ : Circuit).wires l = l := by simp [Circuit.wires]
    rw [hg, wires_snoc, w0]
    refine ⟨?_, ?_⟩
    · rw [show gw n 0 = 1 from rfl, getD_snoc_lt _ _ _ (by omega)]
      have s1 := set0_getD l 1 (by omega)
      have s2 := set0_getD l 2 (by omega)
      have s0 := set0_getD0 l
      simp only [A, Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero]
      rw [s0, s1, s2, Bool.and_false, Bool.or_false]
    · rw [show n + 3 * 0 = l.length by omega, getD_snoc_eq _ _ _ rfl]
      have s1 := set0_getD l 1 (by omega)
      have s2 := set0_getD l 2 (by omega)
      have s0 := set0_getD0 l
      simp only [A, Nat.zero_add, List.range_one, List.foldl_cons, List.foldl_nil, Nat.mul_zero,
        GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id, Bool.and_true]
      rw [s0, s1, s2]
      cases l.getD 0 false <;> cases l.getD 1 false <;> cases l.getD 2 false <;> rfl
  | succ j ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hW := len j
    have hpa := pre j (2 * j + 3) (by omega)
    have hpb := pre j (2 * j + 4) (by omega)
    set W := (⟨gs n j, 0⟩ : Circuit).wires l with hWdef
    rw [gs_succ, wires_snoc, wires_snoc, wires_snoc, gateAt_1, gateAt_2, gateAt_3]
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil,
      List.any_cons, List.any_nil, id, Bool.and_true, Bool.or_false]
    rw [← hWdef]
    set v1 := (W.getD (2 * j + 4) false && W.getD (gw n j) false) with hv1
    set W1 := W ++ [v1] with hW1def
    set v2 := (W1.getD (2 * j + 3) false || W1.getD (n + 3 * j + 1) false) with hv2
    set W2 := W1 ++ [v2] with hW2def
    set v3 := (W2.getD (n + 3 * j) false && W2.getD (2 * j + 4) false) with hv3
    have hW1 : W1.length = n + 3 * j + 2 := by simp [W1, hW]
    have hW2 : W2.length = n + 3 * j + 3 := by simp [W2, hW1]
    refine ⟨?_, ?_⟩
    · rw [show gw n (j + 1) = n + 3 * j + 2 from rfl]
      rw [getD_snoc_lt W2 v3 (n + 3 * j + 2) (by rw [hW2]; omega),
        getD_snoc_eq W1 v2 (n + 3 * j + 2) (by rw [hW1]), hv2,
        getD_snoc_lt W v1 (2 * j + 3) (by rw [hW]; omega),
        getD_snoc_eq W v1 (n + 3 * j + 1) (by rw [hW]), hv1, hpa, hpb, ih1,
        A_succ j (l.set 0 false),
        set0_getD l (2 * j + 3) (by omega), set0_getD l (2 * j + 4) (by omega)]
    · rw [show n + 3 * (j + 1) = n + 3 * j + 3 by omega]
      rw [getD_snoc_eq W2 v3 (n + 3 * j + 3) (by rw [hW2]), hv3,
        getD_snoc_lt W1 v2 (n + 3 * j) (by rw [hW1]; omega),
        getD_snoc_lt W1 v2 (2 * j + 4) (by rw [hW1]; omega),
        getD_snoc_lt W v1 (n + 3 * j) (by rw [hW]; omega),
        getD_snoc_lt W v1 (2 * j + 4) (by rw [hW]; omega), hpb,
        A_succ j l, A_succ j (l.set 0 false), ih2,
        set0_getD l (2 * j + 3) (by omega), set0_getD l (2 * j + 4) (by omega)]
      cases A j (l.set 0 false) <;> cases W.getD (n + 3 * j) false <;>
        cases l.getD (2 * j + 3) false <;> cases l.getD (2 * j + 4) false <;> rfl

theorem final : (∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 3 * m - 1 ∧ (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 2 * m + 1 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 2 * m + 1 → w ≠ 0) ∧ (2 * m + 1 ≤ w → ∀ g ∈ C.gates[w - (2 * m + 1)]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false))) := by
  intro m hm F
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, by omega⟩
  have hF : ∀ y, F y = A M y := fun y => rfl
  set n := 2 * (M + 1) + 1 with hn
  let C : Circuit := ⟨gs n M ++ [⟨GateOp.or, [gw n M, n + 3 * M]⟩], n + 3 * M + 1⟩
  have hgl : (gs n M).length = 3 * M + 1 := by simp [gs]
  have key : ∀ x : Fin n → Bool,
      C.wires (List.ofFn x) = (⟨gs n M, 0⟩ : Circuit).wires (List.ofFn x) ++
        [((⟨gs n M, 0⟩ : Circuit).wires (List.ofFn x)).getD (gw n M) false ||
          ((⟨gs n M, 0⟩ : Circuit).wires (List.ofFn x)).getD (n + 3 * M) false] := by
    intro x
    have := wires_snoc (gs n M) ⟨GateOp.or, [gw n M, n + 3 * M]⟩ 0 (List.ofFn x)
    simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id,
      Bool.or_false] at this
    exact this
  have lenW : ∀ x : Fin n → Bool,
      ((⟨gs n M, 0⟩ : Circuit).wires (List.ofFn x)).length = n + 3 * M + 1 := by
    intro x
    rw [wires_length, hgl, List.length_ofFn]
    omega
  have hgwlt : gw n M < n + 3 * M + 1 := by
    cases M with
    | zero => simp [gw]; omega
    | succ M => simp [gw]; omega
  refine ⟨C, gw n M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [C, List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | rfl
    · simp only [gs, List.mem_map] at hg
      obtain ⟨k, -, rfl⟩ := hg
      unfold gateAt
      split_ifs <;> simp
    · simp
  · simp [C, Circuit.size, hgl]
    omega
  · intro x
    have hm := main n (List.ofFn x) (List.length_ofFn) M (by omega)
    show (C.wires (List.ofFn x)).getD (n + 3 * M + 1) false = F (List.ofFn x)
    rw [key, getD_snoc_eq _ _ _ (by rw [lenW]), hF, hm.2, hm.1]
  · simp [C, Circuit.size, hgl]
    omega
  · refine ⟨{w | (0 < w ∧ w < n) ∨ (n ≤ w ∧ (w - n) % 3 ≠ 0 ∧ w - n < 3 * M + 1)}, ?_, ?_⟩
    · cases M with
      | zero => left; simp [gw]; omega
      | succ M => right; simp only [gw]; omega
    · intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      refine ⟨fun h => by omega, ?_⟩
      intro hnw g hg i hi hiw
      rcases hw with hw | ⟨-, hk3, hkl⟩
      · omega
      have hget : C.gates[w - n]? = some (gateAt n (w - n)) := by
        simp only [C]
        rw [List.getElem?_append_left (by rw [hgl]; exact hkl)]
        simp [gs, hkl]
      rw [hget] at hg
      simp only [Option.mem_def, Option.some.injEq] at hg
      subst hg
      simp only [Set.mem_ofPred_eq]
      unfold gateAt at hi
      have hk0 : w - n ≠ 0 := by omega
      simp only [hk0, ↓reduceIte] at hi
      split_ifs at hi with h1 h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · left; omega
        · cases hq : (w - n) / 3 with
          | zero => left; simp [gw]; omega
          | succ q => right; simp only [gw]; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · left; omega
        · right; omega
      · omega
  · intro x
    have hm := main n (List.ofFn x) (List.length_ofFn) M (by omega)
    rw [key, getD_snoc_lt _ _ _ (by rw [lenW]; exact hgwlt), hF, hm.1]

end PEqualNP.Outside.L_meta_98342_aux

theorem PEqualNP.Outside.L_meta_98342 : (∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 3 * m - 1 ∧ (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) ∧ o < 2 * m + 1 + C.size ∧ (∃ S : Set ℕ, o ∈ S ∧ ∀ w ∈ S, (w < 2 * m + 1 → w ≠ 0) ∧ (2 * m + 1 ≤ w → ∀ g ∈ C.gates[w - (2 * m + 1)]?, ∀ i ∈ g.inputs, i < w → i ∈ S)) ∧ (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false))) := by
  exact PEqualNP.Outside.L_meta_98342_aux.final
