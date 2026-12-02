import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_lib_3390
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

noncomputable def binaries (C : Circuit) : Nat :=
  by classical exact (C.gates.filter (fun g => g.op ≠ GateOp.not)).length

noncomputable def nots (C : Circuit) : Nat :=
  by classical exact (C.gates.filter (fun g => g.op = GateOp.not)).length

lemma count_partition (C : Circuit) : binaries C + nots C = C.size := by
  classical
  have aux : ∀ gs : List Gate,
      (gs.filter (fun g => g.op ≠ GateOp.not)).length +
      (gs.filter (fun g => g.op = GateOp.not)).length = gs.length := by
    intro gs
    induction gs with
    | nil => simp
    | cons g gs ih =>
      by_cases hg : g.op = GateOp.not
      · simp [hg] at ih ⊢
        omega
      · simp [hg] at ih ⊢
        omega
  exact aux C.gates

lemma no_not_of_zero (C : Circuit) (h : nots C = 0) :
    ∀ g ∈ C.gates, g.op ≠ GateOp.not := by
  classical
  have hz : C.gates.filter (fun g => g.op = GateOp.not) = [] :=
    List.length_eq_zero_iff.mp h
  intro g hg he
  have hm : g ∈ C.gates.filter (fun g => g.op = GateOp.not) := by simp [hg, he]
  rw [hz] at hm
  exact List.not_mem_nil hm


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def appendNot (n : ℕ) (C : Circuit) : Circuit :=
  { gates := C.gates ++ [{ op := GateOp.not, inputs := [C.output] }]
    output := n + C.size }

theorem appendNot_size (n : ℕ) (C : Circuit) :
    (appendNot n C).size = C.size + 1 := by
  simp [appendNot, Circuit.size]
theorem appendNot_fan (n : ℕ) (C : Circuit) (hC : FanInTwo C) :
    FanInTwo (appendNot n C) := by
  intro g hg
  simp only [appendNot, List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact hC g hg
  · simp

-- This invariant concerns only lengths, not validity of any gate's sources.
theorem appendNot_fold_length (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun w g =>
      w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih]
      simp only [List.length_append, List.length_singleton]
      omega

theorem appendNot_wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  exact appendNot_fold_length C.gates x

theorem appendNot_getD_last (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  induction w with
  | nil => simp
  | cons a w ih => simpa using ih

-- The source lookup happens in the original wires, so even out-of-range
-- outputs retain their specified default-false semantics.
theorem appendNot_wires (n : ℕ) (C : Circuit) (x : List Bool) :
    (appendNot n C).wires x = C.wires x ++ [Bool.not (C.eval x)] := by
  simp [appendNot, Circuit.wires, List.foldl_append, Circuit.eval, GateOp.eval]

theorem appendNot_eval_of_length (n : ℕ) (C : Circuit) (x : List Bool)
    (hx : x.length = n) :
    (appendNot n C).eval x = Bool.not (C.eval x) := by
  unfold Circuit.eval
  rw [appendNot_wires]
  change (C.wires x ++ [Bool.not ((C.wires x).getD C.output false)]).getD
    (n + C.size) false = Bool.not ((C.wires x).getD C.output false)
  have hlen : (C.wires x).length = n + C.size := by
    rw [appendNot_wires_length, hx]
  rw [← hlen]
  exact appendNot_getD_last _ _

theorem appendNot_eval (n : ℕ) (C : Circuit) (x : Fin n → Bool) :
    (appendNot n C).eval (List.ofFn x) = Bool.not (C.eval (List.ofFn x)) := by
  exact appendNot_eval_of_length n C (List.ofFn x) (by simp)

theorem appendNot_filter (n : ℕ) (C : Circuit) (p : Gate → Bool)
    (hp : p { op := GateOp.not, inputs := [C.output] } = false) :
    ((appendNot n C).gates.filter p) = C.gates.filter p := by
  simp [appendNot, List.filter_append, hp]

theorem appendNot_binary (n : ℕ) (C : Circuit) :
    (by
      classical
      exact ((appendNot n C).gates.filter (fun g => g.op ≠ GateOp.not)).length) =
    (by
      classical
      exact (C.gates.filter (fun g => g.op ≠ GateOp.not)).length) := by
  classical
  simp [appendNot, List.filter_append]


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def endpoint_run (gs : List Gate) (v : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v

def endpoint_above (v w : List Bool) : Prop :=
  v.length = w.length ∧ ∀ i, v.getD i false = true → w.getD i false = true

theorem endpoint_getD_snoc (v : List Bool) (b : Bool) (i : Nat) :
    (v ++ [b]).getD i false = if i = v.length then b else v.getD i false := by
  split_ifs with h
  · subst h
    simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega),
        List.getD_eq_default _ _ (by omega)]

theorem endpoint_above_snoc {v w : List Bool} {a b : Bool}
    (h : endpoint_above v w) (hab : a = true → b = true) :
    endpoint_above (v ++ [a]) (w ++ [b]) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i hi
  rw [endpoint_getD_snoc] at hi ⊢
  by_cases he : i = v.length
  · rw [if_pos he] at hi
    rw [if_pos (by simpa only [← h.1] using he)]
    exact hab hi
  · rw [if_neg he] at hi
    rw [if_neg (by simpa only [← h.1] using he)]
    exact h.2 i hi

theorem endpoint_run_mono (gs : List Gate) :
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ v w, endpoint_above v w →
      endpoint_above (endpoint_run gs v) (endpoint_run gs w) := by
  induction gs with
  | nil => intro _ v w h; exact h
  | cons g gs ih =>
    intro hgs v w h
    change endpoint_above
      (endpoint_run gs (v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]))
      (endpoint_run gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]))
    apply ih (fun a ha => hgs a (by simp [ha]))
    apply endpoint_above_snoc h
    rcases hgs g (by simp) with hop | hop
    · rw [hop]
      simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
      intro hall b hb
      obtain ⟨j, hj, rfl⟩ := hb
      exact h.2 j (hall _ ⟨j, hj, rfl⟩)
    · rw [hop]
      simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
      rintro ⟨b, ⟨j, hj, rfl⟩, hb⟩
      exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hb⟩

theorem endpoint_input_above {n : Nat} (x y : Fin n → Bool)
    (hxy : ∀ i, x i = true → y i = true) :
    endpoint_above (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  by_cases hin : i < n
  · have hx : (List.ofFn x).getD i false = x ⟨i, hin⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hin)]
      simp
    have hy : (List.ofFn y).getD i false = y ⟨i, hin⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa using hin)]
      simp
    rw [hx] at hi
    rw [hy]
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    contradiction

theorem endpoint_positive (C : Circuit) (hf : FanInTwo C)
    (gs : List Gate) (hsub : ∀ g ∈ gs, g ∈ C.gates)
    (hn : ∀ g ∈ gs, g.op ≠ GateOp.not) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  have hop := (hf g (hsub g hg)).1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · exact Or.inl hop
  · exact Or.inr hop
  · exact False.elim (hn g hg hop)

theorem endpoint_filter_zero (gs : List Gate)
    (hz : (by classical exact (gs.filter (fun g => g.op = GateOp.not)).length) = 0) :
    ∀ g ∈ gs, g.op ≠ GateOp.not := by
  classical
  intro g hg hop
  have hm : g ∈ gs.filter (fun g => g.op = GateOp.not) := by
    exact List.mem_filter.mpr ⟨hg, by simp [hop]⟩
  have hp := List.length_pos_of_mem hm
  omega

theorem endpoint_squeeze (post : List Gate)
    (hp : ∀ g ∈ post, g.op = GateOp.and ∨ g.op = GateOp.or)
    (v0 v v1 : List Bool) (b0 b b1 : Bool) (o : Nat)
    (h0v : endpoint_above v0 v) (hv1 : endpoint_above v v1)
    (h0 : (endpoint_run post (v0 ++ [b0])).getD o false = true)
    (h1 : (endpoint_run post (v1 ++ [b1])).getD o false = false) :
    (endpoint_run post (v ++ [b])).getD o false = b := by
  cases b with
  | false =>
    cases he : (endpoint_run post (v ++ [false])).getD o false with
    | false => rfl
    | true =>
      have hab : endpoint_above (v ++ [false]) (v1 ++ [b1]) :=
        endpoint_above_snoc hv1 (by intro h; contradiction)
      have hh := (endpoint_run_mono post hp _ _ hab).2 o he
      rw [h1] at hh
      contradiction
  | true =>
    have hab : endpoint_above (v0 ++ [b0]) (v ++ [true]) :=
      endpoint_above_snoc h0v (by intro _; rfl)
    exact (endpoint_run_mono post hp _ _ hab).2 o h0

theorem endpoint_extract (n : Nat) (f : (Fin n → Bool) → Bool) (C : Circuit)
    (hf : FanInTwo C)
    (h0 : f (fun _ => false) = false) (h1 : f (fun _ => true) = true)
    (hc : ∀ x, C.eval (List.ofFn x) = Bool.not (f x))
    (hn : (by classical exact (C.gates.filter (fun g => g.op = GateOp.not)).length) ≤ 1) :
    ∃ D, (FanInTwo D ∧ ∀ g ∈ D.gates, g.op ≠ GateOp.not) ∧
      (∀ x, D.eval (List.ofFn x) = f x) ∧ D.size + 1 ≤ C.size := by
  classical
  by_cases hnone : ∀ g ∈ C.gates, g.op ≠ GateOp.not
  · have hp := endpoint_positive C hf C.gates (fun _ h => h) hnone
    have hi : endpoint_above
        (List.ofFn (fun _ : Fin n => false)) (List.ofFn (fun _ : Fin n => true)) :=
      endpoint_input_above _ _ (by intro i h; contradiction)
    have hh := (endpoint_run_mono C.gates hp _ _ hi).2 C.output
    have hlo : C.eval (List.ofFn (fun _ : Fin n => false)) = true := by
      rw [hc, h0]
      rfl
    have hbad := hh hlo
    change C.eval (List.ofFn (fun _ : Fin n => true)) = true at hbad
    rw [hc, h1] at hbad
    contradiction
  · push_neg at hnone
    obtain ⟨g, hg, hop⟩ := hnone
    obtain ⟨pre, post, hdecomp⟩ := List.mem_iff_append.mp hg
    have hcount := hn
    rw [hdecomp] at hcount
    simp [List.filter_append, hop] at hcount
    have hpre0 : (pre.filter (fun g => g.op = GateOp.not)).length = 0 := by omega
    have hpost0 : (post.filter (fun g => g.op = GateOp.not)).length = 0 := by omega
    have hpresub : ∀ a ∈ pre, a ∈ C.gates := by
      intro a ha
      rw [hdecomp]
      exact List.mem_append_left _ ha
    have hpostsub : ∀ a ∈ post, a ∈ C.gates := by
      intro a ha
      rw [hdecomp]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    have hpren := endpoint_filter_zero pre hpre0
    have hpostn := endpoint_filter_zero post hpost0
    have hpre := endpoint_positive C hf pre hpresub hpren
    have hpost := endpoint_positive C hf post hpostsub hpostn
    let v : (Fin n → Bool) → List Bool := fun x => endpoint_run pre (List.ofFn x)
    let b : (Fin n → Bool) → Bool :=
      fun x => g.op.eval (g.inputs.map fun i => (v x).getD i false)
    have he (x : Fin n → Bool) :
        (endpoint_run post (v x ++ [b x])).getD C.output false = !(f x) := by
      simpa only [Circuit.eval, Circuit.wires, hdecomp, endpoint_run,
        List.foldl_append, List.foldl_cons, v, b] using hc x
    have hlowx (x : Fin n → Bool) : endpoint_above (v (fun _ => false)) (v x) := by
      apply endpoint_run_mono pre hpre
      exact endpoint_input_above _ _ (by intro i hi; contradiction)
    have hxhigh (x : Fin n → Bool) : endpoint_above (v x) (v (fun _ => true)) := by
      apply endpoint_run_mono pre hpre
      exact endpoint_input_above _ _ (by intro i _; rfl)
    have hb (x : Fin n → Bool) : b x = !(f x) := by
      have hs := endpoint_squeeze post hpost
        (v (fun _ => false)) (v x) (v (fun _ => true))
        (b (fun _ => false)) (b x) (b (fun _ => true)) C.output
        (hlowx x) (hxhigh x)
        (by rw [he, h0]; rfl) (by rw [he, h1]; rfl)
      exact hs.symm.trans (he x)
    cases hins : g.inputs with
    | nil =>
      have hbad := hb (fun _ => true)
      simp [b, hop, hins, GateOp.eval, h1] at hbad
    | cons j js =>
      refine ⟨⟨pre, j⟩, ⟨?_, hpren⟩, ?_, ?_⟩
      · intro a ha
        exact hf a (hpresub a ha)
      · intro x
        have hbx := hb x
        have hnot : Bool.not ((v x).getD j false) = Bool.not (f x) := by
          simpa only [b, hop, hins, List.map_cons, GateOp.eval, List.headD_cons] using hbx
        change (v x).getD j false = f x
        cases hs : (v x).getD j false <;> cases ht : f x <;>
          simp_all
      · change pre.length + 1 ≤ C.gates.length
        rw [hdecomp]
        simp only [List.length_append, List.length_cons]
        omega


end PEqualNP.Outside.L_lib_3390

theorem PEqualNP.Outside.L_lib_3390 :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (n p : Nat) (f : (Fin n → Bool) → Bool),
      let computes := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (neg : Bool) =>
        ∀ x, C.eval (List.ofFn x) = (if neg then !(f x) else f x)
      let positive := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        PEqualNP.MetaComplexity.FanInTwo C ∧
        ∀ g ∈ C.gates, g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not
      let binaries := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
        (C.gates.filter (fun g => g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not)).length
      f (fun _ => false) = false → f (fun _ => true) = true →
      (∃ C, positive C ∧ computes C false ∧ C.size = p) →
      (∀ C, positive C → computes C false → p ≤ C.size) →
      (∀ C, PEqualNP.MetaComplexity.FanInTwo C → computes C false → p ≤ binaries C + 1) →
      ∀ neg : Bool,
        let value := p + (if neg then 1 else 0)
        (∃ C, PEqualNP.MetaComplexity.FanInTwo C ∧ computes C neg ∧ C.size = value) ∧
        ∀ C, PEqualNP.MetaComplexity.FanInTwo C → computes C neg → value ≤ C.size := by
  classical
  dsimp only
  intro n p f h0 h1 hatt hmin hbin neg
  obtain ⟨A, hA, hAc, hAs⟩ := hatt
  have hAc' : ∀ x, A.eval (List.ofFn x) = f x := by simpa using hAc
  have hmin' : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      (PEqualNP.MetaComplexity.FanInTwo C ∧
        ∀ g ∈ C.gates, g.op ≠ PEqualNP.CircuitLowerBounds.GateOp.not) →
      (∀ x, C.eval (List.ofFn x) = f x) → p ≤ C.size := by
    simpa using hmin
  have hbin' : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x, C.eval (List.ofFn x) = f x) →
      p ≤ PEqualNP.Outside.L_lib_3390.binaries C + 1 := by
    simpa [PEqualNP.Outside.L_lib_3390.binaries] using hbin
  cases neg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    refine ⟨⟨A, hA.1, hAc', hAs⟩, ?_⟩
    intro C hf hc
    have hc' : ∀ x, C.eval (List.ofFn x) = f x := by simpa using hc
    by_cases hn : PEqualNP.Outside.L_lib_3390.nots C = 0
    · exact hmin' C ⟨hf, PEqualNP.Outside.L_lib_3390.no_not_of_zero C hn⟩ hc'
    · have hb := hbin' C hf hc'
      have hp := PEqualNP.Outside.L_lib_3390.count_partition C
      omega
  | true =>
    simp only [↓reduceIte]
    constructor
    · refine ⟨PEqualNP.Outside.L_lib_3390.appendNot n A,
        PEqualNP.Outside.L_lib_3390.appendNot_fan n A hA.1, ?_, ?_⟩
      · intro x
        rw [PEqualNP.Outside.L_lib_3390.appendNot_eval, hAc']
      · rw [PEqualNP.Outside.L_lib_3390.appendNot_size, hAs]
    · intro C hf hc
      have hc' : ∀ x, C.eval (List.ofFn x) = Bool.not (f x) := by simpa using hc
      by_cases hn : PEqualNP.Outside.L_lib_3390.nots C ≤ 1
      · obtain ⟨D, hD, hDc, hDs⟩ :=
          PEqualNP.Outside.L_lib_3390.endpoint_extract n f C hf h0 h1 hc' hn
        have hp := hmin' D hD hDc
        omega
      · have hd : ∀ x,
            (PEqualNP.Outside.L_lib_3390.appendNot n C).eval (List.ofFn x) = f x := by
          intro x
          rw [PEqualNP.Outside.L_lib_3390.appendNot_eval, hc']
          simp
        have hb := hbin' (PEqualNP.Outside.L_lib_3390.appendNot n C)
          (PEqualNP.Outside.L_lib_3390.appendNot_fan n C hf) hd
        have he : PEqualNP.Outside.L_lib_3390.binaries
            (PEqualNP.Outside.L_lib_3390.appendNot n C) =
            PEqualNP.Outside.L_lib_3390.binaries C :=
          PEqualNP.Outside.L_lib_3390.appendNot_binary n C
        rw [he] at hb
        have hp := PEqualNP.Outside.L_lib_3390.count_partition C
        omega
