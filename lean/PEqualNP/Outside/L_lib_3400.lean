import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3400

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def step (v : List Bool) (g : Gate) : List Bool :=
  v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]

def good (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem get_push (v : List Bool) (z : Bool) (i : Nat) :
    (v ++ [z]).getD i false = if i = v.length then z else v.getD i false := by
  split_ifs with h
  · subst i
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  · by_cases hi : i < v.length
    · exact List.getD_append _ _ _ _ hi
    · rw [List.getD_eq_default, List.getD_eq_default]
      · omega
      · simp only [List.length_append, List.length_singleton]
        omega

theorem gate_mono (g : Gate) (hg : good g) (a b : List Bool)
    (h : ∀ i ∈ g.inputs, a.getD i false ≤ b.getD i false) :
    g.op.eval (g.inputs.map fun i => a.getD i false) ≤
      g.op.eval (g.inputs.map fun i => b.getD i false) := by
  have hop : g.op = .and ∨ g.op = .or := hg.1
  apply Bool.le_iff_imp.mpr
  rcases hop with hop | hop
  · simp [hop, GateOp.eval]
    exact fun ha i hi => Bool.le_iff_imp.mp (h i hi) (ha i hi)
  · simp [hop, GateOp.eval]
    intro i hi hv
    exact ⟨i, hi, Bool.le_iff_imp.mp (h i hi) hv⟩

theorem support (gs : List Gate) (hg : ∀ g ∈ gs, good g) (n out : Nat) :
    ∃ K : Finset Nat, K.card ≤ gs.length + 1 ∧
      ∀ a b : List Bool, a.length = n → b.length = n →
        (∀ i ∈ K, a.getD i false ≤ b.getD i false) →
        (gs.foldl step a).getD out false ≤ (gs.foldl step b).getD out false := by
  induction gs generalizing n with
  | nil =>
    exact ⟨{out}, by simp, fun _ _ _ _ h => h out (by simp)⟩
  | cons g gs ih =>
    have gg := hg g (by simp)
    obtain ⟨T, ht, hm⟩ := ih (fun e he => hg e (by simp [he])) (n + 1)
    let K := if n ∈ T then T.erase n ∪ g.inputs.toFinset else T
    refine ⟨K, ?_, ?_⟩
    · dsimp [K]
      split_ifs with hn
      · have hu := Finset.card_union_le (T.erase n) g.inputs.toFinset
        have he := Finset.card_erase_of_mem hn
        have hp := Finset.card_pos.mpr ⟨n, hn⟩
        have hl := List.toFinset_card_le g.inputs
        have hb := gg.2
        omega
      · omega
    · intro a b ha hb h
      apply hm (step a g) (step b g) (by simp [step, ha]) (by simp [step, hb])
      intro i hi
      simp only [step, get_push, ha, hb]
      split_ifs with hEq
      · subst i
        apply gate_mono g gg a b
        intro j hj
        exact h j (by simp [K, hi, hj])
      · apply h
        by_cases hn : n ∈ T
        · exact (by simp [K, hn, hi, hEq])
        · simpa [K, hn] using hi

def word {w : Nat} (x y : Bool) (X : Finset (Fin w)) (f : Bool) : List Bool :=
  [x,y] ++ List.ofFn (fun j : Fin w => decide (j ∈ X)) ++ [f]

theorem word_len {w : Nat} (x y f : Bool) (X : Finset (Fin w)) :
    (word x y X f).length = w + 3 := by simp [word]

theorem word_x {w : Nat} (x y f : Bool) (X : Finset (Fin w)) :
    (word x y X f).getD 0 false = x := rfl

theorem word_y {w : Nat} (x y f : Bool) (X : Finset (Fin w)) :
    (word x y X f).getD 1 false = y := rfl

theorem word_tail {w : Nat} (x y f : Bool) (X : Finset (Fin w)) (k : Nat) :
    (word x y X f).getD (k+2) false =
      if k = w then f else if h : k < w then decide (⟨k,h⟩ ∈ X) else false := by
  change (List.ofFn (fun j : Fin w => decide (j ∈ X)) ++ [f]).getD k false = _
  rw [get_push, List.length_ofFn]
  split_ifs with he hl
  · rfl
  · rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_ofFn]
  · exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hl)

theorem compare_words {w : Nat} (D : Circuit) (K : Finset Nat)
    (hm : ∀ a b : List Bool, a.length = w+3 → b.length = w+3 →
      (∀ i ∈ K, a.getD i false ≤ b.getD i false) → D.eval a ≤ D.eval b)
    {x y f x' y' f' : Bool} {X Y : Finset (Fin w)}
    (hx : 0 ∈ K → x ≤ x') (hy : 1 ∈ K → y ≤ y')
    (hX : ∀ j : Fin w, j.val+2 ∈ K → j ∈ X → j ∈ Y)
    (hf : w+2 ∈ K → f ≤ f') :
    D.eval (word x y X f) ≤ D.eval (word x' y' Y f') := by
  apply hm _ _ (word_len ..) (word_len ..)
  intro i hi
  obtain _ | (_ | k) := i
  · exact hx hi
  · exact hy hi
  · simp only [word_tail]
    split_ifs with he hl
    · exact hf (he ▸ hi)
    · apply Bool.le_iff_imp.mpr
      simpa using hX ⟨k,hl⟩ hi
    · exact le_rfl

theorem count_bits {w : Nat} (K : Finset Nat) (S : Finset (Fin w))
    (h0 : 0 ∈ K) (h1 : 1 ∈ K) (hf : w+2 ∈ K)
    (hS : ∀ j ∈ S, j.val+2 ∈ K) : S.card + 3 ≤ K.card := by
  let bits := S.image (fun j : Fin w => j.val+2)
  have mem_bits {i : Nat} (hi : i ∈ bits) : 2 ≤ i ∧ i < w+2 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨by omega, by have := j.isLt; omega⟩
  have hs : insert 0 (insert 1 (insert (w+2) bits)) ⊆ K := by
    simp only [Finset.insert_subset_iff]
    refine ⟨h0, h1, hf, ?_⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact hS j hj
  have hf' : w+2 ∉ bits := fun h => (Nat.lt_irrefl _ (mem_bits h).2)
  have h1' : 1 ∉ insert (w+2) bits := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, fun h => by have := (mem_bits h).1; omega⟩
  have h0' : 0 ∉ insert 1 (insert (w+2) bits) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by omega, by omega, fun h => by have := (mem_bits h).1; omega⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_insert_of_notMem h0', Finset.card_insert_of_notMem h1',
    Finset.card_insert_of_notMem hf'] at hc
  have hinj : Function.Injective (fun j : Fin w => j.val+2) := by
    intro j k h
    exact Fin.ext (by simpa using h)
  simp only [bits, Finset.card_image_of_injective _ hinj] at hc
  omega

def reads {w : Nat} (hit : Finset (Fin w) → Bool) (D : Circuit)
    (x y : Bool) (X : Finset (Fin w)) : Bool := D.eval (word x y X (!(hit X)))

def passes {w : Nat} (hit : Finset (Fin w) → Bool) (B A : Finset (Finset (Fin w)))
    (D : Circuit) : Prop :=
  reads hit D true true ∅ = true ∧
  (∀ X ∈ A, reads hit D true true X = true) ∧
  ∀ p : Bool, reads hit D p (!p) Finset.univ = false ∧
    ∀ b ∈ B, reads hit D p (!p) (Finset.univ \ b) = false

theorem lower {w : Nat} (B A : Finset (Finset (Fin w))) (hit : Finset (Fin w) → Bool)
    (spec : ∀ X, hit X = true ↔ ∀ b ∈ B, ¬ Disjoint b X)
    (hB : B.Nonempty) (ha : ∀ X ∈ A, hit X = true) (D : Circuit)
    (mono : Monotone2 D) (pass : passes hit B A D)
    (wrong : ∃ x y X, reads hit D x y X ≠ (x && y)) :
    ∃ S : Finset (Fin w), S.card+2 ≤ D.size ∧
      (∀ X ∈ A, ¬ Disjoint S X) ∧ ∀ b ∈ B, ¬ b ⊆ S := by
  classical
  obtain ⟨K, hsize, hm⟩ := support D.gates mono (w+3) D.output
  change ∀ a b : List Bool, a.length = w+3 → b.length = w+3 →
    (∀ i ∈ K, a.getD i false ≤ b.getD i false) → D.eval a ≤ D.eval b at hm
  obtain ⟨b₀, hb₀⟩ := hB
  have hEmpty : hit ∅ = false := Bool.eq_false_iff.mpr fun h =>
    (spec ∅ |>.mp h) b₀ hb₀ (by simp)
  have hDiff (b) (hb : b ∈ B) : hit (Finset.univ \ b) = false :=
    Bool.eq_false_iff.mpr fun h => (spec _ |>.mp h) b hb Finset.disjoint_sdiff
  have pos : D.eval (word true true (∅ : Finset (Fin w)) true) = true := by
    simpa [reads, hEmpty] using pass.1
  have neg (p : Bool) (b) (hb : b ∈ B) :
      D.eval (word p (!p) (Finset.univ \ b) true) = false := by
    simpa [reads, hDiff b hb] using (pass.2.2 p).2 b hb
  have reject (x y : Bool) (X : Finset (Fin w)) (hxy : (x && y) = false) :
      reads hit D x y X = false := by
    have hy : y ≤ !x := by cases x <;> cases y <;> simp_all
    apply Bool.eq_false_of_le_false
    by_cases hh : hit X = true
    · rw [← (pass.2.2 x).1]
      apply compare_words D K hm (fun _ => le_rfl) (fun _ => hy)
      · simp
      · simp [hh]
    · have ex : ∃ b ∈ B, Disjoint b X := by
        by_contra! hn
        exact hh ((spec X).mpr hn)
      obtain ⟨b, hb, hd⟩ := ex
      rw [← neg x b hb]
      apply compare_words D K hm (fun _ => le_rfl) (fun _ => hy)
      · intro j _ hj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hd hj⟩
      · simp
  obtain ⟨x, y, R, hwrong⟩ := wrong
  have hxy : (x && y) = true := by
    cases h : x && y
    · exact False.elim (hwrong ((reject x y R h).trans h.symm))
    · rfl
  obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp hxy
  have hr : reads hit D true true R = false := Bool.eq_false_iff.mpr hwrong
  have hHit : hit R = true := by
    by_contra hn
    have hf := Bool.eq_false_iff.mpr hn
    have hle : D.eval (word true true (∅ : Finset (Fin w)) true) ≤
        reads hit D true true R := by
      apply compare_words D K hm (fun _ => le_rfl) (fun _ => le_rfl)
      · simp
      · simp [hf]
    simp [pos, hr, Bool.le_iff_imp] at hle
  have hr' : D.eval (word true true R false) = false := by
    simpa [reads, hHit] using hr
  have endpoint (p : Bool) :
      (0 ∈ K → true ≤ p) → (1 ∈ K → true ≤ !p) → False := by
    intro hx hy
    have hle := compare_words D K hm (X := ∅) (Y := Finset.univ \ b₀)
      hx hy (by simp) (f := true) (f' := true) (fun _ => le_rfl)
    simp [pos, neg p b₀ hb₀, Bool.le_iff_imp] at hle
  have h0 : 0 ∈ K := by
    by_contra hn
    exact endpoint false (by simp [hn]) (by simp)
  have h1 : 1 ∈ K := by
    by_contra hn
    exact endpoint true (by simp) (by simp [hn])
  have hf : w+2 ∈ K := by
    by_contra hn
    have hle : D.eval (word true true (∅ : Finset (Fin w)) true) ≤
        D.eval (word true true R false) := by
      apply compare_words D K hm <;> simp [hn]
    simp [pos, hr', Bool.le_iff_imp] at hle
  let S := Finset.univ.filter (fun j : Fin w => j.val+2 ∈ K ∧ j ∉ R)
  have memS (j : Fin w) : j ∈ S ↔ j.val+2 ∈ K ∧ j ∉ R := by simp [S]
  refine ⟨S, ?_, ?_, ?_⟩
  · have hc := count_bits K S h0 h1 hf (fun j hj => ((memS j).mp hj).1)
    change S.card + 2 ≤ D.gates.length
    omega
  · intro X hX hd
    have hp : D.eval (word true true X false) = true := by
      simpa [reads, ha X hX] using pass.2.1 X hX
    have hle : D.eval (word true true X false) ≤ D.eval (word true true R false) := by
      apply compare_words D K hm (fun _ => le_rfl) (fun _ => le_rfl) _ (fun _ => le_rfl)
      intro j hj hjX
      by_contra hjR
      exact Finset.disjoint_left.mp hd ((memS j).mpr ⟨hj,hjR⟩) hjX
    simp [hp, hr', Bool.le_iff_imp] at hle
  · intro b hb hsub
    obtain ⟨j, hj, hjR⟩ := Finset.not_disjoint_iff.mp ((spec R).mp hHit b hb)
    exact ((memS j).mp (hsub hj)).2 hjR

theorem wire_facts (gs : List Gate) (v : List Bool) :
    (gs.foldl step v).length = v.length + gs.length ∧
    ∀ i < v.length, (gs.foldl step v).getD i false = v.getD i false := by
  induction gs generalizing v with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hl, he⟩ := ih (step v g)
    have hlen : (step v g).length = v.length+1 := by simp [step]
    constructor
    · simp only [List.foldl_cons, List.length_cons, hl, hlen]
      omega
    · intro i hi
      change (gs.foldl step (step v g)).getD i false = _
      rw [he i (by omega)]
      exact List.getD_append _ _ _ _ hi

def addGate (n : Nat) (C : Circuit) (op : GateOp) (i : Nat) : Circuit :=
  ⟨C.gates ++ [⟨op, [C.output, i]⟩], n + C.size⟩

theorem add_size (n : Nat) (C : Circuit) (op : GateOp) (i : Nat) :
    (addGate n C op i).size = C.size + 1 := by simp [addGate, Circuit.size]

theorem add_mono (n : Nat) (C : Circuit) (hC : Monotone2 C) (op : GateOp)
    (hop : op = .and ∨ op = .or) (i : Nat) : Monotone2 (addGate n C op i) := by
  intro g hg
  change g ∈ C.gates ++ [⟨op, [C.output, i]⟩] at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with hg | rfl
  · exact hC _ hg
  · exact ⟨hop, le_rfl⟩

theorem eval_addGate (n : Nat) (C : Circuit) (op : GateOp) (i : Nat) (hi : i < n)
    (v : List Bool) (hv : v.length = n) :
    (addGate n C op i).eval v = op.eval [C.eval v, v.getD i false] := by
  obtain ⟨hl, he⟩ := wire_facts C.gates v
  change (List.foldl step v (C.gates ++ [⟨op,[C.output,i]⟩])).getD (n+C.size) false = _
  rw [List.foldl_append]
  change (step (C.gates.foldl step v) ⟨op,[C.output,i]⟩).getD (n+C.size) false = _
  simp only [step, get_push, hl, hv, Circuit.size, ite_true, List.map_cons, List.map_nil]
  rw [he i (by omega)]
  rfl

theorem selector {w : Nat} (S : Finset (Fin w)) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = S.card ∧
      ∀ x y X f, C.eval (word x y X f) = true ↔ f = true ∨ ¬ Disjoint S X := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨[], w+2⟩, ?_, rfl, ?_⟩
    · intro g hg
      exact False.elim (List.not_mem_nil hg)
    · intro x y X f
      change (word x y X f).getD (w+2) false = true ↔ _
      rw [word_tail]
      simp
  | @insert j S hj ih =>
    obtain ⟨C, hC, hc, he⟩ := ih
    refine ⟨addGate (w+3) C .or (j.val+2), add_mono _ _ hC _ (Or.inr rfl) _, ?_, ?_⟩
    · rw [add_size, hc, Finset.card_insert_of_notMem hj]
    · intro x y X f
      rw [eval_addGate _ _ _ _ (by have := j.isLt; omega) _ (word_len ..)]
      have hjw : j.val ≠ w := Nat.ne_of_lt j.isLt
      rw [word_tail]
      simp [GateOp.eval, hjw, j.isLt, he, Finset.disjoint_insert_left]
      tauto

theorem upper {w : Nat} (B A : Finset (Finset (Fin w))) (hit : Finset (Fin w) → Bool)
    (spec : ∀ X, hit X = true ↔ ∀ b ∈ B, ¬ Disjoint b X)
    (hB : B.Nonempty) (S : Finset (Fin w)) (hA : ∀ X ∈ A, ¬ Disjoint S X)
    (hn : ∀ b ∈ B, ¬ b ⊆ S) :
    ∃ D : Circuit, Monotone2 D ∧ D.size = S.card+2 ∧ passes hit B A D ∧
      ∃ x y X, reads hit D x y X ≠ (x && y) := by
  classical
  obtain ⟨C, hC, hc, he⟩ := selector S
  let E := addGate (w+3) C .and 0
  let D := addGate (w+3) E .and 1
  have hE : Monotone2 E := add_mono _ _ hC _ (Or.inl rfl) _
  have calc_read (x y : Bool) (X : Finset (Fin w)) :
      reads hit D x y X = true ↔
        x = true ∧ y = true ∧ (hit X = false ∨ ¬ Disjoint S X) := by
    unfold reads
    rw [show D = addGate (w+3) E .and 1 from rfl,
      eval_addGate _ _ _ _ (by omega) _ (word_len ..)]
    rw [show E = addGate (w+3) C .and 0 from rfl,
      eval_addGate _ _ _ _ (by omega) _ (word_len ..)]
    rw [word_x, word_y]
    simp [GateOp.eval, he]
    tauto
  refine ⟨D, add_mono _ _ hE _ (Or.inl rfl) _, ?_, ?_, ?_⟩
  · simp [D, E, add_size, hc]
  · obtain ⟨b, hb⟩ := hB
    have hEmpty : hit ∅ = false :=
      Bool.eq_false_iff.mpr fun hh => (spec _).mp hh b hb (by simp)
    refine ⟨(calc_read ..).mpr ⟨rfl, rfl, Or.inl hEmpty⟩, ?_, ?_⟩
    · exact fun X hX => (calc_read ..).mpr ⟨rfl, rfl, Or.inr (hA X hX)⟩
    · intro p
      have mixed (X : Finset (Fin w)) : reads hit D p (!p) X = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨hx, hy, _⟩ := (calc_read ..).mp h
        cases p <;> contradiction
      exact ⟨mixed _, fun _ _ => mixed _⟩
  · let R := Finset.univ \ S
    have hHit : hit R = true := (spec R).mpr (by
      intro b hb
      obtain ⟨j, hj, hjS⟩ := Finset.not_subset.mp (hn b hb)
      exact Finset.not_disjoint_iff.mpr ⟨j, hj, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjS⟩⟩)
    have hd : Disjoint S R := Finset.disjoint_sdiff
    refine ⟨true, true, R, ?_⟩
    change ¬ reads hit D true true R = true
    rw [calc_read]
    simp [hHit, hd]

end PEqualNP.Outside.L_lib_3400

theorem PEqualNP.Outside.L_lib_3400 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ w : Nat,
  let W := Finset (Fin w)
  let V := (Finset.univ : W)
  ∀ B A : Finset W, B.Nonempty → (∀ b ∈ B, b.Nonempty) →
    let hit := fun X : W => decide (∀ b ∈ B, ¬ Disjoint b X)
    (∀ X ∈ A, hit X = true) →
    let read := fun (D : PEqualNP.CircuitLowerBounds.Circuit) (x y : Bool) (X : W) =>
      D.eval ([x,y] ++ List.ofFn (fun j : Fin w => decide (j ∈ X)) ++ [!(hit X)])
    let pass := fun D =>
      read D true true ∅ = true ∧
      (∀ X ∈ A, read D true true X = true) ∧
      ∀ p : Bool, read D p (!p) V = false ∧
        ∀ b ∈ B, read D p (!p) (V \ b) = false
    ∀ s : Nat,
      (∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
        D.size ≤ s ∧ pass D ∧ ∃ x y X, read D x y X ≠ (x && y)) ↔
      ∃ S : W, S.card+2 ≤ s ∧ (∀ X ∈ A, ¬ Disjoint S X) ∧ ∀ b ∈ B, ¬ b ⊆ S) := by
  intro w W V B A hB _ hit hA read pass s
  have spec (X : W) : hit X = true ↔ ∀ b ∈ B, ¬ Disjoint b X := by
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  have hread : read = PEqualNP.Outside.L_lib_3400.reads hit := by
    funext D x y X
    have bit_eq (j : Fin w) :
        @decide (j ∈ X) (Classical.propDecidable _) = decide (j ∈ X) := by
      exact congrArg (@decide (j ∈ X)) (Subsingleton.elim _ _)
    exact congrArg (fun bits : List Bool => D.eval ([x,y] ++ bits ++ [!(hit X)]))
      (congrArg List.ofFn (funext bit_eq))
  have hpass : pass = PEqualNP.Outside.L_lib_3400.passes hit B A := by
    dsimp only [pass]
    rw [hread]
    funext D
    dsimp only [PEqualNP.Outside.L_lib_3400.passes, V]
    congr!
  rw [hpass, hread]
  constructor
  · rintro ⟨D, hm, hs, hp, hw⟩
    obtain ⟨S, hc, hMeet, hBlock⟩ :=
      PEqualNP.Outside.L_lib_3400.lower B A hit spec hB hA D hm hp hw
    exact ⟨S, hc.trans hs, hMeet, hBlock⟩
  · rintro ⟨S, hs, hMeet, hBlock⟩
    obtain ⟨D, hm, hc, hp, hw⟩ :=
      PEqualNP.Outside.L_lib_3400.upper B A hit spec hB S hMeet hBlock
    exact ⟨D, hm, hc.le.trans hs, hp, hw⟩
