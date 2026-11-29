import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3296.Necessity

open Finset

private theorem third_color : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  decide

private def outsideColor {n g v : ℕ} (port : Fin n ⊕ Fin g → Fin v)
    (col : Fin v → Fin 3) (a : Fin 3) : Finset (Fin n) :=
  univ.filter (fun i ↦ col (port (.inl i)) ≠ a)

private theorem use_coloring {n g v : ℕ} {f : Finset (Fin n) → Prop}
    {G : SimpleGraph (Fin v)} {port : Fin n ⊕ Fin g → Fin v}
    (represents : ∀ (S : Finset (Fin n)) (A : Finset (Fin g)),
      (A ≠ univ ∨ f S) ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧
        (∀ i ∈ S, col (port (.inl i)) ≠ a) ∧ (∀ j ∈ A, col (port (.inr j)) ≠ a))
    {col : Fin v → Fin 3} {a : Fin 3} (proper : ∀ i j, G.Adj i j → col i ≠ col j)
    (controls : ∀ j : Fin g, col (port (.inr j)) ≠ a) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, col (port (.inl i)) ≠ a) : f S := by
  rcases (represents S univ).2 ⟨col, a, proper, hS, fun j _ ↦ controls j⟩ with false' | yes
  · exact (false' rfl).elim
  · exact yes

theorem necessary {n g v : ℕ} {f : Finset (Fin n) → Prop}
    (gLe : g ≤ 1) (G : SimpleGraph (Fin v)) (port : Fin n ⊕ Fin g → Fin v)
    (represents : ∀ (S : Finset (Fin n)) (A : Finset (Fin g)),
      (A ≠ univ ∨ f S) ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧
        (∀ i ∈ S, col (port (.inl i)) ≠ a) ∧ (∀ j ∈ A, col (port (.inr j)) ≠ a)) :
    if g = 0 then
      ∀ S, (f S ∧ ∀ T, S ⊆ T → f T → T = S) → ∃ X ⊆ S, f (Sᶜ ∪ X) ∧ f Xᶜ
    else ∀ S, (f S ∧ ∀ T, S ⊆ T → f T → T = S) → f Sᶜ := by
  classical
  have full (S : Finset (Fin n)) (hS : f S ∧ ∀ T, S ⊆ T → f T → T = S) :
      ∃ (col : Fin v → Fin 3) (a : Fin 3), (∀ i j, G.Adj i j → col i ≠ col j) ∧
        (∀ i : Fin n, i ∈ S ↔ col (port (.inl i)) ≠ a) ∧
        (∀ j : Fin g, col (port (.inr j)) ≠ a) := by
    obtain ⟨col, a, proper, permits, control⟩ := (represents S univ).1 (Or.inr hS.1)
    have can (j : Fin g) := control j (mem_univ _)
    have mem (i : Fin n) : i ∈ outsideColor port col a ↔ col (port (.inl i)) ≠ a := by
      simp [outsideColor]
    have accepted := use_coloring represents proper can (outsideColor port col a)
      (fun i h ↦ (mem i).1 h)
    have equals := hS.2 (outsideColor port col a) (fun i h ↦ (mem i).2 (permits i h)) accepted
    exact ⟨col, a, proper, fun i ↦ equals ▸ mem i, can⟩
  split_ifs with zero
  · intro S hS
    obtain ⟨col, a, proper, belongs, _⟩ := full S hS
    obtain ⟨b, ba⟩ := exists_ne a
    obtain ⟨c, ca, cb⟩ := third_color a b ba.symm
    have no_control (color : Fin 3) (j : Fin g) : col (port (.inr j)) ≠ color := by
      have lt := j.isLt
      omega
    let X := S.filter (fun i ↦ col (port (.inl i)) = b)
    refine ⟨X, filter_subset _ _, ?_, ?_⟩
    · apply use_coloring represents proper (no_control c)
      intro i hi
      rcases mem_union.1 hi with h | h
      · have eq : col (port (.inl i)) = a := by
          by_contra d
          exact (mem_compl.1 h) ((belongs i).2 d)
        exact fun t ↦ ca (t.symm.trans eq)
      · have eq := (mem_filter.1 h).2
        exact fun t ↦ cb (t.symm.trans eq)
    · apply use_coloring represents proper (no_control b)
      intro i hi e
      have h : col (port (.inl i)) ≠ a := by rw [e]; exact ba
      exact (mem_compl.1 hi) (mem_filter.2 ⟨(belongs i).2 h, e⟩)
  · intro S hS
    obtain ⟨col, a, proper, belongs, control⟩ := full S hS
    have one : g = 1 := by omega
    let j₀ : Fin g := ⟨0, by omega⟩
    let b := col (port (.inr j₀))
    have ba : b ≠ a := control j₀
    obtain ⟨c, ca, cb⟩ := third_color a b ba.symm
    have avoid_control (j : Fin g) : col (port (.inr j)) ≠ c := by
      have eq : j = j₀ := Fin.ext (by have := j.isLt; simp [j₀]; omega)
      rw [eq]
      exact cb.symm
    apply use_coloring represents proper avoid_control
    intro i hi h
    have eq : col (port (.inl i)) = a := by
      by_contra d
      exact (mem_compl.1 hi) ((belongs i).2 d)
    exact ca (h.symm.trans eq)

end PEqualNP.Outside.L_lib_3296.Necessity

namespace PEqualNP.Outside.L_lib_3296.Partition

open Finset

variable {n g : ℕ}

abbrev Maximal (f : Finset (Fin n) → Prop) (S : Finset (Fin n)) : Prop :=
  f S ∧ ∀ T, S ⊆ T → f T → T = S

abbrev Criterion (f : Finset (Fin n) → Prop) (g : ℕ) : Prop :=
  if g = 0 then ∀ S, Maximal f S → ∃ X ⊆ S, f (Sᶜ ∪ X) ∧ f Xᶜ
  else ∀ S, Maximal f S → f Sᶜ

noncomputable def other (c : Fin n → Fin 3) (a : Fin 3) : Finset (Fin n) :=
  univ.filter (fun i ↦ c i ≠ a)

@[simp] theorem mem_other {c : Fin n → Fin 3} {a : Fin 3} {i : Fin n} :
    i ∈ other c a ↔ c i ≠ a := by
  simp [other]

def Good (f : Finset (Fin n) → Prop) (c : Fin n → Fin 3) (q : Fin g → Fin 3) : Prop :=
  ∀ a, (∀ j, q j ≠ a) → f (other c a)

def Witness (f : Finset (Fin n) → Prop) (S : Finset (Fin n)) (A : Finset (Fin g)) : Prop :=
  ∃ (c : Fin n → Fin 3) (q : Fin g → Fin 3) (a : Fin 3),
    Good f c q ∧ (∀ i ∈ S, c i ≠ a) ∧ (∀ j ∈ A, q j ≠ a)

theorem maximal_extension (f : Finset (Fin n) → Prop) {S : Finset (Fin n)} (hS : f S) :
    ∃ T, S ⊆ T ∧ Maximal f T := by
  classical
  let candidates : Finset (Finset (Fin n)) := univ.filter (fun T ↦ S ⊆ T ∧ f T)
  have h : candidates.Nonempty := ⟨S, by simp [candidates, hS]⟩
  obtain ⟨T, hT, hmax⟩ := exists_max_image candidates card h
  have hT' : S ⊆ T ∧ f T := by simpa [candidates] using hT
  refine ⟨T, hT'.1, hT'.2, fun U hTU hU ↦ ?_⟩
  have hSU : S ⊆ U := fun _ hx ↦ hTU (hT'.1 hx)
  have hU' : U ∈ candidates := by simp [candidates, hSU, hU]
  exact (eq_of_subset_of_card_le hTU (hmax U hU')).symm

private theorem realize_zero {f : Finset (Fin n) → Prop} {S : Finset (Fin n)}
    (hS : f S) (hc : Criterion f 0) (A : Finset (Fin 0)) : Witness f S A := by
  classical
  obtain ⟨T, hST, hT⟩ := maximal_extension f hS
  have hcriterion : ∀ U, Maximal f U → ∃ X ⊆ U, f (Uᶜ ∪ X) ∧ f Xᶜ := by
    simpa [Criterion] using hc
  obtain ⟨X, hXT, hUnion, hCompl⟩ := hcriterion T hT
  let colors : Fin n → Fin 3 := fun i ↦ if i ∈ T then if i ∈ X then 1 else 2 else 0
  let none : Fin 0 → Fin 3 := Fin.elim0
  have h0 : other colors 0 = T := by
    ext i
    by_cases hi : i ∈ T <;> by_cases hx : i ∈ X <;> simp [colors, hi, hx]
  have h1 : other colors 1 = Xᶜ := by
    ext i
    by_cases hx : i ∈ X
    · simp [colors, hXT hx, hx]
    · by_cases hi : i ∈ T <;> simp [colors, hi, hx]
  have h2 : other colors 2 = Tᶜ ∪ X := by
    ext i
    by_cases hi : i ∈ T <;> by_cases hx : i ∈ X <;> simp [colors, hi, hx]
  refine ⟨colors, none, 0, ?_, ?_, ?_⟩
  · intro a _
    fin_cases a
    · change f (other colors 0)
      rw [h0]
      exact hT.1
    · change f (other colors 1)
      rw [h1]
      exact hCompl
    · change f (other colors 2)
      rw [h2]
      exact hUnion
  · intro i hi
    exact mem_other.mp (h0 ▸ hST hi)
  · exact fun j ↦ j.elim0

private theorem realize_one_full {f : Finset (Fin n) → Prop} {S : Finset (Fin n)}
    (hS : f S) (hc : Criterion f 1) (A : Finset (Fin 1)) : Witness f S A := by
  classical
  obtain ⟨T, hST, hT⟩ := maximal_extension f hS
  have hcriterion : ∀ U, Maximal f U → f Uᶜ := by
    simpa [Criterion] using hc
  let colors : Fin n → Fin 3 := fun i ↦ if i ∈ T then 1 else 0
  let control : Fin 1 → Fin 3 := fun _ ↦ 2
  have h0 : other colors 0 = T := by
    ext i
    by_cases hi : i ∈ T <;> simp [colors, hi]
  have h1 : other colors 1 = Tᶜ := by
    ext i
    by_cases hi : i ∈ T <;> simp [colors, hi]
  refine ⟨colors, control, 0, ?_, ?_, ?_⟩
  · intro a havoid
    fin_cases a
    · change f (other colors 0)
      rw [h0]
      exact hT.1
    · change f (other colors 1)
      rw [h1]
      exact hcriterion T hT
    · exact (havoid 0 rfl).elim
  · intro i hi
    exact mem_other.mp (h0 ▸ hST hi)
  · intro j _
    exact by decide

private theorem realize_one_empty {f : Finset (Fin n) → Prop} {S : Finset (Fin n)}
    (hf : f ∅) (hc : Criterion f 1) (A : Finset (Fin 1)) (hA : A ≠ univ) : Witness f S A := by
  classical
  obtain ⟨T, _, hT⟩ := maximal_extension f hf
  have hcriterion : ∀ U, Maximal f U → f Uᶜ := by
    simpa [Criterion] using hc
  let colors : Fin n → Fin 3 := fun i ↦ if i ∈ T then 1 else 2
  let control : Fin 1 → Fin 3 := fun _ ↦ 0
  have h1 : other colors 1 = Tᶜ := by
    ext i
    by_cases hi : i ∈ T <;> simp [colors, hi]
  have h2 : other colors 2 = T := by
    ext i
    by_cases hi : i ∈ T <;> simp [colors, hi]
  have hempty : A = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    apply hA
    exact eq_univ_of_forall fun k ↦ Subsingleton.elim j k ▸ hj
  refine ⟨colors, control, 0, ?_, ?_, ?_⟩
  · intro a havoid
    fin_cases a
    · exact (havoid 0 rfl).elim
    · change f (other colors 1)
      rw [h1]
      exact hcriterion T hT
    · change f (other colors 2)
      rw [h2]
      exact hT.1
  · intro i _
    by_cases h : i ∈ T <;> simp [colors, h]
  · simp [hempty]

theorem witness_iff {f : Finset (Fin n) → Prop} (hf : f ∅)
    (hdown : ∀ S T, S ⊆ T → f T → f S) (hg : g ≤ 1) (hc : Criterion f g)
    (S : Finset (Fin n)) (A : Finset (Fin g)) :
    (A ≠ univ ∨ f S) ↔ Witness f S A := by
  constructor
  · intro h
    interval_cases g
    · have hA : A = univ := Subsingleton.elim _ _
      exact realize_zero (h.resolve_left fun h' ↦ h' hA) hc A
    · rcases h with hA | hS
      · exact realize_one_empty hf hc A hA
      · exact realize_one_full hS hc A
  · rintro ⟨c, q, a, hgood, hS, hA⟩
    by_cases h : A = univ
    · right
      subst A
      exact hdown S (other c a) (fun i hi ↦ mem_other.mpr (hS i hi))
        (hgood a fun j ↦ hA j (mem_univ j))
    · exact Or.inl h

end PEqualNP.Outside.L_lib_3296.Partition

namespace PEqualNP.Outside.L_lib_3296.Shading

open Finset
open PEqualNP.Outside.L_lib_3296.Partition

variable {n g : ℕ} {f : Finset (Fin n) → Prop}

private def binary (T : Finset (Fin n)) : Fin n → Fin 3 :=
  fun i ↦ if i ∈ T then 1 else 0

private theorem binary_ne (T : Finset (Fin n)) (i : Fin n) : binary T i ≠ 2 := by
  by_cases hi : i ∈ T <;> simp [binary, hi]

private theorem binary_other_zero (T : Finset (Fin n)) : other (binary T) 0 = T := by
  ext i
  by_cases hi : i ∈ T <;> simp [binary, hi]

private theorem binary_other_one (T : Finset (Fin n)) : other (binary T) 1 = Tᶜ := by
  ext i
  by_cases hi : i ∈ T <;> simp [binary, hi]

private theorem admissible_binary {T : Finset (Fin n)} (hT : f T) (hCo : f Tᶜ)
    (a : Fin 3) (ha : a ≠ 2) : f (other (binary T) a) := by
  fin_cases a
  · change f (other (binary T) 0)
    rwa [binary_other_zero]
  · change f (other (binary T) 1)
    rwa [binary_other_one]
  · exact (ha rfl).elim

abbrev Shaded (f : Finset (Fin n) → Prop) (S : Finset (Fin n)) (A : Finset (Fin g)) : Prop :=
  ∃ (sh : Fin n → Fin 3) (a : Fin 3),
    (g ≠ 0 → ∀ i, sh i ≠ 2) ∧ (∀ b : Fin 3, (g = 0 ∨ b ≠ 2) → f (other sh b)) ∧
    (∀ i ∈ S, sh i ≠ a) ∧ (∀ j ∈ A, (2 : Fin 3) ≠ a)

theorem shaded_iff (hEmpty : f ∅) (hDown : ∀ S T, S ⊆ T → f T → f S)
    (hg : g ≤ 1) (hCr : Criterion f g) (S : Finset (Fin n)) (A : Finset (Fin g)) :
    (A ≠ univ ∨ f S) ↔ Shaded f S A := by
  constructor
  · intro h
    interval_cases g
    · obtain ⟨sh, q, a, hGood, hPorts, _⟩ := (witness_iff hEmpty hDown (by decide : 0 ≤ 1) hCr S A).mp h
      exact ⟨sh, a, fun h₀ ↦ (h₀ rfl).elim, fun b _ ↦ hGood b (fun j ↦ j.elim0),
        hPorts, fun j ↦ j.elim0⟩
    · have hCriterion : ∀ T, Partition.Maximal f T → f Tᶜ := by simpa [Criterion] using hCr
      rcases h with hA | hS
      · obtain ⟨T, _, hT⟩ := maximal_extension f hEmpty
        have hA₀ : A = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro j hj
          exact hA (eq_univ_of_forall fun k ↦ Subsingleton.elim j k ▸ hj)
        refine ⟨binary T, 2, fun _ ↦ binary_ne T, ?_, ?_, ?_⟩
        · intro b hb
          exact admissible_binary hT.1 (hCriterion T hT) b (hb.resolve_left (by decide))
        · exact fun i _ ↦ binary_ne T i
        · simp [hA₀]
      · obtain ⟨T, hST, hT⟩ := maximal_extension f hS
        refine ⟨binary T, 0, fun _ ↦ binary_ne T, ?_, ?_, fun _ _ ↦ by decide⟩
        · intro b hb
          exact admissible_binary hT.1 (hCriterion T hT) b (hb.resolve_left (by decide))
        · intro i hi
          apply mem_other.mp
          rw [binary_other_zero]
          exact hST hi
  · rintro ⟨sh, a, _, hGood, hPorts, hControl⟩
    by_cases hA : A = univ
    · right
      have hActive : g = 0 ∨ a ≠ 2 := by
        by_cases hg₀ : g = 0
        · exact Or.inl hg₀
        · let j : Fin g := ⟨0, Nat.pos_of_ne_zero hg₀⟩
          exact Or.inr ((hControl j (hA ▸ mem_univ j)).symm)
      exact hDown S (other sh a) (fun i hi ↦ mem_other.mpr (hPorts i hi)) (hGood a hActive)
    · exact Or.inl hA

end PEqualNP.Outside.L_lib_3296.Shading

namespace PEqualNP.Outside.L_lib_3296.Verifier

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

private def runGate (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]

private def run (gs : List Gate) (w : List Bool) : List Bool := gs.foldl runGate w

private theorem run_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    run (g :: gs) w = run gs (runGate w g) := rfl

private theorem run_len (gs : List Gate) (w : List Bool) :
    (run gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => rw [run_cons, ih]; simp [runGate]; omega

private theorem run_keep (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (run gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [run_cons, ih (runGate w g) (by simp [runGate]; omega)]
    exact List.getD_append _ _ _ _ hi

private theorem run_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length)
    (before : ∀ i ∈ gs[j].inputs, i < w.length + j) :
    (run gs w).getD (w.length + j) false =
      gs[j].op.eval (gs[j].inputs.map (fun i => (run gs w).getD i false)) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero] at before ⊢
      rw [run_cons, run_keep gs (runGate w g) w.length (by simp [runGate])]
      have next : (runGate w g).getD w.length false =
          g.op.eval (g.inputs.map (fun i => w.getD i false)) := by
        simp [runGate]
      rw [next]
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [run_keep gs (runGate w g) i (by have := before i hi; simp [runGate]; omega)]
      exact (List.getD_append _ _ _ _ (before i hi)).symm
    | succ j =>
      simp only [List.getElem_cons_succ]
      rw [run_cons, show w.length + (j+1) = (runGate w g).length + j by simp [runGate]; omega]
      exact ih (runGate w g) j (by simp at hj; omega) (by
        intro i hi
        have h := before i (by simpa only [List.getElem_cons_succ] using hi)
        simp [runGate]; omega)

inductive Lit (N : ℕ)
  | var (i : Fin N) (sign : Bool)
  | const (value : Bool)

abbrev Clause (N : ℕ) := Lit N × Lit N × Lit N

def Lit.eval {N : ℕ} (r : Fin N → Bool) : Lit N → Bool
  | .var i s => r i == s
  | .const b => b

def Sat {N : ℕ} (r : Fin N → Bool) (clause : Clause N) : Prop :=
  (clause.1.eval r || clause.2.1.eval r || clause.2.2.eval r) = true

def wire {N : ℕ} (r : Fin N → Bool) (i : ℕ) : Bool :=
  if hi : i < N then r ⟨i, hi⟩ else false

def bit {N : ℕ} (r : Fin N → Bool) : Option ℕ → Bool
  | none => false
  | some i => wire r i

def mismatch (N : ℕ) (i : Option ℕ) (b : Bool) : Lit N :=
  match i with
  | none => .const b
  | some j => if hj : j < N then .var ⟨j, hj⟩ (!b) else .const b

@[simp] theorem mismatch_eval {N : ℕ} (r : Fin N → Bool) (i : Option ℕ) (b : Bool) :
    (mismatch N i b).eval r = true ↔ bit r i ≠ b := by
  cases i with
  | none => cases b <;> simp [mismatch, bit, Lit.eval]
  | some i =>
    by_cases hi : i < N
    · cases b <;> cases hv : r ⟨i,hi⟩ <;> simp [mismatch, bit, wire, Lit.eval, hi, hv]
    · cases b <;> simp [mismatch, bit, wire, Lit.eval, hi]

def gateTruth (g : Gate) (a b : Bool) : Bool :=
  g.op.eval ([a,b].take g.inputs.length)

private theorem gateTruth_sound {N : ℕ} (r : Fin N → Bool) (g : Gate)
    (hs : g.inputs.length ≤ 2) :
    gateTruth g (bit r g.inputs[0]?) (bit r g.inputs[1]?) =
      g.op.eval (g.inputs.map (wire r)) := by
  rcases g with ⟨op, inputs⟩
  rcases inputs with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · rfl
  · rfl
  · have h : tl.length = 0 := by
      change tl.length + 1 + 1 ≤ 2 at hs
      omega
    have he : tl = [] := List.eq_nil_of_length_eq_zero h
    subst tl
    rfl

abbrev Index (C : Circuit) := (Fin C.size × Bool × Bool × Bool) ⊕ Unit

theorem index_card (C : Circuit) : Fintype.card (Index C) = 8 * C.size + 1 := by
  simp [Index, Fintype.card_prod]
  omega

def clause (m : ℕ) (C : Circuit) (hOut : C.output < m+C.size) : Index C → Clause (m+C.size)
  | .inr _ => (.var ⟨C.output,hOut⟩ true, .const false, .const false)
  | .inl (j, a, b, o) =>
      let g := gateAt C j
      if o = gateTruth g a b then (.const true, .const false, .const false) else
        (mismatch (m+C.size) g.inputs[0]? a, mismatch (m+C.size) g.inputs[1]? b,
          .var (Fin.natAdd m j) (!o))

private theorem gate_at_get (C : Circuit) (j : Fin C.size) :
    gateAt C j = C.gates[j.val] := List.getD_eq_getElem _ _ j.isLt

private theorem bool_opposite (a b : Bool) : (a == !b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem sat_bad {N : ℕ} (r : Fin N → Bool) (p q : Option ℕ) (t : Fin N)
    (a b o : Bool) :
    Sat r (mismatch N p a, mismatch N q b, .var t (!o)) ↔
      (bit r p ≠ a ∨ bit r q ≠ b) ∨ r t ≠ o := by
  change (((mismatch N p a).eval r || (mismatch N q b).eval r) || (r t == !o)) = true ↔ _
  simp only [Bool.or_eq_true, mismatch_eval, bool_opposite]

theorem sat_clause_iff (m : ℕ) (C : Circuit) (hOut : C.output < m+C.size)
    (hWidth : ∀ j : Fin C.size, (gateAt C j).inputs.length ≤ 2) (r : Fin (m+C.size) → Bool) :
    (∀ i, Sat r (clause m C hOut i)) ↔
      r ⟨C.output, hOut⟩ = true ∧
      ∀ j : Fin C.size, r (Fin.natAdd m j) = (gateAt C j).op.eval
        ((gateAt C j).inputs.map (wire r)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Sat, clause, Lit.eval] using h (Sum.inr ())
    · intro j
      let g := gateAt C j
      let a := bit r g.inputs[0]?
      let b := bit r g.inputs[1]?
      let o := r (Fin.natAdd m j)
      have he : o = gateTruth g a b := by
        by_contra hne
        have hs := h (Sum.inl (j,a,b,o))
        change Sat r (if o = gateTruth g a b then _ else _) at hs
        rw [ite_eq_right hne, sat_bad] at hs
        exact hs.elim (fun h' ↦ h'.elim (fun hn ↦ hn rfl) (fun hn ↦ hn rfl))
          (fun hn ↦ hn rfl)
      exact he.trans (gateTruth_sound r g (hWidth j))
  · rintro ⟨hO, hG⟩ i
    rcases i with ⟨j,a,b,o⟩ | ⟨⟩
    · let g := gateAt C j
      change Sat r (if o = gateTruth g a b then _ else _)
      split
      · rfl
      · rename_i hne
        rw [sat_bad]
        by_contra hs
        have h₁ : bit r g.inputs[0]? = a := by
          by_contra hn
          exact hs (Or.inl (Or.inl hn))
        have h₂ : bit r g.inputs[1]? = b := by
          by_contra hn
          exact hs (Or.inl (Or.inr hn))
        have h₃ : r (Fin.natAdd m j) = o := by
          by_contra hn
          exact hs (Or.inr hn)
        have eq := hG j
        change r (Fin.natAdd m j) = g.op.eval (g.inputs.map (wire r)) at eq
        rw [← gateTruth_sound r g (hWidth j), h₁, h₂, h₃] at eq
        exact hne eq
    · simpa [Sat, clause, Lit.eval] using hO

private theorem wires_len (C : Circuit) (x : List Bool) : (C.wires x).length = x.length+C.size :=
  run_len C.gates x

private theorem wires_keep (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := run_keep C.gates x i hi

private theorem wires_gate (m : ℕ) (C : Circuit) (readBack : ReadsBack m C)
    (x : List Bool) (hx : x.length = m) (j : Fin C.size) :
    (C.wires x).getD (m+j.val) false = (gateAt C j).op.eval
      ((gateAt C j).inputs.map (fun i ↦ (C.wires x).getD i false)) := by
  have before : ∀ i ∈ C.gates[j.val].inputs, i < x.length+j.val := by
    intro i hi
    rw [hx]
    apply readBack j.val j.isLt i
    simpa only [gate_at_get] using hi
  rw [gate_at_get, ← hx]
  exact run_gate C.gates x j.val j.isLt before

theorem compiled_iff (m : ℕ) (C : Circuit) (readBack : ReadsBack m C)
    (hOut : C.output < m+C.size) (hWidth : ∀ j : Fin C.size, (gateAt C j).inputs.length ≤ 2)
    (x : List Bool) (hx : x.length = m) :
    (∃ (r : Fin (m+C.size) → Bool),
      (∀ i : Fin m, r (i.castAdd C.size) = x.getD i.val false) ∧
      ∀ j, Sat r (clause m C hOut j)) ↔ C.eval x = true := by
  constructor
  · rintro ⟨r,hFix,hC⟩
    obtain ⟨hOutVal, hRule⟩ := (sat_clause_iff m C hOut hWidth r).mp hC
    have hVal (i : ℕ) : i < m+C.size → wire r i = (C.wires x).getD i false := by
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi
        by_cases hM : i < m
        · have eq := hFix ⟨i, hM⟩
          rw [wires_keep C x i (by omega)]
          simpa [wire, hi] using eq
        · let j : Fin C.size := ⟨i-m, by omega⟩
          have he : m+j.val = i := by dsimp [j]; omega
          have hFin : Fin.natAdd m j = ⟨i,hi⟩ := Fin.ext he
          have hg := hRule j
          rw [hFin] at hg
          rw [wire, dite_eq_left hi, hg, ← he, wires_gate m C readBack x hx j]
          congr 1
          apply List.map_congr_left
          intro k hk
          have hlt := readBack j.val j.isLt k hk
          exact ih k (by omega) (by omega)
    have hv := hVal C.output hOut
    unfold Circuit.eval
    rw [← hv, wire, dite_eq_left hOut, hOutVal]
  · intro ho
    let r : Fin (m+C.size) → Bool := fun i ↦ (C.wires x).getD i.val false
    refine ⟨r, ?_, (sat_clause_iff m C hOut hWidth r).mpr ⟨ho, ?_⟩⟩
    · intro i
      exact wires_keep C x i.val (by rw [hx]; exact i.isLt)
    · intro j
      unfold r
      rw [show (Fin.natAdd m j).val = m+j.val from rfl, wires_gate m C readBack x hx j]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hB := readBack j.val j.isLt i hi
      have h : i < m+C.size := by have := j.isLt; omega
      simp [wire, h]

end PEqualNP.Outside.L_lib_3296.Verifier

namespace PEqualNP.Outside.L_lib_3296.AnyVerifier

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

theorem final_gates (v : List Bool) (k o0 o1 : ℕ) (hk : k < v.length) (h0 : o0 < v.length)
    (h1 : o1 < v.length) :
    (wiresFrom [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [v.length, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [v.length + 1, v.length + 2]⟩] v).getD (v.length + 3) false
      = ((!(v.getD k false) && v.getD o0 false) || (v.getD k false && v.getD o1 false)) := by
  have A : ∀ (t : List Bool) (i : ℕ), i < v.length → (v ++ t)[i]?.getD false = v[i]?.getD false := by
    intro t i h; rw [List.getElem?_append_left h]
  simp [wiresFrom, GateOp.eval, A _ _ hk, A _ _ h0, A _ _ h1]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def Back (m : ℕ) (gs : List Gate) : Prop :=
  ∀ (j : ℕ) (hj : j < gs.length) i, i ∈ gs[j].inputs → i < m + j

private theorem append_back (m : ℕ) (xs ys : List Gate) (hx : Back m xs)
    (hy : Back (m+xs.length) ys) : Back m (xs++ys) := by
  intro i hi j hj
  by_cases h : i < xs.length
  · exact hx i h j (by simpa only [List.getElem_append_left h] using hj)
  · have hiy : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have hj' : j ∈ ys[i-xs.length].inputs := by
      simpa only [List.getElem_append_right (Nat.le_of_not_gt h)] using hj
    have := hy (i-xs.length) hiy j hj'
    omega

private theorem final_back (m k o₀ o₁ : ℕ) (hk : k < m) (h₀ : o₀ < m) (h₁ : o₁ < m) :
    Back m [⟨GateOp.not,[k]⟩, ⟨GateOp.and,[m,o₀]⟩, ⟨GateOp.and,[k,o₁]⟩,
      ⟨GateOp.or,[m+1,m+2]⟩] := by
  intro i hi j hj
  have hi₄ : i < 4 := by simpa using hi
  interval_cases i <;> simp at hj <;> omega

theorem shannon (k : ℕ) : ∀ (f : (Fin k → Bool) → Bool) (m : ℕ), k ≤ m →
    ∃ (gs : List Gate) (out : ℕ), (∀ g ∈ gs, Ok g) ∧ gs.length + 4 ≤ 5 * 2 ^ k ∧
      out < m + gs.length ∧ Back m gs ∧
      ∀ w : List Bool, w.length = m →
        (wiresFrom gs w).getD out false = f (fun i : Fin k => w.getD i false) := by
  induction k with
  | zero =>
    intro f m _
    refine ⟨[⟨if f (fun i => i.elim0) = true then GateOp.and else GateOp.or, []⟩], m, ?_, by simp,
      by simp, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨?_, by simp⟩
      by_cases h : f (fun i => i.elim0) = true <;> simp [h]
    · intro j hj i hi
      have : j = 0 := by simp at hj; omega
      subst j
      simp at hi
    · intro w hw
      have hf : (fun i : Fin 0 => w.getD i false) = (fun i => i.elim0) := Subsingleton.elim _ _
      rw [hf]
      by_cases h : f (fun i => i.elim0) = true <;>
        simp [wiresFrom, h, ← hw, GateOp.eval]
  | succ k ih =>
    intro f m hm
    obtain ⟨gs0, o0, ok0, len0, ho0, hb0, ev0⟩ :=
      ih (fun y => f (Fin.snoc y false)) m (by omega)
    obtain ⟨gs1, o1, ok1, len1, ho1, hb1, ev1⟩ :=
      ih (fun y => f (Fin.snoc y true)) (m + gs0.length) (by omega)
    let M := m + gs0.length + gs1.length
    refine ⟨gs0 ++ gs1 ++ [⟨GateOp.not, [k]⟩, ⟨GateOp.and, [M, o0]⟩, ⟨GateOp.and, [k, o1]⟩,
      ⟨GateOp.or, [M + 1, M + 2]⟩], M + 3, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with (hg | hg) | hg | hg | hg | hg
      · exact ok0 g hg
      · exact ok1 g hg
      all_goals (subst hg; simp [Ok])
    · simp only [List.length_append, List.length_cons, List.length_nil]
      rw [pow_succ]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · refine append_back _ _ _ (append_back _ _ _ hb0 hb1) ?_
      simp only [List.length_append]
      rw [← Nat.add_assoc]
      change Back M _
      exact final_back _ _ _ _ (by dsimp [M]; omega) (by dsimp [M]; omega)
        (by dsimp [M]; omega)
    · intro w hw
      rw [wiresFrom_append, wiresFrom_append]
      set w1 := wiresFrom gs0 w with hw1
      set w2 := wiresFrom gs1 w1 with hw2
      have l1 : w1.length = m + gs0.length := by rw [hw1, length_wiresFrom, hw]
      have l2 : w2.length = M := by rw [hw2, length_wiresFrom, l1]
      have e0 : w2.getD o0 false = f (Fin.snoc (fun i : Fin k => w.getD i false) false) := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega)]; exact ev0 w hw
      have e1 : w2.getD o1 false = f (Fin.snoc (fun i : Fin k => w.getD i false) true) := by
        rw [ev1 w1 l1]
        congr 2; funext i
        exact getD_wiresFrom _ _ _ (by have := i.isLt; omega)
      have ek : w2.getD k false = w.getD k false := by
        rw [hw2, getD_wiresFrom _ _ _ (by omega), hw1, getD_wiresFrom _ _ _ (by omega)]
      have hx : (fun i : Fin (k + 1) => w.getD i false)
          = Fin.snoc (fun i : Fin k => w.getD i false) (w.getD k false) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      rw [hx]
      have hk2 : k < w2.length := by omega
      have h02 : o0 < w2.length := by omega
      have h12 : o1 < w2.length := by omega
      rw [show M = w2.length from l2.symm, final_gates w2 k o0 o1 hk2 h02 h12, ek, e0, e1]
      cases w.getD k false <;> simp

theorem any (n : ℕ) (f : Finset (Fin n) → Prop) :
    ∃ (C : Circuit), FanInTwo C ∧ ReadsBack n C ∧ C.output < n+C.size ∧
      ∀ S : Finset (Fin n), f S ↔
        C.eval (List.ofFn (fun i : Fin n ↦ decide (i ∈ S))) = true := by
  classical
  let F : (Fin n → Bool) → Bool :=
    fun b ↦ decide (f (Finset.univ.filter (fun i ↦ b i = true)))
  obtain ⟨gs, out, hs, _, ho, hb, he⟩ := shannon n F n le_rfl
  let C : Circuit := ⟨gs,out⟩
  refine ⟨C, hs, ?_, ho, ?_⟩
  · intro j hj i hi
    have eq : gateAt C j = gs[j] := List.getD_eq_getElem _ _ hj
    exact hb j hj i (eq ▸ hi)
  · intro S
    let input : Fin n → Bool := fun i ↦ decide (i ∈ S)
    have hget : (fun i : Fin n ↦ (List.ofFn input).getD i.val false) = input := by
      funext i
      simp
    have hr := he (List.ofFn input) (by simp)
    rw [hget] at hr
    have hf : Finset.univ.filter (fun i ↦ input i = true) = S := by
      ext i
      simp [input]
    change f S ↔ (wiresFrom gs (List.ofFn input)).getD out false = true
    rw [hr]
    simp only [F, hf, decide_eq_true_eq]

end PEqualNP.Outside.L_lib_3296.AnyVerifier

namespace PEqualNP.Outside.L_lib_3296.Model

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_lib_3296.Verifier

abbrev publicWire {n : ℕ} (w size : ℕ) (i : Fin n) : Fin (n+w+size) :=
  (i.castAdd w).castAdd size

private theorem fan_width (C : Circuit) (h : FanInTwo C) (j : Fin C.size) :
    (gateAt C j).inputs.length ≤ 2 := by
  have e : gateAt C j = C.gates[j.val] := List.getD_eq_getElem _ _ j.isLt
  rw [e]
  exact (h _ (List.getElem_mem j.isLt)).2

open scoped Classical in
private def input {n w : ℕ} (S : Finset (Fin n)) (y : Fin w → Bool) : List Bool :=
  List.ofFn (fun i : Fin n ↦ decide (i ∈ S)) ++ List.ofFn y

private theorem input_length {n w : ℕ} (S : Finset (Fin n)) (y : Fin w → Bool) :
    (input S y).length = n+w := by simp [input]

private theorem input_public {n w : ℕ} (S : Finset (Fin n)) (y : Fin w → Bool) (i : Fin n) :
    (input S y).getD i.val false = decide (i ∈ S) := by
  unfold input
  rw [List.getD_append _ _ _ _ (by simp)]
  simp

private theorem input_private {n w : ℕ} (S : Finset (Fin n)) (y : Fin w → Bool) (i : Fin w) :
    (input S y).getD (n+i.val) false = y i := by
  unfold input
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem forced_iff {n w : ℕ} (C : Circuit) (hRead : ReadsBack (n+w) C)
    (hOut : C.output < n+w+C.size) (hFan : FanInTwo C) (f : Finset (Fin n) → Prop)
    (hDown : ∀ S T, S ⊆ T → f T → f S)
    (hVerify : ∀ S, f S ↔ ∃ y : Fin w → Bool, C.eval (input S y) = true)
    (S : Finset (Fin n)) : f S ↔
      ∃ r : Fin (n+w+C.size) → Bool, (∀ i ∈ S, r (publicWire w C.size i) = true) ∧
        ∀ j, Sat r (clause (n+w) C hOut j) := by
  constructor
  · intro hf
    obtain ⟨y, hy⟩ := (hVerify S).mp hf
    obtain ⟨r, hFix, hCls⟩ :=
      (compiled_iff (n+w) C hRead hOut (fan_width C hFan) (input S y) (input_length S y)).mpr hy
    refine ⟨r, fun i hi ↦ ?_, hCls⟩
    have e := hFix (i.castAdd w)
    rw [Fin.val_castAdd, input_public] at e
    simpa [hi] using e
  · rintro ⟨r,hPri,hCla⟩
    let T := Finset.univ.filter (fun i : Fin n ↦ r (publicWire w C.size i) = true)
    let y : Fin w → Bool := fun i ↦ r ((Fin.natAdd n i).castAdd C.size)
    have hST : S ⊆ T := fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i,hPri i hi⟩
    apply hDown S T hST
    refine (hVerify T).mpr ⟨y, ?_⟩
    apply (compiled_iff (n+w) C hRead hOut (fan_width C hFan) (input T y) (input_length T y)).mp
    refine ⟨r, ?_, hCla⟩
    intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.val_castAdd, input_public]
      change r (publicWire w C.size j) = decide (j ∈ T)
      cases h : r (publicWire w C.size j) <;> simp [T,h]
    · rw [show (Fin.natAdd n j).val = n+j.val from rfl, input_private]

def exportLit {N : ℕ} : Lit N → (Fin N × Bool) ⊕ Bool
  | .var i s => .inl (i,!s)
  | .const b => .inr b

def exportClause {N : ℕ} (c : Clause N) (i : Fin 3) : (Fin N × Bool) ⊕ Bool :=
  if i.val = 0 then exportLit c.1 else if i.val = 1 then exportLit c.2.1 else exportLit c.2.2

def exportedValue {N : ℕ} (r : Fin N → Bool) : (Fin N × Bool) ⊕ Bool → Bool
  | .inl (i,s) => if s then !r i else r i
  | .inr b => b

@[simp] theorem eval_exportLit {N : ℕ} (r : Fin N → Bool) (lit : Lit N) :
    exportedValue r (exportLit lit) = lit.eval r := by
  cases lit with
  | var i s => cases s <;> cases h : r i <;> simp [exportLit,exportedValue,Lit.eval,h]
  | const b => rfl

theorem sat_exportClause {N : ℕ} (r : Fin N → Bool) (c : Clause N) :
    Sat r c ↔ ∃ i, exportedValue r (exportClause c i) = true := by
  simp only [Sat, Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by simpa [exportClause] using h⟩
    · exact ⟨1, by simpa [exportClause] using h⟩
    · exact ⟨2, by simpa [exportClause] using h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (by simpa [exportClause] using hi))
    · exact Or.inl (Or.inr (by simpa [exportClause] using hi))
    · exact Or.inr (by simpa [exportClause] using hi)

end PEqualNP.Outside.L_lib_3296.Model

namespace PEqualNP.Outside.L_lib_3296.Gadgets

def bitColor (b : Bool) : Fin 3 := if b then 1 else 0

theorem bit_ne_base (b : Bool) : bitColor b ≠ 2 := by cases b <;> decide

theorem bit_neg (b : Bool) : bitColor (!b) ≠ bitColor b := by cases b <;> decide

theorem bit_exists (x : Fin 3) (hx : x ≠ 2) : ∃ b : Bool, bitColor b = x := by
  fin_cases x <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩ | contradiction

theorem bit_opposite {b c : Bool} (h : bitColor b ≠ bitColor c) : b = !c := by
  cases b <;> cases c <;> simp_all [bitColor]

def Realizes {s t : ℕ} (edges : List (Fin (s+t) × Fin (s+t))) (pins : Fin s → Fin 3) : Prop :=
  ∃ more : Fin t → Fin 3, ∀ e ∈ edges,
    Fin.append pins more e.1 ≠ Fin.append pins more e.2

private theorem realizes_decidable_form {s t : ℕ} (edges : List (Fin (s+t) × Fin (s+t)))
    (pins : Fin s → Fin 3) : Realizes edges pins ↔ ∃ more : Fin t → Fin 3,
      edges.all (fun e ↦ decide (Fin.append pins more e.1 ≠ Fin.append pins more e.2)) = true := by
  simp [Realizes, List.all_eq_true]

def portEdges (a : Fin 3) : List (Fin (5+3) × Fin (5+3)) :=
  if a = 0 then [(0,5),(3,5),(3,7),(5,7),(4,7)]
  else if a = 1 then [(1,5),(6,7),(2,7),(5,6),(3,5),(3,6),(4,7)]
  else [(1,5),(6,7),(2,7),(5,6),(4,5),(3,6),(3,7)]

def portWord (p : Fin 3) (q : Bool) : Fin 5 → Fin 3 := ![0,1,2,p,bitColor q]

theorem port_edges_length (a : Fin 3) : (portEdges a).length ≤ 7 := by
  fin_cases a <;> decide

set_option synthInstance.maxSize 2048 in
theorem port_test : ∀ (a p : Fin 3) (q : Bool),
    Realizes (portEdges a) (portWord p q) ↔ (p ≠ a → q = true) := by
  simp only [realizes_decidable_form]
  decide +kernel

def clauseEdges : List (Fin (6+4) × Fin (6+4)) :=
  [(1,6),(1,7),(8,9),(6,9),(7,8),(3,6),(4,7),(0,8),(5,9)]

def clauseWord (x y z : Bool) : Fin 6 → Fin 3 :=
  ![0,1,2,bitColor x,bitColor y,bitColor z]

set_option synthInstance.maxSize 2048 in
theorem clause_test : ∀ x y z : Bool,
    Realizes clauseEdges (clauseWord x y z) ↔ (x = true ∨ y = true ∨ z = true) := by
  simp only [realizes_decidable_form]
  decide +kernel

end PEqualNP.Outside.L_lib_3296.Gadgets

namespace PEqualNP.Outside.L_lib_3296.Assemble

open Finset
open PEqualNP.Outside.L_lib_3296.Gadgets (Realizes)

abbrev Vertex (V : Type*) {I : Type*} (extra : I → ℕ) := V ⊕ (Σ i : I, Fin (extra i))
abbrev Edge (E : Type*) {I : Type*} (length : I → ℕ) := E ⊕ (Σ i : I, Fin (length i))

variable {V E I : Type*} {arity extra : I → ℕ}

def localVertex (pins : ∀ i, Fin (arity i) → V) (i : I) :
    Fin (arity i + extra i) → Vertex V extra :=
  Fin.addCases (fun j ↦ .inl (pins i j)) (fun j ↦ .inr ⟨i,j⟩)

def edge (baseEdges : E → V × V) (pins : ∀ i, Fin (arity i) → V)
    (patterns : ∀ i, List (Fin (arity i + extra i) × Fin (arity i + extra i))) :
    Edge E (fun i ↦ (patterns i).length) → Vertex V extra × Vertex V extra
  | .inl j => (.inl (baseEdges j).1, .inl (baseEdges j).2)
  | .inr ⟨i,j⟩ =>
    let p := (patterns i)[j.val]
    (localVertex pins i p.1, localVertex pins i p.2)

private theorem color_local (pins : ∀ i, Fin (arity i) → V)
    (colors : Vertex V extra → Fin 3) (i : I) (j : Fin (arity i + extra i)) :
    colors (localVertex pins i j) = Fin.append (fun k ↦ colors (.inl (pins i k)))
      (fun k ↦ colors (.inr ⟨i,k⟩)) j := by
  refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;> simp [localVertex]

theorem attach_iff (baseEdges : E → V × V) (pins : ∀ i, Fin (arity i) → V)
    (patterns : ∀ i, List (Fin (arity i + extra i) × Fin (arity i + extra i)))
    (baseColor : V → Fin 3) :
    (∃ colors : Vertex V extra → Fin 3,
      (∀ x, colors (.inl x) = baseColor x) ∧
      ∀ j, colors ((edge baseEdges pins patterns j).1) ≠
        colors ((edge baseEdges pins patterns j).2)) ↔
      (∀ j, baseColor (baseEdges j).1 ≠ baseColor (baseEdges j).2) ∧
      ∀ i, Realizes (patterns i) (fun j ↦ baseColor (pins i j)) := by
  constructor
  · rintro ⟨colors, agrees, legal⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ⟨fun j ↦ colors (.inr ⟨i,j⟩), ?_⟩⟩
    · simpa only [edge, agrees] using legal (.inl j)
    · intro e he
      obtain ⟨j, hj⟩ := List.mem_iff_get.1 he
      have entry : (patterns i)[j.val] = e := hj
      have good := legal (.inr ⟨i,j⟩)
      simpa [edge, color_local, agrees, entry] using good
  · rintro ⟨baseOk, blockOk⟩
    choose extension valid using blockOk
    let colors : Vertex V extra → Fin 3 := Sum.elim baseColor (fun y ↦ extension y.1 y.2)
    refine ⟨colors, fun _ ↦ rfl, ?_⟩
    intro j
    cases j with
    | inl j => exact baseOk j
    | inr pair =>
      obtain ⟨i,j⟩ := pair
      have good := valid i ((patterns i)[j.val]) (List.getElem_mem j.isLt)
      simpa [edge, color_local, colors] using good

theorem vertex_card [Fintype V] [Fintype I] (extra : I → ℕ) :
    Fintype.card (Vertex V extra) = Fintype.card V + ∑ i : I, extra i := by
  simp [Vertex, Fintype.card_sum, Fintype.card_sigma]

theorem edge_card [Fintype E] [Fintype I] (length : I → ℕ) :
    Fintype.card (Edge E length) = Fintype.card E + ∑ i : I, length i := by
  simp [Edge, Fintype.card_sum, Fintype.card_sigma]

end PEqualNP.Outside.L_lib_3296.Assemble

namespace PEqualNP.Outside.L_lib_3296.Raw

open PEqualNP.Outside.L_lib_3296.Gadgets
open scoped BigOperators

abbrev Active (g : ℕ) := {a : Fin 3 // g = 0 ∨ a ≠ 2}
abbrev Literal (h : ℕ) := (Fin h × Bool) ⊕ Bool
abbrev Base (n g h : ℕ) := Fin 3 ⊕ (Fin n ⊕ (Active g × Fin h × Bool))
abbrev BaseEdge (n g h : ℕ) := Fin 3 ⊕ ((Active g × Fin h × Fin 3) ⊕ {_i : Fin n // g ≠ 0})
abbrev Block (n g : ℕ) (J : Type*) := (Active g × Fin n) ⊕ (Active g × J)

abbrev palette {n g h : ℕ} (i : Fin 3) : Base n g h := .inl i
abbrev data {n g h : ℕ} (i : Fin n) : Base n g h := .inr (.inl i)
abbrev wire {n g h : ℕ} (a : Active g) (i : Fin h) (neg : Bool) : Base n g h := .inr (.inr (a,i,neg))

def baseEdge {n g h : ℕ} : BaseEdge n g h → Base n g h × Base n g h
  | .inl j => ![(palette 0,palette 1),(palette 1,palette 2),(palette 2,palette 0)] j
  | .inr (.inl (a,i,j)) =>
      ![(wire a i false,palette 2),(wire a i true,palette 2),(wire a i false,wire a i true)] j
  | .inr (.inr i) => (data i.val,palette 2)

def arity {n g : ℕ} {J : Type*} : Block n g J → ℕ
  | .inl _ => 5
  | .inr _ => 6

def extra {n g : ℕ} {J : Type*} : Block n g J → ℕ
  | .inl _ => 3
  | .inr _ => 4

def pattern {n g : ℕ} {J : Type*} (b : Block n g J) :
    List (Fin (arity b + extra b) × Fin (arity b + extra b)) :=
  match b with
  | .inl (a,_) => portEdges a.val
  | .inr _ => clauseEdges

def literalVertex {n g h : ℕ} (a : Active g) : Literal h → Base n g h :=
  Sum.elim (fun (i,b) ↦ wire a i b) (fun b ↦ palette (bitColor b))

def pins {n g h : ℕ} {J : Type*} (input : Fin n → Fin h) (clauses : J → Fin 3 → Literal h)
    (b : Block n g J) : Fin (arity b) → Base n g h :=
  match b with
  | .inl (a,i) => ![palette 0,palette 1,palette 2,data i,wire a (input i) false]
  | .inr (a,j) => ![palette 0,palette 1,palette 2,literalVertex a (clauses j 0),
      literalVertex a (clauses j 1),literalVertex a (clauses j 2)]

abbrev Vertex (n g h : ℕ) (J : Type*) := Assemble.Vertex (Base n g h) (@extra n g J)
abbrev Edges (n g h : ℕ) (J : Type*) := Assemble.Edge (BaseEdge n g h) (fun b : Block n g J ↦ (pattern b).length)

def edge {n g h : ℕ} {J : Type*} (input : Fin n → Fin h) (clauses : J → Fin 3 → Literal h) :
    Edges n g h J → Vertex n g h J × Vertex n g h J :=
  Assemble.edge baseEdge (pins input clauses) pattern

def port {n g h : ℕ} {J : Type*} : Fin n ⊕ Fin g → Vertex n g h J :=
  Sum.elim (fun i ↦ .inl (data i)) (fun _ ↦ .inl (palette 2))

def evalLit {h : ℕ} (word : Fin h → Bool) : Literal h → Bool :=
  Sum.elim (fun (i,b) ↦ if b then !word i else word i) id

def clauseOk {h : ℕ} (word : Fin h → Bool) (clause : Fin 3 → Literal h) : Prop :=
  evalLit word (clause 0) = true ∨ evalLit word (clause 1) = true ∨ evalLit word (clause 2) = true

def Accepts {n g h : ℕ} {J : Type*} (input : Fin n → Fin h)
    (clauses : J → Fin 3 → Literal h) (shade : Fin n → Fin 3) : Prop :=
  (g ≠ 0 → ∀ i, shade i ≠ 2) ∧ ∃ word : Active g → Fin h → Bool,
    (∀ a i, shade i ≠ a.val → word a (input i) = true) ∧
    (∀ a j, clauseOk (word a) (clauses j))

def baseColor {n g h : ℕ} (shade : Fin n → Fin 3) (word : Active g → Fin h → Bool) : Base n g h → Fin 3 :=
  Sum.elim id (Sum.elim shade (fun (a,i,b) ↦ bitColor (if b then !word a i else word a i)))

private theorem literal_color {n g h : ℕ} (shade : Fin n → Fin 3) (word : Active g → Fin h → Bool)
    (a : Active g) (lit : Literal h) :
    baseColor shade word (literalVertex a lit) = bitColor (evalLit (word a) lit) := by
  cases lit <;> rfl

private theorem block_iff {n g h : ℕ} {J : Type*} (input : Fin n → Fin h)
    (clauses : J → Fin 3 → Literal h) (shade : Fin n → Fin 3) (word : Active g → Fin h → Bool) :
    (∀ b, Realizes (pattern b) (fun j ↦ baseColor shade word (pins input clauses b j))) ↔
    (∀ a i, shade i ≠ a.val → word a (input i) = true) ∧
      ∀ a j, clauseOk (word a) (clauses j) := by
  have left (a : Active g) (i : Fin n) :
      Realizes (pattern (Sum.inl (a,i) : Block n g J))
        (fun j ↦ baseColor shade word (pins input clauses (.inl (a,i)) j)) ↔
      (shade i ≠ a.val → word a (input i) = true) := by
    have eq : (fun j ↦ baseColor shade word (pins input clauses (.inl (a,i)) j)) =
        portWord (shade i) (word a (input i)) := by
      funext j
      fin_cases j <;> rfl
    rw [eq]
    change Realizes (portEdges a.val) (portWord (shade i) (word a (input i))) ↔ _
    exact port_test a.val (shade i) (word a (input i))
  have right (a : Active g) (j : J) :
      Realizes (pattern (Sum.inr (a,j) : Block n g J))
        (fun i ↦ baseColor shade word (pins input clauses (.inr (a,j)) i)) ↔
      clauseOk (word a) (clauses j) := by
    have eq : (fun i ↦ baseColor shade word (pins input clauses (.inr (a,j)) i)) =
        clauseWord (evalLit (word a) (clauses j 0)) (evalLit (word a) (clauses j 1))
          (evalLit (word a) (clauses j 2)) := by
      funext i
      fin_cases i <;> first | rfl | exact literal_color shade word a _
    rw [eq]
    change Realizes clauseEdges (clauseWord _ _ _) ↔ _
    exact clause_test (evalLit (word a) (clauses j 0))
      (evalLit (word a) (clauses j 1)) (evalLit (word a) (clauses j 2))
  constructor
  · intro all
    exact ⟨fun a i ↦ (left a i).1 (all (.inl (a,i))), fun a j ↦ (right a j).1 (all (.inr (a,j)))⟩
  · rintro ⟨hPorts,hClauses⟩ (⟨a,i⟩ | ⟨a,j⟩)
    · exact (left a i).2 (hPorts a i)
    · exact (right a j).2 (hClauses a j)

private theorem base_legal {n g h : ℕ} (shade : Fin n → Fin 3) (word : Active g → Fin h → Bool)
    (two : g ≠ 0 → ∀ i, shade i ≠ 2) :
    ∀ e : BaseEdge n g h, baseColor shade word (baseEdge e).1 ≠ baseColor shade word (baseEdge e).2 := by
  rintro (e | (⟨a,i,e⟩ | i))
  · fin_cases e <;> simp [baseEdge, baseColor]
  · fin_cases e
    · exact bit_ne_base _
    · exact bit_ne_base _
    · exact (bit_neg (word a i)).symm
  · exact two i.property i.val

private theorem decode {n g h : ℕ} (shade : Fin n → Fin 3) (col : Base n g h → Fin 3)
    (pal : ∀ a, col (palette a) = a) (atData : ∀ i, col (data i) = shade i)
    (legal : ∀ e : BaseEdge n g h, col (baseEdge e).1 ≠ col (baseEdge e).2) :
    (g ≠ 0 → ∀ i, shade i ≠ 2) ∧ ∃ word : Active g → Fin h → Bool, col = baseColor shade word := by
  have seen (a : Active g) (i : Fin h) (b : Bool) : ∃ w : Bool, bitColor w = col (wire a i b) := by
    apply bit_exists
    cases b
    · have ne : col (wire a i false) ≠ col (palette 2) := legal (.inr (.inl (a,i,0)))
      exact pal 2 ▸ ne
    · have ne : col (wire a i true) ≠ col (palette 2) := legal (.inr (.inl (a,i,1)))
      exact pal 2 ▸ ne
  choose word values using fun a i ↦ seen a i false
  have neg (a : Active g) (i : Fin h) : col (wire a i true) = bitColor (!word a i) := by
    obtain ⟨v,hv⟩ := seen a i true
    have ne : col (wire a i false) ≠ col (wire a i true) := legal (.inr (.inl (a,i,2)))
    rw [← values a i, ← hv] at ne
    rw [← hv, bit_opposite ne.symm]
  refine ⟨?_,word,?_⟩
  · intro active i
    have ne : col (data i) ≠ col (palette 2) := legal (.inr (.inr ⟨i,active⟩))
    rwa [atData, pal] at ne
  · funext v
    rcases v with a | (i | ⟨a,i,b⟩)
    · exact pal a
    · exact atData i
    · cases b
      · exact (values a i).symm
      · exact neg a i

theorem normalized {n g h : ℕ} {J : Type*} (input : Fin n → Fin h)
    (clauses : J → Fin 3 → Literal h) (shade : Fin n → Fin 3) :
    (∃ col : Vertex n g h J → Fin 3,
      (∀ a, col (.inl (palette a)) = a) ∧ (∀ i, col (.inl (data i)) = shade i) ∧
      ∀ e, col ((edge input clauses e).1) ≠ col ((edge input clauses e).2)) ↔
      @Accepts n g h J input clauses shade := by
  constructor
  · rintro ⟨col, hp, hd, he⟩
    let bCol : Base n g h → Fin 3 := fun u ↦ col (.inl u)
    have localFacts := (Assemble.attach_iff baseEdge (pins input clauses) pattern bCol).1
      ⟨col,fun _ ↦ rfl,he⟩
    obtain ⟨ht,word,eq⟩ := decode shade bCol hp hd localFacts.1
    rw [eq] at localFacts
    exact ⟨ht, word, (block_iff input clauses shade word).1 localFacts.2⟩
  · rintro ⟨ht,word,hword⟩
    obtain ⟨col,hBasic,hEdge⟩ := (Assemble.attach_iff baseEdge (pins input clauses) pattern
      (baseColor shade word)).2 ⟨base_legal shade word ht, (block_iff input clauses shade word).2 hword⟩
    exact ⟨col,fun a ↦ hBasic (palette a),fun i ↦ hBasic (data i),hEdge⟩

theorem query_iff {n g h : ℕ} {J : Type*} (input : Fin n → Fin h)
    (clauses : J → Fin 3 → Literal h) (S : Finset (Fin n)) (A : Finset (Fin g)) :
    (∃ (col : Vertex n g h J → Fin 3) (a : Fin 3),
      (∀ e, col ((edge input clauses e).1) ≠ col ((edge input clauses e).2)) ∧
      (∀ i ∈ S, col (port (.inl i)) ≠ a) ∧ (∀ j ∈ A, col (port (.inr j)) ≠ a)) ↔
    ∃ (shade : Fin n → Fin 3) (a : Fin 3), @Accepts n g h J input clauses shade ∧
      (∀ i ∈ S, shade i ≠ a) ∧ (∀ j ∈ A, (2 : Fin 3) ≠ a) := by
  classical
  constructor
  · rintro ⟨col,a,hEdges,hS,hA⟩
    let colors : Fin 3 → Fin 3 := fun i ↦ col (.inl (palette i))
    have h01 : colors 0 ≠ colors 1 := hEdges (.inl (.inl 0))
    have h12 : colors 1 ≠ colors 2 := hEdges (.inl (.inl 1))
    have h20 : colors 2 ≠ colors 0 := hEdges (.inl (.inl 2))
    have hInj : Function.Injective colors := by
      intro i j hi
      fin_cases i <;> fin_cases j <;> grind
    let perm := Equiv.ofBijective colors ⟨hInj,Finite.surjective_of_injective hInj⟩
    let normalizedColor := perm.symm ∘ col
    let shade : Fin n → Fin 3 := fun i ↦ normalizedColor (.inl (data i))
    have normalize (i : Fin 3) : normalizedColor (.inl (palette i)) = i := perm.symm_apply_apply i
    have normEdge (e : Edges n g h J) :
        normalizedColor ((edge input clauses e).1) ≠ normalizedColor ((edge input clauses e).2) :=
      fun eq ↦ hEdges e (perm.symm.injective eq)
    have good := (normalized input clauses shade).1 ⟨normalizedColor,normalize,fun _ ↦ rfl,normEdge⟩
    refine ⟨shade,perm.symm a,good,fun i hi eq ↦ hS i hi (perm.symm.injective eq),fun j hj eq ↦ ?_⟩
    apply hA j hj
    apply perm.symm.injective
    change normalizedColor (.inl (palette 2)) = perm.symm a
    rw [normalize,eq]
  · rintro ⟨shade,a,good,hS,hA⟩
    obtain ⟨col,hPal,hData,hEdges⟩ := (normalized input clauses shade).2 good
    refine ⟨col,a,hEdges,?_,?_⟩
    · intro i hi
      change col (.inl (data i)) ≠ a
      rw [hData]
      exact hS i hi
    · intro j hj
      change col (.inl (palette 2)) ≠ a
      rw [hPal]
      exact hA j hj

open Finset

theorem raw_size (n g h : ℕ) (J : Type*) [Fintype J] :
    Fintype.card (Vertex n g h J) + 4*(2*Fintype.card (Edges n g h J)+(n+g)) ≤
      27 + 241*n + 78*h + 228*Fintype.card J + 4*g := by
  let a := Fintype.card (Active g)
  let j := Fintype.card J
  let b := Fintype.card (Block n g J)
  have activeLe : a ≤ 3 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : Active g → Fin 3) Subtype.val_injective
  have restrictedLe : Fintype.card {_i : Fin n // g ≠ 0} ≤ n := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : {_i : Fin n // g ≠ 0} → Fin n) Subtype.val_injective
  have hBlock : b ≤ 3*(n+j) := by
    change Fintype.card ((Active g × Fin n) ⊕ (Active g × J)) ≤ 3*(n+j)
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    change a*n + a*j ≤ 3*(n+j)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_right _ activeLe
  have hBase : Fintype.card (Base n g h) ≤ 3+n+6*h := by
    simp only [Base,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    change 3+(n+a*(h*2)) ≤ 3+n+6*h
    have t := Nat.mul_le_mul_right (h*2) activeLe
    nlinarith
  have hBaseEdge : Fintype.card (BaseEdge n g h) ≤ 3+9*h+n := by
    simp only [BaseEdge,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    change 3+(a*(h*3)+Fintype.card {_i : Fin n // g ≠ 0}) ≤ 3+9*h+n
    have t := Nat.mul_le_mul_right (h*3) activeLe
    nlinarith
  have hExtra : ∑ i : Block n g J, extra i ≤ 4*b := by
    calc
      _ ≤ ∑ _i : Block n g J, 4 := sum_le_sum (fun i _ ↦ by cases i <;> simp [extra])
      _ = _ := by simp [b,Nat.mul_comm]
  have hPattern : ∑ i : Block n g J, (pattern i).length ≤ 9*b := by
    calc
      _ ≤ ∑ _i : Block n g J, 9 := sum_le_sum (fun i _ ↦ by
        rcases i with (⟨a,_⟩ | _)
        · exact (port_edges_length a.val).trans (by decide)
        · simp [pattern, clauseEdges, List.length])
      _ = _ := by simp [b,Nat.mul_comm]
  change Fintype.card (Assemble.Vertex (Base n g h) (@extra n g J)) +
    4*(2*Fintype.card (Assemble.Edge (BaseEdge n g h) (fun i : Block n g J ↦ (pattern i).length))+(n+g)) ≤ _
  rw [Assemble.vertex_card, Assemble.edge_card]
  change _ ≤ 27+241*n+78*h+228*j+4*g
  omega

end PEqualNP.Outside.L_lib_3296.Raw

namespace PEqualNP.Outside.L_lib_3296.Splitter

open Finset

abbrev Occurrence (E P : Type*) := (E × Bool) ⊕ P
abbrev Wire (V O : Type*) := V ⊕ (O × Fin 4)

private def trunk {V O : Type*} (o : O) : Wire V O := .inr (o, 0)
private def leaf {V O : Type*} (o : O) : Wire V O := .inr (o, 1)
private def leftHelper {V O : Type*} (o : O) : Wire V O := .inr (o, 2)
private def rightHelper {V O : Type*} (o : O) : Wire V O := .inr (o, 3)

section Comb

variable {V O : Type*} [Fintype O] [DecidableEq V]

private noncomputable def indices (f : O → V) (v : V) :
    {o // f o = v} ≃ Fin (Fintype.card {o // f o = v}) := Fintype.equivFin _

private noncomputable def rank (f : O → V) (o : O) : ℕ :=
  (indices f (f o) ⟨o,rfl⟩).val

private theorem rank_lt (f : O → V) (o : O) : rank f o < Fintype.card {q // f q = f o} :=
  (indices f (f o) ⟨o,rfl⟩).isLt

private theorem rank_at (f : O → V) (o : O) (v : V) (h : f o = v) :
    rank f o = (indices f v ⟨o,h⟩).val := by
  subst v
  rfl

private theorem rank_inj (f : O → V) {a b : O} (h : f a = f b)
    (r : rank f a = rank f b) : a = b := by
  rw [rank_at f a (f b) h, rank_at f b (f b) rfl] at r
  exact congrArg Subtype.val ((indices f (f b)).injective (Fin.ext r))

private noncomputable def prev (f : O → V) (o : O) : Wire V O :=
  if h : 0 < rank f o then
    trunk ((indices f (f o)).symm ⟨rank f o - 1, by have := rank_lt f o; omega⟩).val
  else .inl (f o)

private theorem prev_spec (f : O → V) (o : O) :
    (prev f o = .inl (f o) ∧ rank f o = 0) ∨
      ∃ a, prev f o = trunk a ∧ f a = f o ∧ rank f a + 1 = rank f o := by
  unfold prev
  split
  · rename_i pos
    let k : Fin (Fintype.card {a // f a = f o}) :=
      ⟨rank f o - 1, by have := rank_lt f o; omega⟩
    let a := (indices f (f o)).symm k
    have step : rank f a.val = k.val := by
      rw [rank_at f a.val (f o) a.property]
      exact congrArg Fin.val ((indices f (f o)).apply_symm_apply k)
    exact Or.inr ⟨a.val, rfl, a.property, by
      change _ = rank f o - 1 at step
      omega⟩
  · rename_i no
    exact Or.inl ⟨rfl, by omega⟩

private theorem prev_inj (f : O → V) : Function.Injective (prev f) := by
  intro a b h
  rcases prev_spec f a with ⟨ha,ra⟩ | ⟨u,ha,ca,ra⟩ <;>
    rcases prev_spec f b with ⟨hb,rb⟩ | ⟨v,hb,cb,rb⟩ <;>
    rw [ha,hb] at h
  · exact rank_inj f (Sum.inl.inj h) (ra.trans rb.symm)
  · contradiction
  · contradiction
  · have eq : u = v := by simpa [trunk] using h
    subst v
    exact rank_inj f (ca.symm.trans cb) (ra.symm.trans rb)

end Comb

section Anatomy

variable {V O : Type*} [Fintype O] [DecidableEq V] [DecidableEq O]

private def helpers (o : O) : Finset (Wire V O) := {leftHelper o, rightHelper o}

private noncomputable def anchors (f : O → V) (o : O) : Finset (Wire V O) :=
  {prev f o, trunk o, leaf o}

private noncomputable def successors (f : O → V) (u : Wire V O) : Finset (Wire V O) :=
  if h : ∃ o, prev f o = u then helpers h.choose else ∅

private theorem successor_mem (f : O → V) (o : O) {y : Wire V O} (hy : y ∈ helpers o) :
    y ∈ successors f (prev f o) := by
  have existsPrev : ∃ a : O, prev f a = prev f o := ⟨o,rfl⟩
  have same : existsPrev.choose = o := prev_inj f existsPrev.choose_spec
  unfold successors
  rw [dite_eq_left existsPrev, same]
  exact hy

omit [Fintype O] in
private theorem helpers_card (o : O) : (helpers (V := V) o).card ≤ 2 := by
  unfold helpers
  exact (card_insert_le _ _).trans (by simp)

private theorem anchors_card (f : O → V) (o : O) : (anchors f o).card ≤ 3 := by
  unfold anchors
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

private theorem successors_card (f : O → V) (u : Wire V O) : (successors f u).card ≤ 2 := by
  unfold successors
  split
  · exact helpers_card _
  · simp

private theorem anchor_ne_helper (f : O → V) (o : O) {x : Wire V O}
    (ha : x ∈ anchors f o) (hh : x ∈ helpers o) : False := by
  simp only [anchors, helpers, mem_insert, mem_singleton] at ha hh
  rcases ha with rfl | rfl | rfl
  · rcases prev_spec f o with ⟨ev,_⟩ | ⟨a,ev,_,_⟩
    · rw [ev] at hh
      simp [leftHelper,rightHelper] at hh
    · rw [ev] at hh
      simp [trunk,leftHelper,rightHelper] at hh
  · simp [trunk,leftHelper,rightHelper] at hh
  · simp [leaf,leftHelper,rightHelper] at hh

end Anatomy

section Graph

variable {V E P : Type*} [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]

private def owner (edge : E → V × V) (port : P → V) : Occurrence E P → V
  | .inl (e,b) => if b then (edge e).2 else (edge e).1
  | .inr p => port p

private def portWire (p : P) : Wire V (Occurrence E P) := leaf (.inr p)

private noncomputable def other : Occurrence E P → Finset (Wire V (Occurrence E P))
  | .inl (e,b) => {leaf (.inl (e,!b))}
  | .inr _ => ∅

private noncomputable def envelope (f : Occurrence E P → V) :
    Wire V (Occurrence E P) → Finset (Wire V (Occurrence E P))
  | .inl v => successors f (.inl v)
  | .inr (o,j) =>
    if j = 0 then helpers o ∪ successors f (trunk o)
    else if j = 1 then helpers o ∪ other o
    else if j = 2 then insert (rightHelper o) (anchors f o)
    else insert (leftHelper o) (anchors f o)

private theorem envelope_trunk (f : Occurrence E P → V) (o : Occurrence E P) :
    envelope f (trunk o) = helpers o ∪ successors f (trunk o) := by simp [envelope,trunk]

private theorem envelope_leaf (f : Occurrence E P → V) (o : Occurrence E P) :
    envelope f (leaf o) = helpers o ∪ other o := by simp [envelope,leaf]

private theorem envelope_left (f : Occurrence E P → V) (o : Occurrence E P) :
    envelope f (leftHelper o) = insert (rightHelper o) (anchors f o) := by
  simp [envelope,leftHelper]

private theorem envelope_right (f : Occurrence E P → V) (o : Occurrence E P) :
    envelope f (rightHelper o) = insert (leftHelper o) (anchors f o) := by
  simp [envelope,rightHelper]

private theorem adj_forward (f : Occurrence E P → V) (o : Occurrence E P)
    {x y : Wire V (Occurrence E P)} (hx : x ∈ anchors f o) (hy : y ∈ helpers o) :
    y ∈ envelope f x := by
  simp only [anchors,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · have h := successor_mem f o hy
    rcases prev_spec f o with ⟨eq,_⟩ | ⟨a,eq,_,_⟩
    · rw [eq] at h ⊢
      exact h
    · rw [eq] at h ⊢
      rw [envelope_trunk]
      exact mem_union_right _ h
  · rw [envelope_trunk]
    exact mem_union_left _ hy
  · rw [envelope_leaf]
    exact mem_union_left _ hy

private theorem adj_reverse (f : Occurrence E P → V) (o : Occurrence E P)
    {x y : Wire V (Occurrence E P)} (hx : x ∈ helpers o) (hy : y ∈ anchors f o) :
    y ∈ envelope f x := by
  simp only [helpers, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [envelope_left]; exact mem_insert_of_mem hy
  · rw [envelope_right]; exact mem_insert_of_mem hy

private noncomputable def Adj (f : Occurrence E P → V) (x y : Wire V (Occurrence E P)) : Prop :=
  (∃ o, x ∈ anchors f o ∧ y ∈ helpers o) ∨
  (∃ o, x ∈ helpers o ∧ y ∈ anchors f o) ∨
  (∃ o, x = leftHelper o ∧ y = rightHelper o) ∨
  (∃ o, x = rightHelper o ∧ y = leftHelper o) ∨
  ∃ (e : E) (b : Bool), x = leaf (.inl (e,b)) ∧ y = leaf (.inl (e,!b))

private noncomputable def graph (f : Occurrence E P → V) :
    SimpleGraph (Wire V (Occurrence E P)) where
  Adj := Adj f
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨e,b,hx,hy⟩
    · exact Or.inr (Or.inl ⟨o,hy,hx⟩)
    · exact Or.inl ⟨o,hy,hx⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨o,hy,hx⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨o,hy,hx⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e,!b,hy,by simpa using hx⟩)))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨e,b,hx,hy⟩
    · exact anchor_ne_helper f o hx hy
    · exact anchor_ne_helper f o hy hx
    · have h := hx.symm.trans hy
      simp [leftHelper,rightHelper] at h
    · have h := hy.symm.trans hx
      simp [leftHelper,rightHelper] at h
    · have h := hx.symm.trans hy
      cases b <;> simp [leaf] at h⟩

private theorem adj_mem_envelope (f : Occurrence E P → V)
    {x y : Wire V (Occurrence E P)} (h : (graph f).Adj x y) : y ∈ envelope f x := by
  rcases h with ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,rfl,rfl⟩ | ⟨o,rfl,rfl⟩ | ⟨e,b,rfl,rfl⟩
  · exact adj_forward f o hx hy
  · exact adj_reverse f o hx hy
  · simp [envelope_left]
  · simp [envelope_right]
  · rw [envelope_leaf]; simp [other]

private noncomputable def reserved (u : Wire V (Occurrence E P)) : ℕ :=
  if ∃ p : P, portWire p = u then 1 else 0

private theorem envelope_total (f : Occurrence E P → V) (u : Wire V (Occurrence E P)) :
    (envelope f u).card + reserved u ≤ 4 := by
  cases u with
  | inl v =>
    have h := successors_card f (.inl v)
    simpa [envelope,reserved,portWire,leaf] using h.trans (by decide : (2:ℕ) ≤ 4)
  | inr u =>
    obtain ⟨o,j⟩ := u
    fin_cases j
    · change (envelope f (trunk o)).card + reserved (trunk o) ≤ 4
      rw [envelope_trunk]
      have hc := card_union_le (helpers (V := V) o) (successors f (trunk o))
      have ha := helpers_card (V := V) o
      have hb := successors_card f (trunk o)
      have hr : reserved (trunk (V := V) o) = 0 := by simp [reserved,portWire,leaf,trunk]
      rw [hr]
      omega
    · change (envelope f (leaf o)).card + reserved (leaf o) ≤ 4
      rw [envelope_leaf]
      have hc := card_union_le (helpers (V := V) o) (other o)
      have ha := helpers_card (V := V) o
      have hb : (other (V := V) o).card ≤ 1 := by cases o <;> simp [other]
      have hr : reserved (leaf (V := V) o) ≤ 1 := by unfold reserved; split <;> decide
      omega
    · change (envelope f (leftHelper o)).card + reserved (leftHelper o) ≤ 4
      rw [envelope_left]
      have hc := card_insert_le (rightHelper o) (anchors f o)
      have ha := anchors_card f o
      have hr : reserved (leftHelper (V := V) o) = 0 := by simp [reserved,portWire,leaf,leftHelper]
      rw [hr]
      omega
    · change (envelope f (rightHelper o)).card + reserved (rightHelper o) ≤ 4
      rw [envelope_right]
      have hc := card_insert_le (leftHelper o) (anchors f o)
      have ha := anchors_card f o
      have hr : reserved (rightHelper (V := V) o) = 0 := by simp [reserved,portWire,leaf,rightHelper]
      rw [hr]
      omega

end Graph

section Coloring

variable {V E P : Type*} [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P]

private theorem shared_color : ∀ (a b c d : Fin 3), a ≠ b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide

private theorem same_anchor_color (f : Occurrence E P → V)
    (c : Wire V (Occurrence E P) → Fin 3)
    (ok : ∀ x y, (graph f).Adj x y → c x ≠ c y)
    (o : Occurrence E P) {x y : Wire V (Occurrence E P)}
    (hx : x ∈ anchors f o) (hy : y ∈ anchors f o) : c x = c y := by
  have left : leftHelper o ∈ (helpers o : Finset (Wire V (Occurrence E P))) := by simp [helpers]
  have right : rightHelper o ∈ (helpers o : Finset (Wire V (Occurrence E P))) := by simp [helpers]
  apply shared_color (c (leftHelper o)) (c (rightHelper o))
  · exact ok _ _ (Or.inr (Or.inr (Or.inl ⟨o,rfl,rfl⟩)))
  · exact ok _ _ (Or.inl ⟨o,hx,left⟩)
  · exact ok _ _ (Or.inl ⟨o,hx,right⟩)
  · exact ok _ _ (Or.inl ⟨o,hy,left⟩)
  · exact ok _ _ (Or.inl ⟨o,hy,right⟩)

private theorem leaf_color (f : Occurrence E P → V)
    (c : Wire V (Occurrence E P) → Fin 3)
    (ok : ∀ x y, (graph f).Adj x y → c x ≠ c y) (o : Occurrence E P) :
    c (leaf o) = c (.inl (f o)) := by
  have descendants (n : ℕ) : ∀ a : Occurrence E P, rank f a = n →
      c (trunk a) = c (.inl (f a)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a hn
      have hx : trunk a ∈ anchors f a := by simp [anchors]
      have hy : prev f a ∈ anchors f a := by simp [anchors]
      rw [same_anchor_color f c ok a hx hy]
      rcases prev_spec f a with ⟨e,_⟩ | ⟨b,e,eq,rankB⟩
      · rw [e]
      · rw [e, ih (rank f b) (by omega) b rfl, eq]
  have hx : leaf o ∈ anchors f o := by simp [anchors]
  have hy : trunk o ∈ anchors f o := by simp [anchors]
  exact (same_anchor_color f c ok o hx hy).trans (descendants _ o rfl)

private def spread (f : Occurrence E P → V) (old : V → Fin 3) :
    Wire V (Occurrence E P) → Fin 3
  | .inl v => old v
  | .inr (o,j) => if j = 2 then old (f o) + 1 else if j = 3 then old (f o) + 2 else old (f o)

omit [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P] in
private theorem spread_leaf (f : Occurrence E P → V) (old : V → Fin 3) (o : Occurrence E P) :
    spread f old (leaf o) = old (f o) := by simp [spread,leaf]

omit [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P] in
private theorem spread_trunk (f : Occurrence E P → V) (old : V → Fin 3) (o : Occurrence E P) :
    spread f old (trunk o) = old (f o) := by simp [spread,trunk]

omit [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P] in
private theorem spread_left (f : Occurrence E P → V) (old : V → Fin 3) (o : Occurrence E P) :
    spread f old (leftHelper o) = old (f o) + 1 := by simp [spread,leftHelper]

omit [Fintype E] [Fintype P] [DecidableEq V] [DecidableEq E] [DecidableEq P] in
private theorem spread_right (f : Occurrence E P → V) (old : V → Fin 3) (o : Occurrence E P) :
    spread f old (rightHelper o) = old (f o) + 2 := by simp [spread,rightHelper]

private theorem spread_anchor (f : Occurrence E P → V) (old : V → Fin 3) (o : Occurrence E P)
    {x : Wire V (Occurrence E P)} (hx : x ∈ anchors f o) : spread f old x = old (f o) := by
  simp only [anchors,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · rcases prev_spec f o with ⟨ev,_⟩ | ⟨j,ev,ej,_⟩
    · rw [ev]; rfl
    · rw [ev,spread_trunk,ej]
  · exact spread_trunk f old o
  · exact spread_leaf f old o

private theorem rotation : ∀ (a : Fin 3), a ≠ a+1 ∧ a ≠ a+2 ∧ a+1 ≠ a+2 := by decide

private theorem distinct_spread (f : Occurrence E P → V) (old : V → Fin 3)
    (o : Occurrence E P) {x y : Wire V (Occurrence E P)}
    (hx : x ∈ anchors f o) (hy : y ∈ helpers o) : spread f old x ≠ spread f old y := by
  rw [spread_anchor f old o hx]
  simp only [helpers,mem_insert,mem_singleton] at hy
  rcases hy with rfl | rfl
  · rw [spread_left]; exact (rotation _).1
  · rw [spread_right]; exact (rotation _).2.1

private theorem spread_proper (edge : E → V × V) (port : P → V) (old : V → Fin 3)
    (ok : ∀ e, old (edge e).1 ≠ old (edge e).2) :
    ∀ x y, (graph (owner edge port)).Adj x y →
      spread (owner edge port) old x ≠ spread (owner edge port) old y := by
  intro x y h
  change Adj (owner edge port) x y at h
  rcases h with ⟨o,hx,hy⟩ | ⟨o,hx,hy⟩ | ⟨o,rfl,rfl⟩ | ⟨o,rfl,rfl⟩ | ⟨e,b,rfl,rfl⟩
  · exact distinct_spread _ _ _ hx hy
  · exact (distinct_spread _ _ _ hy hx).symm
  · rw [spread_left,spread_right]; exact (rotation _).2.2
  · rw [spread_left,spread_right]; exact (rotation _).2.2.symm
  · rw [spread_leaf,spread_leaf]
    cases b
    · simpa [owner] using ok e
    · simpa [owner] using (ok e).symm

end Coloring

open scoped Classical in
theorem split {V E P : Type*} [Fintype V] [Fintype E] [Fintype P]
    (edge : E → V × V) (port : P → V) :
    ∃ v ≤ Fintype.card V + 4 * (2 * Fintype.card E + Fintype.card P),
      ∃ (G : SimpleGraph (Fin v)) (q : P → Fin v), Function.Injective q ∧
        (∀ u, ((Finset.univ : Finset (Fin v)).filter (fun j ↦ G.Adj u j)).card +
          (if ∃ i, q i = u then 1 else 0) ≤ 4) ∧
        ∀ colors : P → Fin 3,
          (∃ old : V → Fin 3, (∀ e, old (edge e).1 ≠ old (edge e).2) ∧
            (∀ i, old (port i) = colors i)) ↔
          ∃ new : Fin v → Fin 3, (∀ u w, G.Adj u w → new u ≠ new w) ∧
            ∀ i, new (q i) = colors i := by
  classical
  let O := Occurrence E P
  let W := Wire V O
  let f := owner edge port
  let v := Fintype.card W
  let reindex : W ≃ Fin v := Fintype.equivFin W
  let G : SimpleGraph (Fin v) := (graph f).comap reindex.symm
  let q (i : P) := reindex (portWire i)
  have size : v = Fintype.card V + 4 * (2 * Fintype.card E + Fintype.card P) := by
    simp [v,W,O,Occurrence,Fintype.card_sum,Fintype.card_prod]
    omega
  refine ⟨v,size.le,G,q,?_,?_,?_⟩
  · intro i j h
    have e := reindex.injective h
    change (Sum.inr ((Sum.inr i : O), (1 : Fin 4)) : W) = Sum.inr (Sum.inr j, 1) at e
    exact Sum.inr.inj (congrArg Prod.fst (Sum.inr.inj e))
  · intro u
    have small (pred : DecidablePred (G.Adj u)) :
        (@Finset.filter _ (G.Adj u) pred univ).card ≤ (envelope f (reindex.symm u)).card := by
      have cover : @Finset.filter _ (G.Adj u) pred univ ⊆
          (envelope f (reindex.symm u)).map reindex.toEmbedding := by
        intro j hj
        have h : (graph f).Adj (reindex.symm u) (reindex.symm j) :=
          ((@mem_filter _ (G.Adj u) pred _ _).1 hj).2
        exact mem_map.2 ⟨reindex.symm j, adj_mem_envelope f h, reindex.apply_symm_apply j⟩
      simpa only [card_map] using card_le_card cover
    have same : (∃ i, q i = u) ↔ ∃ i : P, portWire i = reindex.symm u := by
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨i, by rw [← hi]; simp [q]⟩
      · rintro ⟨i,hi⟩
        exact ⟨i, by simp [q,hi]⟩
    have total := envelope_total f (reindex.symm u)
    have mark (pred : Decidable (∃ i, q i = u)) :
        (envelope f (reindex.symm u)).card + @ite ℕ (∃ i, q i = u) pred 1 0 ≤ 4 := by
      unfold reserved at total
      by_cases h : ∃ i, q i = u
      · rw [ite_eq_left (same.mp h)] at total
        rwa [@ite_eq_left _ pred h ℕ 1 0]
      · rw [ite_eq_right (same.not.mp h)] at total
        rwa [@ite_eq_right _ pred h ℕ 1 0]
    exact (Nat.add_le_add_right (small _) _).trans (mark _)
  · intro colors
    constructor
    · rintro ⟨old,ok,values⟩
      refine ⟨fun u ↦ spread f old (reindex.symm u), fun x y h ↦
        spread_proper edge port old ok _ _ h, fun i ↦ ?_⟩
      change spread f old (reindex.symm (q i)) = colors i
      rw [show reindex.symm (q i) = portWire i by simp [q],portWire,spread_leaf]
      exact values i
    · rintro ⟨new,ok,values⟩
      let c (x : W) := new (reindex x)
      have cOK (x y : W) (h : (graph f).Adj x y) : c x ≠ c y := by
        apply ok
        change (graph f).Adj (reindex.symm (reindex x)) (reindex.symm (reindex y))
        simpa using h
      let old (u : V) := c (.inl u)
      refine ⟨old,?_ ,?_⟩
      · intro e
        have h : (graph f).Adj (leaf (.inl (e,false))) (leaf (.inl (e,true))) :=
          Or.inr (Or.inr (Or.inr (Or.inr ⟨e,false,rfl,rfl⟩)))
        have e₁ := leaf_color f c cOK (.inl (e,false))
        have e₂ := leaf_color f c cOK (.inl (e,true))
        have different := cOK _ _ h
        rw [e₁,e₂] at different
        exact different
      · intro i
        have eq := leaf_color f c cOK (.inr i)
        exact eq.symm.trans (values i)

end PEqualNP.Outside.L_lib_3296.Splitter

namespace PEqualNP.Outside.L_lib_3296.Result

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_lib_3296.Verifier
open scoped Classical

abbrev Fits {n : ℕ} (f : Finset (Fin n) → Prop) (g v d : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (G : SimpleGraph (Fin v)) (p : Fin n ⊕ Fin g → Fin v),
    Function.Injective p ∧ (∀ u, (Finset.univ.filter (fun j ↦ G.Adj u j)).card +
      (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
    ∀ (S : Finset (Fin n)) (A : Finset (Fin g)),
      (A ≠ Finset.univ ∨ f S) ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
        (∀ i j, G.Adj i j → col i ≠ col j) ∧
        (∀ i ∈ S, col (p (Sum.inl i)) ≠ a) ∧ (∀ j ∈ A, col (p (Sum.inr j)) ≠ a)

abbrev Verified {n : ℕ} (f : Finset (Fin n) → Prop) (k : ℕ) : Prop :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∃ (w : ℕ) (C : Circuit), FanInTwo C ∧ ReadsBack (n+w) C ∧ C.output < n+w+C.size ∧
    n+w+C.size ≤ k ∧ ∀ S, f S ↔ ∃ y : Fin w → Bool,
      C.eval (List.ofFn (fun i : Fin n ↦ decide (i ∈ S)) ++ List.ofFn y) = true

private theorem membershipTape {n : ℕ} (S : Finset (Fin n)) :
    (List.ofFn (fun i : Fin n ↦ @decide (i ∈ S) (Classical.propDecidable _))) =
      List.ofFn (fun i : Fin n ↦ decide (i ∈ S)) := by
  congr 1
  funext i
  exact congrArg (fun d : Decidable (i ∈ S) ↦ @decide (i ∈ S) d) (Subsingleton.elim _ _)

private theorem some_verifier {n : ℕ} (f : Finset (Fin n) → Prop) : ∃ k, Verified f k := by
  obtain ⟨C, hFan, hBack, hOut, hEval⟩ := AnyVerifier.any n f
  refine ⟨n+C.size, 0, C, hFan, by simpa using hBack, by simpa using hOut, by simp, ?_⟩
  intro S
  constructor
  · intro h
    refine ⟨Fin.elim0, ?_⟩
    have hAns := (hEval S).1 h
    rw [← membershipTape] at hAns
    simpa using hAns
  · rintro ⟨y,hy⟩
    apply (hEval S).2
    rw [membershipTape] at hy
    simpa using hy

private theorem literal_same {N : ℕ} (r : Fin N → Bool) (lit : Raw.Literal N) :
    Raw.evalLit r lit = Model.exportedValue r lit := by
  rcases lit with ⟨i,b⟩ | b <;> rfl

private theorem clause_bridge {N : ℕ} (r : Fin N → Bool) (c : Clause N) :
    Raw.clauseOk r (Model.exportClause c) ↔ Sat r c := by
  simp only [Raw.clauseOk, literal_same, Model.sat_exportClause]
  constructor
  · rintro (h | h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

private theorem query_after_split {V E : Type*} {n g v : ℕ}
    (edge : E → V × V) (p : Fin n ⊕ Fin g → V) (G : SimpleGraph (Fin v))
    (q : Fin n ⊕ Fin g → Fin v)
    (same : ∀ colors : Fin n ⊕ Fin g → Fin 3,
      (∃ old : V → Fin 3, (∀ e, old (edge e).1 ≠ old (edge e).2) ∧
        (∀ i, old (p i) = colors i)) ↔
      ∃ new : Fin v → Fin 3, (∀ u w, G.Adj u w → new u ≠ new w) ∧
        ∀ i, new (q i) = colors i)
    (S : Finset (Fin n)) (A : Finset (Fin g)) :
    (∃ (col : V → Fin 3) (a : Fin 3),
      (∀ e, col (edge e).1 ≠ col (edge e).2) ∧
      (∀ i ∈ S, col (p (.inl i)) ≠ a) ∧ (∀ j ∈ A, col (p (.inr j)) ≠ a)) ↔
    (∃ (col : Fin v → Fin 3) (a : Fin 3),
      (∀ i j, G.Adj i j → col i ≠ col j) ∧
      (∀ i ∈ S, col (q (.inl i)) ≠ a) ∧ (∀ j ∈ A, col (q (.inr j)) ≠ a)) := by
  constructor
  · rintro ⟨col,a,edges,inS,inA⟩
    obtain ⟨new,proper,agrees⟩ := (same (col ∘ p)).1 ⟨col,edges,fun _ ↦ rfl⟩
    exact ⟨new,a,proper,fun i hi ↦ by rw [agrees]; exact inS i hi,
      fun i hi ↦ by rw [agrees]; exact inA i hi⟩
  · rintro ⟨col,a,proper,inS,inA⟩
    obtain ⟨old,edges,agrees⟩ := (same (col ∘ q)).2 ⟨col,proper,fun _ ↦ rfl⟩
    exact ⟨old,a,edges,fun i hi ↦ by rw [agrees]; exact inS i hi,
      fun i hi ↦ by rw [agrees]; exact inA i hi⟩

theorem construct {n g k : ℕ} {f : Finset (Fin n) → Prop} (hEmpty : f ∅)
    (hDown : ∀ S T, S ⊆ T → f T → f S) (hg : g ≤ 1) (hVerify : Verified f k)
    (hCr : Partition.Criterion f g) : ∃ v ≤ 2500*(k+1), Fits f g v 4 := by
  classical
  obtain ⟨w,C,hFan,hBack,hOut,hSize,hEval⟩ := hVerify
  have hEval' (S : Finset (Fin n)) : f S ↔ ∃ y : Fin w → Bool,
      C.eval (List.ofFn (fun i : Fin n ↦ decide (i ∈ S)) ++ List.ofFn y) = true := by
    have h := hEval S
    rw [membershipTape] at h
    exact h
  let input := Model.publicWire (n := n) w C.size
  let cls := fun j : Index C ↦ Model.exportClause (clause (n+w) C hOut j)
  let E := Raw.edge (n := n) (g := g) input cls
  let p := Raw.port (n := n) (g := g) (h := n+w+C.size) (J := Index C)
  obtain ⟨v,hv,G,q,hq,hDeg,hSame⟩ := Splitter.split E p
  have hBound : Fintype.card (Raw.Vertex n g (n+w+C.size) (Index C)) +
      4*(2*Fintype.card (Raw.Edges n g (n+w+C.size) (Index C)) +
        Fintype.card (Fin n ⊕ Fin g)) ≤ 2500*(k+1) := by
    rw [show Fintype.card (Fin n ⊕ Fin g) = n+g by simp]
    refine (Raw.raw_size n g (n+w+C.size) (Index C)).trans ?_
    rw [index_card]
    omega
  have hDegree (u : Fin v) :
      (Finset.univ.filter (fun j ↦ G.Adj u j)).card +
        @ite ℕ (∃ i, q i = u) (Classical.propDecidable _) 1 0 ≤ 4 := by
    by_cases hu : ∃ i, q i = u <;> simpa [hu] using hDeg u
  refine ⟨v, hv.trans hBound, G, q, hq, hDegree, ?_⟩
  intro S A
  have hs : ∀ sh : Fin n → Fin 3, Raw.Accepts (g := g) input cls sh ↔
      (g ≠ 0 → ∀ i, sh i ≠ 2) ∧ ∀ b : Fin 3, (g = 0 ∨ b ≠ 2) → f (Partition.other sh b) := by
    intro sh
    have tests (b : Raw.Active g) := Model.forced_iff C hBack hOut hFan f hDown hEval'
      (Partition.other sh b.val)
    constructor
    · rintro ⟨ht, words, hPort, hClause⟩
      refine ⟨ht, fun b hB ↦ (tests ⟨b,hB⟩).2 ⟨words ⟨b,hB⟩, ?_, ?_⟩⟩
      · intro i hi
        exact hPort ⟨b,hB⟩ i (Partition.mem_other.mp hi)
      · intro j
        exact (clause_bridge _ _).1 (hClause ⟨b,hB⟩ j)
    · rintro ⟨ht,hf⟩
      have data (b : Raw.Active g) := (tests b).1 (hf b.val b.property)
      choose words words_ok using data
      refine ⟨ht,words, ?_, ?_⟩
      · intro b i hi
        exact (words_ok b).1 i (Partition.mem_other.mpr hi)
      · intro b j
        exact (clause_bridge _ _).2 ((words_ok b).2 j)
  have ag : Shading.Shaded f S A ↔ ∃ (sh : Fin n → Fin 3) (a : Fin 3),
      Raw.Accepts (g := g) input cls sh ∧ (∀ i ∈ S, sh i ≠ a) ∧
        (∀ j ∈ A, (2 : Fin 3) ≠ a) := by
    constructor
    · rintro ⟨sh,a,h₂,hAccept,hData,hControl⟩
      exact ⟨sh,a,(hs sh).2 ⟨h₂,hAccept⟩,hData,hControl⟩
    · rintro ⟨sh,a,hAccept,hData,hControl⟩
      exact ⟨sh,a,((hs sh).1 hAccept).1,((hs sh).1 hAccept).2,hData,hControl⟩
  exact (Shading.shaded_iff hEmpty hDown hg hCr S A).trans
    (ag.trans ((Raw.query_iff input cls S A).symm.trans
      (query_after_split E p G q hSame S A)))

theorem result {n : ℕ} (f : Finset (Fin n) → Prop) (hEmpty : f ∅)
    (hDown : ∀ S T, S ⊆ T → f T → f S) (g : ℕ) (hg : g ≤ 1) :
    ((∃ v d, Fits f g v d) ↔ Partition.Criterion f g) ∧
    (∀ k, Verified f k → Partition.Criterion f g → ∃ v ≤ 2500*(k+1), Fits f g v 4) := by
  refine ⟨⟨?_, ?_⟩,fun k hV hCr ↦ construct hEmpty hDown hg hV hCr⟩
  · rintro ⟨v,d,G,p,_,_,h⟩
    exact Necessity.necessary hg G p h
  · intro hCr
    obtain ⟨k,hV⟩ := some_verifier f
    obtain ⟨v,_,hv⟩ := construct hEmpty hDown hg hV hCr
    exact ⟨v,4,hv⟩

end PEqualNP.Outside.L_lib_3296.Result

open PEqualNP.Outside.L_lib_3296 in
theorem PEqualNP.Outside.L_lib_3296 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∃ c : Nat, 0 < c ∧ ∀ (n : Nat) (f : Finset (Fin n) → Prop),
  f ∅ → (∀ S T, S ⊆ T → f T → f S) →
  let maximal := fun S => f S ∧ ∀ T, S ⊆ T → f T → T = S
  let verifier := fun (k : Nat) =>
    ∃ (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+w) C ∧
      C.output < n+w+C.size ∧ n+w+C.size ≤ k ∧ ∀ S, f S ↔ ∃ y : Fin w → Bool,
        C.eval ((List.ofFn (fun i : Fin n => decide (i ∈ S))) ++ List.ofFn y) = true
  let fits := fun (g v d : Nat) =>
    ∃ (G : SimpleGraph (Fin v)) (p : Fin n ⊕ Fin g → Fin v),
      Function.Injective p ∧ (∀ u, (Finset.univ.filter (fun j => G.Adj u j)).card +
        (if ∃ i, p i = u then 1 else 0) ≤ d) ∧
      ∀ (S : Finset (Fin n)) (A : Finset (Fin g)),
        (A ≠ Finset.univ ∨ f S) ↔ ∃ (col : Fin v → Fin 3) (a : Fin 3),
          (∀ i j, G.Adj i j → col i ≠ col j) ∧
          (∀ i ∈ S, col (p (Sum.inl i)) ≠ a) ∧ (∀ j ∈ A, col (p (Sum.inr j)) ≠ a)
  ∀ g : Nat, g ≤ 1 →
    let criterion := if g = 0 then
      ∀ S, maximal S → ∃ X ⊆ S, f (Sᶜ ∪ X) ∧ f Xᶜ
      else ∀ S, maximal S → f Sᶜ
    ((∃ v d, fits g v d) ↔ criterion) ∧
    (∀ k, verifier k → criterion → ∃ v ≤ c*(k+1), fits g v 4)) := by
  refine ⟨2500, by decide, ?_⟩
  intro n f hEmpty hDown
  dsimp only
  intro g hG
  have proof := Result.result f hEmpty hDown g hG
  unfold Result.Fits Result.Verified Partition.Criterion at proof

  convert proof using 20
