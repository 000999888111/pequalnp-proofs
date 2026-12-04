import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_422_aux

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl


def active (g : Gate) : List Nat :=
  GateOp.casesOn (motive := fun _ => List Nat) g.op g.inputs g.inputs (g.inputs.take 1)
    (fun _ => g.inputs) g.inputs

def val (g : Gate) (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)

theorem val_congr (g : Gate) (x z : List Bool)
    (h : ∀ i ∈ active g, x.getD i false = z.getD i false) : val g x = val g z := by
  rcases g with ⟨op, l⟩
  cases op <;> unfold val <;> try (congr 1; apply List.map_congr_left; exact h)
  cases l with
  | nil => rfl
  | cons i l =>
    have hi := h i (by simp [active])
    simpa [val, GateOp.eval] using congrArg Bool.not hi

theorem agree (gs : List Gate) (x z : List Bool) (y : Nat) (hlen : x.length = z.length)
    (hin : ∀ i, i ≠ y → x.getD i false = z.getD i false)
    (hg : ∀ (A : List Gate) (g : Gate) (B : List Gate), gs = A ++ g :: B →
      y ∈ active g → val g (W A x) = val g (W A z)) :
    ∀ i, i ≠ y → (W gs x).getD i false = (W gs z).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => exact hin
  | append_singleton gs g ih =>
    have pre := ih (fun A a B he hm => hg A a (B ++ [g])
      (by rw [he]; simp) hm)
    intro i hiy
    rcases lt_trichotomy i (x.length + gs.length) with he | he | he
    · rw [W_getD_prefix _ _ _ _ he, W_getD_prefix _ _ _ _ (by omega)]
      exact pre i hiy
    · rw [he, W_last, hlen, W_last]
      by_cases hy : y ∈ active g
      · exact hg gs g [] rfl hy
      · exact val_congr _ _ _ (fun a ha => pre a (fun e => hy (e ▸ ha)))
    · rw [W_beyond _ _ _ (by simp; omega), W_beyond _ _ _ (by simp; omega)]

theorem upd {n : Nat} (x : Fin n → Bool) (y : Fin n) (b : Bool) (i : Nat) (hi : i ≠ y.val) :
    (List.ofFn (Function.update x y b)).getD i false = (List.ofFn x).getD i false := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h, Function.update_of_ne, Fin.ext_iff, hi]
  · simp [List.getD_eq_getElem?_getD, h]

theorem read_idx {gs A B : List Gate} {g : Gate} (he : gs = A ++ g :: B) :
    (g, A.length) ∈ gs.zipIdx := by
  subst gs
  simp [List.zipIdx_append]


theorem gate_split {gs : List Gate} {j : Nat} {g : Gate} (h : gs[j]? = some g) :
    ∃ A B, gs = A ++ g :: B ∧ A.length = j := by
  induction gs generalizing j with
  | nil => simp at h
  | cons a gs ih =>
    cases j with
    | zero =>
      simp at h
      exact ⟨[], gs, by simp [h], rfl⟩
    | succ j =>
      obtain ⟨A, B, he, hl⟩ := ih (by simpa using h : gs[j]? = some g)
      exact ⟨a :: A, B, by simp [he], by simp [hl]⟩

theorem idx_gate {gs A B : List Gate} {g : Gate} (he : gs = A ++ g :: B) :
    gs[A.length]? = some g := by
  simp [he]

theorem invariant {n : Nat} (x : Fin n → Bool) (y : Fin n) (b : Bool)
    :
    Function.update x y b = x ∨ Function.update x y b = Function.update x y (!(x y)) := by
  by_cases h : b = x y
  · simp [h]
  · right
    congr 1
    cases b <;> cases e : x y <;> simp_all

theorem factor {n : Nat} (y : Fin n) (f : (Fin n → Bool) → Bool) (C : Circuit) (j u : Nat)
    (hnc : ∃ x z, f x ≠ f z)
    (hflip : ∀ x, f (Function.update x y (!(x y))) = f x)
    (hfun : PEqualNP.MetaComplexity.circuitFun n C = fun x => x y && f x)
    (hj : C.gates[j]? = some ⟨.and, [y.val, u]⟩ ∨ C.gates[j]? = some ⟨.and, [u, y.val]⟩)
    (huy : u ≠ y.val)
    (onlyj : ∀ p ∈ C.gates.zipIdx, (decide (y.val < n + p.2) && (active p.1).contains y.val) = true →
      p.2 = j) :
    (∀ x b, (C.wires (List.ofFn (Function.update x y b))).getD u false =
      (C.wires (List.ofFn x)).getD u false) ∧
    ∀ x, f x = true → (C.wires (List.ofFn x)).getD u false = true := by
  have huF (x) (b) : f (Function.update x y b) = f x := by
    rcases invariant x y b with h | h
    · rw [h]
    · rw [h, hflip]
  obtain ⟨x, z, hxz⟩ := hnc
  have ht : ∃ x, f x = true := by cases h : f x <;> cases h' : f z <;> first | exact ⟨x, h⟩ | exact ⟨z, h'⟩ | simp_all
  have hf : ∃ x, f x = false := by cases h : f x <;> cases h' : f z <;> first | exact ⟨x, h⟩ | exact ⟨z, h'⟩ | simp_all
  have out (v) : (W C.gates (List.ofFn v)).getD C.output false = (v y && f v) :=
    congrFun hfun v
  have input (gs : List Gate) (v : Fin n → Bool) :
      (W gs (List.ofFn v)).getD y.val false = v y := by
    rw [W_input _ _ _ (by simp)]
    simp [List.getD_eq_getElem?_getD, y.isLt]
  have oy : C.output ≠ y.val := by
    intro he
    obtain ⟨v, hv⟩ := hf
    have eq := out (Function.update v y true)
    rw [he, input] at eq
    simp [huF, hv] at eq
  have idx {A B : List Gate} {g : Gate} (he : C.gates = A ++ g :: B) (hm : y.val ∈ active g) :
      A.length = j := onlyj _ (read_idx he) (by simp [hm, Nat.lt_add_right _ y.isLt])
  obtain ⟨g, hit, shape⟩ : ∃ g, C.gates[j]? = some g ∧
      (g = ⟨.and, [y.val, u]⟩ ∨ g = ⟨.and, [u, y.val]⟩) := by
    rcases hj with h | h
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  obtain ⟨A, B, he, hl⟩ := gate_split hit
  have pre (v : Fin n → Bool) (b : Bool) :
      (W A (List.ofFn (Function.update v y b))).getD u false = (W A (List.ofFn v)).getD u false := by
    apply agree A _ _ y.val (by simp) (upd v y b) _ u huy
    intro P a Q hp hm
    have hh := idx (A := P) (B := Q ++ g :: B) (by rw [he, hp]; simp) hm
    simp [hp] at hl
    omega
  have propagate (v : Fin n → Bool) (b : Bool)
      (mask : val g (W A (List.ofFn (Function.update v y b))) = val g (W A (List.ofFn v))) :
      (W C.gates (List.ofFn (Function.update v y b))).getD C.output false =
      (W C.gates (List.ofFn v)).getD C.output false := by
    apply agree _ _ _ y.val (by simp) (upd v y b) _ _ oy
    intro P a Q hp hm
    have hpj := idx hp hm
    have hsame : P = A := by
      have eq := congrArg (List.take j) (hp.symm.trans he)
      simpa [← hpj, ← hl, hpj.trans hl.symm] using eq
    subst P
    have ha := idx_gate hp
    rw [hl, hit] at ha
    cases ha
    exact mask
  have valg (v : Fin n → Bool) :
      val g (W A (List.ofFn v)) = (v y && (W A (List.ofFn v)).getD u false) := by
    rcases shape with rfl | rfl <;> simp [val, GateOp.eval, -List.getD_eq_getElem?_getD, input, Bool.and_comm]
  have need (v : Fin n → Bool) (hv : f v = true) : (W A (List.ofFn v)).getD u false = true := by
    by_contra! hh
    have same (b : Bool) : val g (W A (List.ofFn (Function.update v y b))) = val g (W A (List.ofFn v)) := by
      rw [valg, valg, pre, Bool.eq_false_iff.mpr hh]
      simp
    have eq := (propagate v true (same true)).trans (propagate v false (same false)).symm
    rw [out, out] at eq
    simp [huF, hv] at eq
  obtain ⟨v, hv⟩ := ht
  have hlt : u < n + A.length := by
    by_contra! h
    have bad := W_beyond A (List.ofFn v) u (by simpa using h)
    rw [need v hv] at bad
    contradiction
  have full (v : Fin n → Bool) : (C.wires (List.ofFn v)).getD u false = (W A (List.ofFn v)).getD u false := by
    rw [wires_eq, he, W_getD_prefix _ _ _ _ (by simpa using hlt)]
  simpa only [full] using And.intro pre need

end PEqualNP.Outside.L_meta_422_aux

theorem PEqualNP.Outside.L_meta_422 :
∀ (n : ℕ) (y : Fin n) (g : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) (j u : ℕ), (∃ x x' : Fin n → Bool, g x ≠ g x') → (∀ x : Fin n → Bool, g (Function.update x y (!(x y))) = g x) → PEqualNP.MetaComplexity.circuitFun n C = (fun x : Fin n → Bool => x y && g x) → (C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [y.val, u]⟩ ∨ C.gates[j]? = some ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [u, y.val]⟩) → u ≠ y.val → (∀ p ∈ C.gates.zipIdx, (fun p : PEqualNP.CircuitLowerBounds.Gate × ℕ => decide (y.val < n + p.2) && (PEqualNP.CircuitLowerBounds.GateOp.casesOn (motive := fun _ => List ℕ) p.1.op p.1.inputs p.1.inputs (p.1.inputs.take 1) (fun _ => p.1.inputs) p.1.inputs).contains y.val) p = true → p.2 = j) → (∀ (x : Fin n → Bool) (b : Bool), (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD u false) (Function.update x y b) = (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD u false) x) ∧ ∀ x : Fin n → Bool, g x = true → (fun x : Fin n → Bool => (C.wires (List.ofFn x)).getD u false) x = true := by
  exact fun n => @PEqualNP.Outside.L_meta_422_aux.factor n
