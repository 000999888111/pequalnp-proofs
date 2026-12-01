import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124301__k15

namespace L_lib_370_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem getD_snoc (L : List Bool) (b : Bool) (j : ℕ) :
    (L ++ [b]).getD j false = if j = L.length then b else L.getD j false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h1 | h1
    · rw [List.getD_append _ _ _ _ h1]
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem run (φ : ℕ → ℕ) :
    ∀ (gs : List Gate) (W W' : List Bool),
      (∀ k, k < gs.length → ∀ i, (φ i = W'.length + k ↔ i = W.length + k)) →
      (∀ i, W.getD i false = W'.getD (φ i) false) →
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W).getD i false
        = ((gs.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate)).foldl
            (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) W').getD (φ i) false := by
  intro gs
  induction gs with
  | nil => intro W W' _ h; simpa using h
  | cons g gs ih =>
    intro W W' hφ h
    simp only [List.foldl_cons, List.map_cons]
    apply ih
    · intro k hk i
      have := hφ (k + 1) (by simp; omega) i
      simp only [List.length_append, List.length_singleton]
      constructor
      · intro hi; exact by have := this.1 (by omega); omega
      · intro hi; exact by have := this.2 (by omega); omega
    · intro i
      rw [getD_snoc, getD_snoc]
      have hb : g.op.eval (g.inputs.map fun i => W.getD i false)
          = g.op.eval ((g.inputs.map φ).map fun i => W'.getD i false) := by
        rw [List.map_map]; congr 1; apply List.map_congr_left; intro j _; exact h j
      have h0 := hφ 0 (by simp) i
      simp only [Nat.add_zero] at h0
      by_cases hi : i = W.length
      · rw [if_pos hi, if_pos (h0.2 hi)]; exact hb
      · rw [if_neg hi, if_neg (fun h' => hi (h0.1 h'))]; exact h i

theorem main (n n' m m' s : ℕ) (A : Fin n → Fin n' → Bool) (e : Fin m → Fin n) (f : Fin m' → Fin n')
    (he : Function.Injective e) (hf : Function.Injective f) (hA : RepSizeAtMost A s) :
    RepSizeAtMost (fun u v => A (e u) (f v)) s := by
  classical
  obtain ⟨C, hmono, hsize, hrep⟩ := hA
  set L := C.gates.length with hL
  set BIG := m + m' + L with hBIG
  let φ : ℕ → ℕ := fun i =>
    if h1 : i < n then
      (if h : ∃ u : Fin m, (e u : ℕ) = i then ((Classical.choose h : Fin m) : ℕ) else BIG)
    else if h2 : i < n + n' then
      (if h : ∃ v : Fin m', (f v : ℕ) = i - n then m + ((Classical.choose h : Fin m') : ℕ) else BIG)
    else m + m' + (i - (n + n'))
  refine ⟨⟨C.gates.map fun g => ({ op := g.op, inputs := g.inputs.map φ } : Gate), φ C.output⟩,
    ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    have := hmono g0 hg0
    simpa using this
  · simpa [Circuit.size] using hsize
  · intro u v
    have key := run φ C.gates (oneEach (e u) (f v)) (oneEach u v) ?_ ?_ C.output
    · have h1 := hrep (e u) (f v)
      simp only [Circuit.eval, Circuit.wires] at h1 ⊢
      rw [← h1, key]
    · intro k hk i
      simp only [oneEach, List.length_append, List.length_ofFn]
      simp only [φ]
      constructor
      · intro hi
        split_ifs at hi with h1 h3 h2 h4
        · have := (Classical.choose h3).isLt; omega
        · omega
        · have := (Classical.choose h4).isLt; omega
        · omega
        · omega
      · intro hi
        rw [dif_neg (by omega), dif_neg (by omega)]; omega
    · intro i
      simp only [φ]
      by_cases h1 : i < n
      · rw [dif_pos h1]
        have hx : (oneEach (e u) (f v)).getD i false = decide (i = (e u : ℕ)) := by
          simp only [oneEach]
          rw [List.getD_append _ _ _ _ (by simpa using h1)]
          simp [List.getD_eq_getElem?_getD, h1, Fin.ext_iff]
        rw [hx]
        split_ifs with h3
        · have hc := Classical.choose_spec h3
          have hlt := (Classical.choose h3).isLt
          have hy : (oneEach u v).getD ((Classical.choose h3 : Fin _) : ℕ) false
              = decide (((Classical.choose h3 : Fin _) : ℕ) = (u : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append _ _ _ _ (by simpa using hlt)]
            simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
          rw [hy]
          apply decide_eq_decide.2
          constructor
          · intro h; exact congrArg Fin.val (he (Fin.ext (hc.trans h)))
          · intro h; rw [← hc, show Classical.choose h3 = u from Fin.ext h]
        · rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]
          simp only [decide_eq_false_iff_not]
          intro h; exact h3 ⟨u, h.symm⟩
      · rw [dif_neg h1]
        by_cases h2 : i < n + n'
        · rw [dif_pos h2]
          have hx : (oneEach (e u) (f v)).getD i false = decide (i - n = (f v : ℕ)) := by
            simp only [oneEach]
            rw [List.getD_append_right _ _ _ _ (by simp; omega)]
            simp only [List.length_ofFn]
            simp [List.getD_eq_getElem?_getD, show i - n < n' by omega, Fin.ext_iff]
          rw [hx]
          split_ifs with h3
          · have hc := Classical.choose_spec h3
            have hlt := (Classical.choose h3).isLt
            have hy : (oneEach u v).getD (m + ((Classical.choose h3 : Fin _) : ℕ)) false
                = decide (((Classical.choose h3 : Fin _) : ℕ) = (v : ℕ)) := by
              simp only [oneEach]
              rw [List.getD_append_right _ _ _ _ (by simp)]
              simp only [List.length_ofFn, Nat.add_sub_cancel_left]
              simp [List.getD_eq_getElem?_getD, hlt, Fin.ext_iff]
            rw [hy]
            apply decide_eq_decide.2
            constructor
            · intro h; exact congrArg Fin.val (hf (Fin.ext (hc.trans h)))
            · intro h; rw [← hc, show Classical.choose h3 = v from Fin.ext h]
          · rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]
            simp only [decide_eq_false_iff_not]
            intro h; exact h3 ⟨v, h.symm⟩
        · rw [dif_neg h2]
          rw [List.getD_eq_default _ _ (by simp [oneEach] <;> omega),
            List.getD_eq_default _ _ (by simp [oneEach] <;> omega)]

end L_lib_370_aux

theorem L_lib_370 :
    ∀ (n n' m m' s : ℕ) (A : Fin n → Fin n' → Bool) (e : Fin m → Fin n) (f : Fin m' → Fin n'), Function.Injective e → Function.Injective f → PEqualNP.Represents.RepSizeAtMost A s → PEqualNP.Represents.RepSizeAtMost (fun u v => A (e u) (f v)) s :=
  L_lib_370_aux.main

namespace L_meta_26027

open PEqualNP.CircuitLowerBounds

private def legal (g : Gate) : Prop := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2
private def posG (G : List Gate) : Prop := ∀ g ∈ G, legal g

private def tape (G : List Gate) (xs : List Bool) := (Circuit.mk G 0).wires xs

private theorem tapeSnoc (G : List Gate) (g : Gate) (xs : List Bool) :
    tape (G ++ [g]) xs = tape G xs ++ [g.op.eval (g.inputs.map fun i => (tape G xs).getD i false)] := by
  simp [tape, Circuit.wires, List.foldl_append]

private theorem tapeLen (G : List Gate) (xs : List Bool) : (tape G xs).length = xs.length + G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [tape, Circuit.wires]
  | append_singleton G g ih => simp [tapeSnoc, ih, Nat.add_assoc]

private theorem lookSnoc (xs : List Bool) (x : Bool) (i : ℕ) :
    (xs ++ [x]).getD i false = if i = xs.length then x else xs.getD i false := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons y ys ih => cases i with
    | zero => simp [List.getD]
    | succ i => simpa [List.getD] using ih i

private def sig {U : Type*} (xs : U → List Bool) (G : List Gate) (i : ℕ) (u : U) : Bool :=
  (tape G (xs u)).getD i false

private def applyG {U : Type*} (g : Gate) (f : ℕ → U → Bool) (u : U) := g.op.eval (g.inputs.map fun i => f i u)

private theorem sigNext {U : Type*} {n : ℕ} (xs : U → List Bool) (hn : ∀ u, (xs u).length = n)
    (G : List Gate) (g : Gate) (i : ℕ) : sig xs (G ++ [g]) i =
      if i = n + G.length then applyG g (sig xs G) else sig xs G i := by
  funext u; simp only [sig, tapeSnoc, lookSnoc, tapeLen, hn]; split <;> rfl

private structure Scene (U V Q : Type*) where
  emb : V → U
  src : Q → U
  dst : Q → U
  small : V → List Bool
  width : ℕ
  len : ∀ v, (small v).length = width

variable {U V Q : Type*} [DecidableEq Q] (c : Scene U V Q)

private def Safe (s : Finset Q) (f : U → Bool) : Prop := ∀ q ∉ s, f (c.src q) ≤ f (c.dst q)

private theorem safeGrow {s t : Finset Q} {f : U → Bool} (h : Safe c s f) (incl : s ⊆ t) : Safe c t f :=
  fun q hq => h q (fun h => hq (incl h))

private def Av (G : List Gate) (f : U → Bool) : Prop :=
  ∃ i < c.width + G.length, ∀ v, sig c.small G i v = f (c.emb v)

private theorem avGrow {G : List Gate} {f : U → Bool} (h : Av c G f) (T : List Gate) : Av c (G ++ T) f := by
  induction T using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton T g ih =>
    obtain ⟨i, hi, he⟩ := ih
    rw [← List.append_assoc]
    refine ⟨i, by simp only [List.length_append, List.length_singleton] at *; omega, ?_⟩
    rwa [sigNext _ c.len, ite_eq_right (Nat.ne_of_lt hi)]

private def OK (s : Finset Q) (G : List Gate) (f : U → Bool) : Prop :=
  (Safe c s f ∧ Av c G f) ∨ ((∀ v, f (c.emb v) = false) ∧
    ∃ e : Finset Q, e.card ≤ 1 ∧ Safe c (s ∪ e) f)

private theorem okGrow {s : Finset Q} {G : List Gate} {f : U → Bool} (h : OK c s G f)
    (e : Finset Q) (T : List Gate) : OK c (s ∪ e) (G ++ T) f := by
  rcases h with ⟨h,a⟩ | ⟨h,b,hb,a⟩
  · exact Or.inl ⟨safeGrow c h Finset.subset_union_left, avGrow c a T⟩
  · exact Or.inr ⟨h, b, hb, safeGrow c a (by intro q; simp only [Finset.mem_union]; tauto)⟩

private def Next (s : Finset Q) (G : List Gate) (f : U → Bool) : Prop :=
  ∃ (e : Finset Q) (T : List Gate), e.card + T.length ≤ 1 ∧ posG T ∧ OK c (s ∪ e) (G ++ T) f

private theorem idle {s G f} (h : OK c s G f) : Next c s G f :=
  ⟨∅, [], by simp, by simp [posG], by simpa using h⟩

private def bop (o x y : Bool) := if o then x && y else x || y
private def op2 (o : Bool) : GateOp := if o then .and else .or
private theorem bopMono : ∀ (o x y x' y' : Bool), x ≤ x' → y ≤ y' → bop o x y ≤ bop o x' y' := by decide
private theorem bopSwap : ∀ o x y, bop o x y = bop o y x := by decide

private theorem safeBop {o s f g} (hf : Safe c s f) (hg : Safe c s g) :
    Safe c s (fun u => bop o (f u) (g u)) := fun q hq => bopMono _ _ _ _ _ (hf q hq) (hg q hq)

private theorem bothReal {s G f g} (o : Bool) (hf : Safe c s f) (af : Av c G f) (hg : Safe c s g) (ag : Av c G g) :
    Next c s G (fun u => bop o (f u) (g u)) := by
  obtain ⟨i, _, ei⟩ := af; obtain ⟨j, _, ej⟩ := ag
  let gate := Gate.mk (op2 o) [i,j]
  refine ⟨∅, [gate], by simp, ?_, Or.inl ⟨by simpa using safeBop c (o := o) hf hg, ?_⟩⟩
  · cases o <;> simp [posG, legal, gate, op2]
  · refine ⟨c.width + G.length, by simp, ?_⟩
    rw [sigNext _ c.len, ite_eq_left rfl]
    intro v; cases o <;> simp [applyG, gate, op2, GateOp.eval, bop, ei, ej]

private theorem oneGhost {s G f g} (o : Bool) (zero : ∀ v, f (c.emb v) = false)
    (e : Finset Q) (he : e.card ≤ 1) (hf : Safe c (s ∪ e) f) (K : OK c s G g) :
    Next c s G (fun u => bop o (f u) (g u)) := by
  refine ⟨e, [], by simpa using he, by simp [posG], ?_⟩
  rw [List.append_nil]
  rcases K with ⟨hg,ag⟩ | ⟨zg,e',he',hg⟩
  · have H := safeBop c (o := o) hf (safeGrow c hg Finset.subset_union_left)
    cases o with
    | true => exact Or.inr ⟨fun v => by simp [bop, zero], ∅, by simp, by simpa using H⟩
    | false =>
      obtain ⟨j,hj,h⟩ := ag
      exact Or.inl ⟨H,j,hj,fun v => by simpa [bop, zero] using h v⟩
  · refine Or.inr ⟨fun v => by cases o <;> simp [bop,zero,zg], e', he', safeBop c ?_ ?_⟩
    · exact safeGrow c hf Finset.subset_union_left
    · exact safeGrow c hg (by intro q; simp only [Finset.mem_union]; tauto)

private theorem binary {s G f g} (o : Bool) (hf : OK c s G f) (hg : OK c s G g) :
    Next c s G (fun u => bop o (f u) (g u)) := by
  rcases hf with ⟨hf,af⟩ | ⟨zf,e,he,sf⟩
  · rcases hg with ⟨hg,ag⟩ | ⟨zg,e,he,sg⟩
    · exact bothReal c o hf af hg ag
    · simpa only [bopSwap o (g _) (f _)] using oneGhost c o zg e he sg (Or.inl ⟨hf,af⟩)
  · exact oneGhost c o zf e he sf hg

end L_meta_26027

namespace L_meta_26027

open PEqualNP.CircuitLowerBounds

variable {U V Q : Type*} [DecidableEq Q] (c : Scene U V Q)

private theorem constGate {s : Finset Q} {G : List Gate} (op : GateOp)
    (hop : op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    Next c s G (fun _ => op.eval []) := by
  let g := Gate.mk op []
  refine ⟨∅, [g], by simp, ?_, Or.inl ⟨fun _ _ => le_rfl, ?_⟩⟩
  · simpa [posG, legal, g] using hop
  · refine ⟨c.width + G.length, by simp, ?_⟩
    rw [sigNext _ c.len, ite_eq_left rfl]; intro v; rfl

private theorem singleVal (b : Bool) : GateOp.and.eval [b] = b ∧ GateOp.or.eval [b] = b := by cases b <;> decide

private theorem gateStep {s G} (g : Gate) (hg : legal g) (f : ℕ → U → Bool)
    (H : ∀ i, OK c s G (f i)) : Next c s G (applyG g f) := by
  rcases g with ⟨op, l⟩; rcases hg with ⟨hop, hl⟩
  change op ∈ ({GateOp.and, GateOp.or} : Set GateOp) at hop
  change l.length ≤ 2 at hl
  cases l with
  | nil => exact constGate c op hop
  | cons i l =>
    change op = .and ∨ op = .or at hop
    cases l with
    | nil =>
      have eq : applyG ⟨op, [i]⟩ f = f i := by
        funext u; rcases hop with rfl | rfl
        · exact (singleVal _).1
        · exact (singleVal _).2
      rw [eq]; exact idle c (H i)
    | cons j l =>
      cases l with
      | nil =>
        rcases hop with rfl | rfl
        · change Next c s G (fun u => GateOp.and.eval [f i u, f j u])
          simpa [GateOp.eval, bop] using binary c true (H i) (H j)
        · change Next c s G (fun u => GateOp.or.eval [f i u, f j u])
          simpa [GateOp.eval, bop] using binary c false (H i) (H j)
      | cons k ks => simp at hl

private theorem compile {width : ℕ} (big : U → List Bool) (hw : ∀ u, (big u).length = width)
    (initial : ∀ i, OK c ∅ [] (sig big [] i)) (C : List Gate) (legalC : posG C) :
    ∃ (s : Finset Q) (G : List Gate), posG G ∧ G.length + s.card ≤ C.length ∧
      ∀ i, OK c s G (sig big C i) := by
  induction C using List.reverseRecOn with
  | nil => exact ⟨∅, [], by simp [posG], by simp, initial⟩
  | append_singleton C g ih =>
    obtain ⟨s,G,hG,bound,sim⟩ := ih (fun x hx => legalC x (by simp [hx]))
    obtain ⟨e,T,he,hT,out⟩ := gateStep c g (legalC g (by simp)) _ sim
    refine ⟨s ∪ e, G ++ T, ?_, ?_, fun i => ?_⟩
    · intro x hx; rcases List.mem_append.mp hx with h|h; exact hG x h; exact hT x h
    · have hCard := Finset.card_union_le s e
      simp only [List.length_append, List.length_singleton]; omega
    · rw [sigNext _ hw]; split
      · exact out
      · exact okGrow c (sim i) e T

end L_meta_26027

namespace L_meta_26027

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents Finset

private def inputs {n m : ℕ} (u : Fin n × Fin m) := oneEach u.1 u.2

private theorem inputLen {n m : ℕ} (u : Fin n × Fin m) : (inputs u).length = n + m := by simp [inputs,oneEach]

private theorem bitTrue {n m : ℕ} (u : Fin n × Fin m) (i : ℕ) :
    (inputs u).getD i false = true ↔ i = u.1.val ∨ i = n + u.2.val := by
  simp only [inputs, oneEach, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_ofFn, List.getElem?_ofFn]
  split_ifs <;> simp [Fin.ext_iff] <;> omega

private def rowBit {n m : ℕ} (i : Fin n) (z : Fin n × Fin m) := decide (i = z.1)
private def colBit {n m : ℕ} (j : Fin m) (z : Fin n × Fin m) := decide (j = z.2)

private theorem rawRow {n m : ℕ} (i : Fin n) :
    sig (inputs (n := n) (m := m)) [] i.val = rowBit i := by
  funext z; apply Bool.eq_iff_iff.mpr
  change (inputs z).getD i.val false = true ↔ decide (i = z.1) = true
  rw [bitTrue]; simp [Fin.ext_iff, show i.val ≠ n + z.2.val by omega]

private theorem rawCol {n m : ℕ} (j : Fin m) :
    sig (inputs (n := n) (m := m)) [] (n + j.val) = colBit j := by
  funext z; apply Bool.eq_iff_iff.mpr
  change (inputs z).getD (n + j.val) false = true ↔ decide (j = z.2) = true
  rw [bitTrue]; simp [Fin.ext_iff, show n + j.val ≠ z.1.val by omega]

private theorem rawOff {n m i : ℕ} (h : n+m ≤ i) :
    sig (inputs (n := n) (m := m)) [] i = fun _ => false := by
  funext z; apply Bool.eq_iff_iff.mpr
  change (inputs z).getD i false = true ↔ false = true
  rw [bitTrue]; simp only [Bool.false_eq_true, iff_false]; omega

private theorem restrictTable (n m a b : ℕ) (A : Fin n → Fin m → Bool)
    (x : Fin a ↪ Fin n) (y : Fin b ↪ Fin m)
    (varies : ∃ i k j l, A (x i) (y j) ≠ A (x k) (y l))
    (row : ∀ i, (∀ h, x h ≠ i) → ∃ k j, A i j = true ∧ A k j = false)
    (col : ∀ j, (∀ h, y h ≠ j) → ∃ l i, A i j = true ∧ A i l = false)
    (C : Circuit) (hC : Monotone2 C) (hA : Represents A C) :
    ∃ D : Circuit, Monotone2 D ∧ Represents (fun i j => A (x i) (y j)) D ∧
      D.size + (n-a) + (m-b) ≤ C.size := by
  classical
  let R := univ \ univ.map x
  let B := univ \ univ.map y
  have ar (r : ↥R) (t : Fin a) : x t ≠ r.val := fun h =>
    (mem_sdiff.mp r.property).2 (mem_map.mpr ⟨t,mem_univ _,h⟩)
  have ab (j : ↥B) (t : Fin b) : y t ≠ j.val := fun h =>
    (mem_sdiff.mp j.property).2 (mem_map.mpr ⟨t,mem_univ _,h⟩)
  choose kr jr hr using fun r : ↥R => row r.val (ar r)
  choose lc ic hc using fun j : ↥B => col j.val (ab j)
  let U := Fin n × Fin m
  let V := Fin a × Fin b
  let Q := ↥R ⊕ ↥B
  let c : Scene U V Q := ⟨fun z => (x z.1, y z.2),
    Sum.elim (fun r => (r.val, jr r)) (fun j => (ic j, j.val)),
    Sum.elim (fun r => (kr r, jr r)) (fun j => (ic j, lc j)), inputs, a+b, inputLen⟩
  have rs (i : Fin n) (s : Finset Q) (t : ∀ r : ↥R, r.val = i → Sum.inl r ∈ s) : Safe c s (rowBit i) := by
    rintro (r|j) h
    · have hne : i ≠ r.val := fun eq => h (t r eq.symm)
      change decide (i = r.val) ≤ decide (i = kr r); simp [hne]
    · exact le_rfl
  have cs (i : Fin m) (s : Finset Q) (t : ∀ j : ↥B, j.val = i → Sum.inr j ∈ s) : Safe c s (colBit i) := by
    rintro (r|j) h
    · exact le_rfl
    · have hne : i ≠ j.val := fun eq => h (t j eq.symm)
      change decide (i = j.val) ≤ decide (i = lc j); simp [hne]
  have rOK (i : Fin n) : OK c ∅ [] (rowBit i) := by
    by_cases h : ∃ t, x t = i
    · obtain ⟨t,rfl⟩ := h
      refine Or.inl ⟨rs _ _ (fun r eq => (ar r t eq.symm).elim), t.val, by change t.val < a+b+0; omega, ?_⟩
      intro z; change sig inputs [] t.val z = decide (x t = x z.1)
      rw [rawRow]; simp [rowBit, x.injective.eq_iff]
    · have hi : i ∈ R := mem_sdiff.mpr ⟨mem_univ _, fun hi => by
          obtain ⟨t,_,e⟩ := mem_map.mp hi; exact h ⟨t,e⟩⟩
      refine Or.inr ⟨fun z => ?_, {Sum.inl (⟨i,hi⟩ : ↥R)}, by simp, rs _ _ ?_⟩
      · change decide (i = x z.1) = false; simp [show i ≠ x z.1 from fun e => h ⟨_,e.symm⟩]
      · intro r eq; simp; exact Subtype.ext eq
  have cOK (i : Fin m) : OK c ∅ [] (colBit i) := by
    by_cases h : ∃ t, y t = i
    · obtain ⟨t,rfl⟩ := h
      refine Or.inl ⟨cs _ _ (fun j eq => (ab j t eq.symm).elim), a+t.val, by change a+t.val < a+b+0; omega, ?_⟩
      intro z; change sig inputs [] (a+t.val) z = decide (y t = y z.2)
      rw [rawCol]; simp [colBit, y.injective.eq_iff]
    · have hi : i ∈ B := mem_sdiff.mpr ⟨mem_univ _, fun hi => by
          obtain ⟨t,_,e⟩ := mem_map.mp hi; exact h ⟨t,e⟩⟩
      refine Or.inr ⟨fun z => ?_, {Sum.inr (⟨i,hi⟩ : ↥B)}, by simp, cs _ _ ?_⟩
      · change decide (i = y z.2) = false; simp [show i ≠ y z.2 from fun e => h ⟨_,e.symm⟩]
      · intro j eq; simp; exact Subtype.ext eq
  have start (i : ℕ) : OK c ∅ [] (sig inputs [] i) := by
    by_cases h : i < n
    · exact rawRow (m := m) ⟨i,h⟩ ▸ rOK ⟨i,h⟩
    by_cases h' : i < n + m
    · let j : Fin m := ⟨i-n,by omega⟩
      have e : n + j.val = i := by dsimp [j]; omega
      rw [← e, rawCol]; exact cOK j
    · rw [rawOff (Nat.le_of_not_gt h')]; exact Or.inr ⟨fun _ => rfl, ∅, by simp, fun _ _ => le_rfl⟩
  obtain ⟨s,G,good,cost,hs⟩ := compile c inputs inputLen start C.gates hC
  have out (z : U) : sig inputs C.gates C.output z = A z.1 z.2 := hA _ _
  rcases hs C.output with ⟨safe,wire,_,val⟩ | ⟨zero,_⟩
  · have all : s = univ := eq_univ_of_forall (fun q => by
        by_contra miss
        have e := safe q miss
        rw [out, out] at e
        rcases q with r | j
        · change A r.val (jr r) ≤ A (kr r) (jr r) at e
          exact (by decide : ¬ true ≤ false) (by simpa only [(hr r).1,(hr r).2] using e)
        · change A (ic j) j.val ≤ A (ic j) (lc j) at e
          exact (by decide : ¬ true ≤ false) (by simpa only [(hc j).1,(hc j).2] using e))
    have count : s.card = (n-a)+(m-b) := by
      rw [all, card_univ]; change Fintype.card (↥R ⊕ ↥B) = _
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      simp only [R, B, card_sdiff_of_subset (subset_univ _), card_map, card_univ, Fintype.card_fin]
    refine ⟨⟨G,wire⟩,good,fun i j => (val (i,j)).trans (out _), ?_⟩
    change G.length + (n-a) + (m-b) ≤ C.gates.length
    omega
  · obtain ⟨i,k,j,l,diff⟩ := varies
    exact (diff (((out _).symm.trans (zero (i,j))).trans ((zero (k,l)).symm.trans (out _)))).elim

end L_meta_26027

theorem L_meta_26027 : (∀ (n m a b : Nat) (A : Fin n → Fin m → Bool)
    (x : Fin a ↪ Fin n) (y : Fin b ↪ Fin m),
  (∃ i k j l, A (x i) (y j) ≠ A (x k) (y l)) →
  (∀ i, (∀ h, x h ≠ i) → ∃ k j, A i j = true ∧ A k j = false) →
  (∀ j, (∀ h, y h ≠ j) → ∃ l i, A i j = true ∧ A i l = false) →
  ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.Represents.Represents A C →
    ∃ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D ∧
      PEqualNP.Represents.Represents (fun i j => A (x i) (y j)) D ∧
      D.size + (n-a) + (m-b) ≤ C.size) := by
  exact L_meta_26027.restrictTable

namespace L_meta_100285.Checked29932

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i

def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0

theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]

theorem dominanceRefl (mask target word : Nat) : Dominates mask target word word :=
  fun _ _ h => h

theorem dominanceTrans {mask target a b c : Nat}
    (ab : Dominates mask target a b) (bc : Dominates mask target b c) :
    Dominates mask target a c :=
  fun i hi hc => ab i hi (bc i hi hc)

theorem dominanceBin {mask target a b c d : Nat} (op : Bool)
    (ac : Dominates mask target a c) (bd : Dominates mask target b d) :
    Dominates mask target (binWord op a b) (binWord op c d) := by
  intro i mi matchBit
  have h₁ := ac i mi
  have h₂ := bd i mi
  cases op <;> simp only [binWord, Bool.false_eq_true, ite_true, ite_false,
    Nat.testBit_and, Nat.testBit_or] at matchBit ⊢ <;>
    cases ht : target.testBit i <;> cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hc : c.testBit i <;> cases hd : d.testBit i <;> simp_all

theorem dominanceTarget {mask target word : Nat} (gw : Masked mask word)
    (gt : Masked mask target) (h : Dominates mask target word target) :
    word = target := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hm : mask.testBit i = true
  · exact h i hm rfl
  · have hw := congrArg (fun n : Nat => n.testBit i) gw
    have ht := congrArg (fun n : Nat => n.testBit i) gt
    simp_all [Nat.testBit_and]

def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws

def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length

def DomPool (mask target : Nat) (bank source : List Nat) : Prop :=
  ∀ w, AvailableWord mask source w →
    ∃ d, AvailableWord mask bank d ∧ Dominates mask target d w

theorem domPoolCons {mask target w d : Nat} {bank source : List Nat}
    (supply : DomPool mask target bank source)
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: source) := by
  intro v hv
  rcases hv with eq | eq | hv
  · subst v; exact ⟨0, Or.inl rfl, dominanceRefl mask target 0⟩
  · subst v; exact ⟨mask, Or.inr (Or.inl rfl), dominanceRefl mask target mask⟩
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨d, av, dom⟩
    · exact supply _ (Or.inr (Or.inr hv))

theorem dominanceSkip {mask target w d : Nat} {bank : List Nat}
    (av : AvailableWord mask bank d) (dom : Dominates mask target d w) :
    DomPool mask target bank (w :: bank) :=
  domPoolCons (fun _ h => ⟨_, h, dominanceRefl mask target _⟩) av dom

def DomBuilds (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    DomBuilds mask target (w :: bank) ws

theorem normalizeDominance {mask target : Nat} (gt : Masked mask target)
    {original bank values : List Nat} (build : MonoBuilds mask original values)
    (supply : DomPool mask target bank original)
    (bounded : ∀ w ∈ bank, Masked mask w)
    (hit : AvailableWord mask (values ++ original) target) :
    ∃ normalized, normalized.length ≤ values.length ∧
      DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
  classical
  induction values generalizing original bank with
  | nil =>
    obtain ⟨d, av, dominates⟩ := supply target hit
    have eq := dominanceTarget (maskedAvailable bounded av) gt dominates
    exact ⟨[], Nat.le_refl _, trivial, eq ▸ av⟩
  | cons w ws ih =>
    have hit' : AvailableWord mask (ws ++ w :: original) target := by
      simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hit
    obtain ⟨a, b, ha, hb, gate⟩ := build.1
    obtain ⟨a', avA, domA⟩ := supply a ha
    obtain ⟨b', avB, domB⟩ := supply b hb
    have simulate (op : Bool) (wEq : w = binWord op a b) :
        ∃ normalized, normalized.length ≤ (w :: ws).length ∧
          DomBuilds mask target bank normalized ∧ AvailableWord mask (normalized ++ bank) target := by
      let v := binWord op a' b'
      have vd : Dominates mask target v w := wEq ▸ dominanceBin op domA domB
      have vg : MonoGate mask bank v := ⟨a', b', avA, avB, by cases op <;> simp [v, binWord]⟩
      by_cases redundant : ∃ d, AvailableWord mask bank d ∧ Dominates mask target d v
      · obtain ⟨d, av, dv⟩ := redundant
        obtain ⟨ys, len, good, out⟩ := ih build.2 (domPoolCons supply av (dominanceTrans dv vd)) bounded hit'
        exact ⟨ys, by simp only [List.length_cons]; omega, good, out⟩
      · have grow : DomPool mask target (v :: bank) original := by
          intro x hx
          obtain ⟨d, av, dx⟩ := supply x hx
          exact ⟨d, availableWeaken (fun _ hm => Or.inr (Or.inr (List.mem_cons_of_mem _ hm))) av, dx⟩
        have mb : ∀ x ∈ v :: bank, Masked mask x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact maskedGate bounded (Or.inr vg)
          · exact bounded _ hx
        obtain ⟨ys, len, good, out⟩ :=
          ih build.2 (domPoolCons grow (Or.inr (Or.inr List.mem_cons_self)) vd) mb hit'
        refine ⟨v :: ys, by simp [len], ⟨vg, fun d av dv => redundant ⟨d, av, dv⟩, good⟩, ?_⟩
        simpa [AvailableWord, List.mem_append, List.mem_cons, or_assoc, or_left_comm] using out
    rcases gate with h | h
    · exact simulate false h
    · exact simulate true h

def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w

def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)

theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)

def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws

theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩

theorem domAdmissible {mask : Nat} {bank values : List Nat}
    (build : DomBuilds mask target bank values) : AdmissibleBuilds true mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, fun _ => build.2.1, ih build.2.2⟩

theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan

theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]

theorem monoPlanWeaken {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled mask target stock k S) :
    MonoPlan false mask target stock k S := by
  induction k generalizing S with
  | zero => exact h
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,_,tail⟩ := h
    exact ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,by simp [DominanceRule],ih tail⟩

theorem monoLowerWeaken {mask target minimum : Nat} {old new : List Nat}
    (lower : MonoLower mask old target minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    MonoLower mask new target minimum := by
  intro values build hit
  apply lower values
  · clear hit lower
    induction values generalizing new old with
    | nil => trivial
    | cons v vs ih =>
      obtain ⟨a,b,ha,hb,g⟩ := build.1
      refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
  · apply availableWeaken _ hit
    intro w hw
    rcases List.mem_append.mp hw with hv | hn
    · exact Or.inr (Or.inr (List.mem_append_left _ hv))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (supply _ hn)

namespace PackedRect

def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

def base10 : List ℕ :=
  [113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]

def base12 : List ℕ := 0 :: 16777215 :: base10

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {4095}
  | D, k + 1 => D = {4095} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k

theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {4095} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {4095} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := (648361505980415 + 623141535718272 * 10 ^ 15 + 22300745198530 * 10 ^ 30)

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

theorem rectTest (x J n q : Nat) (bounded : J < 4096) :
    (rect x J n).testBit q =
      (decide (q / 12 < n) && x.testBit (q / 12) && J.testBit (q % 12)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    change ((cond (tb x n) (J <<< (12*n)) 0) ||| rect x J n).testBit q = _
    rw [Nat.testBit_or, ih, tb_eq]
    by_cases before : q / 12 < n
    · have start : ¬ 12*n ≤ q := by omega
      have next : q/12 < n+1 := by omega
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, start, before, next]
    by_cases lane : q / 12 = n
    · have start : 12*n ≤ q := by omega
      have off : q-12*n = q % 12 := by omega
      have next : q/12 < n+1 := by omega
      cases enabled : x.testBit n <;> simp [Nat.testBit_shiftLeft, start, off, before, next, lane, enabled]
    · have next : ¬ q/12 < n+1 := by omega
      have off : 12 ≤ q-12*n := by omega
      have beyond : J.testBit (q-12*n) = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) off)
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, before, next, beyond]

def rectScan (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec p (fun k prev s => prev s && prev (s + 2^k))

theorem rectScanAt {p : Nat → Bool} {k s i : Nat}
    (h : rectScan p k s = true) (lo : s ≤ i) (hi : i < s + 2^k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have eq : i = s := by omega
    simpa [eq, rectScan] using h
  | succ k ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases half : i < s + 2^k
    · exact ih left lo half
    · apply ih right (by omega)
      rw [Nat.pow_succ] at hi
      omega

def rectRowMask (p : Nat) : Nat :=
  let table := 0xfffffffffffffffffffff000ffffff000fffffffff000000fff000fffffffff000fff000fff000000ffffff000000000000fffffffff000ffffff000000fff000fff000fff000000000000ffffff000000fff000000000000fff000000000000
  (unpack table 48 (p &&& 15)) |||
    ((unpack table 48 ((p >>> 4) &&& 15)) <<< 48) |||
    ((unpack table 48 ((p >>> 8) &&& 15)) <<< 96)

def rectRepeat (J : Nat) : Nat := J * 0x1001001001001001001001001001001001

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectArithmeticCheck :
    rectScan (fun v => Nat.beq (rectRowMask v) (rect' v 4095 12) &&
      Nat.beq (rectRepeat v) (rect' 4095 v 12)) 12 0 = true := by
  decide +kernel

theorem rectArithmeticAt {i : Nat} (h : i < 4096) :
    rectRowMask i = rect i 4095 12 ∧ rectRepeat i = rect 4095 i 12 := by
  have line := rectScanAt rectArithmeticCheck (i := i) (Nat.zero_le _) (by simpa using h)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp line
  exact ⟨(Nat.beq_eq.mp a).trans (rect'_eq ..), (Nat.beq_eq.mp b).trans (rect'_eq ..)⟩

def rectW' (x : Nat) : Nat :=
  let J := (x >>> 12) ^^^ 4095
  if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
  else rect' x J 12

theorem rectW'_eq (x : Nat) : rectW' x = rectW x := by
  unfold rectW' rectW
  let J := (x >>> 12) ^^^ 4095
  change (if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
    else rect' x J 12) = rect x J 12
  split
  · next good =>
    have small := Nat.blt_eq.mp good
    have modSmall : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [(rectArithmeticAt modSmall).1, (rectArithmeticAt small).2]
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and, rectTest _ _ _ _ (by decide), rectTest _ _ _ _ small,
      rectTest _ _ _ _ small, tb4095, tb4095]
    change (_ && (x % 2^12).testBit (q/12) && _ && _) = _
    rw [Nat.testBit_mod_two_pow]
    have modLt : q % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [modLt, decide_true, Bool.and_true]
    cases decide (q/12 < 12) <;> rfl
  · exact rect'_eq ..

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := (166702896582657 + 328601499764522 * 10 ^ 15 + 5445847423 * 10 ^ 30)

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

def rectP1 (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK1 l
def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)

theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1

theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1

theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1

theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1

theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1

theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1

theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1

theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2

theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 144 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)

theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 144 → ∃ x ∈ l, Env x q := h.1

theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1

theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true := h.2.2.1

theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1

theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1

theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1

theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1

theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))

theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1

theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1

theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2

theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩

theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih

def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w

theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl

def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k

theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]

def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n

theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl

def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items

theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]

def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl

def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))

theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl

noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rectRowMask rectRepeat rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl

noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1

theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel

def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws

theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]

def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0

theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]

noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl

noncomputable def fastRect := fastRectTerm.1

theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)

end PackedRect

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset

theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next

def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 24) w → mixMove move.1 w = relabel move.2 w

def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws

theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]

def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])

theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]

theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 16777215 4095 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail

theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 16777215 4095 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]

def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset

def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))

theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]

theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail

def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1

def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 24 (slot-1) :: next data) width) word

def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 24) ||| w)) ws) 0
  packed <<< (24 * (width - ws.length))

def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none

theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup

def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b

theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]

def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi

def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1

theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction

theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok

def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)

def kwHintFind (packed budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      if Nat.blt first endAt then
        let mid := (first + endAt) / 2
        let entry := (packed >>> (34 * mid)) &&& ((1 <<< 34) - 1)
        let code := entry >>> 18
        if Nat.beq code token then entry &&& ((1 <<< 18) - 1)
        else if Nat.blt token code then next first mid else next (mid + 1) endAt
      else 0) budget) lo hi

def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored

theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩

def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code

theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩

noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel

noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)

noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))

def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous

theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)

def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 16777215 == w)

theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 16777215 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)

noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))

def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws

def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)

def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl

def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]

def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)

def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols

theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl

def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))

theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]

def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start

theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)

def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start

theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)

noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 4095 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 16777215 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckState} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckState treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rectRowMask PackedRect.rectRepeat kwAfterCover kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def kwFastState := kwFastStateTerm.1

theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2

noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))

noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i

noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)

theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 16777215 4095 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  exact ⟨by omega, by simpa only [PackedRect.orFastEq] using cover,
    by simpa only [kwColor, PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring⟩

noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)

noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i

theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked

theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 16777215 4095 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 4095 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 4095 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 16777215 4095 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible

theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩

theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind

theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind

theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega

theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 16777215 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 4095 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 16777215 4095 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound

theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (rootMasked : ∀ w ∈ roots, Masked 16777215 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 16777215 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 16777215 roots 4095 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 16777215 4095)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 16777215 4095 stock k (rootWords stock token).toFinset
    rwa [eq]

theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem monoBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      MonoGate mask (bank ++ values.take i) (values.getD i 0)) :
    MonoBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        MonoGate mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, monoBuildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem monoPrefixLower (values : List (BitVec rows)) (baseCount : Nat)
    (goal : BitVec rows) (minimum : Nat)
    (h : MonoLower (fullMask rows) ((values.take baseCount).map BitVec.toNat) goal.toNat minimum)
    (cap : values.length - baseCount < minimum)
    (legal : ∀ i, baseCount ≤ i → i < values.length →
      MonoGate (fullMask rows) ((values.take i).map BitVec.toNat) (values.getD i 0).toNat) :
    goal ∉ values := by
  intro hit
  let bank := (values.take baseCount).map BitVec.toNat
  let vals := (values.drop baseCount).map BitVec.toNat
  have builds : MonoBuilds (fullMask rows) bank vals := by
    apply monoBuildsIndex
    intro i hi
    have hb : baseCount + i < values.length := by
      have hi' : i < values.length - baseCount := by simpa [vals] using hi
      omega
    have step := legal (baseCount + i) (Nat.le_add_right ..) hb
    have pool : bank ++ vals.take i = (values.take (baseCount + i)).map BitVec.toNat := by
      simp only [bank, vals, ← List.map_take, ← List.map_append]
      rw [List.take_add]
    have value : vals.getD i 0 = (values.getD (baseCount + i) 0).toNat := by
      have eq := List.getD_map (l := values.drop baseCount) (f := BitVec.toNat) (n := i) (d := (0 : BitVec rows))
      simpa [vals, List.getD_eq_getElem?_getD, List.getElem?_drop] using eq
    rw [pool, value]
    exact step
  apply Nat.not_le_of_lt cap
  have av : AvailableWord (fullMask rows) (vals ++ bank) goal.toNat := by
    have hm : goal.toNat ∈ bank ++ vals := by
      have all : bank ++ vals = values.map BitVec.toNat := by simp [bank, vals, ← List.map_append]
      rw [all]
      exact List.mem_map_of_mem hit
    exact Or.inr (Or.inr (by simpa [List.mem_append, or_comm] using hm))
  simpa [vals] using h vals builds av

theorem monoIndexedConst {bank : List (BitVec rows)} {w : BitVec rows}
    (eq : w = BitVec.allOnes rows) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  exact ⟨fullMask rows, 0, Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (by simp [eq, fullMask])⟩

theorem monoIndexedPair {bank : List (BitVec rows)} {w a b : BitVec rows}
    (ha : a ∈ bank) (hb : b ∈ bank) (gate : w = a &&& b ∨ w = a ||| b) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) w.toNat := by
  refine ⟨a.toNat, b.toNat, Or.inr (Or.inr (List.mem_map_of_mem ha)),
    Or.inr (Or.inr (List.mem_map_of_mem hb)), ?_⟩
  rcases gate with rfl | rfl
  · exact Or.inl (BitVec.toNat_and ..)
  · exact Or.inr (BitVec.toNat_or ..)

def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0

def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]

theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k

theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]

theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega

def c0b0Stock : List Nat := [229760, 264466, 557092, 2244616, 3932672, 4201487, 5312576, 8398465, 8413296]

def c0b0Maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Autos : ∀ f ∈ c0b0Maps, KWAuto 4095 c0b0Stock f := by simp [c0b0Maps]

def dictionary : Nat := 0xd17effd17c7fc07effc07c7fbc6ff3bc2f93abe7fdabe7adabe1fcaae6fdaae6ada66f9ba3e7f9a3e1f8a266f9a26689a260788be7f58be1f48ba7a588e6f588a6a5846ff3842f9383e7f183e1f08066f18060708026817f9fcf7f9f8f7f93e47f93c07d9b767d92647d1f5f7d1e4f7d1b527d12407c1f1f7c1e0f5d99765b9def5b91e4599064551d5f551952539dcf5391c0511c4f5110404b9daf441d1f439d8f401c0f3fc3883f8bb63f83a43f83803ecb3e3ec22c3e4b1a3c8b363c82243c0b123c02002ec93e2bc1ac2ac02c26491a23c1882240080f89b60c89360b81a4088024040912038180000681000070

def emptyTable : (Nat × Nat × (Nat → List Nat)) := (0,0, fun _ => [])

def c0b0Memo (_ : Nat) := emptyTable

def levelsAt4 : (Nat × Nat × (Nat → List Nat)) := (4, 5, fun i => unpackKW dictionary 7 5 (unpack 0x87554a9c10921853821143127041e9a54e 35 (i - 0)))

def levelsAt5 : (Nat × Nat × (Nat → List Nat)) := (95, 6, fun i => unpackKW dictionary 7 6 (if i < 32 then unpack 0x81881f85382061e9a14e08187a185382061e7e54e081879f893820542ce15008150b3853820536ce14e0814dab853820536aa24e08148218540205208614e08147a1893819534bdb4c0654d2f6d2c19534bdb3a0654d2f6ce418e34bdb3a0638d2f6ce418e247db3a062491f9938189247dd4e06248a3753818712b1d50061c4ac753818512b664e06144ad754018512b5d4e0610b9f8538184247e14e06108a18538184227e24e 42 (i - 0) else (if i < 64 then unpack 0x844d9e89382113485b440844d2089382103495b4a0840d256d242103495b47083d334913420f3a7a54e083cd266d2820f3499b48083cd25953820d3aa9b4e0834eaa6d3420d34755b60834d1c62d820d3068fb6083481a4cd820d1e99b4e08347a66d3420a2285b4e0824eaa7f382092485b4e08248a171382091e99fce081cdaa85382071e86150081c7a185382063aaa14e0818daa853820634aa54e0818d2a89382062e7e14e 42 (i - 32) else (unpack 0x9153481b3a2450d206ce87123481b3a1a40d256ce86903495b391848d206ce86103495b3a1260d1e74fc4923485b3a1248d2075384923481d3c1244e20753840938755361024d2a74fc38940a1d4e0c40d1f750830938a9d4e0a40d21750828940a5d4e0875534913421a3aa9b4a0868eaa6d20212367a14e0848d216d08212348214e0848d206d1c211430a70008450218538211368a14e0844da18538211368214e 42 (i - 64)))))

def levelsAt6 : (Nat × Nat × (Nat → List Nat)) := (499, 7, fun i => unpackKW dictionary 7 7 (if i < 32 then unpack 0x61039a54da383081c91f6d081840e44fb6840c2071e7e150061038f3f0a703081c79f6d1c1840e25636a00c20712b1b4e061031a550a703081879f85381840a7d6b6840c20536aa14e061029a610a7030814d2d6d081840a695c29c0c20534adb47061029a55127030814b1f85401840a58fc29c0c205207e15006102903f0a703081481f6d1c1840a3d0c2a00c2051e8614e061028f3f1270308144ad6d401840a256b69c0c20512b1d50061028958ea7020814fa16b000832054d34000418e1e69a39 49 (i - 0) else (if i < 64 then unpack 0x61091a3eda1030848d1e85381842468f368e0c2113f0a700061089f6d1c0030844d9e853818422691b6840c211348a14e061089a44da3830844d216d0818422690429c0c211347db44061089a3d127030840d246d1c1841c697b6000c20e34bda3606107123ed80030830d2e6ce81841869736720c20c227db3a06105113eda7030824b9f6d381841248fb69c0c209228db4e061049142da703082489f75381841244fb89c0c2073eb1b42061039a5eda103081cd2e6d081840e69636840c20734aa14e 49 (i - 32) else (if i < 96 then unpack 0x61c48f3eea7030e2479f74f01852068fba840c28c34adb4c061461a56da5830a30d2b6ce818518695b6720c28c207db3a06144a250ea7030a24fad6ce818512794cc9c0c2893ca5d4e061449c54ea7030a24d2d6d3018512696b6740c28934ae64e061449a56ea7030a2482d6d381851240fcc9c0c289207dd5006144903eea7030a247a37540185123d1ba9c0c21a5cda3800610b9a3eda103085cd1e85381842a697b6000c21534bda360610a1a5cd9d030850d2e6ce418424697b6840c21234b9b42 49 (i - 64) else (if i < 128 then unpack 0x63081a48da5831840d246ce818c2069236720c49234bdb4c062491a5eda5831248d2f6ce818924697b6720c492347db4c062491a3ed9d031248d1e99381892468f3a9c0c4923479d3c062489c3cea7031244d236ce8189226913a9c0c490247db4e061cd1c54da1030e38d2a6ce81871c69536720c38e1e7db3a061c61a54d9d030e30d2a6ce4187183cfb6740c3893eb1b3a061c49e50ea7030e24d2f6ce818712697b6720c38934b1b3a061c49a54ea7030e24d2a74f01871248fb6740c3891e7dd50 49 (i - 96) else (if i < 160 then unpack 0x81449b66da7040a24db36d34205126d5b69c1028936a9c4e081449042da8040a248216d38205123d0b89c0ca9a5ed1acb0654d2f68d5c832468e1e6d081922a68f36980c9153479b4b0648a9a3cd9d032454d1e6ce41922868f36740c9143479b390644a1a44d9d032250d226ce41902a697b6000c81534bda360638d2f68d5c831c48d1e6ce818e2468f36720c70f349db3a063879a4ed9c831848d1e6d3018c2468f36960c6123479b3a063091a3cd9c831844d226ce818c2269136720c6103491b4c 49 (i - 128) else (if i < 192 then unpack 0x81481f42da1040a40d9e853820520692b684102903485b42081481a410a7040a40d206d1c2051e86150001028f430a70008147a1690e6840a3d0a36d082051e810c29c1028f3e85d42081479c42da1040a3cda285382051e6d0c29c1028f368214e081479b3d127040a3cd2175082051e690b6881028f348224e081452050da7040a290286d34205146d5369c1028a36a9b4d081450f42da7040a287a16d3420512859b6a01028942cdb4f08144a166da7040a250b36d3420512814b69c1028940a1d4e 49 (i - 160) else (if i < 224 then unpack 0x81848f3ee27040c20d2a6d08206106953682103081269636081839a54da1040c1c79f6d0820542cda409e102a166d204d0814fa166da1040a7d0b36d0020536cda409a1029b550a7000814daa690e6840a6cf3285382053671536841029a42cdb420814d2166da0040a690b06d082053485836801029a40c214e0814d2052da1040a690286d10205346d9b6841029a36cdb400814d1b60da1040a68db06d00205346d5b6841029a36a9d420814d1b54da2040a58fa16d082052c7d0b680102923481b42 49 (i - 192) else (if i < 256 then unpack 0x81868f3eda6840c30d2a6ce8206183cfb6741030b34a9b3f081851e50da7040c28d2a6d38206143cfb69c1030940a1b4e08184a050da6840c24eaa6d3820612755369a1030938a9b4e081849c3aa9b040c24daa6d38206126d5369a1030934a9fce081849a54ea7040c24d2a74fc206126953a781030934a9c4e081849a3aadb040c24d1c62d82061260d1f6c103092e7db4e08184973eda6840c2481f6d382061240d266c103091e99b4e081848f4cda6840c247a16d38206123d0b69a103091e7dfce 49 (i - 224) else (if i < 288 then unpack 0x81881a3cda4840c40d1e6d1c2061e99a409a1030f42d204d081879f85380040c3cfb68e002061e7da489a1030f3a7a14e081879c3eda1040c3cd9e85382061e69336841030f3499b40081879a4b0a7040c3cd226d1c2061e690b6841030f348214e081879a3eea1040c3cd1f6d282061e68fb6901030f347db44081879a3d2a7040c3cd1e89382061a69636001030d34adb00081869a54da7040c34d2a6d342061a69536741030d34a9b39081869a44a1b040c34d1c54d82061a40d1f6c1030d1e7db4e 49 (i - 256) else (if i < 320 then unpack 0x81c49b54da7040e247a16d40207123d0b69c1031d54d204d0818daa69026840c695429c0020634a9d42001031a54da5000818d2a6d240040c69536900020634a9b47001031a54da2000818d2a69226840c690286d082063479436881031a3aa9b420818d1d54da0040c68e2a6d08206346d53684103183479b420818c1a3cda0840c5cfb481342062e68fb68410317347db400818b9a3d0a7040c48d1e6d08206226913684103103495b42081881a4ada0840c40d1f6d082062068f429c103103479b4a 49 (i - 288) else (if i < 352 then unpack 0x82489b40da7041244d9e713820922690b674104913485b38082489a40ea7041244d2074f020922690389c104903495b3f082481a4ad9e841240d256cf02091e99a3e9a1048f3a79fce082479a4cd9f84123cd266cf82091e692bf9c1040f3495b42082069a54d8004103479a3ed820812695367e1040934a9b3d082049a3aa9b040e690286d08207346d53684103923481b42081c89a40da1040e3cfa16d082071e6cf429c1038f3495b42081c79a42da1040e3cd2085382071e690368e1038940a1b4e 49 (i - 320) else (if i < 384 then unpack 0x83479a4ada6841a3cd256ce820d1e692b6721068f3475136083479a3895b041848d206c0020c226903674106103495b00083079a4ad9d04165cd1e6cfc20b1e692b67e105113679b4e082889a42d80041444d206d382093aa9a3e9a1049a3aa9b3f0824d1d54d9f041260d1e6cfc2093068f367a10497347db3f0824b9a3ed9f04125cd1f6ce02092e68f3a7e104923679b4e082491a42d80041248d206d382092469036781049142da70008248a042da7041244e206d38209226d1369c104913685b4e 49 (i - 352) else (if i < 416 then unpack 0x840d2568d64841e74f34913420f3499a35901079a4ada500083cd256d240041e692b6900020f3495b47001079a4ad244d083cd1d3cda5041e68e9e6d2020e2469036001069d54d1acd0834d316c000041a692a86c0020d34755b46a1069a3aa9b000834d1d54d5b041a68e3168d420d3068fb46a106983479b000834b9a3ed80041a5cd1c3cd820d20693346a106903495b00083481a4ad1b041a40d1d3cd820d1e99a359a1068f3a79b4e083479d3cda6841a3cd266c0020d1e693356c1068f3495b4e 49 (i - 384) else (if i < 448 then unpack 0xa24d1b56da6051268dab6ce8289246903674144903e85b3a0a2481b56da7051240da16d38289206cf389c144903495b3a0a2481a42d9d051240d207538289206903a781448f3881d4e0868eaa68d64042e68e9e6d08217346cf36841091a40da1000848d1b3cda1042454d206c002122869036001089b3d0a7000844d216d0800422690429c002113481b47001089a40da2000844d2042da1042268e206d08211346d136841089a3685b420844d1b40da1042268d9e6d10211286903674108923481b42 49 (i - 416) else (if i < 480 then unpack 0xe2479f42d9d07123cd216ce83891e6903a9c1c48f3481d3c0c40d1e75080062068e1e6d0830d2068f3674186903479b390c3081a3cd9d06183cd226ce8309347153674184983479b3a0c24c1a3cd9c861248d1e6ce83092468f3672184913489b3a0c2489a44d9c861240d256ce830920692b67218490347db3a0c2481a3ce9f861240d1e74f03091e70f3a9c1840934a9b3a0c2049a54d9c861024d1c54d83071269536741838934a9b390a40d2075080052068d9e750828c2069036741449a40a5b3a 49 (i - 448) else (unpack 0xd20692b46ae44983479ab97a2491a40d9d001248d1b3cda6092468d9e6ce84913471036742489a3689b3a124491a40d9d092048d9e6d3840938755346a2049a54d5cbd102479c3a79b08123cd1e74fc38e1e69036741c60f3481b3a0e24d2050d9d071268daa6ce83892469036741c4913481b3a 49 (i - 480))))))))))))))))))

def levelsAt7 : (Nat × Nat × (Nat → List Nat)) := (857, 8, fun i => unpackKW dictionary 7 8 (if i < 32 then unpack 0x61028934b1b38061028934adb4e061028934adb3c061028934a9d4e061028934a9d3c061028934a9c4e06102892c7db5006102892c7db4f06102892c7db4e06102892c7db4d0610289227db3a0610289207db500610289207db4e0610289207db3c06102891e8db5006102891e8db4e06102891e85b5006102891e85b4f06102891e85b4e06102891e85b4d06102891e7dd5006102891e7dd4e06102891e7dd3c06102891e7dc4e061028734a9b4206102871e7db42041029a3679ac004102893e85a80020c4902469a00020c3891e69a39020c20e1e69a00020c2071e69a41 56 (i - 0) else (if i < 64 then unpack 0x61028c34ada36061028c34a9b3a061028c34a9b39061028c207db00061028c1e7db3a061028b34b9a36061028a3ca1b4e061028a3ca1b4d061028a34a9b4e061028a34a9b4d061028a1e7db4e061028a1e7db4d061028958da800061028958da780061028958da700061028958da680061028944a1b4e061028940a1b4e061028940a1b4d06102893eb5b0006102893eb1b3a06102893ca5b4e06102893ca1d4e061028938a9b4e061028936a9b4e061028936a9b4d061028934c1b4e061028934c1b4d061028934b9b3a061028934b9b39061028934b5b00061028934b1b3a 56 (i - 32) else (if i < 96 then unpack 0x610296347db400610296347a14e06102923479b4206102913eda10006102913489b4206102903eda10006102903491b420610290347db420610290347a14e06102903479b47061028f42d204f061028f42d204d061028f3f0a800061028f3f0a700061028f3eea100061028f3eda380061028f3ed21cd061028f3e8db42061028f3e85b42061028f3e85b40061028f387db42061028f367a14e061028f348db42061028f348a14e061028f3489b47061028f3485b42061028f3485b40061028f348214e061028f347dd42061028f347db44061028f347a24e061028c34adb00 56 (i - 64) else (if i < 128 then unpack 0x61029f58da100061029f58da000061029f50da100061029f50da000061029b54d204d061029a60da100061029a60da000061029a60d204d061029a5cda100061029a58da100061029a58da000061029a56da100061029a56da080061029a56d1ac6061029a550a700061029a54ea100061029a54da380061029a54da200061029a54d21cd061029a44a1b42061029a40a1b42061029a40a1b40061029a3ca5b42061029a3ca1b44061029a38a9b42061029a36a9b42061029a36a9b4006102963eda10006102963eda00006102963ed204f06102963ed204d0610296347db42 56 (i - 96) else (if i < 160 then unpack 0x61038e1e7db00061038c34a9b00061038c34a9a36061038c1e7db0006103893eb1b0006103893ca1b4e061038934bdb00061038934bda36061038934b9b00061038934b9a36061038934b1b00061038934a9b4e061038934a9b3c0610389247db000610389227db0006103891e7db5006103891e7db4e06103891e7db3c061031a54da100061031a54d204d061031a3ca1b42061030f3ed204d061030f347db42061030f347a14e06103093ca1b4e06103093ca1b4d061030934a9b4e061030934a9b4d06103091e7db4e06103091e7db4d06102ac690278006102ac6902680 56 (i - 128) else (if i < 192 then unpack 0x6104913eda70006104913ed9e0006104913879b4e06104913679b4e061049134b9b3a061049134b9b390610491348db0006104913489b4e06104913489b3c06104913485b0006104913481b4e0610491347db3a0610491347db3806104913479d4e06104913479d3c06104913479c4e06104903491b3c061039a5ed1ac1061039a5cd1ac1061039a54da100061039a54d1ac6061039a3ca1b4206103923479b4206103913479b42061038f3eda100061038f349db42061038f3491b42061038f347db42061038f347a14e061038f3479b47061038e34a9b00061038e34a9a36 56 (i - 160) else (if i < 224 then unpack 0x6107123479a3606107113ed1a80061070f349db00061070f349da36061061a5cd8000061061a5cd1b00061061a5cd1ab906106123479b0006106123479a3606106113ed800006106113489b0006106113489a3606106113479b3a06106113479b3906106103491b0006106103491a36061060f3491b3a061060f3491b39061059a5cd1abb061059134b9a360610511347db0006105113479b4e061049a5cd9e000610497347db0006104973479b4e061049234bdb00061049234bda36061049234b9b00061049234b9a360610492347db0006104923479b4e06104923479b3c 56 (i - 192) else (if i < 256 then unpack 0x610a1a5cd80000610a1a5cd1b000610a1a5cd1ab9061091a5ed1ac1061091a5cd1ac1061091a3cda100061091a3cd1ac606109153479b0006109153479a3606109143479b0006109143479a36061089a5cda100061089a44da100061089a44d1ac6061089a40da100061089a3eda100061089a3d0a700061089a3cda380061089a3cda200061089a3879b42061089a3679b4206108943489b0006108943489a3606108943479b3a06108943479b3906108923479b42061081a48d1ac6061079a48da380061071a5ed1a80061071a5cd1a8006107123ed1a8006107123479b00 56 (i - 224) else (if i < 288 then unpack 0x6144913489b3906144903eda70006144903ed9d0006144903ca5b4e06144903879b4e06144903679b4e061449034b5b00061449034adb4e06144903491b4c06144903491b4b06144903491b3a06144903491b3906144903481b4e0614490347db4c0614490347db3a0614490347db380614490347a64e06144903479d4e06144903479d3c06144903479c4e061448f3e8db3a061448f387db3a061448f3879d4e061448f348db3a061448f3489d4e061438934a9b3a061438934a9b3906143891e7db3a0610d2e68d63000610b9a3cda1000610a9a5ed1a800610a9a5cd1a80 56 (i - 256) else (if i < 320 then unpack 0x6184903479b4e061499a56d8000061481a44da100061481a3cea100061481a3879b4206148133491a36061461a56d1acb061461a56d1ab9061461034adb00061461034ada3606146103479b4c06146103479b4b06146103479b3a06146103479b39061460f3489b3a061460f3489b39061459a56d8000061459a56d1b0006145903ed8000061449a56da600061449a56da580061449a56d9d00061449a56d9c80061449a44a1b3a061449a3ca5b4c061449a3ca5b3a061449a38a9b3a06144923479b4c06144923479b4b06144923479b3a06144923479b3906144913489b3a 56 (i - 288) else (if i < 352 then unpack 0x62489a3879b3a06248923479b3a06248923479b39062481234bdb00062481234bda3606248123491b0006248123491a360624812347db0006248123479b4e061c79a3879b42061c71a54d1ab9061c70f3479b3a061c70f3479b39061c61a54d1ab9061c60f3479b3a061c60f3479b39061c49a5ed1ab9061c49a54d9d00061c49a54d9c80061c49a54d5cbb061c49a3ca1b3a061c49a38a9b00061c4923479b3a061c4923479b39061c4913479b3a061c4913479b39061c48f3ed9d00061c48f349db3a061c48f349db39061c48f347db3a061c48f3479d4e061c48f3479d3c 56 (i - 320) else (if i < 384 then unpack 0x8143091e7db3a0648a9a3cd1acb0648a9a3cd1ab90648a1a3cd1ab90644a1a44d1ab90640a9a5ed1a800640a9a48d1a8006409153479b0006409153479a36063891a3cd1ab9063879a4ed1ab9063091a3cd1acb063091a3cd1ab9063089a44d1ab9063081a48d8000063081a48d1b00063081a48d1acb063081a48d1ab906308123479b0006308123479a36062c89a44d8000062491a5ed1acb062491a5ed1ab9062491a3cda600062491a3cda580062491a3cd9d00062491a3cd9c80062491a3cd5cbb062491a3ca5b00062491a3879b00062489a44d9d00062489a44d9c80 56 (i - 352) else (if i < 416 then unpack 0x8144903481b3c081448f42da800081448f42da780081448f42da700081448f42da680081448f42d1bcd081448f428db00081448f4085b4e081448f4085b4d081448f3e85b3a081448f3885b00081448f3881b4e081448f3689b4e081448f3685b4e081448f3685b4d081448f3681b4e081448f3681b4d081448f3679c4e081448f3495b3a081448f3485b3a081448f3485b38081448f3481d4e081448f3481d3c081448f3481c4e081438f3481b42081431a54da10008143103479b42081430f3eda100081430f3489b42081430b34a9a36081430934a9b3a081430934a9b39 56 (i - 384) else (if i < 448 then unpack 0x81449b54da680081449b54d1bcd081449b3cc9b4e081449b3cc9b4d081449b38a9b00081449a60d9c00081449a42cdb00081449a42cdab6081449a42c1b00081449a42c1ab6081449a40c1b4e081449a40c1b4d081449a40a5b00081449a40a1b3a081449a40a1b38081449a36cdb00081449a36cdab6081449a36c1b00081449a36c1ab6081449a36adb00081449a36a9b3a081449a36a9b3808144963e85b0008144963e85ab60814496347db3808144923481b0008144913481b3a08144903e85b0008144903679b4e08144903495b0008144903485b0008144903481b4e 56 (i - 416) else (if i < 480 then unpack 0x81479a4085b40081479a3881b42081479a3689b42081479a3685b42081479a3685b40081479a3681b42081479a3681b40081479a3679d42081479a3679b4408146103481b00081460f3481b3a081452050d1acd081451b54d1acd081451a40a1b00081451a40a1ab6081451a36a9b00081451a36a9ab6081450f42d1acd081450f3679b4e081450f3679b4d081450f3485b00081450f3485ab6081450f3481b4e081450f3481b4d08144a166d1acf08144a166d1acd08144a050da70008144a050da680081449f42cdb00081449f42cdab6081449b66d1acd081449b54da700 56 (i - 448) else (if i < 512 then unpack 0x814d1b54da0000814d1b54d1ac30814d1b3cc9b420814d1b3cc9b400814c9a3ed1ac30814b1f42d1ac00814b1a3ed20430814b1a3679b420814b1a3679b40081489a40da100081481a40da100081481a3679b4208147a1690278008147a1690268008147a042d204d081479f42da100081479f42da000081479b42d204d081479b40d204d081479b3d0a700081479b3cd21cd081479b3879b42081479a4ada100081479a42da100081479a42da000081479a42d1ac3081479a410a700081479a40ea100081479a40da380081479a40da200081479a40d21cd081479a4085b42 56 (i - 480) else (if i < 544 then unpack 0x81848f3479d3f081848f3479d3c081848f3479c4e081848f3475136081848f34712b6081841a54d1ac1081840f3479b42081840f3479b41081840934b1a35081840934a9b00081840934a9a360818409347943608184091e68fb6081839a54d1ac1081838f3479b42081838934a9b00081838934a9a3608183891e7db000814fa166d1ac00814daa69026800814d9e64d204d0814d2166d1ac00814d2160d1ac00814d2060da1000814d2060da0000814d2060d204d0814d2050da1000814d2050da0000814d2050d1ac30814d1b66d1ac00814d1b60d1ac00814d1b54da100 56 (i - 512) else (if i < 576 then unpack 0x8184903479b3c08184903474f36081848f4cd1acd081848f42d1acd081848f3eda700081848f3eda680081848f3ed9e00081848f3ed1f4d081848f3a79b4e081848f3a79b4d081848f387db00081848f3879b4e081848f3874f36081848f3679b4e081848f3679b4d081848f3499b00081848f3499ab6081848f3495b4e081848f3495b4d081848f3495b3a081848f3495b39081848f3489b3c081848f3485b00081848f3485ab6081848f3481b4e081848f3481b4d081848f347db3f081848f347db3e081848f347db3a081848f347db38081848f3479fce081848f3479d4e 56 (i - 544) else (if i < 608 then unpack 0x81849a3aada35081849a3aa9b00081849a3aa9ab6081849a38c5a35081849a38a9b00081849a36a9b00081849a36a9ab60818498347da3508184983479b0008184983479a3608184973ed1acd08184973489b000818497347db000818497347dab608184973479b4e08184973479b4d08184973479b3a08184973479b3908184973470f3608184923479b0008184923479a3608184913489b0008184913489a3608184913479b3a08184913479b3908184903499a3508184903495b0008184903495a360818490347db0008184903479b4e08184903479b3f08184903479b3d 56 (i - 576) else (if i < 640 then unpack 0x81858f3495b00081858f3479b3f081851e50d1acd081851a54d8000081851a54d1acd081851a3ca1b00081850f3ed1acd081850f347db00081850f3479b4e08184a050d1acd081849d54d1acd081849c3aa9a35081849b54d1acd081849a62d8000081849a58d8000081849a56d8000081849a54da700081849a54da680081849a54d9f80081849a54d9f00081849a54d9e80081849a54d9e00081849a54d9d00081849a54d9c80081849a54d9c00081849a54d5cbd081849a54d1f4d081849a4aa1b00081849a44a1b00081849a40a1b00081849a40a1ab6081849a3ca1b38 56 (i - 608) else (if i < 672 then unpack 0x81879a3879b42081879a3679b42081869a58d1a80081869a56d1a80081869a54d8000081869a54d5b00081869a54d1b00081869a54d1acd081869a54d1ab9081869a44a1a35081869a3ca1b00081869a38a9a350818690347da3508186903479b0008186903479a36081868f3ed1acd081868f3489b00081868f347db00081868f347dab6081868f3479b4e081868f3479b4d081868f3479b3a081868f3479b39081868f3470f36081861a54d800008186103479b00081860f3ed8000081860f3489b00081860f3479b3a081859a54d800008185973479b0008185913479a36 56 (i - 640) else (if i < 704 then unpack 0x818b9a3cd204d081891a3cd1ac1081889a44d1ac1081889a3cda100081881a4ad1ac1081881a3cda100081881a3cda080081881a3cd1ac9081879f6902680081879d3cd204d081879b3cd204d081879a4cd1ac0081879a4ada100081879a4ada080081879a4ada000081879a4ad204d081879a42d1ac0081879a40da100081879a40d204d081879a3eda100081879a3eda000081879a3ed1ac8081879a3d0a700081879a3cea100081879a3cda500081879a3cda480081879a3cda400081879a3cda380081879a3cda200081879a3cd244d081879a3a79b42081879a3a79b40 56 (i - 672) else (if i < 736 then unpack 0x82048f3495b00082048f3479b3f082048f3479b3d082048f3474f36081c79a40da100081c79a3679b42081c70f3481b00081c60f3481b00081c49a40a1b00081c49a36a9b00081c4923481b00081c4913481b00081c48f3e85b00081c48f3679b4e081c48f3495b00081c48f3485b00081c48f3481b4e081c48f3481b3c0818d2a6d080000818d2a6d040000818d2a6d000000818d2a69026800818d2a68d64800818d2a68d64000818d2050d1ac00818d1d54d1ac00818d1b54d1ac00818c1a3cd1ac10818b9a3ed1ac00818b9a3cda1000818b9a3cda0800818b9a3cda000 56 (i - 704) else (if i < 768 then unpack 0x82491a42d1a80082491a40d8000082491a3679b00082489b3cda700082489a42d8000082489a40da700082489a40d9e00082489a40d9d00082489a40d9c00082489a4085b00082489a3881b00082489a3689b00082489a3685b00082489a3681b00082489a3679b3a082489a3679b3808248923481b00082481a4ad1abd082479d3cd1f4d082479a4cd1abe082479a4ad9f80082479a4ad9f00082479a4ad9e80082479a4ad9e00082479a4ad1f4d082479a3a79b3f082479a3a79b3e082069a54d1a80082068f347da35082068f3479b00082049a54d1abd082049a3aa9a35 56 (i - 736) else (if i < 800 then unpack 0x834b9a3879a35083481a4ad1a80083481a3a79a35083479d3cd1acd083479a4cd1a80083479a4ad8000083479a4ad5b00083479a4ad1b00083479a4ad1acd083479a4ad1ab9083479a3a89a35083479a3a79b00083479a3a79ab6083479a3895a35083091a40d1a80083089a40d8000083081a4ad1a80083079a4ad8000082c89a40d8000082889a42d1a80082889a40d8000082889a3679b000824d1d54d1abe0824c1a3cd1abd0824b9a3ed1abe0824b9a3cd9f800824b9a3cd9f000824b9a3cd9e800824b9a3cd9c000824b9a3cd5cbd0824b9a3a79b000824b9a3679b00 56 (i - 768) else (if i < 832 then unpack 0xa2c81a40d80000a2481b3cda7000a2481a40d9d000a2481a40d9c000a2481a36adb000a2481a3685b000a2481a3681b000a2481a3679b4c0a2481a3679b3a0a2481a3679b380a2479a3881b3a0a2479a3689b3a0a1c48f3481b3a0a184903479b3a0a184903479b390a1848f3489b3a0a1848f3489b390848a9a40d1a800848a1a40d1a800844d206d080000844d1b3cda1000844a1a40d8000083cd2568d6480083cd2568d6400083cd1d3cd1ac8083891a40d1a800834d3168d40000834d2550d1a800834d1d54d1a800834c1a3cd1a800834b9a3ed1a800834b9a3cd8000 56 (i - 800) else (unpack 0x124091a3679b00102479c3a79a35102479a3cd5cbd0e2479a40d9d000e2479a3679b3a0c3481a3cd1ab90c24c1a3cd1ab90c2491a3cd1ab90c2489a44d1ab90c2481a4ad1ab90c2481a3cd9d000c2481a3cd9c800c2481a3cd9c000c2481a3cd5cbd0c2481a3879b000c2481a3679b000c2479a3879b3a0c2049a54d1ab90c2049a38a9a350c2048f3479b3a0c2048f3479b390c2048f3470f360c1c49a54d1ab90c1c48f3479b3a0c1c48f3479b39 56 (i - 832)))))))))))))))))))))))))))))

def levelsAt8 : (Nat × Nat × (Nat → List Nat)) := (714, 9, fun i => unpackKW dictionary 7 9 (if i < 32 then unpack 0x6102891e7db4d000c205123cfb678001840a2479f6ce8003081448f3ed1bcd06102891e7d1b6000c205123cfa16c001840a2479f42d5b03081448f387db0006102891e70f369c0c205123cd9e6d381840a2479b3cda683081448f3491b3a06102891e69236720c205123cd236c001840a2479a44da703081448f3489b3c06102891e690b6000c205123cd216ad81840a2479a40da703081448f3481b4d06102891e68fb6740c205123cd1f6ce01840a2479a3cea703081448f3479d3c06102891e68f389c0c2050e695346b041840a1c79a3cda103081438934a9b00061028712695346c0c2050e2479f6c001040a24d1b3cd400106103891e69a00 63 (i - 0) else (if i < 64 then unpack 0x61028934794b6000c2051268f286ce81840a24d1e50d9c03081449a38a9b000610289346d536000c2051268daa6ad81840a24b1f6c0000308144963ed5b0006102892c7da359e0c2051258fb46b341840a24b1a3ed80030814496347dab606102892c68f369c0c2051258d1e6d341840a2491a3cd800308144923479a360610289227db00000c2051244d226c001840a2489a44d1b0308144913479b3a06102892268f36720c2051240fb600001840a2481a48d800308144903491a3606102892068fb6000c2051240d1e6d381840a2481a3cd9e03081448f42d1acf06102891e85a359a0c205123cfb6a0001840a2479f6d3c003081448f3eda700 63 (i - 32) else (if i < 96 then unpack 0x6102893eb5a35000c205127d63600001840a24fac6ad8003081449f50d800006102893ea1ab6000c20512794369c001840a24f286d34003081449b54d1acd061028934c1b00000c20512698356c001840a24d3068d6683081449a5cd8000061028934b9a36000c20512697346ae41840a24d2d68d4003081449a58d8000061028934b1ab6000c20512696346adc1840a24d2b6c00003081449a56d1b00061028934ada35760c20512695369c001840a24d2a6d34003081449a54d9e00061028934a9b3a000c205126953672001840a24d2a6ce0003081449a54d5cbb061028934a9a379a0c20512691286c001840a24d2050d8003081449a40a1ab6 63 (i - 64) else (if i < 128 then unpack 0x61028c207da35000c2051840d1e6c001840a3081a3cd1b03081460f3ed8000061028c1e69136000c205183cd2268d81840a3079a3cd9d03081460f3479b39061028b3eb1a35000c20516697346a001840a2cd2c68d4003081459a54d8000061028b34a9a36000c20516695346aec1840a2c89f68d400308145913479a36061028b1e7db00000c205163cd2468d81840a28f2868d6683081451a54d8000061028a34a9ab6000c20514695346b341840a28d1e50d8003081451a3ca1ab6061028a1e7da359a0c205143cd1f6c001840a2879a3ed5b03081450f3479b4e061028a1e68f369a0c20512b1a359e001840a256346b3400308144a050d1acd 63 (i - 96) else (if i < 160 then unpack 0x61028f3eda100000c2051e7db4000001840a3cfb4813c003081479f6902680061028f3e85a35800c2051e6cf3481341840a3cd246d08003081479a44da100061028f3489b41000c2051e691346b181840a3cd2168d6003081479a40da100061028f3481b40000c2051e6903481341840a3cd1f6d08003081479a3eda000061028f347da40860c2051e68fb46b0c1840a3cd1e8538003081479a3cea100061028f3479b47000c2051e68f3688001840a3cd1e690e683081479a3879b42061028f346cf36840c2051e68d9e6d001840a38d2a68d4003081470f3ed1a80061028c34ada35000c205186953600001840a30d2a68d8003081461a54d1ab9 63 (i - 128) else (if i < 192 then unpack 0x61029f50d1ac0000c2053ca1a409a001840a698346b000030814d2e68d6080061029a58d1ac0000c20534ada3582001840a6953684000030814d2a6d04000061029a54da000000c20534a9a409a001840a695346b180030814d2a68d6280061029a54d1ac3000c20534814346b001840a68f286d080030814d1e50da000061029a3ca1a35860c205346d5346b001840a58fb480000030814b1f68d60000610296347da40000c2052c68fb46b001840a58d1e6d080030814b1a3cda00006102963479a409a0c2052468f346b041840a44d2268d6083081489a3cda10006102903491a35820c2052068f3684001840a40d1e6d04003081481a3cd1ac6 63 (i - 160) else (if i < 224 then unpack 0x610389247da35000c2071248d1e6c001840e2491a3cd1b03081c4913ed1a8006103892268f36000c2071244d1e68d81840e2479f6c00003081c48f349db0006103891e693b46c0c207123cd246c001840e2479a48d1b03081c48f347db0006103891e68f369c0c207123cd1e6cf01840c695346b000030818d1e50d1ac0061030f347da35800c2061e68f3684001840c3cd1e6902683081849e50d1acd061030934a9b00000c20612695356c001840c24d2a68d6683081849a3ca1b00061030934794356c0c206123cfb46b341840c2479a3ed8003081848f347dab606103091e68f369c0c206123cd1e6d341840a7d63480000030814fac68d6000 63 (i - 192) else (if i < 256 then unpack 0x6104913479b39000c2092268f3670001841244d1e6ae5d83082489a3879b000610491346cf36000c2092248d1e6c00184124491a3cd1b03082481a48d1abb061048f3491b3c000c20734a9a3582001840e48d1e68d6083081c89a3cd1ac1061038f349da35820c2071e692346b041840e3cd1e6d08003081c79a3cd1ac6061038e34a9a35000c2071c3cfb46a001840e3879a3cd8003081c70f3479a36061038c34a9a35000c207183cfb46a001840e3079a3cd8003081c60f3479a3606103893eb1a35000c20712697b46a001840e24d2e68d4003081c49a58d1a80061038934a9b00000c20712695346c001840e24d2a68d5d83081c49a3ca1b00 63 (i - 224) else (if i < 288 then unpack 0x61060f3491a36000c20c1e692346ae41841644d2e68d4003082c89a3ed1a8006105913479b00000c20b2268f346c001841644d1e68d5d83082c79a48d1abb0610511347da35000c20a2268f36000018412697346aec0030824b9a3ed1a8006104973479b00000c20924697b46a001841248d2e68d4003082491a3ed1a8006104923479b00000c2092468f346c001841248d1e68d5d83082489a5cd8000061049134b9a36000c20922697346ae41841244d2368d4003082489a44d800006104913489a36000c20922691346aec1841244d2168d4003082489a40d80000610491347db00000c2092268f369c001841244d1e6cf0003082489a3cd9d00 63 (i - 256) else (if i < 320 then unpack 0x61448f3470f36740c28712695346ae41850e2479a3cd9d030a1c48f3479b390610a1a5cd1a80000c2123479a3582001842454d1e68d40030848a1a3cd1a80061089a5cd1ac1000c2113489a3582001842268f3684000030844d1e68d630006108953479a35000c21128691346a001842250d1e6c000030844a1a3cd1b0006108943479a35720c2112468f346b041841e692346b18003083891a3cd1a8006107113479a35000c20e1e693b46a001841c3cd2468d40030830d2e68d400006106123479a35000c20c227da3500001841844d2268d4003083089a3cd800006106113479a36000c20c2268f346ae41841840d2468d4003083079a48d8000 63 (i - 288) else (if i < 352 then unpack 0x61458f3489b00000c28b1e691346c0018512695b46b2c0030a24d2b68d5c8006144923479a35960c2892468f346ae41851244d2268d5c830a2481a5ad1a80061449034adb00000c28920695b46c001851240d246c000030a2481a48d1b0006144903491a35960c28920692346ae41851240d226c000030a2481a44d1b0006144903481b00000c2892068fb600001851240d1e6d380030a2481a3cda60006144903479b4b000c2892068f3674001851240d1e6ce40030a2481a3cd9c0006144903479ab9760c2892068f296c001851240d1c3cd80030a2481a3679b0006144902468f36000c2892048d1e68d8185123cd226ce80030a2479a44d9c80 63 (i - 320) else (if i < 384 then unpack 0x61c4923479a35720c3892268f346ae4187123cd2768d5c830e2479a3cd9d00061c48f3479b39000c3891e68f3572ec187123cd1c3cd80030c2481a3cd8000061499a56d1a80000c29334794b46a0018520691346b040030a40a9a3cd1a8006148133491a35000c2902668fb46a00185204cd1e6c000030a4099a3cd1b00061479a44d1ac5000c28c20695b46a001851840d1e6c000030a3081a3cd1b0006146103479a35960c28c2068f346ae4185183cd2268d5c830a2cd2b68d4000061459a44a1a35000c28b34715346a001851640fb46a000030a2c81a3cd800006145903479a36000c28b1e7d1b46a00185163ce1f68d40030a2c79a46d1a80 63 (i - 352) else (if i < 416 then unpack 0x81430b1e7da350010286163cd1e68d82050c24d2a6c000040a1849a54d1b00081430934a9a3572102861240d1e6c002050c2481a3cd1b040a1848f3ed800008143091e691360010286123cd2268d82050c2479a3cd9d040a1848f3479b3906409153479a35000c6103491a35000018c2048d1e68d40031644d2268d4000062c89a3879a35000c4923479a3596001892468f346ae40031248d1e52d1a80062491a3879a35000c4913489a3572001892248d1e68d5c83124091a5ed1a8006248123491a35000c4902468fb46a001892048d1e6c00003124091a3cd1b00061c70f3479a35720c38c1e68f346ae418712695346ae40030e24d1c54d1a80 63 (i - 384) else (if i < 448 then unpack 0x81448f3685a359a102891e6d0346b34205123cd9e6d380040a2479b3cda680081448f3679a379a102891e6ce1e6c00205123cd256c000040a2479a42d8000081448f3485ab600102891e690b46adc205123cd206d380040a2479a40da680081448f3481b3c00102891e690367400205123cd206ce00040a2479a40d1bcd081448f34810b600102891e690216ad8205123cd1c40d80040a2479a3689b00081448f346d0b600102891e68da16ad8205123cd1b40d80040a2479a3681ab6081448f346cf3674102891e68d9e6ce02050e2479a40d80040a18d2a68d608008143103479a3582102861e691346b042050c3cd1e6d080040a1859a54d1a80 63 (i - 416) else (if i < 480 then unpack 0x81449a40c1a359a1028934814b46a0020512690286c000040a24d2050d5b00081449a40a1a356e10289346d9b46a002051268db068d40040a24d1b56d1a80081449a36a9b000010289346d5356c002051268daa68d5b840a24d1b3cc9b00081449a36799356c102892c7d0b46a002051258d1f68d5b840a24b1a3cd9c000814496346cf3600102892c68d9e6ad82051248d2068d40040a2489a40d800008144903e85a35001028920692b46a002051240d2168d40040a2481a40d80000814490346cf3600102891e85a359e00205123d0b46b340040a247a146d1a80081448f4085a359a102891e7d0b60000205123cfa16ad80040a2479c42d1a80 63 (i - 448) else (if i < 512 then unpack 0x81479a4085a35801028f346d0b46b002051e68da068d60040a3cd1b3cda100081479a3679b40001028f346cf346b0c2051840d2068d40040a3079a40d8000081459a36a9a35001028b1e7d0b46a00205163cd206c000040a28d2050d1a80081451a36a9a35001028a3268fb46a00205143cd9e68d66840a2879a42d1a80081450f3481b00001028a1e690356c00205143cd2068d66840a2879a3ed1ac3081450f346cf36001028a1e68d9e6ad820512814346b340040a24fa166d1a80081449b54d1acd001028936799346b34205126ce2a68d40040a24d3068d5b80081449a42cda35001028934858346a0020512690306c000040a24d2060d5b00 63 (i - 480) else (if i < 544 then unpack 0x81848f34751346a103091e68e9e6c00206123cd1d3cd5b040c2479a3895a35081848f3470f3600103091e68d9e6c00206123cd1b3cd5b040c2079a3cd1ac1081840934a9a3500103081268f2868d4206102479a3ed1a840c2048f3479b0008184091e68f346c103071e68f346b042060e24d2a68d40040c1c48f3ed1a8008183891e68f360010307123cd1e68d820534818346b000040a6902868d60000814d1b54d1ac0001029a36799346b002053268f346b0c0040a58d1e69021800814b1a3679a35801028f3e85a3580002051e6cf3481340040a3cd2168d6000081479a40da100001028f3481b4000002051e6903481340040a3cd2068d6180 63 (i - 512) else (if i < 576 then unpack 0x8184903479a357a103092068e9e68d4206123cfb46b340040c2479d3cd1acd081848f387da3500103091e70e9e68d4206123cd9e68d66840c2479a4cd1a80081848f3495b0000103091e692b56c00206123cd2568d80040c2479a4ad1acd081848f3495a3572103091e691360000206123cd2168d40040c2479a40d8000081848f3481ab600103091e690346b34206123cd1f6c000040c2479a3ed5b00081848f347da357c103091e68f369c00206123cd1e6d340040c2479a3cd9f80081848f3479b3e00103091e68f367a00206123cd1e6cf00040c2479a3cd9d00081848f3479b3900103091e68f367000206123cd1e6ae5e840c2479a3cd1f4d 63 (i - 544) else (if i < 608 then unpack 0x81849a54d8000001030934a9ab6000020612695346c000040c24d2a68d6680081849a54d1abe001030934a9a357a0020612695346ae40040c24d2550d1a80081849a44a1a35001030934814346a002061268f286c000040c24d1d54d1a80081849a38a9a350010309346d5346a002061260d1e68d40040c24b9a44d1a800818497347da3500103092e68f360000206125cd1e6ad80040c24b9a3cd1b0008184973479a359a103092e68f346ae4206125cd1c3cd1a840c2491a3cd1a8008184913489a3500103092268f3600002061244d1e68d80040c2489a3cd1ab908184903495a3500103092068fb46a002061240d1e6c000040c2481a3cd1b00 63 (i - 576) else (if i < 640 then unpack 0x81879a3cd1ac8001030f3474f346b002061e68d9e68d60040c34d2a68d4000081869a3ca1a35001030d2068f346a002061a3cd2268d40040c3479a3ed1a80081868f3479b00001030d1e68f356c002061a3cd1e68d80040c3479a3cd1acd081868f3479a35721030d1e68e1e68d420618695346a000040c3081a3cd1a80081860f3ed1a80001030c1e691346a00206183cd1e6c000040c2cd2a68d400008185973479a35001030b2268f346a00206163cd2568d40040c2c79a3cd8000081851a54d1a80001030a34794346a00206143cd1f68d40040c2879a3cd8000081850f3479a359a1030934c5a35000020612696346a000040c24d2b68d4000 63 (i - 608) else (if i < 672 then unpack 0x82479a4ad1abd001048f3474f346af82081a3cd1e68d4004102479a4ad1a80082048f3479a357a104091e68e9e68d42071c3cd2068d40040e3079a40d1a80081c49a40a1a350010389346d5346a002071248d2068d40040e2489a40d1a80081c48f3e85a3500103891e692b46a00207123cd2168d40040e2479a40d8000081c48f346cf36001031a54d1ac1000020634a9a3580000040c5cd1e68d60800818b9a3cd1ac000103113479a3582002062068f346b040040c3cd2568d6080081879a4ad1ac0001030f3481a3580002061e68fb46b000040c3cd1e6d08000081879a3cda080001030f3479b4000002061e68f3481340040c3cd1e68d6480 63 (i - 640) else (if i < 704 then unpack 0xa2481a36ada350014490346d0b46a002892068da068d40051240d1b3cd80000a184903479a3572143091e691346ae421128690346a000041a5cd1e68d4000083479a4ad1a80001068f3474f346a0020c22690346a00004183cd2568d4000082c89a40d1a800010591346cf346a0020a22690346a000041444d1b3cd1a800824b9a3cd1abe00104973479a357a002092e68e9e68d4004125cd1b3cd1a80082491a40d1a800010492346cf346a0020922690b46a000041244d206c00000082489a4085a35001049134710346a002092268da268d40041244d1b42d1a80082489a3681a350010491346cf3600002092248d2068d4004123cd2568d5f00 63 (i - 672) else (unpack 0x4902468d9e68d40061240d1e68d5c800c2481a3879a350018490346cf346a00308123cd1e68d5c86102479a3879a350c1c48f3479a357214813346cf346a0028b20690346a000051440d1b3cd1a80 63 (i - 704)))))))))))))))))))))))))

def levelsAt9 : (Nat × Nat × (Nat → List Nat)) := (268, 10, fun i => unpackKW dictionary 7 10 (if i < 32 then unpack 0x6102891e70fb46a001840a2479b3cd1acd06102891e6923600001840a2479a48d1b0006102891e692346ae41840a2479a46d1a8006102891e6913600001840a2479a44d1b0006102891e691346aec1840a2479a42d1a8006102891e6903600001840a2479a40d5b0006102891e690346b341840a2479a3ed800006102891e68fb56c001840a2479a3ed1ab706102891e68f369c001840a2479a3cda68006102891e68f3678001840a2479a3cd9d0006102891e68f3672001840a2479a3cd9c0006102891e68f3572ec1840a2479a3cd1bcd06102891e68e1e6c001840a2479a3679b0006102891e68d9e6ad81840a1c79a3cd1ac1061028712695346a001840a1c48f3ed1a800610287123cd1e6c001840a1c48f3479a36 70 (i - 0) else (if i < 64 then unpack 0x61028934a9a356e001840a24d2250d1a80061028934814346a001840a24d1e52d1a800610289347943600001840a24d1e50d5b00061028934794346adc1840a24d1c54d1a800610289346d5346a001840a24b1f68d400006102892c68fb46a001840a24b1a3cd800006102892c68f356c001840a24b1a3cd1acd06102892468f346a001840a2489f68d4000061028922691346a001840a2489a3cd800006102892268f346c001840a2489a3cd1ab90610289207da3500001840a2481a48d1a8006102892068fb46a001840a2481a3cd800006102892068f346c001840a2481a3cd1abb06102891e7db0000001840a2479f6ad800006102891e7da359e001840a2479f68d668006102891e7d1b46a001840a2479f42d1a80 70 (i - 32) else (if i < 96 then unpack 0x61028c1e691346a001840a3079a3cd8000061028c1e68f346c001840a3079a3cd1ab9061028b34a9a3500001840a2cd1e50d1a80061028b2268f346a001840a2c79f68d4000061028b1e692346a001840a2c79a3ed1a80061028b1e68f3600001840a2c79a3cd1b00061028b1e68f346aec1840a28d2a68d4000061028a34794346a001840a2879a3ed1a80061028a1e68f3600001840a2879a3cd5b00061028a1e68f346b341840a24fac68d400006102893ea1a3500001840a24f2868d6680061028934c1a3500001840a24d2e68d4000061028934b1a3500001840a24d2b68d4000061028934a9b0000001840a24d2a6ad8000061028934a9a3600001840a24d2a68d6680061028934a9a3576001840a24d2a68d5c80 70 (i - 64) else (if i < 128 then unpack 0x6103091e68fb46a001840c2479a3cd800006103091e68f356c001840c2479a3cd1acd061029a54d1ac100001840a695346b00000061029a3ca1a4000001840a68f2868d600006102963479a4000001840a58d1e68d600006102913479a3582001840a40d1e68d6080061028f3ed200000001840a3cfb46b00000061028f3491a3582001840a3cd2268d6080061028f3481a3580001840a3cd1f6900000061028f347da3580001840a3cd1e6d08000061028f3479b4100001840a3cd1e6d00000061028f3479a409a001840a3cd1e6902180061028f3479a358c001840a3cd1e68d6280061028f3479a3586001840a3cd1b3cd1ac0061028e1e68f346a001840a30d2a68d4000061028c2068f346a001840a3079f68d4000 70 (i - 96) else (if i < 160 then unpack 0x6105113479a350000184125cd1e68d400006104923479a3500001841244d2e68d400006104913489a3500001841244d2068d40000610491347da3500001841244d1e6c0000006104913479a3600001841244d1e68d5d8006104913479a3572001841244d1c3cd1a800610491346cf346a00184124491a3cd1a80061048f3491a3576001840e3cd1e68d6080061038e1e68f346a001840e3079a3cd1a80061038934a9a3500001840e24d1e50d1a8006103892468f346a001840e2489a3cd1a8006103891e7da3500001840e2479a4ed1a8006103891e692346a001840e2479a3ed1a8006103891e68f3600001840e2479a3cd1b0006103891e68f346aec1840c3cd1e68d6000061030934a9a3500001840c24d1e50d1a80 70 (i - 128) else (if i < 192 then unpack 0x8143091e68f346c002050c2479a3cd1ab906248123479a350000187123cd1e68d5c80061c48f3470f346a001861240d1e68d400006148133479a3500001851840d1e68d400006145903479a350000185163cd2268d4000061458f3470f346a001851440d1e68d4000061449034ada3500001851240d2468d400006144903489a3500001851240d2068d40000614490347da3500001851240d1e6c0000006144903479a3600001851240d1e68d658006144903479a3572001851240d1e52d1a8006144903470f346a001851240d1b3cd1a8006144902468f346a00185123cd2268d5c8006143891e68f346ae41842268f346b0400006108943479a3500001841844d1e68d4000061060f3491a3500001841644d1e68d4000 70 (i - 160) else (if i < 224 then unpack 0x81449a36a9a3500002051268d9e64d1a8008144963479a356e002051258d1b3cd1a8008144913481a3500002051240d2068d40000814490346cf346a00205123cfa168d4000081448f3679a359a00205123cd9c3cd1a80081448f3495a350000205123cd2168d4000081448f3481b000000205123cd206ad8000081448f3481a359a00205123cd2068d5b80081448f34810b46a00205123cd1c40d1a80081448f346d1346a00205123cd1b42d1a80081448f346d0346a00205123cd1b3cd8000081448f346cf356c00205123cd1b3cd1ab708143891e690346a002050c3cd1e68d6080081430b1e68f346a002050c24d2a68d400008143092068f346a002050c2479f68d400008143091e691346a002050c2479a3cd8000 70 (i - 192) else (if i < 256 then unpack 0x81849a3ca1a350000206125cd1e68d400008184913479a3500002061240d1e68d4000081848f3495a350000206123cd2268d4000081848f3481a350000206123cd1f68d4000081848f3479b000000206123cd1e6ad8000081848f3479a360000206123cd1e68d6680081848f3479a357c00206123cd1e68d5e80081848f3479a357200206123cd1d3cd1a80081848f3470f346a00206123cd1b3cd1a8008184091e68f346a002060e2479a3cd1a80081479a40d1ac000002051e68d9e68d6000081460f3481a350000205163cd2068d4000081458f346cf346a002051464d1e68d4000081450f3481a350000205143cd1f68d4000081450f3479a358600205143cd1b3cd1a80081449a40c1a350000205126902868d4000 70 (i - 224) else (unpack 0xa2481a3679a35000020922690346a00000082489a3679a350000207123cd2068d4000081c48f346cf346a002061e68f346b04000081879a3cd1ac000002061a3cd1e68d4000081860f3479a350000206163cd1e68d4000081850f3479a35000020612695346a00000 70 (i - 256)))))))))))

def levelsAt10 : (Nat × Nat × (Nat → List Nat)) := (35, 10, fun i => unpackKW dictionary 7 10 (if i < 32 then unpack 0x81448f346cf346a002050c2479a3cd1a8006144903479a3500001841244d1e68d400006103891e68f346a001840c2479a3cd1a80061028f3479a4000001840a3cd1e68d6080061028f3479a3580001840a3079a3cd1a80061028b1e68f346a001840a2879a3cd1a80061028934a9a3500001840a24d1e50d1a8006102892c68f346a001840a2489a3cd1a8006102892068f346a001840a2479f68d400006102891e692346a001840a2479a44d1a8006102891e690346a001840a2479a3ed1a8006102891e68f3600001840a2479a3cd5b0006102891e68f346c001840a2479a3cd1acd06102891e68f346aec1840a2479a3cd1ab906102891e68f346adc1840a2479a3879a3506102891e68d9e68d41840a1c48f3479a35 70 (i - 0) else (unpack 0x206123cd1e68d4000081450f3479a350000205123cd2068d4000 70 (i - 32))))

def levelsAt11 : (Nat × Nat × (Nat → List Nat)) := (1, 9, fun i => unpackKW dictionary 7 9 (unpack 0x3081448f3479a35 63 (i - 0)))

def c0b0Levels : Nat → (Nat × Nat × (Nat → List Nat))
  | 4 => levelsAt4
  | 5 => levelsAt5
  | 6 => levelsAt6
  | 7 => levelsAt7
  | 8 => levelsAt8
  | 9 => levelsAt9
  | 10 => levelsAt10
  | 11 => levelsAt11
  | _ => emptyTable

def hintsAt5 (i token : Nat) : Nat :=
  kwHintFind 0xcd0006106280010418d000410628001040044004106280008418d0002106280008418a0000103280018418d000010628000040cd000610334000040cd000210334001840cd000410334000840cd00001031c001040cd00061031c001840cd000010328000040c700041031c0008400a0004100340008400a00021 3 (unpack 0xef7bdef7bdef7bdef7bdef7bdef39bd6738c6318bdab5ad6b394a308421083dee6b16a5292841ce7398c5294a5294a418c6318c6318c6318c6318820 5 i) (unpack 0xef7bdef7bdef7bdef7bdef7bdef39bd6738c6318bdab5ad6b394a308421083dee6b16a5292841ce7398c5294a5294a418c6318c6318c6318c6318820 5 (i+1)) token

def hintsAt6 (i token : Nat) : Nat :=
  kwHintFind 0x31000b41063502a8418a40ac1001202f0424d00ac106400298400400ba10f4c0290419000a4106340288400700ae1001c02e0400700b2106400280400400b81001c02b0418a00a01001c02a8400700a8106290278400d00b61003402d0400d00b0106400270401000ae1001002d8400400b4103400278400700ae106340270401000a2100280290418a409a109340268400d00b01001c02c8419000981004002a0400400b21001002c040d0009a1001c02b0418a00981001c02a8400700a8106280260400700a610c40024840d00096106350230418a408e109340238419000901004202f0401080ba106290208418a0088100290210400440901063402204004408e1062a0218418a00881001102304004408a1063501e8418a407c10640021841900084106400208419000801093401f04190007e1001002e8431000761062801c840ca009610c4001b0419000721063501a8418a406e1001101e0400440761062901b0400440741062801c8424d006e1064001c040cd00941093401b040cd00921004202e0431000661034002584007c06210f4c019041908068103420250400d406410640019840d0009210f4c018843d300601093501804007406010640018843d3005e10935017840d080781004202d840d000761004002d04310005e1064001904310005a1034001c8424d005c1063401a040d00070109340168418d006610942017040d0806e1001d01784250005a1034001b0424d005c1034001a8424d005a1001c02d8400700b410640019041900062103420228401080b21001c02c840d080741004202c0400700b010934016040d0007e10942016040d0807c10934016040d0007a103400258419000561034c025040d300921004002b8400700ae10934015040d0009010942015040d0808e1004202b0424d0054103400230401000aa1034c0228401000a810334022040074054103400218401000a610340021040d00082103400200424d00521034001f8400700ac10940014840d3007c100280298400700aa1001c02a0424d00521034001e840d300781034c01d840d300741034001c8424d005010634015840d0007010940014040d3006e1034c01b0424d00501034001a840ca0060100400288400a00a41064001384250004c109340128418d004e1031c02404250004a1031c0238424d004a1031c023040c7008a1004002804190004e1064001304190004a10328015040d0009610335011040c7404810635011040c780941031e0248418d40421031c0258419000481034c025040d300921064001184250004010934010040d300781034c01d84250003e100400278424d003e1033401e040cd00761033401d040d000721033500e040ca403c1031d01004007403e1032801c8424d003c10634012040d000701093400e8418d00461094000f040d3006e1034c01b0424d003c1034001a84250003a1093400e84007009e1094000e040cd006e1033401b0425000361093400e0418d00441033401a840ca00701093400d8418d00421032a0190419000441032801a040ca006610340018840d0005e1032801804190003810334017040cd005a1064001084190003610640012040d000561031c01a040c70066100400270400400a410640011841900044103280158400a009c100100288419000421031c019040c700621031c0180419000401064000f840c7005e1064000f040d000501031c017040c7005a1064000e841900038103340140419000361064000d0418a40301002900b84004404e1093400c0419000321064000c04190002e1064000b040d3008a1094000a8424d00281063400b840c700901034c01d0425000281031c02384010009a1093400a040c7008c1033401d040c7008a1062a00d04007402a100110130418a80321031c02204007402810011012840c700861063400b840c700841063400c040c700821031c0200424d00261063400b040c7007e1001c0268425000261031c01f0424d00261031c01e84190002c10640009840ca00581064000d041900032100400260400d0098100100280419000301064000b84190002c1064000a841900028103280150419000261032801484310002210c40007840cd002410334008840cd00201003402f040cd001e1003402e840d080241034000884310001a109340060418d001c1003402e0418d001a106340070418d001a1003402c8400d00b01031c009040c700221031c008040c7001e109400058425000141003402b0424d0016109340050400d00aa1003402a0424d0012100340298425000121093400484190001610334007040cd001a10328006042500010109340038400a00a01031c007040c7001a109400038424d000e1031c0060424d001010934003840ca00141003402684004009e1093400204250000a109340030424d0008100280260424d00081001002704250000c109400020424d000c1093400204250000c10934003040ca0016109340028424d0008103280050424d000a10934002040ca0012109400018424d000610342008040d0001e109400010400d008e109340010400d008c100280240400d008a1031d0010400d4000100290008400a00881001d0018424d00021004001f8400d0080100280210425000021004c01f0424d00021004001e8400a0080109400000400d007c109340000400d007a1002801f8400d007410342007040d0001a103420060419000001003401604190000610640001040d0001410034015040d00012106400008401000521001c016040cd001210328005041900000100340148400a004e100340130418a000410034012840d0001010340003840100042100280118418a00061004000d8400d003a1004000b0400700461002800b8400a002c1001c0108418a00061003400a8418a00041003400a04007003e106280008401000261001c00e8418a00001003400984007003610340002840d0000810334002840c7001010334002040c7000e1 4 (unpack 0xfdfebf5f7fbfdbebf5fa7d3e7f3f97c3dfeef6fb7d9ecf67afd3e8f3f9fcde5f2793c7e2f178bc5e2f1787c1dfef77bbbdcee76fb7dbed767afd6eb75ba9d4ea753a9d3e8f3f9dcce572b95c8e371789c0df6ef75b8dbedf6db5da6cb63b1d86bb59a9d469f4da5d16833f9dce6733798cb6572993c9647218dc5e270f84c15fefb7bbd5e6f177bb5d2e771b85c2e16eb65aad367b3596cb65b2d96c962afd72b558abd5aab54a9d46a14ea652e9348a3d1a8b42a04fe7b3d9ecf2773b9d4ea73399cce26b3599cc6612f974b6572a954a25126934964b2491c8e4721904823f1f8fc7e3d1e8ec763b1c8dc6631178b4562914884421f0c8642a110782c16090381401fefe7d3e1f0f77abd1e8f47a3cde2ef773b9dcee773b5d8ec763a5d0e773395cae371385c2e06fb79badc6e36db4d76b355aad369349a4d269349a4d268b45a2ce673359acc6633198cc6633196cb65b2d94ca64b2592c863b1186c05f2f172b55aad568b45a2c960af562ad52a753a9d4ca65229146a351289429f4f2793a9c4da652e964aa55289348a411e8f47a3d1c8d462251087432190c8542a150a8542a11088341205007f3e9f0f4793b9d8ea743a1cce471389c4e270371b4d86b351a8d26833198c86432190c86431988c25f2e970b65a2c960ac5529948a050279389a4c26130984c2511c8c41208f87c3d1e8ec7036198c86230178bc5e2f168b052281288c422110884422010080401f0e874381b0c8582c140a050261308844200f060301809030140802000000000 9 i) (unpack 0xfdfebf5f7fbfdbebf5fa7d3e7f3f97c3dfeef6fb7d9ecf67afd3e8f3f9fcde5f2793c7e2f178bc5e2f1787c1dfef77bbbdcee76fb7dbed767afd6eb75ba9d4ea753a9d3e8f3f9dcce572b95c8e371789c0df6ef75b8dbedf6db5da6cb63b1d86bb59a9d469f4da5d16833f9dce6733798cb6572993c9647218dc5e270f84c15fefb7bbd5e6f177bb5d2e771b85c2e16eb65aad367b3596cb65b2d96c962afd72b558abd5aab54a9d46a14ea652e9348a3d1a8b42a04fe7b3d9ecf2773b9d4ea73399cce26b3599cc6612f974b6572a954a25126934964b2491c8e4721904823f1f8fc7e3d1e8ec763b1c8dc6631178b4562914884421f0c8642a110782c16090381401fefe7d3e1f0f77abd1e8f47a3cde2ef773b9dcee773b5d8ec763a5d0e773395cae371385c2e06fb79badc6e36db4d76b355aad369349a4d269349a4d268b45a2ce673359acc6633198cc6633196cb65b2d94ca64b2592c863b1186c05f2f172b55aad568b45a2c960af562ad52a753a9d4ca65229146a351289429f4f2793a9c4da652e964aa55289348a411e8f47a3d1c8d462251087432190c8542a150a8542a11088341205007f3e9f0f4793b9d8ea743a1cce471389c4e270371b4d86b351a8d26833198c86432190c86431988c25f2e970b65a2c960ac5529948a050279389a4c26130984c2511c8c41208f87c3d1e8ec7036198c86230178bc5e2f168b052281288c422110884422010080401f0e874381b0c8582c140a050261308844200f060301809030140802000000000 9 (i+1)) token

def hintsAt7 (i token : Nat) : Nat :=
  kwHintFind 0x94e0f5040d383de112580f38419003d2106340f40400703e2109410ee8424d43bc1062a0f18400743c21001c0f80400443ca10c400ef0419003c41001c0f7043d303b0100340f9043d303a6100400f8843d303a210f4c0e7843d3039a100100f90424d4398103400ed840104396100350e70400743a8100110ec8400d439a1001d0e98400443b01001c0f8840d383b41094c0e48419003aa10f4c0e38401003d0112580e30400a03d2109400e4040ca03a81004c0f304250038e103280e984253038c100340f3843d30388109400e2840ca03a4109400e2040ca03a2109350dd0418d43761001e0f504250436c109350db8418a8380103400e184010436a100350dc04007437a1001c0f80400443821094e0dd84193837e1094e0dd04190037e1001c0f784310036e106400df040d303841001c0f70425303721094c0da0418d03801001c0f684190037c1001c0f6040ca037a1004c0ee0400a03c01001c0f2040d003701004c0e50400a03a41001c0eb8400a03a2100280e80400703ac100280e7843d3035c10f4c0d68418d43541062b0d38418a43561001f0d304004c340100110d80424d4348109340d5841900358100350d284004435e100430d084004435a10c400cd84004433e10c400cd041904330106290ce843d3032c109340ce84193033c103340d9843d3032a10c400c984007c31c10f4c0c9043d3831e10f4c0c80419383281034e0d98400d432210f4c0c60424d431a10f4c0c584007431a109350c58418d03261002b0c5040074318112580c504190031c10f4d0c3843d30310109350c4840d0833e100420f904496030c10c400c484190032210f4c0c18424d030a106340ca040d3033c10f4e0c0843d303041094e0c2840d3833a1001d0c484250c300109350c10418d03261062a0c9040d08338100430bf0400ac2f61001d0c40425042fe109350c0840d00334103400cd8401042fa1001d0c3843d302fe109340c2840d3033010f4c0be8400703e4112580be04190032210c400c1042538308106400c8040d3832e100410be04007430c10c400c0842530306106400c7840d3032c112580bd84190031c10f4c0bd040d08352100430bc8400742f410f4c0bc040d08332100430bb8400742f010f4c0b984250c2e4109350b9840d0835010c400b98425382e81034e0d1043d302de1064c0b8840d6036610f4c0b68401003e210f4c0b58424d42d8100410b48400742dc100110bb0424d42d61001d0b68424d42d41001c0f8840d383641034e0d8843d302ce109430b30424d42ce103420d8040c7835c100420f80431002ce1094e0b4040d3835e1004e0f70424d42c0109340b2040d00358100350b08400742d0109420b2040d08356100430ae8400742ce109360b18424d02c8103400d50401042b6100290b10400742cc1034c0d48401042b41001d0b28425042b6109350ae840c783421002a0f68400783d61001c0f80425042b2109350ae040d303501094e0b1840d3834e1094e0b1040d3834c1004e0f68425382c21034e0d28401383d81094e0b0040d383481094e0af840d3834610c400ae8401003d81001c0f70431002b81094c0af040d603441034e0d0040c7035a1004e0f5843d302ae103580cf8424d02aa106340b8840d3033c10f4c0a90425302aa103580ce8425042a2109350a9840d303381001d0ac0400442ea109350a9040d303341034c0cd8400742ae1034c0cc8400742ac109340aa840d3033010c400a98425302a8106400b8040d6032e10c400a90419002de103580cb043d3029e112580a7040ca031a10c410a704250029e103280c6043d30298100400f4044960296100280f48419382a0109400a6840ca02dc1004c0f3042500298103280b6842530296100340f3842504284109350a18418a82941031d0a4040c7036010c400a184253028a106400a4840c7035e103280ca8401383ca1064e0a0840ca02f41004e0f20425382801064e0a50401383c61094e09f8419382921004e0f10419382901031c0ca8401383c21064e0a38401383c010c4e09f04193828c1004e0ef84310027a1094009f84193028a103280b404193828810c4e09e841938286103280b38401383bc10c4009e8424d02801064c0a1040ca02cc1004c0ee841960282103280b28401303b81063509d040d042701031f0980400d42721001f09704004c1bc1034109b84004c1ba1034109b040c7c25e10341099840c7427810c4009b84310026c10641099840c7836610f4c097841930278103580d984193027610f4c095843d302501094c09504250424e10935094840ca83641001d096040074256109350940424d02541003509284007424c10f4c091840d6033e109410908424d42441034d090040cd42481031d0960401003b61002a0ed040d3423e10335091840c7425610f4c08f840cd033e1034108c840ca423a1031d0950424d023a1063409e040d3033c1093408e0418d027610f4c08a04253023a103580ce8425042261093508a840d303381001d0920400442a01034c0cd8400742461093508a040d303341093408e840d303301094c08e042504220109350888418a82641093408e0425002361034d087040cd422a1031d09484010421e1002908b8400742441034d086840cd42281031d094043d3021a1094c08c840cd033a1093408d8418d027410341085840cd42261032908c040c7424e1001d0908424d421e1063409c8400703b6109410858424d421c1063409c040cd03381032a0cb8400742401063409b840cd03361001d08f8424d421a1063409b040cd03341032a0cb0424d02341063409a840cd03321003508904007423c109410850424d42181063409a0418a82621093408c8418d0266103340cc040ca033c10c4008a84253023010640098040d6032e1031c0d904310022810640097840d6032c1094008b84190025c1001c0ed0431002221094c08b04190025a1031c0d8843d3021210f4c084040ca8322109430838424d42121064209c040cd03261032a0c804010c20a100350840400ac204100110a784250420c1064009b040ca831e1064009b84010420810f4c083041930266103280ca043d3020811258081843100212103340c90400d420611258081040d0031c11258080840d00312103280c684310420210940084041938240103400c4040cd830c103280c60401383b21064c08f840d0030e1004c0ec043d301fe1064c08c840cd030a109400840424d8206103360be0431382001094008484193821c103400c1040ca03161002908084004429c10c4c07f84193021a103400c084310020010940083841930216103400c0040cd030810c4007f84250020c103400bf840cd030610940082840d002fc100280ec842500208103400be8400a03b01094c081040d302f6103280c504190826a1004307f04193823c103400bc0401383ae1064208d04010c1fa1064e0890401383ac10c4007e8425001fc103400bb8401003ac100280eb840d0c1f81034e0bb040d382ea1094007e040d002ea103280bb04250c1f41064209a0425381f61064e0988431381f21064e0860431001f21094007d0424d01f61064c085043d301ee10f4c07a8419302781034c0b8840c70328112580798400403d210f4c0788419302761031c0c98400ac1d41031d08484004c1b81032b075840c742101064009d040d041e01032907b040c7420e100410778400a41e81032907a840c7420c109410780419302701032a0b80401041dc1001d07e04004429a1064c09b040ca82de1064c09b8400442981064c09a8401041da1094107784190027210341077040c7420a1002a0ea8400483901031d08204004838e10941076041930268100100f4041930266103280b8840c703241031d0818425381f01064e0990425301ee106580988449601d61031c0c88425381ec1064e098040d382e01031c0c80401041d6100290798400442961094c07a84193025e1034c0b7840c7031e11258075040c7031c1094e07a04193825c10341075040ca41e61031d0810401383aa100120e30425381e41064e0968425301e211258074840c7031a10c410748419382581034e0b7040c703181004e0ea0419302561034c0b68401303a610f4c07384193025410c4e0740419382521034e0b6040c70316100290748431301ce1064c094040d302d610c4007404193024e10c40073840d302d2100280ea0400a03a61094c075040c703141064e0930401383a41004c0e884193824a1004e0e804013039e100400e80400a03a4100400e78400a03a211258072840c7031210c410728419382481034e0ac040c703101004e0e70419302461034c0ab840c7030e1004c0e68431381cc1064e091040d041ca10329074840c742021004e0e60431001cc1064c090841960240103400ac040ca02dc1004c0e584196023e103400ab840ca02da1065808f040d002ac1004c0e5043d301ca1094c075840c7030c10f4c07184193023a1034c0aa840c7030a10f4c0708419302381064008d840d041c010335072040ca41d01031d0800400a41cc10335071840ca41ce1031d07f8419302341064c08c840cd02aa10c400720425001ec1064c08c040d302a81031c0c20431001c61094007a840c703061064e08b8425001e81004c0e48425301e6100100f38431001c41094007904193022c10c400708425001e210c4e07204193822a1034e0a9840c70304100290728431301c61064c08a040d302a41031c0c08431001c81064c089840d302a21031c0c00431001c61031c0bf840c702fc100280e7040c702fa100280e684196022410c4e07104193822210c4c0708431001c41093407c04193022010c400708424d01ee10c4c07004196021c103400a9840ca02d810658086840d002a4103280b584193021e100280e60431301be10658086040ca02d410c400700425001e01064c085840d002a2103340aa0425001de100340e48425001dc103280b48400a0396100100f30425001da100280e50431001be109400760419302141094c075840c702f81094c075040c702f610f4c06e8425001bc10628096040d002a01094006e8418a02561125806e0431041b81094e06f040d3829a103360a5840ca029e1004e0e40400d838c1094c06e840d302981004c0e3843d301b810c4c06e0418d01d2103280a70431001b41094006d8418a024c103400a20425381b61004e0e28401303881094e06d043d301ac10c3c0010419301b21062906a8424d01aa10f4c0678419301b010f4c066841904198106290670418a419a1003506584004429410f4c0640419301aa10f4c0630424d41921064006a040104188100350628400741a2100110a48424d41901064c0698431001921064c06904310019010f4c06084190018e1031c0d884190018c1034c0d4840074180100110a38425041761093505e0418a81961034d05d040cd417a1031d060040c70360100400e18431001781094c05f04190018a1031c0d78401303841062a06c8418a81b01094005c8418d81ae1004105a0400a416c1001d05f84004428c1063606b0418d01aa109350588424d01701063406a0418a81a41031c0d60400d41641001d05f04004428a1093405b8418d01a6109400598419001a21034c0cc84007417a100110a204250017010636068040c70356100410570400a41661001d05e0400442861063606784253016e1093605a8424d017010636066040c703541001d05d84004428410935057040070386103340cc840c703521001d05d040044282109410560424d415a1062a065040c703501093405b84253016a10634067040c7034e1063406684250016610634065840c7034c1094c05904190018a1031c0d284253016210640064840c703481064006404253016010640063840c703461064006304310015c1064006204007038410c4005684253015e10640061840c703441064e05d040d002f0103280bd040138382103400bb840ca02f2100280e08400403c810f4c055043d301501064c0698425381561064e0650425301541094e0548419381861094c054043d3014c1064c05b84310014e1094005484193015e103280ba04310014c1094005404313814e1064e056840ca02e610c4c05304310014e10934055841930158103280b904310014c10934055043d301481064c06c843d301441064c06c040104140100350508400442801094e0528419381ae1094c0520419301ac10f4c04f0419301aa1093504f8419001a81003504e84004427e1093504f0419301a610c4004f8419301a410c4004f0419381a21094e0518419381a01094c05104193019e1064e06704193019a1064c0660425381421064e0658401383801094c050040100380100100f18419601941094e04f8419381921094c04f0419301901064e06384193018c1094e04e84193818a1004e0df041930188100400df0400403c41094c04e0419601861064e061041930182103280b50419381801034e0b2840c702f41004e0de840d302b41031c0bc8400a037a100100f00431381361064e05f84013837810c4004d04250013a1064c05f040ca02d01064e05e840d382ac1031c0bc04013837010c4e04d041938178103280b384013836e10c4004d0424d01421064c05d840ca02cc1004c0db041960174103400ab040ca02ca1004c0da8424d814a1064005c8400a41361001109f0424d814810936051841900170103280b20400a41341001109e8424d81441064c05b84193816c1064c05a840ca02c61064c05a0400a0378100100ef84193816610934050840ca02c41004c0da04250013a1064c059040ca02c21094004f841930162103280b00400a03741094004f041930160103280af8431001321094004e04193015e103280af0400a03721031c0bb8400a03701064c057040ca02ba100280db8400403bc10c4c04c84196015a103280ae0424d0140103280ad8400d0368100280db0400403ba103280ad0400a036a100100ee0431001321064c056040ca02b210628060040d60282103400a2040ca028e1034c09a8400441b61064005e840d6023c10328093040d302341001106d040d6022410328092840d301da1032807f04004038a100100e2040ca01fa10f4c04a040cd013010f4c049040cd012e10f4c048043d3011c10f4d046043d3011a10c48000840d0813010640046840d3812a10640046040d3012810f4c0448418d011610f4c04384312000010634045843d3010a10f4c041843d30102106430400419040fe10f4c03f843d300fa1064e04304193010a10f4c03d840c7013010f4c03c840c7012e1094103b0424d40f01063503e040c7812a1002a0f78418d40f61031e04a0425040ea1093503b8418d40f41031e0498400d03e01002a0f70418d40f21031e049040d3812c109410388424d40e41031e0478400a83d81031e0470431000e41094c0398401003da1031c0488401003d61031c0480419380f8103280468419300f6103280460431380e01064e03c0431000e01064c03b0400d03d410640037840c7012c10f4c036840cd011610c400360425000dc10340044040ca0114100400f28425000da10340043840ca011210f4c0350431000d210940035840ca0108100400f20425000d410328041843d300ca1031c0458425040c610935032040cd40cc1031d0370400a83c410335032840c740da10c400320425300ce100340f18419380de10c400308425000cc1031c0450401003c210940032840c70112100400f00431040c010936034040ca40c21031d0360400d83be10940033040c7011010940032840c7010e10c4c02f8425000c81032803b8401003bc10c4002f8425000c610934033840ca00ea100400ee8431000bc10940031040ca00e8100400ee0424d40ba100340e18400a8384100100ed840c7012c100100ed043d300b610f4c02c8425380b81094c02d8425000b810340040040ca010c1094002d840d000fe103280428431000b01094002d040d000fc10328042040100382100100eb8425000b21034003e840ca01061094002d040ca0104100100eb0425000b2103280408425040a010935029040c740b81002a0df840c740b6109410278424d40a21031d02d0400a837c1031d02c8431000a21094c02b8431000a41094c02a8431000a21094c02a0400d038010c400288425300a6100100ea840c7010c1031c042840d300e81031c04204010037a100100e9040c70106100100e8840c70104100100e8040c70102100100e784250409a10935027040ca80e010c410260424d80ac1031d02c0400d837810c400270425300aa1004c0dc84313809c1094e02904310009c1094c0280400d03761031c040040c700fe1031c03f0401003701031c03e84313009a10940029040ca00f010c4c0258425000a21064c02e840ca00ee100400db84004039810c400268425000a01093402a840ca00ec10c4002584250009e1093402a040ca00ea100400db040ca00e8100400da840040394100340dc8431300941094002b043100092109400298424d00a810328039840100368100100e484313009210940028840ca00e410c4002484250009e1093402b840ca00e21034c031040ca00d6100100e2840ca00d4100100e2040d300bc1032803484250408c109350238400a836210f4d022043d3008a1034204b840d0c08610341021043d300841094101f0424d407e10635020840ca812c100340d80400a835e10640022840d38126100400d70419000881034c049040d38122100400d6840d301201031d0200425040701093501c8400a834a1094101a8424d406c1004c0d40400a83461094001e040cd40721031d01f8401340681003501b0400d03561001d0238424d00781033501c040c7407c100410198400d406a100340d50400a4074100280d604007408c1093401d8418d00901033501b840c7407a100340d48425040661093501a0400d03501002a0d10431000721031c04b04010034c10c4001b042530074100580d10401003461001c0d8840d3811e1034c04704190008610340047840c70122100400d084190008410340047040c701201064002004010034010634024040c74064100340cc843d3406010f4c018840d0811610f4c01784310005e10940018840d38114100400ca8425000601034c0448425000621034e0440425000601034c04384190809010343017040d0405a10f4c01684193807a1034e0420401002f41034c0418419080761034301604193806e1034e041040d3010210c4001604250005c10340041040ca0108100400bc84250005a10340040840ca01061064e019040d380fc100400bc040d300fa10940017040ca00fc100400bb84250005a1032803e8431380561064e01a0401002e610c40015841930066100400b90400d02e81064c0240431380541064e0238401382d410c4001504193008c1064e0208418a008a1034e03d0418a00881034c03c84193808010c4e01484193807e1034e03b8401002ce10c4001484193007c1034c03a8401002cc100340b404196007a1034c03a0401002ca1064001e040d0404c10335014040ca4052100410128400d404e100340b20400a40541001d01584193007610c40014040d300e6100400b104310004e1064c01d0401302bc100400af8400702e8106280218418a008410c4e0140419380721034e0390431000501064c01c040d300e2100340b084196006e10c4e01384193806c1004e0ae0400702e610c4001384193006a1004c0ac8400d02be1001c0b904313004c10340039040ca00ee100400ae84313004a1065801a0401002b8100280b504310004c10340038840cd00e61032803a8401002b61032803a0401002b410c40012841930066100400ac8400d02bc106580190401002ac109410100424d404210635011840ca80de1002a0a4843100042100340a504310003c1094001184010029010c4000e842500044100400a3843104038109360120418a403c100360a30425000461094001104010028810c4c00d8425000421062801f84010028610c4000d8425000401062801f040100284100340a28431000341094000f8418a007a100400a08419000621034e0370419000601034c0368418d005e1034e03604253803e1034e035840d300d41094e00d040d380d210c4e00c8425380481034e0340431000301034c0338400d02801094e0118418a00621034e0330418a00601034c03284253804410c4e00c0425380421034e0320431000301094c010040d300c61003409f84256003e1034c03104253803c10628017840d380c21094e00e8431000321094c00e040d300c01004009f0431000301094c00d8418d00521034c02f84010027a1095800d040d300bc1094100b8401302681002a0968400a0276100580988400d02641003408e04313002c106280238401602181004008884310002c1094000b8418a008c1004c0850401002201003408b0400d01f01002807d8400d01ee1094c00b8401301d8100340790400a01f41003407884253002c106340150401301be100400710400a01f210040070840cd402a1031d0120401301a61001c09d8425040261002a0638400a818c1064c024040c7404410335009040c74042109410088424d40241064d0080400a818a10335008840c74040100410078400d40261002900a0400a01a81001d00b8400702741002a06204007027210634024040cd40201031d00f84007026a109410078400a81861001c09a0400a01a610c400090401601941001c099043100024100340658400d01941001c0988431000241031c0378400a01a21001c0970425300281005806184010018e1001c09684010018c10c410070400d81841003606084313001a1062802384310001a109400098418a008c1065801e8401001801001c0930419300761031d00e84196006e1001c0928431040181093600a8419340141003605f8419600641004005e843130016109400090418a007e1034c02e8401001781001c091043100016109400088418a007c1004005d8400d017c1001c090843100014109400080419000641062801e8401001741001c08f04013016e1001c08e040ca40181031d00e0400d40121003405c8400a401c1062801e040ca40161031d00d84010400e100350040400d01701002900684007402c1001c08d8400d81681062801d840ca40141031d00d0400702341003405b84250002a1003405b043130012100280610400a01821004005984007022e10c400040425000281062801d04013015e1004005804007022c109400090418a0072109400088418a0070100340590425000201062801b84007022410c4c0040418a006c1005805684007022210c400040425000261062801a840130158100340580400702201032802e84010015c1001c08784313000e1062801a04010015a1001c08604310000e109400078418a0066100400560400d015e1001c0850425380201034e02d040d300b210640017040d000b41031c0358400701fc10640016840d000b21031c0350425380141034e02c0418d00581033402c040c700d21001c07e8400d01561001c07d8400d01541094c0078400d01521001c07d0400d01501094c0038418d0056100400538400701f210040053040d0400810335003040c7403210341001840cd400a1031d00c04310000a1034c02b8400a01561001c07c0400a01541001c07b84313800c1094e00a840d380ac10c4c002040d000ac1031c03404310000a1034c02a0400d014210c40001840d000a81033402b840c700ce1003405004310000a1034c0298400701e81094c00a040130138100280548400701e4100280540400701e21094c0098418a005c1062801684313800a1094e009040d380a210c4c001840d000a21031c03204310000a1094c008840d3009e1003404e84256002010c40001840d0009e10334029840c700c61001c077840c700c41001c07684253001e1003404e0400701d81094c00704253001a106340150418a005810c400030425300181034c02604010013610c4000284253001610634014840d300961004004d0400701cc1095800504310000c1034c02504310000a10634014040d300921094c00484253001010634013840130132100280538400701c4100280530400701c210c40002040d0009410334026040c700c010c400018418d004c10340024840cd00961031c02f840c700bc1094c0038418d004a1004004c8400701be1065800f8419000441001c06d8419600341063400e8400701b41094e0010418d0002106280000419380001 5 (unpack 0x81481281080e8088058038018007ff7fd7f77f47f47f37f27f27f07ee7ec7e97e77e57e47e27e07e07dd7d47d47d27d17d17cf7cb7ca7c77c57c17bd7bc7ba7b97b87b77b17ac7aa7a87a57a17a079e79d79879679479078e78978678277d77577276f76c76a76876275e75c75b75875775475475375074d74a74874774374274174073f73e73d73c73773372e72a72472171b71871671371070e70c7097067037016fe6fb6f66f46f26f06ee6ea6e76e66e46e16df6dd6dc6d96d76d56d06cc6ca6c76c46c16be6bc6b96b56b46b06ab6a86a26a069e69c69b69869869569469369168d68c68b68a68a68a68868667f67c67a67767467266f66a66866666466366065f65865565264b64864263f63b63663262e62962662361f61e61c61361060e60b60a6096066046015fa5f75f45f15ea5e75e25de5db5d85d55d35d05ce5cc5c75c65c55c55c45c15c15bf5bf5bd5bd5bb5b75b65b25b05ae5ac5aa5a85a25a059a59859659458e58c58a58958758658558358258157f57857457256b56956856656155e55c55c55755455255154f54e54c54a54954754654454254053b53753152f52b52852552251e51c51651351251050b5085075055035004fe4f94f54f14ef4ed4eb4ea4e84e74e44e24de4db4d94d64d14cf4cb4c94c64c44c24c14be4bc4bb4b44b14b04ad4ad4a94a74a64a54a24a14a049e49d49b49a49a49849849849649548f48e48d48b48a48a48948948748648347b47647547447446e46d46c46c46446246045d45645545444e44c44844444344043f43c43943643543243142e42a42642242141f41d41c41a41941741341140e40d4094074054034004003fe3fc3fa3f63f53f43f23f13f03f03ee3ec3eb3ea3e93e93e63e33e23e03de3dd3dc3d93d63d43d33d23d13cd3c93c63c23be3ba3b53b13ad3ac3a73a63a53a43a23a239f39e39b39839439339139138c38a38638337e37b37837437236f36d36b36b36836736636436236136035c35c35a35835635335235135034f34e34d34c34b34a34a34834634133f33933733733733633233132e32c32b32932732732732532232031e31931631531130f30d3083063063033022fe2fc2fb2fb2f62f42f22ee2e92e52e52e52e52e12df2df2de2dd2dc2db2d82d52cf2cc2c92c72c72c72c72c32c22be2bd2bb2b92b62b32b22b12ad2ab2a92a72a42a029e29e29d29b29829729629429329329028a28a28628127e27d27b27b27527226e26b26926726726426126126025f25e25e25e25825825525325125024f24c24c24824123823322f22c22722622522121e21c21c21921621621521120f20f20d20b2092082072042032011ff1fe1f91f61f31f21ef1ed1ed1ed1ea1e61e51e21e01dd1db1da1da1d61d11ce1c51c41c11bc1bb1ba1b71b31b21ae1a91a51a119c19a19619419419418f18f18d18a18718318218017c17717317116f16d16b16a16816516215f15d15c15c15915515315014f14b14614414114013e13d13913313113012c12b12612512512512312312312312111f11e11e11c11a11a11611611610e10c1081051041031011010ff0fd0f90f50f40f20f10f10f10ef0ef0ec0e90e70e50e10df0d90d30cd0cd0cb0c60bd0bc0b80b70b50b30b20b00aa0a80a50a209e09e09809509108b08908808408107f07b07b07907807507407006f06c06c06906906706506306005d05a05505204e04c04b04b04a04904604304303f03e03903703403303303103103002c02602502302001f01f01a01801400f00e00a007004004003002001000000 12 i) (unpack 0x81481281080e8088058038018007ff7fd7f77f47f47f37f27f27f07ee7ec7e97e77e57e47e27e07e07dd7d47d47d27d17d17cf7cb7ca7c77c57c17bd7bc7ba7b97b87b77b17ac7aa7a87a57a17a079e79d79879679479078e78978678277d77577276f76c76a76876275e75c75b75875775475475375074d74a74874774374274174073f73e73d73c73773372e72a72472171b71871671371070e70c7097067037016fe6fb6f66f46f26f06ee6ea6e76e66e46e16df6dd6dc6d96d76d56d06cc6ca6c76c46c16be6bc6b96b56b46b06ab6a86a26a069e69c69b69869869569469369168d68c68b68a68a68a68868667f67c67a67767467266f66a66866666466366065f65865565264b64864263f63b63663262e62962662361f61e61c61361060e60b60a6096066046015fa5f75f45f15ea5e75e25de5db5d85d55d35d05ce5cc5c75c65c55c55c45c15c15bf5bf5bd5bd5bb5b75b65b25b05ae5ac5aa5a85a25a059a59859659458e58c58a58958758658558358258157f57857457256b56956856656155e55c55c55755455255154f54e54c54a54954754654454254053b53753152f52b52852552251e51c51651351251050b5085075055035004fe4f94f54f14ef4ed4eb4ea4e84e74e44e24de4db4d94d64d14cf4cb4c94c64c44c24c14be4bc4bb4b44b14b04ad4ad4a94a74a64a54a24a14a049e49d49b49a49a49849849849649548f48e48d48b48a48a48948948748648347b47647547447446e46d46c46c46446246045d45645545444e44c44844444344043f43c43943643543243142e42a42642242141f41d41c41a41941741341140e40d4094074054034004003fe3fc3fa3f63f53f43f23f13f03f03ee3ec3eb3ea3e93e93e63e33e23e03de3dd3dc3d93d63d43d33d23d13cd3c93c63c23be3ba3b53b13ad3ac3a73a63a53a43a23a239f39e39b39839439339139138c38a38638337e37b37837437236f36d36b36b36836736636436236136035c35c35a35835635335235135034f34e34d34c34b34a34a34834634133f33933733733733633233132e32c32b32932732732732532232031e31931631531130f30d3083063063033022fe2fc2fb2fb2f62f42f22ee2e92e52e52e52e52e12df2df2de2dd2dc2db2d82d52cf2cc2c92c72c72c72c72c32c22be2bd2bb2b92b62b32b22b12ad2ab2a92a72a42a029e29e29d29b29829729629429329329028a28a28628127e27d27b27b27527226e26b26926726726426126126025f25e25e25e25825825525325125024f24c24c24824123823322f22c22722622522121e21c21c21921621621521120f20f20d20b2092082072042032011ff1fe1f91f61f31f21ef1ed1ed1ed1ea1e61e51e21e01dd1db1da1da1d61d11ce1c51c41c11bc1bb1ba1b71b31b21ae1a91a51a119c19a19619419419418f18f18d18a18718318218017c17717317116f16d16b16a16816516215f15d15c15c15915515315014f14b14614414114013e13d13913313113012c12b12612512512512312312312312111f11e11e11c11a11a11611611610e10c1081051041031011010ff0fd0f90f50f40f20f10f10f10ef0ef0ec0e90e70e50e10df0d90d30cd0cd0cb0c60bd0bc0b80b70b50b30b20b00aa0a80a50a209e09e09809509108b08908808408107f07b07b07907807507407006f06c06c06906906706506306005d05a05505204e04c04b04b04a04904604304303f03e03903703403303303103103002c02602502302001f01f01a01801400f00e00a007004004003002001000000 12 (i+1)) token

def hintsAt8 (i token : Nat) : Nat :=
  kwHintFind 0x49606b010f4c1a6840104696100351a78400746a4100111a9844960694112581a4844960688109401a3840ca06a41004c1ab0455906861094c1a30400d06ae112581a0042500684103281a8843d3067e1125819d8449606741125819c8431046741094e19f04193c6701064119d8400786b0112581988400a06a2112581978400a06a010f4c19504004465a10f4c1900424d4642106341928400ac63e1001d191043d3863210f4d18c043d306341094f18b8424d4636106341928418a86481034e194040d086521004318b0400ac6241001d18f0449686261125818a0431006361095a18e0419006461035a19384010462a1001d18e843d306201001d188843d3061c1001d187843d3061a10f4c1858424d46181125818504310061810f4c1828424d460e10f4c1820401046041001d18404496060211258180043d305fc1093517f840c7865c1125817e8431005fe10f4c17d8400745fe1094317d0424dc5ec1093517d840d086581031e19504010c5f01002b17a84007c5de1001d17f04004461a1125817b0449605ea1125817a0449605e6112581790431045e610c4017d8425385f81034e19584013c5e21004117a0400745fa11258177840c7065a10f4c1750425345ce10935176040d6065010f4c174840d606521001d1770449605ca10c401760425605da10640184840d9064e112581710431045c610940172040ca06441125816f8449605ba10940170840ca06101004c1ab0455905b81094c1700400d06ae1125816c840ca064c1125816c040ca06221125816b8449605ac1125816a840c7064c1125816a0449605a6112581688449605a01032817f84313c59e10c411680424d85ae1064e16d840ca45aa1032817f040c745b21004e1aa843d305a010c5a1690425305ac1065a16d040ca05fa1005a1aa0431005981034d16484004c43410c401658419045941034d164040c7c58c10f4c16084007458810f4c16004253457e109351618400d457a1001d15f043d305721035915c040cd45761031d162043d305641035819484007457610f4c1588425345601093515a040d606501094d1568424d455e1062a163843d305561094c15b840d645541033515a040c74586109411548424d455810634166840d3454e10335159840cac5421031d1610401045501002b14f8400745741001310c8418d05981034d153040cd45641031d1608400745721001310c0424d455610634165840d3454a10335158840cac5401031d1600424d056e10634165040d3454410335158040ca456c1031d15f843d3054c10634164840cd06521001d15c043d3054a1094d1510424d455410634164040cd06501032a19384496054010c4015a04256056c10640163040d9064e10c4015784256056a10640162843d3853410f4d14c843d305361094f14c0424d453a1064e16404190859210334192840ca86461004314b8400d45381002b14a0400445c81125814a84310053a103341920400d452c1125914884496052410c411498425005381064e15c040d0063c1033618e840ca06441004e1a984496051e1094014e0424d852c1033618a84496851a112581470431685201094014e8419685541034018d840ca0642100291498400445c610c4f14604310451c1094014d8424d852a1064e153840d006341033618a040ca06401004f14504010451e100371440400a45241001117104313451610c411468425005341064c152840d00632103361898425005321064c153040d006301004d1448400a4522112581458431005201094014c0419605441034018b840cd06381125814484250052e1034018b0400a06a6115641440425305281034c189040ca063e10f4c14384496050c10340187843d3050a1125814204310050a109401438419385481034018704013c506100411420400a450c10f4c141044960502112591400449604fe10940141040d3c4fc1034113f840ca450210f4c13e04253c4f61125813d0425684fa1125813c0431684f210c4f13b8431044f01094013e0424d84f41064e1518431004f21094013d8424d04fa10f4c139040c7064a1002b12e043d304e21031d14e84004c42e10f4c138040cac4be1031d14e04250c4de1093513884190859a10343136840cd44e41032b12f040c74536100431348400d44e01002b12d8400745041001310b0425044dc10640165840d044d81032b12e840c7453410640166040d044d61031d14c8401044d01001310a843d304dc1064c165040d344ca1032913a840c7453010f4c1360425344ca10658164040ca861210f4c135841960592100411330400445c210f4c134040d044cc1031d14b84004868e11258132040c7064811258131840c7452c1125a1308449604c41095a13b04196858e10c40138840cd44c81031d14a8400d44c61001310a0449684ba1125812f0425684ea1065a163040d686121031c1918401044be1002913a0400445c01125812d840d044b81032913a040c74528100121a30449684b21125812d0425684e61065a1628449644ac1125812b8431044b01064e162040d386101031c1910401386a41125812a0449684a4112581298431684aa1065a161840d6860e1031c1908400a44b010c4f1288431044a6109401390419385841034e183040cd86021031c19004013c49e1004112a0400dc49a1002912b84007450210c4d1280431044a41064c160040d3060a1064c160840d306081004d1270400a44ac112581280431004aa1065815f84496049c1034c1810400a06a4115641268425304b81031c18f8449644961125812604193857c1004e1a88449644921125812504193857a1004e1a80419385781004f1240401044941002912604013448e100411248400a44961001d14004496048e100401a80400a06a21125912204496048a10c411230419385761034e177040c7063c1004e1a784496048610341123040ca44b01031d14984313c48410c411218425004e01064e15d040d3c48210341122840cdc47c1032912b840c745241004e1a70400d86941064c15c840d3448010341122040ca44ac1031d14884013069a1125812004199057010340177040ca06101004c1a584559047c10f4c1230425304be1031c18e843d304741064c15b840d344701033511e840ca44aa1031d14804496046c10c4011e8425004ea1065815b040d605da1031c18e04496046a115641198425304e8100101ab84496046210c4011e0425004e61065815a84496845e1125811804316847a1065a15a040d685d81031c18d8400a448c10c4f117043104460109401390424d84c81064e159840d385d61031c18d04013c4581003710d8400a448a1001d13f8400445be10c4d11684310445e1064c158840d305d41031c18c8419305641034c174840c706301004d1158400a44881125811684310047a10658158040d605ce1031c18b8449604561031c18b0400a069e109401380424d84c61033710e040ca44a81031d147844968450112581148431684781065a15784313c44e10c411148424d84c41064e15704313444c10c411140424d84c2112581130431004781093413b04196055a10c4e11d8425004e21064e156040d3c44a10341118040ca44a61031d14704013c4461003511a8400a4486100131098431304741064c155840d3444810341117840ca44a41031d14684496044810c5811c04199055410340176040ca060e10c4011d8425004de1064c154840d3444210341117040cd446e10329128840c745181004d1100400d44681002912104310047410940137040d0445a1033511b040ca44a01031d14584313444210c411128425004da10658153840d005d610336173040ca060c1004d10f8400a44821001d13f0400445bc10c411120425004d810658152840d005d410336172840ca060a1094013584196054c10340174840ca0608100291200400445ba10c4011c8425004d410658152040d005d01004d10f0401044541002911f84313444010c411118425004d21064c154040d3443e10341116040ca449e1031d1450400d8690100281a704004868a10940134040d0445610329127040c74512100281a684004868810c4d10e843104444109401338424d84c010658151840ca0606100281a60425004cc103281810400a0696100101ab0431004701094013284196054410340173840cd05da1156410e0425304be1031c18a843d3046010c5a11b8425304bc1065a150840d685cc10328180840c706281004d10e0400d44661002911f0400445b810f4c11784316046c1094c12e84196054010358172840c706261156410d8425304b81031c18904316846810c4c11a8425304b61065a14f840d3443610335119840ca449a1031d144040168690100281a504004868610f4c1148431684641094c12d04196853c103281800400a069210f4c1140431604621094c12c8449604301094010d0418a05881125910a84496042c10c4110b8425384341034e170840cd85c01032817204013868e100361a304559042810f4c10b84559042610c4c10b8418d04b010328171843d3442610c4c10b0431084281095a10c8418d04ae1035a16f040d305be1034216e040ca05c41005a1a284010868610c4c10a8425604301063412b040d605ba100581a20425004241062815f04496441e112581080425384241004e1a104496041c10f4c1070431304201095a1088418d04981034c16884016868210c4c1078418d0496100581a0043d3040e1064d1030418a441210f4c102043d303fe10935101041930418112580fe043d2000a10c40101041960416109350fd8424d43f2112580fb84190040210f4c0f78425303e6106361068424d43dc109340f90418d04181062a105843d303ce1094c0f90418d8414109410f28424dc3c0109350f40418d84101062a102840d343c6103350f4840c743ec1031c1960401043c81002b0ef0400743ea100130c38400445b6109370ef8424d43ce106361038418a8408109360f88424d03e4106361030425343c2109350f30418a8406112580ef8425603e2106341048449603b6109580f7041900404112580ec8425603da106401008431043b810c400f40425303d8106401000418d83fa1031c1958401343b0100410ee8400a43d41001d0fa0400445b410c410ed8431003ce106400ff8418d83f810c400f30425603d6106400ff0449603ac10340187840ca06221064e0f1840d0061c1032818804013c3aa100290eb0400445b0103281868400a067e1125a0e88449603a41095a0ea0419684061125a0e78449603a01095a0e98419683fc1065a0fd84496039810c400e70425003a6106580f5844968394112580e584316839c1065a0f3040ca061810c4f0e4843104396109360e90419383c41032818584313439010c410e50424d83a2112580e404310039c109340ea0419603c2106280fd843d3039610c5a0e68425303a01065a0eb840ca061410f4c0e50431603981094c0e7843d303881125a0e104496038610f4800204256838e1065a106843d3037e109350e0841930418112580de043100382106581058449603761125a0dc0449603721095a0e30419684141125a0db04496036e1065a10484253c36a109350db8419384101094d0da0424d436c1064c103844960368106581030449603661094e0e284193840a1004f0d90401043661001116b8425303881064c1020419904061125a0d78449603601095a0e08419684041125a0d684496035c1065a10084496035810c410d80425383801064e10004013c356100410d60400a43761001116b04310435e1094c0df8419303fe109580df0419903fc10f4c0d804256837a1065a0fe843d3035e109580de0419603f81125a0d40449603521065a0fd04310434e109400dd040ca06061094c0d70419683f01032818004253035a106580fb84496034c1031c1888419383ec1034e17c840c706201004f0d28400a434c1001116a044960348112580d1040c7061e112580d0840ca05fe10c4f0d0043104342109360d98419383ea1034f0cf840d04344103290d3040ca05fc1031d0eb04013867a1001c19f843d3034210c5a0d18425303581065a0fa040ca05fa1005a19b843d3033a109360e38419303e610f4c0cd8424d838c1064c0f9044960332112580cb8419603e210c4e0cf0425083861064e0f804013c32c100350cc8400a43481001116984313033a109420e10419303de112580ca844960322109400e08419603dc112580c78419603da10c410c9043100338109400e00424d837a1064c0f6040ca05f8100410c98400a43461002819f0400445a410c410c8843100336109400df8424d837810c400cd04250037c106580f584313032a1094c0dd8419683d41064e0f4840d385d01031c18704013c31a100290d10400445a210c4e0ce0425083721064e0f4040ca05f61004f0c60400d432a100290d08400445a010c4c0cd8425083701064c0f3843160334106640f304310833010c400ce04250836a109340e28419303ca1032817d040134314100350ca0400a43401001116784310832e10c400cd842508368109340e20419603c610340174040ca05f21004d0c48400a433e1001116704313431410c410c60424d83641064c0f2040d34312103410c6840ca434a1032817c040c743aa1003619a8400a067a100121998400406aa10c4d0c4043104316109400dd0424d8362106580f1040ca05ee1002819e043100334106580f0843168330109400db8419683c01032817b04316032e109400db0419603be10c5a0ca04313032a109400d98419683bc1032817a84016866a10c5a0c98425303581065a0ee840ca05e81005a19a0431683241094c0d80419683b8103281798400a067410c580c884253035e106580ed8431683201094c0d70419683b4103281790400a067210c580c784253035a106580ec843d303181094c0d58419603b0103281788401306681002819b8400406a810f4c0c584316031c1094c0d50419903ae103281780400a066c1095a0c38418d034c1035a167040d305a21033416a040ca05b01005a1998400444241032815f040ca057a10c400c204250030c106400f4840d605481032815e040104306100290c2840044422112590c10431303041033414004253830c1034e135040ca050e1004f0c08400444201004d0c00400a430410011107844960300100101a104256830a1064c0d1040d6847e10334126040ca050c1005a199040cd0496100581988425383081034e11c840ca050a1004f0bf84004441c1095a0c1840d6845410334125040ca05081005a198040cd049210058197843d302fe10c4c0c084193031a1035810f040cd0490103281418401306601003419904004068210c4c0c0040cd048e1004c1978400d0662100101a00449642ee112580bc0419002f41034e0bf043d342e010f4c0b884190c2de1031e0bc8449642d8112580b68419382e810f4c0b5843d302ce106350b5040c782fc10f4c0b28418d42d21031e0be8449602c6112580b1043d302c01031e0bd8449602ba1031c0be0449642b6112580ae043d500061064e0b5040ca02f4112590ac8449602b4103280bc8449602b010c4f0ab8431042b0109410ae0419382d0106360b1840ca82f0100361ac0425042b61064c0b3840ca82ee112580a98425002aa103400ba840ca02ec112580a80425002a4103280b9843d3029a103350a7840c742aa112580a5044960290109400a7840c702ec112580a304496028610f5400104250029e1031c0ba84313428210c410a104310028a109400a70424d8296103410a2040ca4292103280b3040c742a8100401aa8400d86a8109400a6840d04286103290a4040ca02ca1031d0a9842500298103280b20425302941065a0ab040ca02c410c4f09f840138698100361a4843d3027c103400bc844964274103280bc84190027c1034109d04496426c1125809b8425382721094f09a84250426e103400b8840ca82da1094d09a04250426c103400b8040ca82d81125809a042500272103400b7840ca02e811258099042500270103400b7040ca02e611258098042500270103280b9043d3425c10f4c097843d3025a10c4009684250025e1004019f84250025c10940097840ca02d610940097043d302561031d09c843d302521031d09c0449602461031c0ba0449602421034c0b2040c702e6100101a884496023e1031c0b90400406a01125808c84313c23010c4108c8425382581062809f040c7426e1003619d8425302561031d09b04253c22e1032a0ad040c702e21094d08b0418a82741032a0ac840c702e01125808b040c702de1125808a040c702dc1064e09e84313c2261004e19e0400d867210c4e08f04253c2241094108c840ca82b01004f08804310023c1094d0878425042301093508e040ca82ae1004d0860401042261003508d0400d067c1001109f84313421e10c4108904250025810936093840d0422e10329092040ca02d01031d09a8400d867010940095840d0422c10329091840ca02ce1031d09a04313421c10c4108884310023a109400950424d824c1064c09e040d3421a1034108a840ca4244103280b3040c742661004019e8400d866e1001219904004069c10940094840d0422810329090840ca02ca1031d099040048662100101a684313421810c410880401006781003619b040040698103280b2043d3023210c5a08e04256824e103280b18431682361065a09d840ca02c4100101a50431682341005a19b040130672100101a48425682481034c0ad040c702da10958091840d302b21031c0b604313420e10c4108404250025410936094040ca4240103280b0840c742621003619a04004866010940094840ca423e103280b0040c7426010012197843d3021010c580848431302141094c09284250024c103280af84013066a100101a404496020a1034c0a6040ca02a4100101a1043d3020810c4c0830418d0244103580a0040cd028e103280a8840130666100101a084313020a10634090840cd028c103280a804004068010f4d07f043d301fe1034307e840c742001063507e0449641ee1125807c0419002021034e0be84010065c1125907a8449601ec1034e0be04010065a1031d07d8425041de109350780418d41e810335079840cac1d81031f073040c741f41004d0768400d41e2100341960400ac1d61002a19584007420410634081840cd41e41031d07c841900200112590748449601d41034e0bd8419001fe1034f074040d041d41031d07b0401006541064007f040d341ce10341074840c741ea112580738419001fa103400bd840c702f81064007d8418d02061031d0728449641be112580700431001c210940071840d382ec100401930431001bc109400710449641b81125806e843d5000210940071840d382ea10940071043d341b410f4c06d8419082061034306c840c741c41125906b8449601b01064e07c840d382e610040188843d301ac1031d06f0449641a81125806a8419381e41034e0b90431001ac1094006d8419381dc1034f069840d041aa1032906c0401006201094006d040d341a41034106a040ca41ae112580690425001b2103400b9040ca02e6112590680449601a21064e072840d382dc100401878425001b61064e072040d3c19e10329068840ca02e2100401870425001b41034d067040ca41a0103280b804496019c1094006c840ca02dc112590660418a0200103400b584010061a1094106604250019a109400668449601961004018604313c19410c410658419381da100401858400d861410658081840c7419a1125806404313c18e10c410640419382041004e1818400d86001125906284496018c1064e07e0418a02021034e0b4844964186112580620419381f6106280800449601841004017f84313c18210c4106104250418c1064e07d0418a81f01034e0b3040cd82c41004017f0400d85fa109410628418a81ee1034c0b28419901f21034c0b20419381e81062807f840d3c176103290620418a01fc1034d05d040ca41861031d0660449601741062807e84496017210c4f05c0431041721064e0798418a81d41034e0b0840c702d61003617a0418a81d21034c0b00419901e41125805b04007061810c4f05a84310416c1064e0788401385ee1003617904007061610c4e05f8419381e01034f05a040d041721032906104013c1661004105b0401005f61002906404007419610c4005f8419301de1034d059040d041701033505e840ca41821004d05804010416a1004017d0400d41781003417e0400a418e1001d06504310017c109400648419601dc1034d058840d0416e103290600401005f210c4d0590431041681094105d8418a81d0103400b0840cd82be1032a0af040ca02cc1004017c0400d85e21094105d0418a81ce103400b0040ca82ba103280b284313416010c410598419601da1004017b8400d85e010028181840ca02c810f4c05c84316817a1065a076040d682be103280b10401305ea10f4c05b0431681781065a0758401685e01004c1790400a06001001c1850425301881065a0730418a01ec1035a0af0401305de1094c0618418a01ea103580ae8419901ca109400648419601c8103290578401005d01063505704250015c10940056843d500001094005704250015a10c4d05184310414810c400538425001581093605504190414c106290548418a01f4103360ab0401005b61003616d0425001561062807c844964140112580508419001c61034e0aa84496013e10634070843d3013e10c4c0508419301ba10634070040d682a81004c16c8431301401064c06e0418d01be103580a984496413a1125804f0425381561034e0a904496013810f4c04e04313013c1095a0510418d01b01035a0a88401305b010c4c04e8418d01ae103580a80449601361125904c0449601321094e0570418a01c61034e0a784496412c1125804b84253815a1062807104496012a10c4f04a04310412a1094e05604190413210629050840d3829c103360a50400d85ac1064104c0418a41401034c0a68425901561034c0a6043d3012a10c5a04d0425681541035a0a58401005ae112580490418a01c210f4c0490431301321095a0548418a01c01035a0a48401305aa10c4c04c0418a01be103580a40449601221062806f043d3012210c4c04b8425681501035a0a38401305a810c4c04b040d6028c10f4f0480431081361094e0538418d41241062904f840d3828a100421698431301321095a0530418a01ba1035a0a20431301301062806e040d6028610c4c04b84256814a1004c16884313012c10f5a04784313012a1095a0520418d01841035a0a10401305a010f4c04784313012810c4004d04256014610634060840d602821004c1678401005a410f4c047043130126109640510418d0180103580a004013059c1094d0460400a858a100341638431601141004015784313411010c4104484250011a109360458418a02041005815184010055c1003614f0431001141094004604010055a1003415a84496010c1003413b0400a04fa10c4f04284253811a1004e1338400d84b41002813e0431341081003612c844960108109580460400d04e61002813d84316810e1095a0458401684c0100401310400a04f410c580430401004c2112580410425601141004011e0400a04f210f5a041842568112106340640401684441004c1148400a04f010f5804104013045010f4c04184313010a10c4004384256011010634063840cd027e1005810e84013044e100401190400a04ee10f4c04104313010810c4004304013044c10040118843d300fc1094c040843d300f810934040043d300f21094d03c0400a840210658081840c7415a10f4c03a84253010010f4c0398419640e4109410388424d40ec1064d0378418d40ee10341038040cd40e81032b033840c7c00e1031d0560401340dc1003503d0400ac0cc1002a10004007830c1001d04684007059a103350398400705981093503a8400d40f21002b0328400a83fe1001c1658424d01001004d0368400d40f01002903d8400a04181001d04604007059410634081840cd40e41031d0558425340da1002a0ff0449600d41006410184007058e10c4003b0424d00fa10341034840cd40d81031d0550401640d0100350358400d040a1001d0458431000ea1093403e0400d40d4100341020400d0406112580328425600f6100640ff0401004021001c162843d300c610c4d0310400d83f41005a0fc8449600be10c580308431340bc10c410300431000c81094003d0418a0204100360fc0431040be10c400318425000f2100360fb8431000c21094003c0419901f21001c15f0419901e41001c15e8431000b81094003b8419601dc1034102d840ca40ba1031d0540401003ec1001c15e0419901ca10c4d02b8431040b010c4002d0425000e8109360348419640ac1064102c8418a40ba1062807d040d302781034009e840cd8276100400fa8400d83e81001e0c284007057410940039840070572109400390419001ca1062807c8431040a61093603f8419340a01062902e040d040a210337027040ca40b41031f003040c7414e100370268400d83e0100290320400783081093603f0400dc098100360f78400a40c6109340408400d40aa100340f98400a40c41093404004013409e1003502a0400d03e4100290308400741141001c15b84496009810c5802a8400a03f410c4002a0425000f6100580f58401003da1001c15a8425000ee10658072040ca40b21031d0528401003d210c4d0240431040921094003a0424d80d8106590238418a40b610628079840ca027a100360ee840078306109400398425000e41062807904496008a10c5802a0401903cc1001c15784313408810c410230425000f4109360358418a01e2100580f10400d83b41001c15704310408a1094003c8424d80d4100360ec8431000a81094003c0401603c2100340f684007055a10c4c0290425000ec1093403e8418a01e01034d021840d0409210335025840ca40b01031d052040164084100410230401003d0100290300400741121001c1560425000ea1093403e04010408a100400f38400a40be1001c1558400a03f210c580278401003cc10c400290425000e210628077840d040901032902b840c741461004d020840104088100400f28400d4094100340f60400a40bc1001d04404007055210c410218431000a210940038040ca0278100400f20400d83b01001c1540431000a0109400378419001c810628077040d0408e1032902b040c74144100400f184007054810c4d020843104084109400370424d80d0106280768401003c4100360eb84007054610c400278425000da100400f08400d03d610f4c0248431300961094c0338425000d210628076040ca02761031c0ab0401303bc100340f504007053e10f4c0230431600941094c0330418a01d6100640eb8401303b4100280fc04007053c10f4c0228425300ca1004c0ec8400a03ee106400710418d01bc1125901f8449600801094e039040d382701094e0378419001b61034f01f040d040801031d04f04007050e1064006d040d3407a1034101f840c7413a1125801e8419001b21034009c040c702a41125801e043d3007810c4c0200425680ac1064c0688418d01b01035a0998401303ac1001c14304313007e1064c0680418d01ae103580990425380a01063406b040d3c0761033501e040c741381001c1428431300801095a0238418d01aa1035a09884007050810c4c01f8418d01a810358098043d3007610c4c01f04193019e10634069840d3026210334099840c702a21004c0ea84007050610c4c01e84193019c10634069040d3026010334099040c702a01125901d04193819a10628071040d0025e1001c14104190407410340097040078304106400668418a01bc10c4c01d040070500103340968431300741125801c0400d03a81001c13e84313c06e1094e0370400d83a01001c13e04313406c100360e784496006c109580368400d03a61001c13d8431680721095a0340401003a41001c13d043160070100400e88449600681095802784010039c1001c13c843d6806a1095a0210418d01961004c0e58400704f010f5801a04013039410f4c01a84313006e10c4001c84256008210634065040130392100400e68400704ee10f4c01a04313006c10c4001c040130390100400e6043d300641094c040843d300601094c04004496005a100280ea0400704ec112580160431380661094e03f840d3c05610341016040c7413610c4c0190425300fc1094e03e8425300f810c40018840d3405210341015040cd405e1031d04d0400d405c100340e28400a40721001d043843100060100350168400d03881002901c04007410c112580130425600f6100580df0400a03a61001c13984313c04a1094e03d040138374100360d70431340481094c03c8400d835a112580120425600f01094e03b8419381921062806d840d3c0461031d04b8418a01b41034d011040ca40741031d04b0449600441062806c84496004210c4e0188425380ec1034f010040d040421031d04a84013c03e1001c1388431300601094c03a84313c03c10c410108425380e81064f00e8418a40801034e095040ca025e100360d60400704e01094c0398418a407e1034c094840ca025c109640390431000621094c038840d340381034100f040cd40501031d04a040134034100410128400d404e100340e00400a406e1001d0428400704de10c40018040104048100350130400d037e1002901b0400741081001c1370425600de10640064840d340361034100e840c741261001c13504313403810c410100425300e01064d00d8419040461062901f040d0025410336092840c7820c1031c0a70400d83561001e0c08400704d2106410110418a407a10340094840c7820a1031c0a68400783001001c13404313403410c4100f8425600dc100400dd0400d83541001c133840c70298109580368400d037c10f4c01084316805e1095a036040d682501001c13184316805c1095a035840168362100280e90400704c410c580168425600d4100280e88400704c210f4c0108431680541095a034840d6824c100400d9843d3004010c58014840d3024c10340094040c70296100400d9043d3003e109640340401003621001c130043d3004210c5a0140425680ce1035a092840c70294100340dd8400704b610c5a0138425680cc1005a0d504013035c100280e80400704b410c580130425600ca1004c0d68400a039e1001c12c843d3c0321094e03204010835210f4d00c0425300c6100420d40449600301095803104496002c10958030843d6802e1095a0300418d01901005a0d3843d6002c1095802f843d3002e10c4c0128425600bc10634063843d3002c10c4c0120425680ba1065a0600418a01b01035a09104013034c1001c1260418a01ae103580908400704961094e02e04193817c1062806b040d3c02a1031d0488425680b61065a05b8418a01aa1035a0900400704941062806a040d6023e1001c124843d3002a10c4c01184196016210628069840d3024010334091040c7028e1004c0d284007049010c4c0110418a01a41034c08f840cd02421031c0a304007048e10f4f00a0431080581094e02d04193c0241062901e040d3823a103280968401083481095a02c84196815e10628068840d6822a1004c0d10418a01a01035808a043d6802610c4c0108425680b010634061040d682221004c0d084007048610f4c00984313003c10c400150425600ae10634060840d6021c1034008d840130340100400d184007048410f4c00904313003a1096402b04193015e10634060040d6021a1004c0cf84007047e112580070425600aa112580060425600a8100580cd0400a039c1001c11e0431000661094c029840d3401610341008840cd40281031d04804010401e100400cf0400d403210c4001904010401c100400ce8400d403010c400188425300a41063405f840d3401410341008040cd40261033408f040c7411e1004d00404010401a100400ce0400d402e1002901a8400741061001c11d843100060100410060401003361003500b0400a40681001d041040070474109580280418d017c1034d004840cd40241031d04704007047210f4d0058431080561094c0288419340121063500a8418a407610342085840cd023a1031e082040c7028a100420cb0400782fe1095802784010033410f5a0088431300581095a027040d68216100400cc843d6801e1095a0268400d035210f58007042560098100340d40425680961035a08504013032a1001c11a843d3002010c4c0140431000541063405e840d602121033408d8401303281001c11a043d3001a10c4c0138425600941063405e040cd0234100580c7040130320100280e684007046410f4c00604313004c1004c0c78400a03981001c11884313004610628067840cd022a1004c0c684313004410628067040cd022810f5a0080431300421095a0248418d01721035a084043d3002010c4c00f04310005e109580240418d01701035808384010032610c4c00e84259008e1063405b84007045410f5a00684256808c1063405b040168316100280e584007045210f5800604256008a100280e504007045010f4c00684313004a10c400170425600881063405a840cd0226100580c4040100320100280e484007044e10f4c00604313004810c4001684010031e100280e404007044c10f58005043130040109580218418d01681034c084040d0021410334088840c702841004c0c604007044610f5800404313003e109640210418d016610334088040130316100340d384007044410f4c00504313003810c400148418d01641034c083840d0021210334087040c702821004c0c504007044010f4c00484313003610634058840cd021a1031c0a00401303121001c10f043d3001010c4c00d04256008210634058040cd02181004c0c404010031c1001c10e8419901561064005684007042410f4c00304313000e1093402e8419901441064c0528418d01501004c0c384007042210c5a0038419681261064c04b8418d013c1035a0830400704201064c04b0418d013a1035808284007041e10c5a00304196811c106400488418d01381035a08204007041c1095a002843168000109340008419680041 6 (unpack 0xb51b50b4bb4ab49b45b42b3fb3fb3eb3eb3db3cb3bb36b34b32b30b2bb1fb17b15b13b12b12b10b0eb0cb09b08b07b04b02b00af6af5af4af3af2af1aeaae8ae4ae1adcad8ad7ad3ad0aceaccacbacaac8ac7ac6ac5ac3abbab5ab2aaeaacaa9aa7aa3aa0a9ca99a94a89a83a7da77a73a6da68a65a58a54a4ba47a3ea31a2ba26a20a1ca18a17a15a14a13a0ca0ba0aa09a08a04a02a009fe9f99f69f39f09ed9e19dc9d79d29ce9ca9c69c49c29be9b99b09ab9a79a099f99898c98898498197e97b97797396f96b96896195d95294c94794393d93793693392f92891c91791290d90a9059018fd8fa8f68eb8e58e08d58cf8c48be8b88b18a68a089989589088d88287c87986e86886586285985785384884384183d83c83683383082f82c82882782682482181d81a80c8088058027ff7fc7f97ee7ea7e77e47de7de7de7dc7d87d47d37cf7ca7c57c27be7bd7b87b57b47af7ac7a97a87a87a47a179e79b79979879379179078c78978878177e77c77977677377377076d76b76976376276075e75374d74a74774674473d73a73973673472a72672372071a71270f70d7036ff6f96ec6e56e36df6dc6d66d16cc6c96c46c16ba6b46ad6ac6ab6aa6a26a16a169f69a69769568f68d68868368167867366f66b66866766766466166065f65d65b65665365264b64864464163e63d63a63963562a62562362061d61c61c61c61b61961961861761761461060c6086046015ff5ff5ff5fe5fb5fa5fa5fa5fa5f85f75f55f35f15ed5ea5e95e35e15de5da5d85d65d55d55d25cd5c35ba5b55a659f59a59959559158d58a58757e57957156d56556055c55b55655255155154454154053d53853453052f52d52752552051f51a51551350f5085045004fb4f54f14ee4ec4ec4ea4e94e84e74e54e04de4dd4d84d34cf4cd4c44c14bf4bb4b74b54b44ad4ab4aa4a84a249848b48447a47546f46e46846145c45945845445345245144f44e44344143d43b43543142d42c42642342241d41941841040d40b4064043fe3fb3f93f43f23eb3e73e43e13e03da3d23cc3ca3c93c73bf3bb3b83b33b13ad3a83a63a239c39a39038b38b38938838738438238037e36e36c36736035d35d35b35834f34b34a34534534234133f33933533333132f3273263163143113043002fc2f52f22ed2e82de2dd2db2d72cf2cb2c62b72b12b02ae2a029929028828427a27226e26d26c26826225e25a25925124d24724223f23623023022d22d22b22822722622422322221f21b21921521120f20b2062041fc1f71f51f31f01ef1ea1e81e71e61dd1d81d31cf1cc1ca1c51c11bf1be1b71b51b51ac1a81a719a19318d18017917317217016b16616215d15715314c14614113e13b13913713313112d12b12512211d11811510c1060fe0f90f70f00e60de0dc0d70ce0ca0bb0b40ae0a20a009b09809509108908007b07707406f06806405e05a05004a04003802e02701f01c01400e00a004003000 12 i) (unpack 0xb51b50b4bb4ab49b45b42b3fb3fb3eb3eb3db3cb3bb36b34b32b30b2bb1fb17b15b13b12b12b10b0eb0cb09b08b07b04b02b00af6af5af4af3af2af1aeaae8ae4ae1adcad8ad7ad3ad0aceaccacbacaac8ac7ac6ac5ac3abbab5ab2aaeaacaa9aa7aa3aa0a9ca99a94a89a83a7da77a73a6da68a65a58a54a4ba47a3ea31a2ba26a20a1ca18a17a15a14a13a0ca0ba0aa09a08a04a02a009fe9f99f69f39f09ed9e19dc9d79d29ce9ca9c69c49c29be9b99b09ab9a79a099f99898c98898498197e97b97797396f96b96896195d95294c94794393d93793693392f92891c91791290d90a9059018fd8fa8f68eb8e58e08d58cf8c48be8b88b18a68a089989589088d88287c87986e86886586285985785384884384183d83c83683383082f82c82882782682482181d81a80c8088058027ff7fc7f97ee7ea7e77e47de7de7de7dc7d87d47d37cf7ca7c57c27be7bd7b87b57b47af7ac7a97a87a87a47a179e79b79979879379179078c78978878177e77c77977677377377076d76b76976376276075e75374d74a74774674473d73a73973673472a72672372071a71270f70d7036ff6f96ec6e56e36df6dc6d66d16cc6c96c46c16ba6b46ad6ac6ab6aa6a26a16a169f69a69769568f68d68868368167867366f66b66866766766466166065f65d65b65665365264b64864464163e63d63a63963562a62562362061d61c61c61c61b61961961861761761461060c6086046015ff5ff5ff5fe5fb5fa5fa5fa5fa5f85f75f55f35f15ed5ea5e95e35e15de5da5d85d65d55d55d25cd5c35ba5b55a659f59a59959559158d58a58757e57957156d56556055c55b55655255155154454154053d53853453052f52d52752552051f51a51551350f5085045004fb4f54f14ee4ec4ec4ea4e94e84e74e54e04de4dd4d84d34cf4cd4c44c14bf4bb4b74b54b44ad4ab4aa4a84a249848b48447a47546f46e46846145c45945845445345245144f44e44344143d43b43543142d42c42642342241d41941841040d40b4064043fe3fb3f93f43f23eb3e73e43e13e03da3d23cc3ca3c93c73bf3bb3b83b33b13ad3a83a63a239c39a39038b38b38938838738438238037e36e36c36736035d35d35b35834f34b34a34534534234133f33933533333132f3273263163143113043002fc2f52f22ed2e82de2dd2db2d72cf2cb2c62b72b12b02ae2a029929028828427a27226e26d26c26826225e25a25925124d24724223f23623023022d22d22b22822722622422322221f21b21921521120f20b2062041fc1f71f51f31f01ef1ea1e81e71e61dd1d81d31cf1cc1ca1c51c11bf1be1b71b51b51ac1a81a719a19318d18017917317217016b16616215d15715314c14614113e13b13913713313112d12b12512211d11811510c1060fe0f90f70f00e60de0dc0d70ce0ca0bb0b40ae0a20a009b09809509108908007b07707406f06806405e05a05004a04003802e02701f01c01400e00a004003000 12 (i+1)) token

def hintsAt9 (i token : Nat) : Nat :=
  kwHintFind 0x496057810c4115f04190457e1031e16104007859210f4c1540424dc54e10935154840c785721002b15304007c5421001d1558400445661125815104310454810c4015484010454a1001d155040044564112581480431045221093614b840ca452a10328155840c7453211564147843d305221094c14b040ca055410f4c1418418d051c10359140040cd45101031d1460400745121001310c043d305041094d1408424d450a10634146840d644fe10335143840cac4fc1031d1458449684ec1125913a8449604ee10c5b13a0431044f01094013e0424d84f61065a13f8419385001034015b840cd856c1032815c04013c4e61004113c8400dc4e41002913d04004453a112581368431004de10940138840d00568100411370400a44e0112581340425004d810341134840ca44d61125813204316c4c610c411328425004ce10936133043d384bc10f4d12e843d304be1094f12e0424d44c21064e14684190851c1034f12d840d0c4b410335131040cac4a81031d13e04010c4b2100351300400ac4a61001d13604004c42e1125812a8431004c21033512c040c744f61003512b84004c42c1125a1268449644981125812704316c49610c411278425004c41065a1458419385181035a157840d3855c10336156840c705701004f1250401044a0100371248400a44a21001d13584496448a112581230419385141004f12204010448e100291240400744d41125912004496048210c411210425004c01064e144840d3c47e10341121840cdc47c10329128840c744f41004e1640400d858e1125a11b04496446a1125811b84316c46810c4111c0425004c41093612c04196850e1064e144040d685401034e14f840c7056e1004f1198400dc438100291218400744d21001114e044960464109401300424d84ae1033710f840ca44a01031d13c84496845e1125811804316c45c10c411188424d84ac1065a1430449684581125811684316847a1094013084196850a1035b115840d0447010329127840c744f01003511d8400a44841001310a84313c45410c411168425004be1093612a8419385081034f114040d0446e1033710f040ca449c1031d13b84013c448100411190400dc436100291208400744d01001310a04313445210c411160425004bc1064c141040d3444e1034111b040cdc43a10329126840c744ec1094012e8419305061034d113040d0446a10329126040c744ea1004d1118400a44801001310984496045210c4011e8425004b810658140840d644401034111a040cd447810329125840c744e81125811384316444010c411158425004b61066413f840d005401033614f040ca055e112581130425004b410664140040d0053e103281570401344421002911f840044536112581118425004b21034d110840d0446610329125040c744e61002816404004858a1156610e84559043c10f4c11c0431984781094c12a0419984fc1036614f040ca055a1031c15b04013443e1003511d0400a447c1001114d04559043610c4c11d8425304a61034d10e040cd447410329124840c744e4100281638400485881156610c84559043410f4c1188431984721094c1290419984fa103281560400a058c1156510984559042810f4d10a84313042e10c4210b04256843010634128840d685361034c14e040d085341032814e84016858a1004216204559441c11564107843d3042010c4c10884256842410634124040d305241005a161843d304041094d1008424dc3fe109351020418d841a1062a1060449603f610c410ff04310040810958102841900416106361050449603f01034015a040ca056a100290fc840044530112580fa840ca0566100281608425303ee103281590431043e41065a1048449683dc112580f784316c3da10c410f80424d83e81065a100040ca05621065b0f60418a43e410c410f60418a0412115660f50455903d610f4c0f80431983e21094c0f98419983f4103281580400a05801125a0f00449603c21095b0ef8424d43c41065a1068449683b8112580ee8425683d21065a1060401043bc1001114b8449683ac112580eb8431043b41095a0f3841968416100410ec0400a43ca1001d0fb84004452c115660e98455903a811254000843d303b4109660f304199841410c410e88425003c8115660e704559039e1094c0ec84199840e103281560449603981031c15a8400a439a1001114a04496039010c410e48424d83bc103410e5040ca439a10328155840c743f21001c16084559038e10f4c0e48425303b010328155044968382112580e104316838c109420f404196840c100350e20400a43961001d0fb040044526112580de04310437e10c400e28425003ce109360f304196040a115640dd0431303801094c0f28449603721031c15a0400a43941001114904496836e112580dc04316838a109420f1841968408103281548400d4380100290e484004452210c4f0da84310c35e10c410dc0425083c2109360ee8419384061034f0d9840d04372103290e6040ca05501031d0fc04013c364100370d68400a43901001d0fa84004c34a1001114804313436810c430d704310436e109420f00424d83b81064c10104496036810c420e184310038a109420ef8424d03d21065810084316436010c410db0425003c8109360ed841990400115660d704559035e10c660e18425003c4106660ff840ca054e115640d6843130380109400ef040ca054c115640d60425303b010328152845598354115640d584319837e1094c0ed0419983fc103281520400a057c115660d404559035210c660df0425303b2106660fe840ca05461002815e843d3435610f4c0dc04316837a1094c0eb8425083a81065a0fe040ca05441005b0d3840134358100350dd0400a438e1002815e04004451e10f4d0d5043d3036e10c580de0425303ac109420e98419603f610f4c0db0431903761094c0ea8419c03f4115640d28418d039a1034c149040cd05281032814c04250034810328145040104344100290d1840044424115650cf043d3033e10c4c0d0040cd04d4112590ce04496033a1094e0d2040ca04e21004f0cd8400a434010011108845594332115640cd0425683461064c0e5040cd049010328138040168576112580cc040ca04de100290cf840044420115650cb04559032e1095a0d1040cd048e1032813704016857410f4c0cc04313033a1095a0d08419303721035a112840cd048c1032813684016c32a1004d0cb8400d433410011107843130338103341228401643281004d0cb0400d4332100290cf04004441c115640ca043130336103341220401305741003415d840040586112590c204496030a10c410c30425043101064e0c70418d83181032a0c98400d8592112580bd842500302103410be840ca42fe103280c6840c74306115640bc842530300103280c58449602f0100361630449642e0112580b88431042e4106400bb8418d82ec103410b9840ca42e8100361610449642d8112580b684253c2d6109410b70418a82e8103400c9040ca8322112590b18449602c810c400b28425002d0100401608449642bc112580af8431042c0109400b40424d82ce1064e0b7840ca032010f4c0b00431302c21094c0b3040ca031e100361600449642ac112580ab8431042b01094e0ae8418a02ee1031d0b70400d857e112590aa0449602aa1094f0a98418a82e61032a0c3840c70324112590a80449602a21064e0ba84496029e1003615e84496029c109410ac0418a82e41032a0c304313c29a10c410a704253c298109410ab8424dc28c1062a0b8840d042aa1032b0a1840ca830a1031d0b684013c290100410a78400dc2881003615e0400442f01094d0a58425042ac1062a0b8040d042a81032b0a1040ca83081031d0b6044960296109400ae840d042a6103290ad840ca031c1031d0b5844960292109400ae040d3428e103410a9040ca42b4103280c6840c742d41001215d840040590115640a3043d302b0106280bb040ca0318115640a2840ca0316100101638455902881004c15e84007058010010163045594284115640a18425682b6106340ba040d3030e1031c0c8844960280109400ae0419902de103290ac840ca03141031d0b48400485741156409e04313027c106340ad040d602f4103340bf040ca0304100101618418d426e1033509b040c7c25c1031d09d044964260112580988419002761034f097840d0426410329099840c742701004015c8449642461125809204310024c109400940419382681034f091040d0424a10329093840c742561004015a84496423e112580900425002501064e096840d3c23c10329090840ca03241031d0948401005681125908d04496023610c4108e04250423a1062a099840d00320103360c78401005661003615904496022c10c4108b8401005621003615804496022610c4108a0400d85581125908704496021e10c410880425042241064e09d0418a82721034e0c6840cd8316100401558400d8554112590858449602181064e09b8418a02761034f085040ca42221031d08e84496420e112580840431042121064e09b0418a82641034e0c5040c703201003615284496020810c410828400d85461001c15884496020610341084840ca42201031d08e04010420a100401548400a42281001d08b84313c20410c410818425042181064e09a8418a82621034f080040d042101033707e040cac1f410329087840c742361004f07f040104208100401540400dc1f6100361510400a42261001d08b0425042161062a098040d341fe10341083840cac1f210329087040c742341094008a8419902681034d07e840d0420c10329086840c742321125807f8425042141062a097840d003141032a0c4840ca031a1156407e043d30212103280c5840c7031e1004c1530455901f610f4c082840130546100281560400705601156507c8455901f41094c08884196825c106340998418a02701035a0c48401305421094008a84199025a1032907c040c742301094007b0419041e61062907a8418a0274115650760455901da10f4c0770431301de1064c0950418d02581035a0c1840130532115650740455901d210f4c0750431301d61095a0780418d024e1035a0c1040130530112590710449601c610c410720425381ec106410730418a41de1034e0c0840cd83001003614b0455901c010f4c07204010052e1156506e8455901bc10f4c06f8431301cc1095a07a8418a02581035a0bf84013052a1156506d0455901b610f4c06e0431301ca1095a07a0418a02561035a0bf0401305281125806c8431081ce1063506f8418a41dc100421498455941ae1156406c04498000010c4c0730425681e610628095040d682fa1156506a8455901ac10c4c0728425681e4106280948401305241156406a0431301c81063408804013052210f5b069843d341a810f4c06c8431301c610c420700425681e21064d06c0418d41bc106340878418a41da1035a0be040d082f21004c14804010851e10c4c0710419341ae1063506e8418d021c10629076040d602f610c4c0708425c01e010634086840d602f410c5906684310419e109400688424d81a0100401430400d84fa1125a06504496019610c5b0648425681a2100361290400a04ce1156606384559019010c660660425981a01004012b0400a04cc1156606204559018a10f6606304259819e1063408a04013046210028132843d6c18610f4d06284313019610c4206404256819c10634089840cd02f01005a1110401304601004210d0400a04c810f59061043d3418810c4c06504310818e1004c11784010843211564061043d3018c10c4c0648431001981096406684013045c1004011c8400a04c610f4c05c04196416a1063505e040d641681033505d040c7c00c1031d07b0400783481001c147043d3016e1094d05b0424d4176100590598400d417a1002b0570400a84161001d06884007051a112580580431001761095805f0424d017e100650578400d4164100341060400741a010c4105584310015a1005a10404496015010c5905384310415410c4005604250017a100361038425001781066409a040d0414a10329053040c741e81001c1450449601421094005d041994140106410518418a414c1062809d040d002ea1001e0d1840070512109360608400a415a10f4c04f04313413a109360600400dc136100361030400a41581094005e04199025a10329051840c741e41125804b8425001741066504b0418a414a1062809b040d902de103280ba8400783441125804984316412410c4104a84250017a10936059040190400100360fe84007050c1005b0478400a4156112580480431601381094005d8424d017e1006504704010412a100401020400a41541001d06784007050a10c4d04684310412210c4004f842500172109360588419641161064104c8418a41481062809a840d341181034104c040cdc11010329051040c7c00a1031d0788401641141004104a040100406100370438400d83f8100290548400783421001d0670400705081094005c040d0412e1032905084007050610c4104804310013c1094005b8424d816010041049840100404100370430400d83f61002905404007050410c4004e04250016c1093405f040164112100410490401004021003504d0400d040a1002905384007419a1001c14084310411e1002810404250016a106400968418a02681034104b040ca41401031d078042500168103400b784316411210c4104704250016610936057840100400100360fd04559010c10f4c04a8431901341094c0570401c03f41004c0fe8400a040e1001c13e843d3010810c4c042841930252106340958449641021125804104253816a10640094040d3c10010341041840ca410a1031d0758400704e21156503e8455900fc10f4c03f8431301061095a05004193024210634093840d682d41004c0fc8400704e01125803e0418d024c1033503f840ca41081031d0750400704de1156503d0455900f610c4c04184256812c10634092840d682d21001c137043d300f810c4c0410425681161064c0900418d02481035b03c840d340f61033503f040cd02da1031d0748401303f01001c1368431301021064c08f8418d02461035903c040d340f41033503e840cd02d81031d0740455900f010c4c04004193023c10634091040d302d2103340b5040c70304112590398449600e810c4103a8425381681064f0390419040ec10629042840d002d0103360b30400d83ee1001e0d00400704d810f4c03a840d002ce11565038043d300e210c4c03b041968232106280958400704d4112580378431080ee106350388418a4108103420b1040cd02ca100420fb04007833e115650370431300ec1065a08c0418a025210c4c03a8418d02381034c0b0040d002c210f4c0378431300e81063408d840d302be103340b20401303ea1001c1340431300e61064d0370418d40e01063408d040d302bc103340b184007833c10c4c0390419302301063408c8449680d61125803604316c0d41095a0598400d83e61001c1338455980d0115640348431980da109660578401003e81001c1330455980ca11564033043d980ce109660470418d022e1004c0f80400704ca10f5b032043d340cc10c4c0360431080d21095a0450418d022c1004c0f78401083d61001c132043d640c610f4d0328431300d610c420340401303dc100420f50455900c610f4c0338431300d410c400368425901121004c0f68401003e21001c1318449680ba1125802f0431680c41095a0600425601821034102f840ca40ee1031d0738449680b61125802e04256817e1125802c8431000c21095805f0400d40c0100340f48400a40da1001d0660449680ac1125802b84316c0aa1095a05e8401683c8100360ec8449640a61125802a0425381781064e08a8418a02501034f029040ca40ec1031d07284496809e112580280431680c21095a05d840d040a21032903a840c741c81005b0270400704c21125902604496009a10c410288425381741064f0258418a41061034e0ae040ca02d0100360ec0400704c010c4f0250431040a01094e05c84193c0901064102a0418a41041034f023840d0409a1033701e040ca40e81031f002040c741c61004f0228401040ae1003701d8400d83ae1002903604007833a1001d0658400704be10c4d02484310409e1094c05b8401040ac1003701d0400d83ac100290358400741941001c12f042530170106410298418a41021034d023040d0409810329039840c7c0061031d0710400783381001c12e84496009210c4003084256016c100590218401040aa1003502c0400d03ce100290350400741921001c12e04259016a1064008a840d3408810341025840ca40e41031d07084496008c1096405a041934088106410290418a4100103400ae040c7827c1031c0c08400783361001c12c84316408610c41027042590166100400f20400d83aa11564021043d300a2103280b38400704ae1156602004559008210c66030042598164100660ed8400a03e81001c12b04559007e10f4c0288401003bc10f4c0280431680b410c4002e0425681621035b01f040d3407e10341021040c741c01005b01e840104082100400ee8400a40d21001d0640400704aa10f4c0278431600b210c4002d842560160100410200401003b81002903404007418e10f4c0270425c015e100400ed84559007810f4c028840ca02cc1031c0c00400d03ca1001c1298455980741156401d8431980b0109660570401983aa1004c0ec8400a03e61001c1290449680701125801c843d6c06e1095a05604256015a100420e90455980681156401a843d9806c109660550425901561063408a0401983a210f5b019843d3406a10f4c01c8431300ae1095a0548418d02261005a0e804010839e10f59019043d3406810f4c01c0431300ac1095805404010839c11564019043d3006c10c4c02a84259014e115650180455900621095a05304196821a10628093840d682b41004c0e6840070490112580178418a024c10329038840c741b81156501684559005c1095a05284196820c10628092840d682b21001c123843d3005e10c4c02a0425681481065a0808418a02481035b016040d3405c10335018840c741b61004c0e604007048c10c4c0298418a024610359015840d3405a10335018040ca40e01031d06d04007048a115640158431300a41065807e8418a02441034c0ac840cd02b41031c0bf040070488112580150431080be1062903f840ca02ca100420e5845594050115640148425681461065a07c0418a02421035a0a9040130394115640138431300a2106340880401303921001c121043d6c04c10f4d013843d3005410c4c02684310807e1095a05104196c04a1064d0148418d4062106340878418a40fc1035a0a5040d302a2103420a2840ca02c81004c0e404010838e1001e0cd04007048210c4c0260425601421064d0140418d4060106340870418a40fa103580a4840d302a0103280b18400783321001c120043130096109700500419301f010634086840d6028e10f4f0110431080bc1094e04f84193c03c106350178418a40f81034f00e840d0c03610335015040ca40de1031f001040c741b21004300d0401083841003501c84007833010f4d0108431080ba1094c04f04010c032100420e08400d4070112580108431000c41095804e840104048100400e30400d406e1125800f8431000c21095804e0401640381004101184010038a1003501b0400a40ce1001d06304007047a1156400d8431300be103280b10401003881156600c84559003410f66012042598136100340e9045590030103280b08401303801001c11d84559002a10f4c0118431300b01096404d0401903761004c0df0400a03e21001c11c8431300a81095a04c8419681ee10628090040d6c02810335014840cd02aa1031d06b04013037210c4c0298418a023e10359009840cd4050103340aa040ca40dc1031d06a84559002610c4c0290418a023c103340a904559002410c4c0288418d0212103280b0043d6c02210f4d00904313009a10c420210425681301065b0080418d405c106340840418a40f61035a0a0840cd02a2103280af8401083581001e0cb84007046410c4c02604256012e106350168418d020e1062903d040d60280103340a8040ca02bc1001e0cb0431300961097004b0418d020c1156600704559001e10f6601184259812a1063408284019836c100280f804007046210f5b006843d3401e10c4c02b8431080821095a04a0418d0208103340a7840168362100420d48400a03de1001c118043d6401810f4d0070431300ac10c42020042560126100420d40400a03dc1001c11784559001810f4c0118431300aa10c40030042590124100640d804010037c100280f684007045c10f5a0100431300a010c4002e04256812210634081840d6c0161034d009040d0403010335013840cd029c1031d06a04016c0141004d0078401303701003501a8400a40cc1001d06284007045a10f5800f84313009e10c4002d8425601201004d00704013036e1003501a0400a40ca1001d06204007045810f6400e04313009c1097004704013036c100340e8843d3004010c4c0250431000b4109580468418d020410359004840d340221034100b840cd404c103340a6840c741a61005900384013401a1004c0da84010402c100400de8400d4066100290320400741861001c115043d3003e10c4c0248431000b21004d0060401303681004100a840100378100350190400a40c61001d06104007045210f4c00f043130090109640458419301ee10634080840d640101034d008040cd404a1031d0690401303661001c112843d6401210f4d005843d3003a10c4c02384310807c109580460419640101064d00a0418d4058106340800418a40f21034c0a0840d0827e103340a5040c7827a1031c0be040130364100420d384007832a1001c11204313008c1064d0098418d40561063407f8418a40f01034c0a0040cd02921031e09e040c702f61001e0ca04007044610f59003843d3401410c4c02284310807a109640450418d01fc103340a4040130362100420d30400d03a01001c1110431300881063407e840cd028e1031c0bd043d3003810c4c0218425901121004c0d804010037611258009043d9802e10f5800c04316007810c4c01f8425981101063407e040d9827e103340a2840c702f2100580d68401003741001c10d84496001e10f6600b043160076109660438418d01f6103340a204019834c100580d48400d039e100280f584007043411258007043d9002a10c5801d04259010c100580d40400d039c100280f504007043210c4c0030424d014c106700780419301e41063407a0400704241156500184559000810c5a0030424d010a1065a0708419301ca10634075840d6827c1001c108845590004109340420419001b81063407504007042011258001043d6000810c66002842500062106660690419601ac1064006d8418d01d21036609e84016034a1001c107843d60006109400180419601aa1064006d0418d01d01036409e04007041c1 6 (unpack 0x7a5f41e63c978cf11e07bcf68ec5d7bacf48e85cc79571ee1bc1f80ef5dcbb7369ecad85aeb596a5d39a5343e7fcf39cf3766bcd399f3065ecb995327e49c818eb1c633c5f89f11e1ac2984706e04be77b6f3de2bb9762eadceb8f6eada5b0b5769ad159bb29642c557faf15cab5564ac357eabd50a97512a053fa714ca97d2da5346a89d0da094027ecf99e73b272ce19b333e634bd9732da564a593b26648c7f8f11ca364678c516a2b45289510a1cc3685d09a10c1a829042013fc7f0fc9f63e67bef51e73c677aed1da3ac752e8dceb94724e31c43806f0dd9b63546a0d199db39666cc595b2363ec59863065febcd75ae45b0b59682c8588b015cab255eaa551a9c526a3542a7d4f49cd36a654b89491f2354568850da11418821009fe3e07a0f29df3ae744e51c23786e0d81ac34a668c918a30a5f8bc9662b6558a31402744c09612724646c8910b20e40c7a0eb1d03806a8cd1882c8540a311e2103c8650b413c258460720b81302002e04803800 11 i) (unpack 0x7a5f41e63c978cf11e07bcf68ec5d7bacf48e85cc79571ee1bc1f80ef5dcbb7369ecad85aeb596a5d39a5343e7fcf39cf3766bcd399f3065ecb995327e49c818eb1c633c5f89f11e1ac2984706e04be77b6f3de2bb9762eadceb8f6eada5b0b5769ad159bb29642c557faf15cab5564ac357eabd50a97512a053fa714ca97d2da5346a89d0da094027ecf99e73b272ce19b333e634bd9732da564a593b26648c7f8f11ca364678c516a2b45289510a1cc3685d09a10c1a829042013fc7f0fc9f63e67bef51e73c677aed1da3ac752e8dceb94724e31c43806f0dd9b63546a0d199db39666cc595b2363ec59863065febcd75ae45b0b59682c8588b015cab255eaa551a9c526a3542a7d4f49cd36a654b89491f2354568850da11418821009fe3e07a0f29df3ae744e51c23786e0d81ac34a668c918a30a5f8bc9662b6558a31402744c09612724646c8910b20e40c7a0eb1d03806a8cd1882c8540a311e2103c8650b413c258460720b81302002e04803800 11 (i+1)) token

def hintsAt10 (i token : Nat) : Nat :=
  kwHintFind 0x125a07b0449641ea1125807b84316c1e810c4107c0425002001093607f84196820a1064e083040d6c1e61034f079040d041f610337078040ca41fc1031d08204013c1e21004107d0400dc1de1002907e040074204100130768431041c81065b0718418a41cc1125a0690449601a610c5b06884310c19e10c4106a0425081c2109360700419681d61034106a840ca41b610328085040c741d2100370670400a41b41001d07404004c18e1001108404559819211564065043d3419810f4c06a0431981ae1094c06f8425081bc10666075040ca02121004d0668400d41ac1002906c8400a02161001d07384004420e1156505f84559018010f4c0610431301881095a0630419301aa1033407e840ca02061005b05f040134182100350618400a418a1001107604496415a1125805704310415e1094f056042504166109370550418a817210341059040cac14e1032a05e840c74170100410580400dc150100360858400741681001105d04496412e1125804c0431041321094104e0419381481062a051840d3c12a1034104d840cdc1281032b049040ca413a1031d050040104134100400850400dc126100360848400a413c1001d04f84559410811564042843d3410c10f4c04484313011a10c420460425681201064d0440418d41161063404e8418a411e1035a05e040d081761004c08404010820e1156603e8455900fc10f6703e043d340fe10c4c040843108100109660410418d013c1033405d0401301f2100420770400a020210c410370431000e61093603c84016c0d01002903b8449600d61094003d8419940ce106410388418a40ea10628052040d940cc10341038040ca40e81031f002040c741201001e06304007020c112580350431640d210c410368431000e41094003d0424d80f0100650328401040de100400758400dc0c8100360750400a40ec1001d04104007020a1156502e8455900bc10f4c0300431300c41095a03384193014210634051040d6c0b81034d02f840cd40c21033405c040ca40c61031d0470401301d21001c0818455940a81156402a843d340ac10f4c02c0431300b610c4202d0425680cc1065b0298419340ae1063502c8418d014010629031840d3016c1034205a840cd016e1004c0740401081ce1001e0628400702041156602704559009e10f67026843d340a010c4c0290431080a2109660328418d013e1033405a0401301ca100420710400702021125a0220449640861125802284316c08410c410238425680f41094e03d84193c082106410240418a40c41034f020040d0408c1033701c040ca40b61031f001840c7411a1005b01f8401040921003701b8400d81be100290290400781881001d0408400702001156601d04559007610f4c02384319809410c400258425980f01096403c840d340781034101f040ca40b41031d04604019c0721004101e8401001c0100290288400741001001c07f8455980661156401a043d9c06410f4d01a843d3006c10c4c0248425980ec1096403b8418d013c1006606e8401081b81156501684559005c10f4c0180431300901095a03a84196812c10628051040d6c0581034d017840cd40621032902c840c741141004c06d8400701fa1156501384559005010f4d014843d3005610c4c0230431080781095a03a04196c04c1064d0150418d40621063404e8418a40c21035a055840d3016210342054840ca016e1004c06d0401081b21001e0618400701f81125a01204496004a10f5b0118431080981095a0390425600e6106350180418a40c010343010840cd40561032902c040c7c0041031d04484010c0401004206c0400d406c1001e0610455940381156400e8431300901095a03884196812210628050840d6c03610335015040cd01641032902b840c7410e1004c06a8455940301156400c843d3403410c4c02304310807c1095a03804196c02e106350178418d01361062902f840d6814c10334058840ca016c100420668400781821001c07d0455980281156400a843d9c02610f4d00b04313009210c4201e8425980de1063404d040cd016010066068040108196100280728400701f21156600884559002410f6601104313008e10c400258425980da109640370418d01321034d00d040d0403e10335014840cd015e1032902b040c7410c1006700804013402c1004c06a0400d406a100290280400a01c81001d03f8400701f010f5b007843d3402410f4c01284313008a10c4201d8425680d81065b00684193403a106350170418d01301062902f040d6c0181034d00c840d0c00e10335014040cd015c1032902a840c7c0021031d04284016c0141004d00a8401301a6100430030401081941003501a0400a409e1001e0600400740fc1001c07b843d6401c10f4d008843d3004810c4c022043108074109580350401340281004c06904010c00a100420648400d4066100290270400740fa1001c07b04313008610958035841934038106350168418d012e1062902e840d640161034d00c040cd404e10334056840ca40a81031f000040c741081001e05f8400701ea11564007043d3004410c4c021043100094109640348401940101004d0098401301a21004100f0401001ae100350190400a409a1001d03e0400701e810c4c0208425c00ce1064c0488418d012c10359004840d3402e10335013040ca40a61031d04184559001610c4c0200425c00cc10659004841934036106350160418d012a1062902e040d3014c10334055840c7814a1031c05e04007817c1001c078843d9401010f4d00804313007e10c4201c8425c00ca1004c0680401081901003406e8461c000e1125800d043d6003e10c5801c0431300781063404a040cd01521032805a840c70176100580670401001ac1001c0778461c800a1187000304496002c10f7200f04316006e109720320418d0126103340540401c8190100580658400d01b8100280710400701dc118710000461c000211258001043d6000610c66002042500062109340318419981061065804384190011410634047040d9814a100580638400701d81 6 (unpack 0x811ef7b1db731bf6bd9d639825f57058953501344710b400f2378cd304b12908e1c463150460f42f09c1b03800 10 i) (unpack 0x811ef7b1db731bf6bd9d639825f57058953501344710b400f2378cd304b12908e1c463150460f42f09c1b03800 10 (i+1)) token

def hintsAt11 (i token : Nat) : Nat :=
  kwHintFind 0x55980101156500384559001210f67003043d3401410f4c00704313002610c4200904259802e1096400c8425680301065b00284193401a106350080418d00381062900b040d6c0081034d006040d0c00410335007840cd003a1032900a840c7c0001031d00d84019c0061004d0058401300401004300084010803e100350088400a40281002801084007803c1001d00d0400700441 7 (unpack 0x8c0 6 i) (unpack 0x8c0 6 (i+1)) token

def c0b0Hints : Nat → Nat → Nat → Nat
  | 5 => hintsAt5
  | 6 => hintsAt6
  | 7 => hintsAt7
  | 8 => hintsAt8
  | 9 => hintsAt9
  | 10 => hintsAt10
  | 11 => hintsAt11
  | _ => fun _ _ => 0

noncomputable def rootCheck (token : Nat) := kwClosed c0b0Maps (c0b0Levels 11) (c0b0Memo 11) (rootState c0b0Stock 11 token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart0 : treeBlock 0 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart32 : treeBlock 32 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart64 : treeBlock 64 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart96 : treeBlock 96 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart128 : treeBlock 128 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart160 : treeBlock 160 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart192 : treeBlock 192 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart224 : treeBlock 224 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart256 : treeBlock 256 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart288 : treeBlock 288 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart320 : treeBlock 320 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart352 : treeBlock 352 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart384 : treeBlock 384 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart416 : treeBlock 416 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart448 : treeBlock 448 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerifiedPart480 : treeBlock 480 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootVerified : treeBlock 0 512 rootCheck = true := (@treeBlock_merge 0 256 256 rootCheck (@treeBlock_merge 0 128 128 rootCheck (@treeBlock_merge 0 64 64 rootCheck (@treeBlock_merge 0 32 32 rootCheck rootVerifiedPart0 rootVerifiedPart32) (@treeBlock_merge 64 32 32 rootCheck rootVerifiedPart64 rootVerifiedPart96)) (@treeBlock_merge 128 64 64 rootCheck (@treeBlock_merge 128 32 32 rootCheck rootVerifiedPart128 rootVerifiedPart160) (@treeBlock_merge 192 32 32 rootCheck rootVerifiedPart192 rootVerifiedPart224))) (@treeBlock_merge 256 128 128 rootCheck (@treeBlock_merge 256 64 64 rootCheck (@treeBlock_merge 256 32 32 rootCheck rootVerifiedPart256 rootVerifiedPart288) (@treeBlock_merge 320 32 32 rootCheck rootVerifiedPart320 rootVerifiedPart352)) (@treeBlock_merge 384 64 64 rootCheck (@treeBlock_merge 384 32 32 rootCheck rootVerifiedPart384 rootVerifiedPart416) (@treeBlock_merge 448 32 32 rootCheck rootVerifiedPart448 rootVerifiedPart480))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Roots : kwCheckRoots c0b0Stock c0b0Maps (c0b0Levels 11) (c0b0Memo 11) 11 = true := rootVerified

noncomputable def checkAt4 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt4 (c0b0Levels 3) emptyTable (c0b0Hints 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified4Part0 : treeBlock 0 4 checkAt4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified4 : treeBlock 0 4 checkAt4 = true := verified4Part0

noncomputable def checkAt5 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt5 (c0b0Levels 4) emptyTable (c0b0Hints 5) 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part0 : treeBlock 0 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part8 : treeBlock 8 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part16 : treeBlock 16 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part24 : treeBlock 24 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part32 : treeBlock 32 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part40 : treeBlock 40 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part48 : treeBlock 48 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part56 : treeBlock 56 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part64 : treeBlock 64 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part72 : treeBlock 72 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part80 : treeBlock 80 8 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5Part88 : treeBlock 88 7 checkAt5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified5 : treeBlock 0 95 checkAt5 = true := (@treeBlock_merge 0 48 47 checkAt5 (@treeBlock_merge 0 24 24 checkAt5 (@treeBlock_merge 0 8 16 checkAt5 verified5Part0 (@treeBlock_merge 8 8 8 checkAt5 verified5Part8 verified5Part16)) (@treeBlock_merge 24 8 16 checkAt5 verified5Part24 (@treeBlock_merge 32 8 8 checkAt5 verified5Part32 verified5Part40))) (@treeBlock_merge 48 24 23 checkAt5 (@treeBlock_merge 48 8 16 checkAt5 verified5Part48 (@treeBlock_merge 56 8 8 checkAt5 verified5Part56 verified5Part64)) (@treeBlock_merge 72 8 15 checkAt5 verified5Part72 (@treeBlock_merge 80 8 7 checkAt5 verified5Part80 verified5Part88))))

noncomputable def checkAt6 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt6 (c0b0Levels 5) emptyTable (c0b0Hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part0 : treeBlock 0 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part8 : treeBlock 8 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part16 : treeBlock 16 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part24 : treeBlock 24 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part32 : treeBlock 32 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part40 : treeBlock 40 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part48 : treeBlock 48 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part56 : treeBlock 56 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part64 : treeBlock 64 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part72 : treeBlock 72 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part80 : treeBlock 80 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part88 : treeBlock 88 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part96 : treeBlock 96 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part104 : treeBlock 104 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part112 : treeBlock 112 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part120 : treeBlock 120 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part128 : treeBlock 128 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part136 : treeBlock 136 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part144 : treeBlock 144 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part152 : treeBlock 152 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part160 : treeBlock 160 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part168 : treeBlock 168 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part176 : treeBlock 176 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part184 : treeBlock 184 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part192 : treeBlock 192 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part200 : treeBlock 200 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part208 : treeBlock 208 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part216 : treeBlock 216 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part224 : treeBlock 224 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part232 : treeBlock 232 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part240 : treeBlock 240 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part248 : treeBlock 248 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part256 : treeBlock 256 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part264 : treeBlock 264 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part272 : treeBlock 272 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part280 : treeBlock 280 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part288 : treeBlock 288 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part296 : treeBlock 296 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part304 : treeBlock 304 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part312 : treeBlock 312 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part320 : treeBlock 320 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part328 : treeBlock 328 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part336 : treeBlock 336 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part344 : treeBlock 344 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part352 : treeBlock 352 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part360 : treeBlock 360 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part368 : treeBlock 368 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part376 : treeBlock 376 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part384 : treeBlock 384 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part392 : treeBlock 392 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part400 : treeBlock 400 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part408 : treeBlock 408 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part416 : treeBlock 416 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part424 : treeBlock 424 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part432 : treeBlock 432 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part440 : treeBlock 440 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part448 : treeBlock 448 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part456 : treeBlock 456 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part464 : treeBlock 464 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part472 : treeBlock 472 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part480 : treeBlock 480 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part488 : treeBlock 488 8 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6Part496 : treeBlock 496 3 checkAt6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified6 : treeBlock 0 499 checkAt6 = true := (@treeBlock_merge 0 248 251 checkAt6 (@treeBlock_merge 0 120 128 checkAt6 (@treeBlock_merge 0 56 64 checkAt6 (@treeBlock_merge 0 24 32 checkAt6 (@treeBlock_merge 0 8 16 checkAt6 verified6Part0 (@treeBlock_merge 8 8 8 checkAt6 verified6Part8 verified6Part16)) (@treeBlock_merge 24 16 16 checkAt6 (@treeBlock_merge 24 8 8 checkAt6 verified6Part24 verified6Part32) (@treeBlock_merge 40 8 8 checkAt6 verified6Part40 verified6Part48))) (@treeBlock_merge 56 32 32 checkAt6 (@treeBlock_merge 56 16 16 checkAt6 (@treeBlock_merge 56 8 8 checkAt6 verified6Part56 verified6Part64) (@treeBlock_merge 72 8 8 checkAt6 verified6Part72 verified6Part80)) (@treeBlock_merge 88 16 16 checkAt6 (@treeBlock_merge 88 8 8 checkAt6 verified6Part88 verified6Part96) (@treeBlock_merge 104 8 8 checkAt6 verified6Part104 verified6Part112)))) (@treeBlock_merge 120 64 64 checkAt6 (@treeBlock_merge 120 32 32 checkAt6 (@treeBlock_merge 120 16 16 checkAt6 (@treeBlock_merge 120 8 8 checkAt6 verified6Part120 verified6Part128) (@treeBlock_merge 136 8 8 checkAt6 verified6Part136 verified6Part144)) (@treeBlock_merge 152 16 16 checkAt6 (@treeBlock_merge 152 8 8 checkAt6 verified6Part152 verified6Part160) (@treeBlock_merge 168 8 8 checkAt6 verified6Part168 verified6Part176))) (@treeBlock_merge 184 32 32 checkAt6 (@treeBlock_merge 184 16 16 checkAt6 (@treeBlock_merge 184 8 8 checkAt6 verified6Part184 verified6Part192) (@treeBlock_merge 200 8 8 checkAt6 verified6Part200 verified6Part208)) (@treeBlock_merge 216 16 16 checkAt6 (@treeBlock_merge 216 8 8 checkAt6 verified6Part216 verified6Part224) (@treeBlock_merge 232 8 8 checkAt6 verified6Part232 verified6Part240))))) (@treeBlock_merge 248 128 123 checkAt6 (@treeBlock_merge 248 64 64 checkAt6 (@treeBlock_merge 248 32 32 checkAt6 (@treeBlock_merge 248 16 16 checkAt6 (@treeBlock_merge 248 8 8 checkAt6 verified6Part248 verified6Part256) (@treeBlock_merge 264 8 8 checkAt6 verified6Part264 verified6Part272)) (@treeBlock_merge 280 16 16 checkAt6 (@treeBlock_merge 280 8 8 checkAt6 verified6Part280 verified6Part288) (@treeBlock_merge 296 8 8 checkAt6 verified6Part296 verified6Part304))) (@treeBlock_merge 312 32 32 checkAt6 (@treeBlock_merge 312 16 16 checkAt6 (@treeBlock_merge 312 8 8 checkAt6 verified6Part312 verified6Part320) (@treeBlock_merge 328 8 8 checkAt6 verified6Part328 verified6Part336)) (@treeBlock_merge 344 16 16 checkAt6 (@treeBlock_merge 344 8 8 checkAt6 verified6Part344 verified6Part352) (@treeBlock_merge 360 8 8 checkAt6 verified6Part360 verified6Part368)))) (@treeBlock_merge 376 64 59 checkAt6 (@treeBlock_merge 376 32 32 checkAt6 (@treeBlock_merge 376 16 16 checkAt6 (@treeBlock_merge 376 8 8 checkAt6 verified6Part376 verified6Part384) (@treeBlock_merge 392 8 8 checkAt6 verified6Part392 verified6Part400)) (@treeBlock_merge 408 16 16 checkAt6 (@treeBlock_merge 408 8 8 checkAt6 verified6Part408 verified6Part416) (@treeBlock_merge 424 8 8 checkAt6 verified6Part424 verified6Part432))) (@treeBlock_merge 440 32 27 checkAt6 (@treeBlock_merge 440 16 16 checkAt6 (@treeBlock_merge 440 8 8 checkAt6 verified6Part440 verified6Part448) (@treeBlock_merge 456 8 8 checkAt6 verified6Part456 verified6Part464)) (@treeBlock_merge 472 16 11 checkAt6 (@treeBlock_merge 472 8 8 checkAt6 verified6Part472 verified6Part480) (@treeBlock_merge 488 8 3 checkAt6 verified6Part488 verified6Part496))))))

noncomputable def checkAt7 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt7 (c0b0Levels 6) emptyTable (c0b0Hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part0 : treeBlock 0 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part8 : treeBlock 8 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part16 : treeBlock 16 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part24 : treeBlock 24 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part32 : treeBlock 32 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part40 : treeBlock 40 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part48 : treeBlock 48 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part56 : treeBlock 56 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part64 : treeBlock 64 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part72 : treeBlock 72 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part80 : treeBlock 80 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part88 : treeBlock 88 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part96 : treeBlock 96 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part104 : treeBlock 104 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part112 : treeBlock 112 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part120 : treeBlock 120 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part128 : treeBlock 128 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part136 : treeBlock 136 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part144 : treeBlock 144 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part152 : treeBlock 152 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part160 : treeBlock 160 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part168 : treeBlock 168 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part176 : treeBlock 176 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part184 : treeBlock 184 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part192 : treeBlock 192 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part200 : treeBlock 200 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part208 : treeBlock 208 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part216 : treeBlock 216 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part224 : treeBlock 224 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part232 : treeBlock 232 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part240 : treeBlock 240 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part248 : treeBlock 248 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part256 : treeBlock 256 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part264 : treeBlock 264 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part272 : treeBlock 272 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part280 : treeBlock 280 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part288 : treeBlock 288 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part296 : treeBlock 296 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part304 : treeBlock 304 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part312 : treeBlock 312 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part320 : treeBlock 320 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part328 : treeBlock 328 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part336 : treeBlock 336 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part344 : treeBlock 344 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part352 : treeBlock 352 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part360 : treeBlock 360 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part368 : treeBlock 368 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part376 : treeBlock 376 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part384 : treeBlock 384 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part392 : treeBlock 392 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part400 : treeBlock 400 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part408 : treeBlock 408 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part416 : treeBlock 416 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part424 : treeBlock 424 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part432 : treeBlock 432 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part440 : treeBlock 440 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part448 : treeBlock 448 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part456 : treeBlock 456 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part464 : treeBlock 464 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part472 : treeBlock 472 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part480 : treeBlock 480 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part488 : treeBlock 488 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part496 : treeBlock 496 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part504 : treeBlock 504 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part512 : treeBlock 512 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part520 : treeBlock 520 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part528 : treeBlock 528 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part536 : treeBlock 536 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part544 : treeBlock 544 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part552 : treeBlock 552 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part560 : treeBlock 560 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part568 : treeBlock 568 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part576 : treeBlock 576 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part584 : treeBlock 584 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part592 : treeBlock 592 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part600 : treeBlock 600 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part608 : treeBlock 608 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part616 : treeBlock 616 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part624 : treeBlock 624 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part632 : treeBlock 632 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part640 : treeBlock 640 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part648 : treeBlock 648 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part656 : treeBlock 656 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part664 : treeBlock 664 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part672 : treeBlock 672 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part680 : treeBlock 680 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part688 : treeBlock 688 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part696 : treeBlock 696 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part704 : treeBlock 704 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part712 : treeBlock 712 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part720 : treeBlock 720 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part728 : treeBlock 728 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part736 : treeBlock 736 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part744 : treeBlock 744 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part752 : treeBlock 752 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part760 : treeBlock 760 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part768 : treeBlock 768 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part776 : treeBlock 776 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part784 : treeBlock 784 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part792 : treeBlock 792 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part800 : treeBlock 800 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part808 : treeBlock 808 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part816 : treeBlock 816 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part824 : treeBlock 824 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part832 : treeBlock 832 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part840 : treeBlock 840 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part848 : treeBlock 848 8 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7Part856 : treeBlock 856 1 checkAt7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified7 : treeBlock 0 857 checkAt7 = true := (@treeBlock_merge 0 432 425 checkAt7 (@treeBlock_merge 0 216 216 checkAt7 (@treeBlock_merge 0 104 112 checkAt7 (@treeBlock_merge 0 48 56 checkAt7 (@treeBlock_merge 0 24 24 checkAt7 (@treeBlock_merge 0 8 16 checkAt7 verified7Part0 (@treeBlock_merge 8 8 8 checkAt7 verified7Part8 verified7Part16)) (@treeBlock_merge 24 8 16 checkAt7 verified7Part24 (@treeBlock_merge 32 8 8 checkAt7 verified7Part32 verified7Part40))) (@treeBlock_merge 48 24 32 checkAt7 (@treeBlock_merge 48 8 16 checkAt7 verified7Part48 (@treeBlock_merge 56 8 8 checkAt7 verified7Part56 verified7Part64)) (@treeBlock_merge 72 16 16 checkAt7 (@treeBlock_merge 72 8 8 checkAt7 verified7Part72 verified7Part80) (@treeBlock_merge 88 8 8 checkAt7 verified7Part88 verified7Part96)))) (@treeBlock_merge 104 56 56 checkAt7 (@treeBlock_merge 104 24 32 checkAt7 (@treeBlock_merge 104 8 16 checkAt7 verified7Part104 (@treeBlock_merge 112 8 8 checkAt7 verified7Part112 verified7Part120)) (@treeBlock_merge 128 16 16 checkAt7 (@treeBlock_merge 128 8 8 checkAt7 verified7Part128 verified7Part136) (@treeBlock_merge 144 8 8 checkAt7 verified7Part144 verified7Part152))) (@treeBlock_merge 160 24 32 checkAt7 (@treeBlock_merge 160 8 16 checkAt7 verified7Part160 (@treeBlock_merge 168 8 8 checkAt7 verified7Part168 verified7Part176)) (@treeBlock_merge 184 16 16 checkAt7 (@treeBlock_merge 184 8 8 checkAt7 verified7Part184 verified7Part192) (@treeBlock_merge 200 8 8 checkAt7 verified7Part200 verified7Part208))))) (@treeBlock_merge 216 104 112 checkAt7 (@treeBlock_merge 216 48 56 checkAt7 (@treeBlock_merge 216 24 24 checkAt7 (@treeBlock_merge 216 8 16 checkAt7 verified7Part216 (@treeBlock_merge 224 8 8 checkAt7 verified7Part224 verified7Part232)) (@treeBlock_merge 240 8 16 checkAt7 verified7Part240 (@treeBlock_merge 248 8 8 checkAt7 verified7Part248 verified7Part256))) (@treeBlock_merge 264 24 32 checkAt7 (@treeBlock_merge 264 8 16 checkAt7 verified7Part264 (@treeBlock_merge 272 8 8 checkAt7 verified7Part272 verified7Part280)) (@treeBlock_merge 288 16 16 checkAt7 (@treeBlock_merge 288 8 8 checkAt7 verified7Part288 verified7Part296) (@treeBlock_merge 304 8 8 checkAt7 verified7Part304 verified7Part312)))) (@treeBlock_merge 320 56 56 checkAt7 (@treeBlock_merge 320 24 32 checkAt7 (@treeBlock_merge 320 8 16 checkAt7 verified7Part320 (@treeBlock_merge 328 8 8 checkAt7 verified7Part328 verified7Part336)) (@treeBlock_merge 344 16 16 checkAt7 (@treeBlock_merge 344 8 8 checkAt7 verified7Part344 verified7Part352) (@treeBlock_merge 360 8 8 checkAt7 verified7Part360 verified7Part368))) (@treeBlock_merge 376 24 32 checkAt7 (@treeBlock_merge 376 8 16 checkAt7 verified7Part376 (@treeBlock_merge 384 8 8 checkAt7 verified7Part384 verified7Part392)) (@treeBlock_merge 400 16 16 checkAt7 (@treeBlock_merge 400 8 8 checkAt7 verified7Part400 verified7Part408) (@treeBlock_merge 416 8 8 checkAt7 verified7Part416 verified7Part424)))))) (@treeBlock_merge 432 216 209 checkAt7 (@treeBlock_merge 432 104 112 checkAt7 (@treeBlock_merge 432 48 56 checkAt7 (@treeBlock_merge 432 24 24 checkAt7 (@treeBlock_merge 432 8 16 checkAt7 verified7Part432 (@treeBlock_merge 440 8 8 checkAt7 verified7Part440 verified7Part448)) (@treeBlock_merge 456 8 16 checkAt7 verified7Part456 (@treeBlock_merge 464 8 8 checkAt7 verified7Part464 verified7Part472))) (@treeBlock_merge 480 24 32 checkAt7 (@treeBlock_merge 480 8 16 checkAt7 verified7Part480 (@treeBlock_merge 488 8 8 checkAt7 verified7Part488 verified7Part496)) (@treeBlock_merge 504 16 16 checkAt7 (@treeBlock_merge 504 8 8 checkAt7 verified7Part504 verified7Part512) (@treeBlock_merge 520 8 8 checkAt7 verified7Part520 verified7Part528)))) (@treeBlock_merge 536 56 56 checkAt7 (@treeBlock_merge 536 24 32 checkAt7 (@treeBlock_merge 536 8 16 checkAt7 verified7Part536 (@treeBlock_merge 544 8 8 checkAt7 verified7Part544 verified7Part552)) (@treeBlock_merge 560 16 16 checkAt7 (@treeBlock_merge 560 8 8 checkAt7 verified7Part560 verified7Part568) (@treeBlock_merge 576 8 8 checkAt7 verified7Part576 verified7Part584))) (@treeBlock_merge 592 24 32 checkAt7 (@treeBlock_merge 592 8 16 checkAt7 verified7Part592 (@treeBlock_merge 600 8 8 checkAt7 verified7Part600 verified7Part608)) (@treeBlock_merge 616 16 16 checkAt7 (@treeBlock_merge 616 8 8 checkAt7 verified7Part616 verified7Part624) (@treeBlock_merge 632 8 8 checkAt7 verified7Part632 verified7Part640))))) (@treeBlock_merge 648 104 105 checkAt7 (@treeBlock_merge 648 48 56 checkAt7 (@treeBlock_merge 648 24 24 checkAt7 (@treeBlock_merge 648 8 16 checkAt7 verified7Part648 (@treeBlock_merge 656 8 8 checkAt7 verified7Part656 verified7Part664)) (@treeBlock_merge 672 8 16 checkAt7 verified7Part672 (@treeBlock_merge 680 8 8 checkAt7 verified7Part680 verified7Part688))) (@treeBlock_merge 696 24 32 checkAt7 (@treeBlock_merge 696 8 16 checkAt7 verified7Part696 (@treeBlock_merge 704 8 8 checkAt7 verified7Part704 verified7Part712)) (@treeBlock_merge 720 16 16 checkAt7 (@treeBlock_merge 720 8 8 checkAt7 verified7Part720 verified7Part728) (@treeBlock_merge 736 8 8 checkAt7 verified7Part736 verified7Part744)))) (@treeBlock_merge 752 56 49 checkAt7 (@treeBlock_merge 752 24 32 checkAt7 (@treeBlock_merge 752 8 16 checkAt7 verified7Part752 (@treeBlock_merge 760 8 8 checkAt7 verified7Part760 verified7Part768)) (@treeBlock_merge 776 16 16 checkAt7 (@treeBlock_merge 776 8 8 checkAt7 verified7Part776 verified7Part784) (@treeBlock_merge 792 8 8 checkAt7 verified7Part792 verified7Part800))) (@treeBlock_merge 808 24 25 checkAt7 (@treeBlock_merge 808 8 16 checkAt7 verified7Part808 (@treeBlock_merge 816 8 8 checkAt7 verified7Part816 verified7Part824)) (@treeBlock_merge 832 16 9 checkAt7 (@treeBlock_merge 832 8 8 checkAt7 verified7Part832 verified7Part840) (@treeBlock_merge 848 8 1 checkAt7 verified7Part848 verified7Part856)))))))

noncomputable def checkAt8 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt8 (c0b0Levels 7) emptyTable (c0b0Hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part0 : treeBlock 0 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part8 : treeBlock 8 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part16 : treeBlock 16 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part24 : treeBlock 24 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part32 : treeBlock 32 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part40 : treeBlock 40 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part48 : treeBlock 48 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part56 : treeBlock 56 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part64 : treeBlock 64 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part72 : treeBlock 72 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part80 : treeBlock 80 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part88 : treeBlock 88 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part96 : treeBlock 96 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part104 : treeBlock 104 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part112 : treeBlock 112 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part120 : treeBlock 120 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part128 : treeBlock 128 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part136 : treeBlock 136 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part144 : treeBlock 144 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part152 : treeBlock 152 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part160 : treeBlock 160 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part168 : treeBlock 168 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part176 : treeBlock 176 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part184 : treeBlock 184 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part192 : treeBlock 192 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part200 : treeBlock 200 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part208 : treeBlock 208 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part216 : treeBlock 216 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part224 : treeBlock 224 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part232 : treeBlock 232 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part240 : treeBlock 240 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part248 : treeBlock 248 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part256 : treeBlock 256 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part264 : treeBlock 264 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part272 : treeBlock 272 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part280 : treeBlock 280 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part288 : treeBlock 288 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part296 : treeBlock 296 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part304 : treeBlock 304 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part312 : treeBlock 312 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part320 : treeBlock 320 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part328 : treeBlock 328 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part336 : treeBlock 336 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part344 : treeBlock 344 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part352 : treeBlock 352 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part360 : treeBlock 360 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part368 : treeBlock 368 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part376 : treeBlock 376 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part384 : treeBlock 384 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part392 : treeBlock 392 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part400 : treeBlock 400 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part408 : treeBlock 408 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part416 : treeBlock 416 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part424 : treeBlock 424 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part432 : treeBlock 432 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part440 : treeBlock 440 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part448 : treeBlock 448 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part456 : treeBlock 456 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part464 : treeBlock 464 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part472 : treeBlock 472 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part480 : treeBlock 480 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part488 : treeBlock 488 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part496 : treeBlock 496 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part504 : treeBlock 504 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part512 : treeBlock 512 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part520 : treeBlock 520 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part528 : treeBlock 528 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part536 : treeBlock 536 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part544 : treeBlock 544 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part552 : treeBlock 552 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part560 : treeBlock 560 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part568 : treeBlock 568 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part576 : treeBlock 576 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part584 : treeBlock 584 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part592 : treeBlock 592 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part600 : treeBlock 600 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part608 : treeBlock 608 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part616 : treeBlock 616 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part624 : treeBlock 624 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part632 : treeBlock 632 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part640 : treeBlock 640 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part648 : treeBlock 648 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part656 : treeBlock 656 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part664 : treeBlock 664 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part672 : treeBlock 672 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part680 : treeBlock 680 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part688 : treeBlock 688 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part696 : treeBlock 696 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part704 : treeBlock 704 8 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8Part712 : treeBlock 712 2 checkAt8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified8 : treeBlock 0 714 checkAt8 = true := (@treeBlock_merge 0 360 354 checkAt8 (@treeBlock_merge 0 176 184 checkAt8 (@treeBlock_merge 0 88 88 checkAt8 (@treeBlock_merge 0 40 48 checkAt8 (@treeBlock_merge 0 16 24 checkAt8 (@treeBlock_merge 0 8 8 checkAt8 verified8Part0 verified8Part8) (@treeBlock_merge 16 8 16 checkAt8 verified8Part16 (@treeBlock_merge 24 8 8 checkAt8 verified8Part24 verified8Part32))) (@treeBlock_merge 40 24 24 checkAt8 (@treeBlock_merge 40 8 16 checkAt8 verified8Part40 (@treeBlock_merge 48 8 8 checkAt8 verified8Part48 verified8Part56)) (@treeBlock_merge 64 8 16 checkAt8 verified8Part64 (@treeBlock_merge 72 8 8 checkAt8 verified8Part72 verified8Part80)))) (@treeBlock_merge 88 40 48 checkAt8 (@treeBlock_merge 88 16 24 checkAt8 (@treeBlock_merge 88 8 8 checkAt8 verified8Part88 verified8Part96) (@treeBlock_merge 104 8 16 checkAt8 verified8Part104 (@treeBlock_merge 112 8 8 checkAt8 verified8Part112 verified8Part120))) (@treeBlock_merge 128 24 24 checkAt8 (@treeBlock_merge 128 8 16 checkAt8 verified8Part128 (@treeBlock_merge 136 8 8 checkAt8 verified8Part136 verified8Part144)) (@treeBlock_merge 152 8 16 checkAt8 verified8Part152 (@treeBlock_merge 160 8 8 checkAt8 verified8Part160 verified8Part168))))) (@treeBlock_merge 176 88 96 checkAt8 (@treeBlock_merge 176 40 48 checkAt8 (@treeBlock_merge 176 16 24 checkAt8 (@treeBlock_merge 176 8 8 checkAt8 verified8Part176 verified8Part184) (@treeBlock_merge 192 8 16 checkAt8 verified8Part192 (@treeBlock_merge 200 8 8 checkAt8 verified8Part200 verified8Part208))) (@treeBlock_merge 216 24 24 checkAt8 (@treeBlock_merge 216 8 16 checkAt8 verified8Part216 (@treeBlock_merge 224 8 8 checkAt8 verified8Part224 verified8Part232)) (@treeBlock_merge 240 8 16 checkAt8 verified8Part240 (@treeBlock_merge 248 8 8 checkAt8 verified8Part248 verified8Part256)))) (@treeBlock_merge 264 48 48 checkAt8 (@treeBlock_merge 264 24 24 checkAt8 (@treeBlock_merge 264 8 16 checkAt8 verified8Part264 (@treeBlock_merge 272 8 8 checkAt8 verified8Part272 verified8Part280)) (@treeBlock_merge 288 8 16 checkAt8 verified8Part288 (@treeBlock_merge 296 8 8 checkAt8 verified8Part296 verified8Part304))) (@treeBlock_merge 312 24 24 checkAt8 (@treeBlock_merge 312 8 16 checkAt8 verified8Part312 (@treeBlock_merge 320 8 8 checkAt8 verified8Part320 verified8Part328)) (@treeBlock_merge 336 8 16 checkAt8 verified8Part336 (@treeBlock_merge 344 8 8 checkAt8 verified8Part344 verified8Part352)))))) (@treeBlock_merge 360 176 178 checkAt8 (@treeBlock_merge 360 88 88 checkAt8 (@treeBlock_merge 360 40 48 checkAt8 (@treeBlock_merge 360 16 24 checkAt8 (@treeBlock_merge 360 8 8 checkAt8 verified8Part360 verified8Part368) (@treeBlock_merge 376 8 16 checkAt8 verified8Part376 (@treeBlock_merge 384 8 8 checkAt8 verified8Part384 verified8Part392))) (@treeBlock_merge 400 24 24 checkAt8 (@treeBlock_merge 400 8 16 checkAt8 verified8Part400 (@treeBlock_merge 408 8 8 checkAt8 verified8Part408 verified8Part416)) (@treeBlock_merge 424 8 16 checkAt8 verified8Part424 (@treeBlock_merge 432 8 8 checkAt8 verified8Part432 verified8Part440)))) (@treeBlock_merge 448 40 48 checkAt8 (@treeBlock_merge 448 16 24 checkAt8 (@treeBlock_merge 448 8 8 checkAt8 verified8Part448 verified8Part456) (@treeBlock_merge 464 8 16 checkAt8 verified8Part464 (@treeBlock_merge 472 8 8 checkAt8 verified8Part472 verified8Part480))) (@treeBlock_merge 488 24 24 checkAt8 (@treeBlock_merge 488 8 16 checkAt8 verified8Part488 (@treeBlock_merge 496 8 8 checkAt8 verified8Part496 verified8Part504)) (@treeBlock_merge 512 8 16 checkAt8 verified8Part512 (@treeBlock_merge 520 8 8 checkAt8 verified8Part520 verified8Part528))))) (@treeBlock_merge 536 88 90 checkAt8 (@treeBlock_merge 536 40 48 checkAt8 (@treeBlock_merge 536 16 24 checkAt8 (@treeBlock_merge 536 8 8 checkAt8 verified8Part536 verified8Part544) (@treeBlock_merge 552 8 16 checkAt8 verified8Part552 (@treeBlock_merge 560 8 8 checkAt8 verified8Part560 verified8Part568))) (@treeBlock_merge 576 24 24 checkAt8 (@treeBlock_merge 576 8 16 checkAt8 verified8Part576 (@treeBlock_merge 584 8 8 checkAt8 verified8Part584 verified8Part592)) (@treeBlock_merge 600 8 16 checkAt8 verified8Part600 (@treeBlock_merge 608 8 8 checkAt8 verified8Part608 verified8Part616)))) (@treeBlock_merge 624 48 42 checkAt8 (@treeBlock_merge 624 24 24 checkAt8 (@treeBlock_merge 624 8 16 checkAt8 verified8Part624 (@treeBlock_merge 632 8 8 checkAt8 verified8Part632 verified8Part640)) (@treeBlock_merge 648 8 16 checkAt8 verified8Part648 (@treeBlock_merge 656 8 8 checkAt8 verified8Part656 verified8Part664))) (@treeBlock_merge 672 24 18 checkAt8 (@treeBlock_merge 672 8 16 checkAt8 verified8Part672 (@treeBlock_merge 680 8 8 checkAt8 verified8Part680 verified8Part688)) (@treeBlock_merge 696 8 10 checkAt8 verified8Part696 (@treeBlock_merge 704 8 2 checkAt8 verified8Part704 verified8Part712)))))))

noncomputable def checkAt9 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt9 (c0b0Levels 8) emptyTable (c0b0Hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part0 : treeBlock 0 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part8 : treeBlock 8 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part16 : treeBlock 16 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part24 : treeBlock 24 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part32 : treeBlock 32 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part40 : treeBlock 40 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part48 : treeBlock 48 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part56 : treeBlock 56 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part64 : treeBlock 64 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part72 : treeBlock 72 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part80 : treeBlock 80 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part88 : treeBlock 88 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part96 : treeBlock 96 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part104 : treeBlock 104 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part112 : treeBlock 112 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part120 : treeBlock 120 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part128 : treeBlock 128 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part136 : treeBlock 136 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part144 : treeBlock 144 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part152 : treeBlock 152 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part160 : treeBlock 160 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part168 : treeBlock 168 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part176 : treeBlock 176 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part184 : treeBlock 184 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part192 : treeBlock 192 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part200 : treeBlock 200 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part208 : treeBlock 208 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part216 : treeBlock 216 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part224 : treeBlock 224 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part232 : treeBlock 232 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part240 : treeBlock 240 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part248 : treeBlock 248 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part256 : treeBlock 256 8 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9Part264 : treeBlock 264 4 checkAt9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified9 : treeBlock 0 268 checkAt9 = true := (@treeBlock_merge 0 136 132 checkAt9 (@treeBlock_merge 0 64 72 checkAt9 (@treeBlock_merge 0 32 32 checkAt9 (@treeBlock_merge 0 16 16 checkAt9 (@treeBlock_merge 0 8 8 checkAt9 verified9Part0 verified9Part8) (@treeBlock_merge 16 8 8 checkAt9 verified9Part16 verified9Part24)) (@treeBlock_merge 32 16 16 checkAt9 (@treeBlock_merge 32 8 8 checkAt9 verified9Part32 verified9Part40) (@treeBlock_merge 48 8 8 checkAt9 verified9Part48 verified9Part56))) (@treeBlock_merge 64 32 40 checkAt9 (@treeBlock_merge 64 16 16 checkAt9 (@treeBlock_merge 64 8 8 checkAt9 verified9Part64 verified9Part72) (@treeBlock_merge 80 8 8 checkAt9 verified9Part80 verified9Part88)) (@treeBlock_merge 96 16 24 checkAt9 (@treeBlock_merge 96 8 8 checkAt9 verified9Part96 verified9Part104) (@treeBlock_merge 112 8 16 checkAt9 verified9Part112 (@treeBlock_merge 120 8 8 checkAt9 verified9Part120 verified9Part128))))) (@treeBlock_merge 136 64 68 checkAt9 (@treeBlock_merge 136 32 32 checkAt9 (@treeBlock_merge 136 16 16 checkAt9 (@treeBlock_merge 136 8 8 checkAt9 verified9Part136 verified9Part144) (@treeBlock_merge 152 8 8 checkAt9 verified9Part152 verified9Part160)) (@treeBlock_merge 168 16 16 checkAt9 (@treeBlock_merge 168 8 8 checkAt9 verified9Part168 verified9Part176) (@treeBlock_merge 184 8 8 checkAt9 verified9Part184 verified9Part192))) (@treeBlock_merge 200 32 36 checkAt9 (@treeBlock_merge 200 16 16 checkAt9 (@treeBlock_merge 200 8 8 checkAt9 verified9Part200 verified9Part208) (@treeBlock_merge 216 8 8 checkAt9 verified9Part216 verified9Part224)) (@treeBlock_merge 232 16 20 checkAt9 (@treeBlock_merge 232 8 8 checkAt9 verified9Part232 verified9Part240) (@treeBlock_merge 248 8 12 checkAt9 verified9Part248 (@treeBlock_merge 256 8 4 checkAt9 verified9Part256 verified9Part264))))))

noncomputable def checkAt10 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt10 (c0b0Levels 9) emptyTable (c0b0Hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part0 : treeBlock 0 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part8 : treeBlock 8 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part16 : treeBlock 16 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part24 : treeBlock 24 8 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10Part32 : treeBlock 32 3 checkAt10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified10 : treeBlock 0 35 checkAt10 = true := (@treeBlock_merge 0 16 19 checkAt10 (@treeBlock_merge 0 8 8 checkAt10 verified10Part0 verified10Part8) (@treeBlock_merge 16 8 11 checkAt10 verified10Part16 (@treeBlock_merge 24 8 3 checkAt10 verified10Part24 verified10Part32)))

noncomputable def checkAt11 := kwCheckNodeIn false c0b0Stock c0b0Maps levelsAt11 (c0b0Levels 10) emptyTable (c0b0Hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified11Part0 : treeBlock 0 1 checkAt11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified11 : treeBlock 0 1 checkAt11 = true := verified11Part0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Certified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Levels fuel)) (kwCheckNode false c0b0Stock c0b0Maps c0b0Levels c0b0Memo c0b0Hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0MemoCertified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Memo fuel)) (kwCheckMemo c0b0Memo fuel) = true := by intro fuel cap; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Lower : MonoLower 16777215 [4201487, 8413296, 229760, 3932672, 8398465, 264466, 557092, 5312576, 2244616] 4095 12 := by

  apply lowerKW c0b0Autos _ _ _ _ _ c0b0Roots c0b0Certified c0b0MemoCertified

  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold c0b0Stock
    decide +kernel
  · simp only [c0b0Stock, List.mem_cons, List.not_mem_nil, or_false]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, properWord]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def twinRows (i : Fin 24) : Fin 4 × Fin 5 :=
  ([(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (0, 0), (0, 1), (0, 3), (1, 0), (1, 4), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (0, 3), (1, 0)] : List (Fin 4 × Fin 5)).getD i.val (0, 0)

def twinBase : List (BitVec 24) := [4201487, 8413296, 229760, 3932672, 8398465, 264466, 557092, 5312576, 2244616]

end L_meta_100285.Checked29932

namespace L_meta_100285
open Checked29932 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem minor : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (36311 : ℕ).testBit (5 * u.val + v.val)) 11) := by
  intro existsCircuit
  have lower := repLowerOnRows twinRows twinBase (4095 : BitVec 24) 12 _
    (by decide +kernel) (by decide +kernel) c0b0Lower 11 existsCircuit
  omega
end L_meta_100285

namespace L_meta_100285

namespace PromisePin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev Ref := Option Nat

def rd (x : List Bool) : Ref → Bool
  | none => false
  | some i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i none)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

def drop : GateOp → List Ref → Option Ref
  | .and, [none] => some none
  | .and, [none, _] => some none
  | .and, [_, none] => some none
  | .or, [none] => some none
  | .or, [none, x] => some x
  | .or, [x, none] => some x
  | _, _ => none

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (fun x => x.getD lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [some lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, some i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (some i)) : some i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j none=some i) : some i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=some i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref) :
    op.eval ((as.map (fun a => a.getD x.length)).map (fun i => x.getD i false)) =
    op.eval (as.map (rd x)) := by
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro a _
  cases a <;> simp [rd,List.getD_eq_getElem?_getD]

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | none => rfl
  | some i => exact List.getD_append _ _ _ _ (h i hk)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : some i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        simp only [wired_sem]
        rfl
      have mapped : (a++[some x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[some x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[some x.length]) y va
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[some lim]) (lim+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or)
    (sz : as.length≤2) (hz : none ∈ as) : ∃ z, drop op as=some z := by
  cases as with
  | nil => simp at hz
  | cons a t =>
    cases t with
    | nil => cases a <;> rcases hop with rfl|rfl <;> simp_all [drop]
    | cons b t =>
      cases t with
      | nil => cases a <;> cases b <;> rcases hop with rfl|rfl <;> simp_all [drop]
      | cons c t => simp at sz

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p none=none)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : none ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)

private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i none) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega

def specialize (lim : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w := plan lim a C.gates
  ⟨w.1,(w.2.getD C.output none).getD (lim+w.1.length)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_eval (C : Circuit) (a : List Ref) (x : List Bool) (v : valid a x.length) :
    (specialize x.length a C).eval x = C.eval (a.map (rd x)) := by
  let z := plan x.length a C.gates
  let y := z.1.foldl step x
  change y.getD ((z.2.getD C.output none).getD (x.length+z.1.length)) false =
    (C.gates.foldl step (a.map (rd x))).getD C.output false
  rw [plan_sound C.gates a x v]
  change _ = (z.2.map (rd y)).getD C.output false
  rw [lookup_map]
  cases he : z.2.getD C.output none with
  | none =>
    have hy : y.length = x.length+z.1.length := wire_count _ _
    simp [rd,←hy,List.getD_eq_getElem?_getD]
  | some i => rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_mono (C : Circuit) (a : List Ref) (n : Nat) (h : Monotone2 C) :
    Monotone2 (specialize n a C) := plan_legal C.gates a n h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem specialize_smaller (C : Circuit) (a : List Ref) (n p : Nat) (h : Monotone2 C)
    (hp : p<a.length) (pin : a.getD p none = none) (used : ∃ g∈C.gates,p∈g.inputs) :
    (specialize n a C).size < C.size := plan_strict _ _ _ p hp pin h used

def leOff (p : Nat) (x y : List Bool) : Prop :=
  x.length=y.length ∧ ∀ i, i≠p → x.getD i false=true → y.getD i false=true

private theorem gate_order (op : GateOp) (w : List Nat) (f h : Nat → Bool)
    (ok : op=.and ∨ op=.or) (asc : ∀ i∈w, f i=true → h i=true) :
    op.eval (w.map f) = true → op.eval (w.map h) = true := by
  rcases ok with rfl|rfl
  · simp [GateOp.eval,List.all_eq_true]
    exact fun hf i hi => asc i hi (hf i hi)
  · simp [GateOp.eval,List.any_eq_true]
    intro i hi hf
    exact ⟨i,hi,asc i hi hf⟩

private theorem step_order {p} {x y : List Bool} (ord : leOff p x y) (g : Gate)
    (ok : legal g) (unread : p∉g.inputs) : leOff p (step x g) (step y g) := by
  obtain ⟨hl,ho⟩ := ord
  constructor
  · simp [step,hl]
  · intro i hi
    by_cases lt : i<x.length
    · simpa only [step,List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ (hl ▸ lt)] using ho i hi
    · have hx : x.length ≤ i := by omega
      have hy : y.length ≤ i := by omega
      simp only [step,List.getD_append_right _ _ _ _ hx,List.getD_append_right _ _ _ _ hy,hl]
      cases h : i-y.length with
      | zero =>
        apply gate_order _ _ _ _ (by simpa using ok.1)
        intro j hj
        exact ho j (by rintro rfl; exact unread hj)
      | succ k => simp [List.getD_eq_getElem?_getD]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unread_order (C : Circuit) (p : Nat) (x y : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (unread : ∀g∈C.gates,p∉g.inputs) (out : C.output ≠ p) :
    C.eval x=true → C.eval y=true := by
  have go (gs : List Gate) (hx : ∀g∈gs, legal g) (hu : ∀g∈gs,p∉g.inputs) :
      ∀ a b, leOff p a b → leOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs with
    | nil => exact fun _ _ hh => hh
    | cons g gs ih =>
      intro a b hh
      exact ih (fun k hk => hx k (by simp [hk])) (fun k hk => hu k (by simp [hk])) _ _
        (step_order hh g (hx g (by simp)) (hu g (by simp)))
  exact (go _ h unread x y ord).2 C.output out

private theorem original_wire (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false = x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step]; omega)]
    exact List.getD_append _ _ _ _ hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem needed (C : Circuit) (p : Nat) (x y z : List Bool) (h : Monotone2 C)
    (ord : leOff p x y) (yes : C.eval x=true) (no : C.eval y=false)
    (hz : p<z.length) (diff : C.eval z ≠ z.getD p false) : ∃ g∈C.gates, p∈g.inputs := by
  by_contra! none
  have hout : C.output ≠ p := by
    intro eq
    apply diff
    change (C.gates.foldl step z).getD C.output false = z.getD p false
    rw [eq,original_wire _ _ _ hz]
  have hh := unread_order C p x y h ord none hout yes
  simp [no] at hh

def ordB (p : Nat) (x y : List Bool) : Bool :=
  x.length==y.length && (List.range x.length).all (fun i => (i==p) || !(x.getD i false) || y.getD i false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ord_of {p x y} (h : ordB p x y = true) : leOff p x y := by
  simp only [ordB,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨hlen,hall⟩ := h
  refine ⟨hlen,?_⟩
  intro i hne yes
  by_cases hi : i<x.length
  · have hu := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    have on : x[i]?.getD false = true := by simpa [List.getD_eq_getElem?_getD] using yes
    simpa [hne,on,List.getD_eq_getElem?_getD] using hu
  · have hn : x.length ≤ i := Nat.le_of_not_gt hi
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none hn] at yes

def validB (a : List Ref) (n : Nat) : Bool :=
  a.all (fun o => match o with | none => true | some i => decide (i<n))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid_of {a n} (h : validB a n=true) : valid a n := by
  intro i hi
  simpa using List.all_eq_true.mp h (some i) hi

open PEqualNP.Represents

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pin_transfer {n m r c : Nat} (A : Fin n → Fin m → Bool) (B : Fin r → Fin c → Bool)
    (a : List Ref) (p k : Nat) (hp : p<a.length) (pin : a.getD p none=none)
    (validity : validB a (r+c)=true)
    (keep : ∀ i j, ∃ u v, a.map (rd (oneEach i j)) = oneEach u v ∧ A u v = B i j)
    (w : ∃ u v i j, ordB p (oneEach u v) (oneEach i j)=true ∧ A u v=true ∧ A i j=false)
    (diff : ∃ u v, p < (oneEach u v).length ∧ A u v ≠ (oneEach u v).getD p false) :
    RepSizeAtMost A (k+1) → RepSizeAtMost B k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨u,v,i,j,asc,yes,no⟩ := w
  obtain ⟨z,t,hl,hd⟩ := diff
  have use := needed C p _ _ _ hm (ord_of asc) ((hr u v).trans yes) ((hr i j).trans no) hl (by simpa only [hr z t] using hd)
  have small := specialize_smaller C a (r+c) p hm hp pin use
  refine ⟨specialize (r+c) a C, specialize_mono C a _ hm, by omega,?_⟩
  intro i j
  obtain ⟨u,v,embedding,agree⟩ := keep i j
  have len : (oneEach i j).length=r+c := by simp [oneEach]
  have sv : valid a (oneEach i j).length := len ▸ valid_of validity
  have hev := specialize_eval C a (oneEach i j) sv
  simpa only [len,embedding,hr u v,agree] using hev

end PromisePin

open PromisePin PEqualNP.Represents

def big (u : Fin 4) (v : Fin 6) := (817007 : Nat).testBit (6*u.val+v.val)
def small (u : Fin 4) (v : Fin 5) := (36311 : Nat).testBit (5*u.val+v.val)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pin : RepSizeAtMost big 12 → RepSizeAtMost small 11 :=
  pin_transfer big small [some 0, some 1, some 2, some 3, none, some 4, some 5, some 6, some 7, some 8] 4 11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end L_meta_100285

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem L_meta_100285 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (817007 : ℕ).testBit (6 * u.val + v.val)) 12)) := fun h => L_meta_100285.minor (L_meta_100285.pin h)

namespace L_meta_76225_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [1, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [3, 12]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [11, 19]⟩, ⟨.and, [14, 20]⟩, ⟨.or, [4, 21]⟩, ⟨.or, [10, 20]⟩, ⟨.or, [13, 23]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [0, 25]⟩], 26⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end L_meta_76225_aux

theorem L_meta_76225 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8406440767 (6 * i.val + j.val)) C) := by
  exact ⟨L_meta_76225_aux.witness, L_meta_76225_aux.witnessFit, by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide, by decide, by decide +kernel⟩

namespace PNP124301

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.Represents

private def whole (i j : Fin 6) : Bool :=
  (8406440767 : Nat).testBit (6 * i.val + j.val)

private def keptCols : Fin 4 ↪ Fin 6 where
  toFun i := ![0, 2, 3, 5] i
  inj' := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide

theorem minorOf613 (C : Circuit) (hm : Monotone2 C)
    (hr : Represents (fun (i j : Fin 6) => (8406440767 : Nat).testBit (6 * i.val + j.val)) C) :
    ∃ D : Circuit, Monotone2 D ∧
      Represents (fun (i : Fin 6) (j : Fin 4) => (3875311 : Nat).testBit (4 * i.val + j.val)) D ∧
      D.size + 2 ≤ C.size := by
  obtain ⟨D, hmD, hrD, hs⟩ := L_meta_26027 6 6 6 4 whole
    (Function.Embedding.refl (Fin 6)) keptCols (by decide) (by decide) (by decide) C hm hr
  refine ⟨D, hmD, ?_, by simpa using hs⟩
  have tableEq : ∀ (i : Fin 6) (j : Fin 4),
      whole i (keptCols j) = (3875311 : Nat).testBit (4 * i.val + j.val) := by decide
  exact fun i j => (hrD i j).trans (tableEq i j)

end PNP124301

namespace PNP124301
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

private theorem readRow {n m} (u : Fin n) (v : Fin m) (i : Nat) (h : i<n) :
    (oneEach u v).getD i false = decide (i=u.val) := by
  simp only [oneEach]
  rw [List.getD_append _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD,h,Fin.ext_iff]

private theorem readCol {n m} (u : Fin n) (v : Fin m) (i : Nat) (h : n ≤ i) (h' : i < n + m) :
    (oneEach u v).getD i false = decide (i - n = v.val) := by
  simp only [oneEach]
  rw [List.getD_append_right _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD,show i-n<m by omega,Fin.ext_iff]

theorem transposeRep {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    RepSizeAtMost (fun v u => A u v) s := by
  obtain ⟨C,hm,hs,hr⟩ := h
  let φ (k : ℕ) := if k < n then m+k else if k < n+m then k-n else k
  let gs := C.gates.map fun g => ({op := g.op, inputs := g.inputs.map φ} : Gate)
  refine ⟨⟨gs,φ C.output⟩,?_,?_,?_⟩
  · intro g hg
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hg
    simpa using hm old mem
  · simpa [Circuit.size,gs] using hs
  intro v u
  let W := oneEach u v
  let V := oneEach v u
  have hw : W.length = n+m := by simp [W,oneEach]
  have hv : V.length = m+n := by simp [V,oneEach]
  have shift (k i : ℕ) : φ i = V.length+k ↔ i=W.length+k := by
    rw [hv,hw]
    simp only [φ]
    split_ifs <;> omega
  have eq (i : ℕ) : W.getD i false = V.getD (φ i) false := by
    by_cases a : i<n
    · rw [show φ i = m+i by simp [φ,a],
        show W.getD i false = _ from readRow u v i a,
        show V.getD (m+i) false = _ from readCol v u (m+i) (by omega) (by omega)]
      simp
    · by_cases b : i<n+m
      · rw [show φ i = i-n by simp [φ,a,b],
          show W.getD i false = _ from readCol u v i (by omega) b,
          show V.getD (i-n) false = _ from readRow v u (i-n) (by omega)]
      · have ew : W.length ≤ i := by omega
        have ev : V.length ≤ i := by omega
        rw [show φ i = i by simp [φ,a,b],List.getD_eq_default _ _ ew,List.getD_eq_default _ _ ev]
  have same := L_lib_370_aux.run φ C.gates W V (fun k _ i => shift k i) eq C.output
  exact same.symm.trans (hr u v)

private def rowMap : Fin 4 → Fin 4 := ![1, 0, 3, 2]
private def colMap : Fin 6 → Fin 6 := ![0, 1, 4, 5, 2, 3]

private def minorTable (i : Fin 6) (j : Fin 4) : Bool :=
  (3875311 : Nat).testBit (4 * i.val + j.val)

private def archiveTable (i : Fin 4) (j : Fin 6) : Bool :=
  (817007 : Nat).testBit (6 * i.val + j.val)

private theorem minorFloorFrom (lower : ¬ RepSizeAtMost archiveTable 12) (D : Circuit)
    (hm : Monotone2 D) (hr : Represents minorTable D) : 13 ≤ D.size := by
  by_contra! hsmall
  have base : RepSizeAtMost minorTable 12 := ⟨D, hm, by omega, hr⟩
  have rotated := transposeRep minorTable base
  have mapped := L_lib_370 4 6 4 6 12 (fun i j => minorTable j i)
    rowMap colMap (by decide +kernel) (by decide +kernel) rotated
  have entries : (fun i j => minorTable (colMap j) (rowMap i)) = archiveTable := by
    funext i j
    exact (by decide +kernel : ∀ i j, minorTable (colMap j) (rowMap i) = archiveTable i j) i j
  exact lower (entries ▸ mapped)

theorem minorFloor (D : Circuit) (hm : Monotone2 D)
    (hr : Represents (fun (i : Fin 6) (j : Fin 4) =>
        (3875311 : Nat).testBit (4 * i.val + j.val)) D) : 13 ≤ D.size :=
  minorFloorFrom L_meta_100285 D hm hr

end PNP124301
end PEqualNP.Outside.V_meta_124301__k15

theorem PEqualNP.Outside.V_meta_124301__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8406440767 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8406440767 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_124301__k15.L_meta_76225, ?_⟩
  intro C hm _ htable
  obtain ⟨D, hd, ht, hs⟩ := PEqualNP.Outside.V_meta_124301__k15.PNP124301.minorOf613 C hm htable
  have hl := PEqualNP.Outside.V_meta_124301__k15.PNP124301.minorFloor D hd ht
  omega
