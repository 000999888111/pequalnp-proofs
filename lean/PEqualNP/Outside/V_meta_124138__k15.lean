import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124138__k15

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

namespace L_meta_60478_aux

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

def sStock : List Nat := [229760, 263329, 1114180, 2244616, 3932672, 4201487, 4231696, 8413296, 8923394]

def sDict : Nat := 0xc8ff7fc87d7fc0fe7fc07c7fbe6b7abe6278bc6ff3bc6b72bc66f1bc6270bc2fa3bc2b02bb697eabe9faaa697aa3e1f8a260789969768c6df38c2da38be9f2886972882f0f8829028464f183e1f080667d8060707c9ebf7c1eaf559eff539fdf539dcf519e5f449ebf441caf439f9f439d8f439390409e1f409210401c0f3f46ed3f424c3e46a93e42083d06e53d02443c0fa33c0b023c06a13c02003744ed33c1cc33404c2644a923c1882240081785e51504e51381c4110044040fa3040da30404a1038180000b0200090200060d000210

def sLv11 : (Nat × Nat × (Nat → List Nat)) := (1, 9, fun i =>
  unpackKW sDict 7 9 (
    unpack 0x50c246933a795af 63 (i - 0)))

def sLv10 : (Nat × Nat × (Nat → List Nat)) := (31, 10, fun i =>
  unpackKW sDict 7 10 (
    unpack 0x30a1a4ce9e56bc0000c247133a795af00003091a4cea056bc0000c246933a790ab5e00309143499d3cad7800a246943a795af00002861a5ce9e56bc0000a1858d2674f2b5e00286143499d3cad7800a184993a795af0000286124ce9e5ed80000a184933a795af6c00286124099d3cad7800a1848f2674f2b5e00286123899d3cad7800a1848d3a795bb00002861234e9e56bde800a1848d2e74f2b5e002861234a1d3cad7800a1848d267d5af0000286123499d40ad7800a1848d2674fab5e00286123499d3cc40000a1848d2674f2b6600286123499d3cad8800a1848d2674f2b5f0c286123499d3cad72f0a1848d2674f2b5abc286123499d3c8d5af0a1848d2674f2156bc286122c6933a795af 70 (i - 0)))

def sLv9 : (Nat × Nat × (Nat → List Nat)) := (249, 10, fun i =>
  unpackKW sDict 7 10 (
    if Nat.blt i 128 then
      if Nat.blt i 64 then
        if Nat.blt i 32 then
          unpack 0xa1848d267d12b5e00286123499e46ad7c30a1848d26790ab5f0c286123499d44ad7800a1848d26750310000286123499d40ad8800a1848d267502b5f0c286123499d3ec40000a1848d2674fab6600286123499d3ead8800a1848d2674fab5cbc286123499d3ead6af0a1848d2674f318a00286123499d3cc61800a1848d2674f316a00286123499d3cc5a000a1848d2674f316400286123499d3cb97c30a1848d2674f2d5f0c286123499d3cada000a1848d2674f2b670c286123499d3c8d8800a1848d2674f2356c4286123499d3c858800a1848d2674f2156c4286122cc9d3cad7800a1848b2674f2f6c00286122c69d3cadd800a1848b1a4cfab5e00286122c6933a79880061848d2674f2156000850c2469d56bc000 70 (i - 0)
        else
          unpack 0xa1848d3a7d5af7a002861234e9e62fc0000a1848d3a797bd86002861234e9e56fc0000a1848d3a795bc00002861234e9e56ee1800a1848d3a795b37a002861234e9e56bdf000a1848d3a795ae76002861234e9e56b5d800a1848d3a791ab76002861234e9e46ad7bd0a1848d3a790ab76002861234e9e42ad7bd0a1848d3074f2b5e002861234b9f56bc0000a1848d2e74f3100002861234b9d3cad9800a1848d287d5af00002861234a1d3ead7800a1848d2874f3100002861234a1d3cad8800a1848d2874f2b5f0c286123499f62000000a1848d267d5b30000286123499f56c40000a1848d267d5af8800286123499f56be1800a1848d267d5ae5e00286123499f4aad7800a1848d267d22b5e00286123499f46ad780 70 (i - 32)
      else
        if Nat.blt i 96 then
          unpack 0xa184933a797b68600286124ce9e5ed9b800a184933a7972f6c00286124ce9e56cdb000a184933a795af6e00286124ce9e46bdb000a184933a791ab5ed8286124ce9e42ad7b60a184922674f2b5e002861240e9e56ec0000a184902874f2b5e00286124099f56bc0000a184902674f310000286124099d3cad9800a1848f3a795bb0000286123ce9e56bde800a1848f2e74f2b5e00286123c99f56bc0000a1848f2674fab5e00286123c99d3cc40000a1848f2674f2b5f0c2861238e9e56ec0000a1848e3a795af7a00286123899d3ead7800a1848e2674f310000286123899d3cad8800a1848e2674f2b5f0c2861234fab76000000a1848d3ead7bd00002861234ea056ec0000a1848d3a815af7a002861234e9f56ec000 70 (i - 64)
        else
          unpack 0xa1850d2674fab5e00286143499d3cc40000a1850d2674f2b6200286143499d3cad7c30a1849d3cd9d8000002861274f2f6d040000a1849d3cbdb3d00002861274f2b6cec0000a1849d3cad7c10000286126ce9e56bc0000a1849a3a795af00002861264fab5e000000a184993a7d5af00002861264e9e62000000a184993a795b300002861264e9e56c40000a184993a795af86002861264e9e56b97800a184993a795ad5e002861264e9e46ad7800a184993a790ab5e00286125ce9e5ed80000a184943a797b600002861250e9e56bdb000a184933ebdb000000286124cfab5ed80000a184933a815af6c00286124ce9f5ed80000a184933a7d5af6c00286124ce9e66d80000a184933a798b80000286124ce9e62d8000 70 (i - 96)
    else
      if Nat.blt i 192 then
        if Nat.blt i 160 then
          unpack 0xa246933a791ab66002891a4ce9e46ad72f0a2458f2674f2b5e002891634a1d3cad7800a2458d2674f2b66002862e74f2b5ed80000a18b9b3a795af00002861e5ce9e56bc0000a186983a795af00002861a5cfab5e000000a186973a795b300002861a5ce9e56c40000a186973a795ae5e002861a5cc1d3cad7800a185993a795af0000286164ce9e5ed80000a185933a795af6c00286164899d3cad7800a185902674f2b5e002861634e9e56ec0000a1858d3a795af7a002861634c1d3cad7800a1858d2e74f2b5e00286163499f56bc0000a1858d2674fab5e00286163499d3cc40000a1858d2674f2b6200286163499d3cad7c30a185193a795af0000286144ce9e56bdb000a1850d3a795bb00002861434e9e56bde80 70 (i - 128)
        else
          unpack 0xc246933a790ab5abc309163499d40ad7800c245193a795af0000309144ce9e5ed80000c2450f2674f2b5e003091434a1d3cad7800c2450d267d5af0000309143499d3cc40000c2450d2674f2b660028d2860e9e56bc0000a2c7933a795af000028b1a50e9e56bc0000a2c6933a795b3000028b1a4ce9e56b97800a2c6933a791ab5e002892874f2b5ed80000a24a1a3a795af00002892050e9e56bc0000a247943a795af00002891e4ce9e46ad7800a246943ead78000002891a50e9f56bc0000a246943a795bc00002891a50e9e56cc0000a246943a795b100002891a50e9e56be1800a246943a795af7c002891a50e9e56b97800a246943a795ad5e002891a50e9e52ad7800a246943a791ab5e002891a50c1d3cad780 70 (i - 160)
      else
        if Nat.blt i 224 then
          unpack 0xc248133a815af00003091e4cea056bc0000c247933a790ab5e003091c74f2b5ef40000c247133a815af00003091c4ce9f56bc0000c247133a795af6e003091c4ce9e42ad7800c2469d40add8000003091a7502b5ef40000c2469d3c855bb00003091a74f2156bde800c246943a815af00003091a50e9e42ad7800c246933e895af00003091a4cf2156be1800c246933c851ab5e003091a4cea256bc0000c246933a8512b5e003091a4cea062000000c246933a815b300003091a4cea056c40000c246933a815af86003091a4cea056b97800c246933a815ad5e003091a4cea046ad7800c246933a8112b5e003091a4cea042ad7800c246933a790b100003091a4ce9e42ad9800c246933a790ab62003091a4ce9e42ad72f 70 (i - 192)
        else
          unpack 0x48d287502b5e000001234a1d3c855af000030b1a4cea056bc0000c2c6933a790ab5e0030a3274f2b5e000000c2899d3cad7b6000030a224ce9e56bc0000c288133a795af000030a1e4ce9e56bc0000c287133a795af000030a1a5ce9e56bc0000c286943a795af000030a1a4cea056bc0000c286933a7d5af000030a1a4ce9e62000000c286933a795b1000030a1a4ce9e56be1800c286933a7932b5e0030a1a4ce9e46ad7800c286933a790ab5e0030a183499d3cad7800c2858d2674f2b5e003093274f2156bc0000c2499d40ad7b600003092674f2156bdb00 70 (i - 224)))

def sLv8 : (Nat × Nat × (Nat → List Nat)) := (746, 9, fun i =>
  unpackKW sDict 7 9 (
    if Nat.blt i 384 then
      if Nat.blt i 192 then
        if Nat.blt i 96 then
          if Nat.blt i 32 then
            unpack 0xa1848d26791b186143091a4cf216314286123499e42c61850c246933a898800a1848d267512b62143091a4cea06314286123499d40c61850c246933a7d8b40a1848d2674fb164143091a4ce9f56d0286123499d3cd22850c246933a79a430a1848d2674f346a143091a4ce9e6514286122ce9e6cec0050c245993ead7800a1848b3274f310014309164cfaf6c00286122c99d3cc5c050c2458d3eadd800a1848b1a74f317e14309163499f62001861264e9e42ac0030c2499d3c855b6061848d3a790ab7a0c3091a4cfa256000861234ea156bc0010a1858d3aad78002143091e755af00042861234eaf86000850c2469d56cc0010a1848d3a8d5af 63 (i - 0)
          else
            if Nat.blt i 64 then
              unpack 0xa1848d287d5af88143091a50fab5f0c2861234a1f4aad7850c246943a7d8800a1848d2874fab62143091a50e9e63142861234a1d3cc61850c246943a798b50a1848d26915af88143091a4d22556bc28612349a256be2050c2469344ad7c30a1848d267d8c600143091a4cfb18a00286123499f63100050c246933ec61800a1848d267d8b500143091a4cfb16800286123499f5cbe2050c246933eb97c30a1848d267d6af86143091a4cfab6800286123499f56ce2050c246933ead9c30a1848d267d2ab66143091a4cfa46200286123499f48ad8850c246933e8d8800a1848d267d1ab62143091a4cfa26200286123499f44ad8850c246933c8d8c5 63 (i - 32)
            else
              unpack 0xa1848d3a895af7a143091a750317e002861234ea05ef61850c2469d40adf800a1848d3a815bb86143091a74fb17e002861234e9f56fc0050c2469d3eade000a1848d3a7d5b37a143091a74fab5ef82861234e9f56b9d850c2469d3ead6bb0a1848d3a79fc500143091a74f3f86002861234e9e66f61850c2469d3cc60000a1848d3a797be86143091a74f2e770c2861234e9e5aee1850c2469d3cae0000a1848d3a795bc86143091a74f2362fc2861234e9e46adf850c2469d3c858bf0a1848d3a790ab7e143091a60fab5e002861234b9f62000050c246973ead9800a1848d2e7d22b5e143091a5ce9e62d02861234a1f62000050c246943ead880 63 (i - 64)
        else
          if Nat.blt i 128 then
            unpack 0xa1848f267d2ab5e143091c74fab76002861238e9f56bde850c2471d3cc5f800a1848e3a797bd86143091c74f2b7e002861238e9e56ee1850c247133ead7c30a1848e2674fb100143091c4ce9f56c4286123899d3cc62850c247133a798c30a1848d3ec5f8000143091a7d7bd88002861234faf7b0c0050c2469f56fc0000a1848d3eade0000143091a7d5bb88002861234fab770c0050c2469f56cde800a1848d3ead7be00143091a7d5ae76002861234fa456ec0050c2469f48ad7bd0a1848d3e8d5bb00143091a7d1ab5ef42861234fa256ec0050c2469f44ad7bd0a1848d3c8d7bd86143091a791ab770c2861234f2156ee1850c2469d44add80 63 (i - 96)
          else
            if Nat.blt i 160 then
              unpack 0xa184933a79c4500143092674f347000286124ce9e68d80050c2499d3ccdb430a184933a798ba00143092674f317200286124ce9e5ede1850c2499d3c8d8b80a184933a791b16c143092674f2162e0286124ce9e42c5b050c249133ead7800a184903eadd8000143092074f317e002861240e9e56f00050c248143ead7800a184902874f310014309204cfb10000286124099f56cc0050c248133e915af0a184902674f3168143091e7d5bb0000286123cfab5ef40050c2479d3eadd800a1848f3a7d5af7a143091e74f317e00286123ce9e5ef61850c2479d3caddc30a1848f2e7d5af00143091e4cfb10000286123c99f56be2050c247933ead7c3 63 (i - 128)
            else
              unpack 0xa184943ead7b600143092874faf6c002861250e9f56bdb050c24a1d3cc5c000a184943a798b600143092874f2f6d0c286124cfb36c000050c2499f62e00000a184933ec5b000014309267d7b68800286124cfaf6d0c0050c2499f5cbdb000a184933ead9b60014309267d2af6c00286124cfa45ed80050c2499f48ad7b60a184933e8d7b60014309267d1ab5ed8286124cfa256bdb050c2499e46bdb430a184933c857b68614309267512b5ed8286124cea062e00050c2499d40c5b000a184933a817b686143092674fb36c00286124ce9f62e00050c2499d3ec5b000a184933a7d7b66e143092674fae5ed8286124ce9f56cdb050c2499d3ead7b7 63 (i - 160)
      else
        if Nat.blt i 288 then
          if Nat.blt i 224 then
            unpack 0xa184993ec40000014309327d5b300002861264fab62000050c24c9f56be2000a184993ead72f0014309327d2ab5e002861264fa456bc0050c24c9f46ad7800a184993e895af001430932791ab5f0c2861264f2156be1850c24c9d3ec40000a184993a7d5b300143093274fab62002861264e9f56b97850c24c9d3ead6af0a184993a798c500143093274f316a002861264e9e62d00050c24c9d3cc59000a184993a7972f86143093274f2d5f0c2861264e9e56d00050c24c9d3cad9c30a184993a791b100143093274f2356c42861264e9e42c40050c24c9d3c855b10a184973ebdb0000143092e74f336c00286125ce9e62e00050c24a1f5ed8000 63 (i - 192)
          else
            if Nat.blt i 256 then
              unpack 0xa1849f5ed9e8000143093eadb3b0000286127d5af82000050c24ea056d9d800a1849d3ebdb4100143093a7d7b67a002861274fab6cec0050c24e9f56be0800a1849d3ce1f8000143093a79b3c00002861274f36770c0050c24e9e6cddd800a1849d3ccdb4100143093a798c200002861274f2f830c0050c24e9e5cd9d800a1849d3cadbbb00143093a795b678002861274f2b67040050c24e9e46bdb410a1849d3c8d5b676143093a791ab5f042861274f2156d9d850c24e9e42ad7c10a1849c3a795af0014309367d5af0000286126ce9e62000050c24d9d3cad9800a1849a3ead78000143093474fab5e002861268e9e62000050c24d1d3cad7c3 63 (i - 224)
            else
              unpack 0xa1858d267d880001430b1a4cfab6200286163499f56be2050c2c6933ead7c30a1858d267d42b5e1430b1a4cfa556bc286163499d3ec40050c2c6933a7d5b10a1858d2674f318a1430b1a4ce9e630c286163499d3cc5a850c28e9e56d9d800a185193a7d5af001430a3274f3100002861464e9e56c40050c28c9d3cad7c30a185133a7d5af6c1430a2674f317000286144ce9e5eda1850c2869d3eadd800a1850d3a7d5af7a1430a1a74f317e002861434e9e5ef61850c2869d3cadf800a1850d3a795bb861430a1a4cfab5f0c286143499d3ec40050c286933a7d5b10a1850d2674f318a1430a1a4ce9e630c286127db3b00000050c24faf6d04000 63 (i - 256)
        else
          if Nat.blt i 320 then
            unpack 0xa185993ead780001430b3274fab5e002861664e9e62000050c2cc9d3cad8800a185993a795af861430b3074f2f6c00286165ce9e5ed80050c2c99f5ed80000a185933ead7b6001430b2674faf6c00286164ce9f56bdb050c2c99d3cc5c000a185933a798b6001430b2674f2f6d0c2861648e9e56ec0050c2c9133ead7800a185922674f31001430b2074f2b7600286164099f56bc0050c2c8133a798800a1858d3eadd80001430b1a7d5af7a002861634e9f56ec0050c2c69d3ead7bd0a1858d3a798bf001430b1a74f2f7b0c2861634e9e56fc0050c2c69d3caddc30a1858d307d5af001430b1a60e9e62002861634b9f56bc0050c2c6973a79880 63 (i - 288)
          else
            if Nat.blt i 352 then
              unpack 0xa2458d3a795bc001448b1a50fab5e002891634a1d3cc4005122c6933ead9800a2458d267d22b5e1448b1a4ce9e62d02863074f2b5ed80050c60e1d3cad7800a18c1b3a795af00143173ead7b600002862e74f2b66d80050c5cd9f56bc0000a18b9b3a795b30014310267d2ab5e002861e5cfab5e000050c34c1f56bc0000a186983a795b1001430d2e7d5b300002861a5cfab62000050c34b9f56be2000a186973ead72f001430d2e7d2ab5e002861a5cfa456bc0050c34b9f44ad7800a186973a795b4001430d2e60fab5e002861674f3676000050c2ce9e5eda0800a1859d3cadb3b001430b3a795af82002861670e9e56bc0050c2cd9d3cad780 63 (i - 320)
            else
              unpack 0xa246943e955af001448d287d22b5e002891a50fa356bc0051234a1f44ad7800a246943ca55af861448d28791ab5f0c2891a50e9f56f00051234a1d3ead8800a246943a7d5af7c1448d2874f3186002891a50e9e5efa1851234a1d3cae0000a246943a795bc861448d2874f2b68002891a50e9e52ad8851234a1d3c8d8800a246943a791ab621448d2860fab5e002891a4cfa456cc005123499f48ad72f0a246933e8d5b3001448d267d1ab5cbc2891a4cf235cbe185123499e46ad9c30a246933a791b1681448d2674f2356d02891668e9e56bc005122cc9d3cad9800a245943a797b6001448b2674f336c00289163ce9e56ec005122c7933ead780 63 (i - 352)
    else
      if Nat.blt i 576 then
        if Nat.blt i 480 then
          if Nat.blt i 416 then
            unpack 0xa24a1d3cad9b600144943a794ab5ed82892874f235ed80051250e9e46ad7b60a24a1a3ead78000144943474fab5e002892868e9e56be185124ce9e46cdb000a2499d3c8d72f6c144933a791ab66d82892050fab5e000051240a1d3cade000a2479d3c8d5bb001448f3a791ab5ef42891e50fab5e00005123c99f48ad7800a247933e8d5af001448d3a794ab78002891a74f2956bdf051234e9e46ade000a2469d3c8d5b37a1448d3a791ab5ef82891a74f2356b9d851234c1d3cade000a246943eade00001448d287d5b300002891a50fab62000051234a1f56be2000a246943ead7c3001448d287d5af7c002891a50fab5cbc0051234a1f54ad780 63 (i - 384)
          else
            if Nat.blt i 448 then
              unpack 0xa2c69d3cad9bd001458d3a795af7c0028b1a74f2b5cec0051634e9e46add800a2c69d3c8d5af7a1458d3074f2b660028b1a5ce9e56cc0051634a1f56bc0000a2c6943a7d5af001458d2874f31000028b1a50e9e56c40051634a1d3cad7c30a2c6933ead980001458d267d5ae5e0028b1a4cfa456bc005163499d3ead9800a2c6933a7d5ae5e1458d2674f31680028b1a4ce9e5cbe185163499d3cada000a2c6933a795b3861458d2674f23620028b1a4ce9e46ad8851268e9e52ad7800a24d1d3c8d5af00144993a791ab66002893274f2356b97851260d1d3cad7800a24a1f56bdb0000144943a7d5af6c002892874f2f6d0c0051250e9e56d9e00 63 (i - 416)
            else
              unpack 0xa50c1c3a795af00148143074f2b5e0028f3074f2b5e000051e5cc1d3cad7800a34c1d3cade0000146983a795b3000028d3074f2b5ef80051a60e9e56b97800a34b983a795b30014694307d5af000028d2860e9f56bc0051a50c1d3cad8800a34a183a795af861459a3a795af000028b3274f2b66000051664e9e56b97800a2cc9d3c8d5af00145943a797b6000028b2874f2b5ed8005164ce9e66d80000a2c99d3cad9b600145933a791af6c0028b2674f2356bdb051648a1d3cad7800a2c9133a795b300145902874f2b5e0028b204ce9e56cc005163ce9e56ec0000a2c7983a795af001458f2e74f2b5e0028b1e4cfab5e000051634e9e56f0000 63 (i - 448)
        else
          if Nat.blt i 512 then
            unpack 0xc246933a818c3001848d267503168003091a4cea062c8006123499d40b97c30c246933a816af861848d267502b68003091a4cea056ce186123499d408d8800c246933a811ab621848d267502262003091a4cea044ad886123499d40858800c246933a810ab621848d2674f2162d03091a4ce9e42c5906123499d3c855b40c2458d267d12b5e1848b1a4cea062003091468e9e56bc0061228c9f56bc0000c245193a79880001848a3274f2b6600309144ce9e66d8006122899d3cc5c000c2450f267d5af001848a1a50fab5e00309143499f620000612286933ead9800c2450d267d22b5e1848a1a4ce9e62d02983474f2b5e000052860e9e56bdb00 63 (i - 480)
          else
            if Nat.blt i 544 then
              unpack 0xc246943a81880001848d287502b62003091a50ea056be1861234a1d3c858800c246943a790ab621848d26895af88003091a4d12b5f0c00612349a248ad7800c24693448d5af001848d268512b5f0c3091a4d02356be18612349a044ad7c30c2469340855af861848d267d3ab5e003091a4cfa26200006123499f44ad9800c246933e895b1001848d267d12b5cbc3091a4cf216314006123499e42c61800c246933c856af861848d26790ab670c3091a4cf2146c4006123499e428d5b10c246933a89880001848d267512b66003091a4cea256c4006123499d44ad72f0c246933a895ad5e1848d26750a262003091a4cea144ad886123499d40c6280 63 (i - 512)
            else
              unpack 0xc2469e428d5af7a1848d3a895bb00003091a7512b5ef40061234ea144add800c2469d42895af7a1848d3a818bf00003091a7502f7b0c0061234ea056fc0000c2469d40ade00001848d3a815bb86003091a7502b66f40061234ea056bdf000c2469d40ad73b001848d3a815ad76003091a7502356ec0061234ea046ad7bd0c2469d40895bb001848d3a8112b5ef43091a7502156ec0061234ea042ad7bd0c2469d3c858bf001848d3a790ab7e003091a74f2156f00061234e9e42ad9bd0c2469d3c855af7c1848d3a790ab5cec3091a74f2156b5d861234b9f44ad7800c246953a790ab001848d287d12b5e003091a50f2156be1861234a1d44ad780 63 (i - 544)
      else
        if Nat.blt i 672 then
          if Nat.blt i 608 then
            unpack 0xc2499d408d5af6c184933a8112b5ed8309267502156bdb06124ce9e42c5c000c2499d3c858b600184933a790ae5ed83092674f2156cdb06124ce9e42ad7b70c248143a815af0018490267d12b5e00309204cea06200006123ce9e42add800c2479d3c855af7a1848f267d12b5e003091e4cea062000061238ea056ec0000c2471d40ad7bd001848e3a7d5af7a003091c74f2156ec0061238e9e42ad7bd0c247133c855af861848e267512b5e003091c4cea06200006123899d40ad8800c247133a815af861848e2674fab5edc3091c4ce9e42c4006123899d3c855b10c2469f44add80001848d3e895af7a003091a790ab770c0061234f2146add80 63 (i - 576)
          else
            if Nat.blt i 640 then
              unpack 0xc2860d2674f31001850b3274f2b5e0030a164ce9e5ed8006142c6933ead7800c2858d2674f31001849d40bdb3d00003093a815b676000061274f215ed9e800c24e9e42adb3b001849d3c855af82003093474f2156bc0061264fa256bc0000c24c9e42ad7c300184993c851ab5e003093274f2162000061264e9e42ad9800c24c9d3c855b100184993a790ab5cbc3093274f2156b57861250ea056bdb000c24a1d3c855af6c184933e895af6c0030926790af6d0c006124cf2146ad7b60c2499d44ad7b600184933a8512b5ed830926750317000006124cea062d80000c2499d40bdb4300184933a8172f6c00309267502b66d8006124cea056bdb80 63 (i - 608)
            else
              unpack 0xc287133a7d5af001850e2674f31000030a1c4ce9e56be1861434ea056ec0000c2869d40ad7bd001850d3a798bf000030a1a74f2156ec0061434e9e42ad7bd0c286983a795af001850d2e7d5af000030a1a5ce9e62000061434b9d3cad9800c286943a7d5af001850d2874f31000030a1a4cfa356bc006143499e4cad7c30c286933c855af861850d267512b5e0030a1a4cea06200006143499d40ad8800c286933a815af861850d2674fb1000030a1a4ce9f56c4006143499d3cc62800c286933a798b5001850d2674f31680030a1a4ce9e62c8006143499d3c998800c286933a7932b621850d2674f23620030a1a4ce9e42c4006143499d3c855b1 63 (i - 640)
        else
          if Nat.blt i 704 then
            unpack 0xc2c6933e895af001858d26790ab5f0c30b1a4cea256bc006163499d40c40000c2c6933a815b1001858d267502b5f0c30b1a4ce9e42c4006163499d3c855b10c28d9d3cad78000185193a7d5af000030a3274f3100000061464e9e56c40000c28c9d3cad7c300185193a791ab5e0030a267502b5ed8006144ce9f56bdb000c2899d3cc5c0000185133a798b6000030a2674f2f6d0c006144ce9e4cad7b60c2899d3c855af6c185112874f2b5e0030a224ce9f56bc006144499d3cc40000c288933a795b100185112674f2b5f0c30a2050e9e56bc006144099f56bc0000c288133a79880001850f2e74f2b5e0030a1e4ce9e62000061438e9e56bde80 63 (i - 672)
          else
            if Nat.blt i 736 then
              unpack 0x142c6933a795b30024a1d3c855af6c004943474f2156bc0091a50fa256bc0001234a1e42ad7c300246943c851ab5e0048d287512b5e000091a50ea056f00001234a1d40ad88000246943a815af860048d287502b5ef80091a50ea052ad7801234a1d408d5af00246943a8112b5e0048d2874f2156f00091a50e9e42ad8801234a1d3c855af7c246933a811ab660048d267502356b97891634a1d40ad7800e246933a790ab00188933a7932b5e0030d2e7d12b5e000061664e9e42ad7800c2c99d40ad7b600185933a790ab5ed830b244cea056bc006164099d40ad7800c2c69d40add80001858d3a815af7a0030b1a74f2156ec0061634e9e42ad7bd 63 (i - 704)
            else
              unpack 0x694307502b5e0000d2860e9e42ad7801634a1d40ad780002c6943a790ab5e0058d267502b660000b1a4cea056b9780163499d3c855b3002c6933a790ab5cbc50d2874f2356bc00a163c99d3cad780 63 (i - 736)))

def sLv7 : (Nat × Nat × (Nat → List Nat)) := (1026, 8, fun i =>
  unpackKW sDict 7 8 (
    if Nat.blt i 512 then
      if Nat.blt i 256 then
        if Nat.blt i 128 then
          if Nat.blt i 64 then
            if Nat.blt i 32 then
              unpack 0xa1848d26898c50a1848d26898c40a1848d26898c30a1848d267da460a1848d267da450a1848d267da440a1848d267da430a1848d267da350a1848d267d9450a1848b3ed9d800a1848b327d8800a1848b267d8b80a1848b1a7d8bf081848d3e8958006246943e8958006186973e89580061849d3c855c106184993e8958006184933e895b6061848d3e895bd021858d3a855af021848f3a855af021848d428d5af021848d3a855b3021458d3aad980021458d3a8d5af021448f3a8d5af021448d3a8d5b3021430b1a757c302143091e757c302143091a8d7c302143091a759c3 56 (i - 0)
            else
              unpack 0xa1848d3ebdf430a1848d3eb9dc40a1848d3eb9dc30a1848d3eb5dc30a1848d3eae0000a1848d3eade440a1848d3eade430a1848d3e918bf0a1848d3e915bf0a1848d3e8d8bf0a1848d3e8d5bf0a1848d3e898bf0a1848d3e895bf0a1848d3c8dfc50a1848d3c8dfc30a1848d3a898bf0a1848d3a895bf0a1848d3a81fc50a1848d3a81fc30a1848d3a7d8c00a1848d3a7d5c00a1848d3a7a0450a1848d3a7a0430a1848d2e7d8b40a1848d287d8c60a1848d287d8c50a1848d287d8c40a1848d287d8c30a1848d287d8b50a1848d26918c60a1848d26918c40a1848d26898c6 56 (i - 32)
          else
            if Nat.blt i 96 then
              unpack 0xa184933a7d8b90a184933a79cc50a184903ec5f800a184903eade000a184903e915bb0a184903a798c00a18490287d8800a18490267d8b40a1848f3ec5f800a1848f3ebdec40a1848f3ebdec30a1848f3eaddc40a1848f3eaddc30a1848e3eaddc30a1848e3a7d8bf0a1848e3a7d5bf0a1848e3a79fc50a1848e3a79fc30a1848e267d8c50a1848e267d8c30a1848d48bdec40a1848d48addc40a1848d44addc40a1848d44addc30a1848d3efe3000a1848d3efe2800a1848d3efe2000a1848d3efe1800a1848d3ecdec40a1848d3ecdec30a1848d3ec60000a1848d3ebdf44 56 (i - 64)
            else
              unpack 0xa184943ebdb440a184943ebdb430a184943e957b60a184943a7d8b80a184943a7d8b60a184943a79c450a184943a798ba0a1849348bdb440a1849348957b60a1849344bdb440a1849344bdb430a184933ee23000a184933ee22800a184933ed1c000a184933ed1b000a184933ecdb440a184933ecdb430a184933ec5d000a184933ebdbc30a184933e959b60a184933e918b80a184933e918b60a184933e8d8b80a184933e8d8b60a184933e898b80a184933e898b60a184933c85c450a184933a898b80a184933a898b60a184933a81c450a184933a7da380a184933a7da36 56 (i - 96)
        else
          if Nat.blt i 192 then
            if Nat.blt i 160 then
              unpack 0xa1849a3ec40000a1849a3ead7c40a1849a3e955af0a1849948ad7c40a1849948955af0a1849944ad7c40a184993ec63000a184993ec62800a184993ec62000a184993ec5a800a184993ec5a000a184993eb97c40a184993eada000a184993ead9c40a184993e955b30a184993e918800a184993e915b10a184993e8d8800a184993e8d5b10a184993e898800a184993e895b10a184993c8d8c50a184993c858c50a184993a7d8b40a184993a7d5b40a184993a79a450a184993a79a350a184973ecdb000a184973ec5c000a184973e917b60a184943ec5c000a184943ec5b00 56 (i - 128)
            else
              unpack 0xa1849f5cd9d800a1849f56d9e000a1849f56ce0800a1849f48d9d800a1849f48bdb410a1849f48adb3b0a1849f48ad7c10a1849f46bdb410a1849f46adb3b0a1849f46ad7c10a1849f44adb3b0a1849f44ad7c10a1849e46d9dc30a1849e46be0c30a1849e42d9dc30a1849d44adb3b0a1849d40d9dc30a1849d3ee1f800a1849d3ed9f800a1849d3ecdb410a1849d3eb9b3b0a1849d3eadbbb0a1849d3eadb3c0a1849d3ead9c10a1849d3cdddc30a1849d3cd9e430a1849d3cce0c30a1849c3ead7800a1849b3ec40000a1849b3ead9800a1849b3e915af0a1849b3a798b4 56 (i - 160)
          else
            if Nat.blt i 224 then
              unpack 0xa1858d3a7d8bf0a1858d3a7d5bf0a1858d3a79fc50a1858d3a79fc30a1858d307d8800a1858d2e7d8800a1858d267d8c60a1858d267d8c50a1858d267d8c40a1858d267d8c30a1858d267d8b50a1851d3eadb3b0a1851d3cd9dc30a185193a7d8800a185193a7d5b10a185193a798c50a185133ebdb430a185133a7d8b80a185133a79c450a1850d3eaddc30a1850d3a7d8bf0a1850d3a7d5bf0a1850d3a79fc50a1850d3a79fc30a1850d267d8c50a1850d267d8c30a1849f6cf00000a1849f6cee2000a1849f6cee1800a1849f66da0800a1849f63080000a1849f5f06200 56 (i - 192)
            else
              unpack 0xa185993ea15af0a185993e955af0a185993a7d8800a185993a7d5b10a185993a798c50a185993a798b50a185983ebdb000a185983a798b80a185973ebdb000a185973a798b80a185933ec5c000a185933ec5b000a185933ebdb440a185933ebdb430a185933ea17b60a185933e957b60a185933a7d8b80a185933a7d8b60a185933a79c450a185933a798ba0a185923eadd800a185923a798bf0a18592267d8800a185903eadd800a185903a798bf0a18590267d8800a1858d3ec5f800a1858d3ebdec40a1858d3ebdec30a1858d3eadf800a1858d3eaddc40a1858d3eaddc3 56 (i - 224)
      else
        if Nat.blt i 384 then
          if Nat.blt i 320 then
            if Nat.blt i 288 then
              unpack 0xa187973ead7c40a187973e955af0a186983ead8800a186983ead7c40a186983ea15af0a186983e955af0a1869748ad7c40a1869748955af0a1869744ad7c40a186973ec62000a186973eb97c40a186973eada000a186973ead9c40a186973e955b30a186973e915b10a186973e895b10a1859f6cec0000a1859f5eda0800a1859f56d9d800a1859f56be0800a1859d3ebdb410a1859d3eadb3b0a1859d3ead7c10a1859d3cd9dc30a1859d3cbe0c30a1859c3ead7800a1859c3a798800a1859b3ead7800a1859b3a798800a185993ec40000a185993ead8800a185993ead7c4 56 (i - 256)
            else
              unpack 0xa246933e8d8b40a246933e8d5b40a246933c8da450a246933c8da430a2459d3cd9e000a2459a3ead7800a245993ead9800a245993e915af0a245993a798b40a245943ebdb000a245943a798b80a245933ecdb000a245933e917b60a2458f3eadd800a2458d3eade000a2458d3e915bb0a2458d3a798c00a2458d267d8b40a18d9f4aad7800a18c1f56bdb000a18c1c3ead7800a18c1b3ead7800a18b9f5eda2000a18b9f56cdb000a18b9f4abdb000a18b9f48ad7b60a18b9f44ad7b60a18b9b3ead9800a18b9b3e915af0a189133ea15af0a188143e955af0a188133e955b3 56 (i - 288)
          else
            if Nat.blt i 352 then
              unpack 0xa246983ea95af0a246983e915af0a246973e915b30a2469454ad7c40a2469448ad7c40a2469448955af0a2469444ad7c40a246943ec62000a246943ec61800a246943ebdf440a246943ebdf430a246943eb97c40a246943eae0000a246943eade440a246943eade430a246943eada000a246943ead9c40a246943ea95b10a246943e918800a246943e915b10a246943e8d8800a246943e8d5b10a246943e895b10a246943ca58c30a246943c8d8c50a246943c8d8c30a246943a7d5c00a246943a7a0430a2469348b97c40a2469348ad9c40a246933e918b40a246933e915b4 56 (i - 320)
            else
              unpack 0xa2499d3c8da380a2499d3c8da360a248143eade000a248143ea95af0a248143e915af0a248133e915b30a2479f48add800a2479f48ad7bd0a2479f46add800a2479f46ad7bd0a247973e915af0a247943ead7c40a2469f54ade000a2469f54ad7be0a2469f48ade000a2469f48ad9bd0a2469f48ad7be0a2469f48ad73b0a2469f46ade000a2469f46ad9bd0a2469f46ad7be0a2469f46ad73b0a2469e52bdf430a2469e52ade430a2469e46cdec30a2469e46bdf430a2469e46b9dc30a2469e46ade430a2469d3ca55c00a2469d3c8d8c00a2469d3c8d5c00a246983eade00 56 (i - 352)
        else
          if Nat.blt i 448 then
            if Nat.blt i 416 then
              unpack 0xa24c9f48ad72f0a24c9f46ad72f0a24c9e46b97c30a24c9e46ad9c30a24c9d3c8d8b40a24c9d3c8d5b40a24c1a3ead7800a24a1f5eda2000a24a1f5eda1800a24a1f56d9e000a24a1f56cdb000a24a1f54ad7b60a24a1f48bdb000a24a1f48ad7b60a24a1f46bdb000a24a1f46ad7b60a24a1f44ad7b60a24a1e52bdb430a24a1e46bdb430a24a1d3eadb3c0a24a1d3cd9e430a24a1d3c8d8b80a24a1d3c8d8b60a24a1a3ead7c40a24a1a3ead7c30a24a1a3e955af0a2499f48cdb000a2499f48b97b60a2499f48ad9b60a2499f46b97b60a2499f46ad9b60a2499e46cdb43 56 (i - 384)
            else
              unpack 0xa2c6973ead9800a2c6973e915af0a2c6973a798b40a2c6943ec40000a2c6943ead8800a2c6943ead7c40a2c6943ead7c30a2c6943a7d8800a2c6943a7d5b10a2c6943a798c50a2c6943a798c30a2c69348955af0a2c6933ec5a000a2c6933eb97c40a2c6933eb97c30a2c6933eada000a2c6933ead9c40a2c6933ead9c30a2c6933a7d8b40a2c6933a7d5b40a2c6933a79a450a2c6933a79a430a2c6933a79a350a24e9e52adb3c0a24e9e46cdb410a24e9e46b9b3b0a24e9e46adb3c0a24e9e46ad9c10a24d1f54ad7800a24d1f48ad7800a24d1f46ad7800a24c9f48ad980 56 (i - 416)
          else
            if Nat.blt i 480 then
              unpack 0xa2c9143a798800a2c9133ead9800a2c9133e915af0a2c9133a798b40a2c81d3cade000a2c8143ead7800a2c8143a798800a2c8133ead9800a2c8133a798b40a2c79f56ec0000a2c7983ead7800a2c7973ead7800a2c69f56f00000a2c69f56cde800a2c69f56bdf000a2c69f56b9d800a2c69f48add800a2c69d3eade000a2c69d3ead9bd0a2c69d3ead7be0a2c69d3ead73b0a2c69d3ccdec30a2c69d3cc60000a2c69d3cbdf430a2c69d3cb9dc30a2c69d3cae0000a2c69d3cade430a2c69d3c8d8bf0a2c69d3c8d5bf0a2c6983ead9800a2c6983e915af0a2c6983a798b4 56 (i - 448)
            else
              unpack 0xa2cd9d3cad9800a2cd1f56bc0000a2cc9f56cc0000a2cc9f56b97800a2cc9f48ad7800a2cc9d3ead9800a2cc9d3ead72f0a2cc9d3cc5a000a2cc9d3cb97c30a2cc9d3cada000a2cc9d3cad9c30a2cc9d3c8d8800a2cc9d3c8d5b10a2cc1d3ccdb000a2cb9d3ccdb000a2ca1f5ed80000a2ca1f56bdb000a2ca1d3ebdb000a2ca1d3ead7b60a2ca1d3cc5c000a2ca1d3cc5b000a2ca1d3cbdb430a2c99f66d80000a2c99f56cdb000a2c99f48bdb000a2c99d3ecdb000a2c99d3ead9b60a2c99d3ccdb430a2c99d3c8d8b80a2c99d3c8d8b60a2c91d3cade000a2c9143ead780 56 (i - 480)
    else
      if Nat.blt i 768 then
        if Nat.blt i 640 then
          if Nat.blt i 576 then
            if Nat.blt i 544 then
              unpack 0xa3cb9f48ad7800a3cb983ead7800a34c1f56f00000a34c1f56cc0000a34c1f56bdf000a34c1f56b97800a34c1f54ad7800a34c1f48ad7800a34c1d3eade000a34c1d3ead7be0a34c1d3cbdf430a34c1d3cae0000a34c1d3cade430a34c1d3cada000a34b9f48ad9800a34b9f48ad72f0a34b983ead9800a34b983e915af0a34a183ead8800a34a183ead7c40a34a183ead7c30a34a183e955af0a34a183a7d5b10a34a183a798c30a2ce9e6cf00000a2ce9e66da0800a2ce9e56d9e000a2ce9e56ce0800a2ce9e46bdb410a2ce9e46adb3b0a2ce9e46ad7c10a2ce1d3cad980 56 (i - 512)
            else
              unpack 0xc246933c859450c246933a898b40c246933a898b20c246933a895b40c246933a81a450c246933a81a430c246933a819450c245993e895af0c245933a818b80c2458d3e895bb0c2458d3a818bf0c2451a3ead7800c245193ec40000c245193ead9800c245193e915af0c245193a798b40c245133ec5c000c2450d267d8b40a60e9e56d9e000a60e9e56cdb000a60e1d3cade000a60e1d3cad9800a60d9d3cad9800a60d1f56bc0000a50c1f56bdb000a50c1d3ead7b60a50c1d3cbdb430a50c1c3ead7800a40c1d3cade000a40a1f4aad7800a40a183ead7800a3cc1f56bc000 56 (i - 544)
          else
            if Nat.blt i 608 then
              unpack 0xc246943e9d5af0c246943e898800c246943e895b10c246943c858c50c246943c858c30c246943a898800c246943a895b10c246943a818c50c246943a818c30c24693489d5af0c2469344c63000c2469344c62800c2469344c62000c2469344c61800c2469344b57c30c2469344ad9c40c2469344ad9c30c2469344918800c2469344915b10c24693448d8800c24693448d5b10c2469342898c50c2469342898c30c24693408d8c50c24693408d8c30c2469340898c50c2469340898c30c2469340858c50c2469340858c30c246933e9d5b30c246933e898b40c246933e895b4 56 (i - 576)
            else
              unpack 0xc2469d44c5f800c2469d44adf800c2469d44ade000c2469d44ad9bd0c2469d44ad7be0c2469d44ad73b0c2469d44ad6bb0c2469d42898bf0c2469d42895bf0c2469d40fe2800c2469d40fe1800c2469d40cdec30c2469d40c60000c2469d40bdf430c2469d40b9dc30c2469d40b5dc30c2469d40ae0000c2469d40ade430c2469d408d8bf0c2469d408d5bf0c2469d40898bf0c2469d40895bf0c2469d40858bf0c2469d40855bf0c2469d3c858c00c2469d3c855c00c246983e895af0c2469744915af0c246973e895b30c246953e895800c2469444ad7c40c2469444ad7c3 56 (i - 608)
        else
          if Nat.blt i 704 then
            if Nat.blt i 672 then
              unpack 0xc2471d40adf800c2471d40addc30c2471d3c858bf0c2471d3c855bf0c2471344ad7c30c247133c858c50c247133c858c30c247133a898800c247133a895b10c247133a818c50c247133a818c30c246a256ee2000c246a256ee1800c246a248add800c246a248ad7bd0c246a246add800c246a246ad7bd0c246a144addc30c246a046bdec30c246a046addc30c246a044addc30c246a042addc30c2469f44c5f800c2469f44adf800c2469f44ade000c2469f44ad9bd0c2469f44ad7be0c2469f44ad73b0c2469e42b5dc30c2469e42ade430c2469e428d8bf0c2469e428d5bf 56 (i - 640)
            else
              unpack 0xc2499d40e22800c2499d40d1c000c2499d40d1b000c2499d40cdb430c2499d40c5c800c2499d40bdbc30c2499d408d8b80c2499d408d8b60c2499d40898b80c2499d40898b60c2499d40858b80c2499d40858b60c2499d3c85a380c2499d3c85a360c2499d3c858b90c2481f44add800c2481d40c5f800c248143e895af0c248143a818800c2481344915af0c248133e895b30c248133a818b40c2479f44add800c2479f44ad7bd0c2479d40c5f800c247973e895af0c247933e9d5af0c2471e42addc30c2471d44add800c2471d44ad7bd0c2471d40c5f800c2471d40bdec3 56 (i - 672)
          else
            if Nat.blt i 736 then
              unpack 0xc24a9d3c855b60c24a1f44ad7b60c24a1e42bdb430c24a1d44ad7b60c24a1d40c5c000c24a1d40c5b000c24a1d40bdb430c24a1d3c858b80c24a1d3c858b60c249a25eda2000c249a25eda1800c249a248ad7b60c249a246ad7b60c249a144bdb430c249a044bdb430c249a042bdb430c2499f44c5c000c2499f44c5b000c2499f44b97b60c2499f44ad9b60c2499e42e22800c2499e42cdb430c2499e42bdbc30c2499e428d8b80c2499e428d8b60c2499d44c5c000c2499d44c5b000c2499d44b97b60c2499d44ad9b60c2499d44ad7b70c2499d42898b80c2499d42898b6 56 (i - 704)
            else
              unpack 0xc24ea25ed9e800c24ea256d9d800c24ea144adb3b0c24ea070fc0000c24ea06cee1800c24ea05cd9d800c24ea056ddd800c24ea056d9e000c24ea046adb3b0c24ea044adb3b0c24ea042adb3b0c24e9e42e1f800c24e9e42d9f800c24e9e42b9b3b0c24e9e42adbbb0c24e9e42adb3c0c24e9e42ad9c10c24d9f44ad7800c24d1f44ad7800c24ca256be2000c24ca248ad7800c24c9f4ead7800c24c9f44c40000c24c9f44ad9800c24c9f44ad8800c24c9f44ad72f0c24c9e42c62800c24c9e42ad9c30c24c9e428d8800c24c9e428d5b10c24c9d3c858b40c24c9d3c855b4 56 (i - 736)
      else
        if Nat.blt i 896 then
          if Nat.blt i 832 then
            if Nat.blt i 800 then
              unpack 0xc286973ead9800c286973e915af0c286973a798b40c2869344ad7c30c286933ec62800c286933ec5a800c286933e8d8800c286933c998c50c286933c8d8c50c286933c858c50c286933c858c30c286933a898800c286933a895b10c286933a818c50c286933a818c30c286933a7d8b40c286933a7d8b20c286933a79a450c286933a79a350c286933a799450c286133a798b80c2860d3a798bf0c285993ead7800c285993a798800c285933a798b80c2858d267d8800c24fa25ed9e800c24fa256d9d800c24fa256be0800c24f216cee1800c24f2146adb3b0c24f2146ad7c1 56 (i - 768)
            else
              unpack 0xc2899d3c998b80c2899d3c998b60c2899d3c8d8b80c2899d3c858b80c2889d3cc5f800c288943a798800c288933a7d8800c288933a7d5b10c288933a798c50c288933a798b40c288143ead7800c288133ec40000c288133a798b40c2879d3cc5f800c287973ead7800c2871d3ead7bd0c2871d3cc5f800c2871d3cbdec30c287133ead7c30c287133a7d8800c287133a798c50c2869e42addc30c2869d44add800c2869d44ad7bd0c2869d40c5f800c2869d40bdec30c2869d40adf800c2869d40addc30c2869d3c858bf0c2869d3c855bf0c286983ead7800c286973ec4000 56 (i - 800)
          else
            if Nat.blt i 864 then
              unpack 0xc2c6933e898800c2c6933e895b10c2c6933c858c50c2c6933c858c30c2c6933a898800c2c6933a895b10c2c6933a818c50c2c6933a818c30c28ea056d9d800c28e9e42adb3b0c28d9f56bc0000c28d9d3cc40000c28c9f46ad7800c28c9d3ec40000c28c9d3ead8800c28c9d3cc62800c28c9d3cc5a800c28c9d3cc5a000c28c9d3c8d8800c28b9d3cc5c000c28a1d3cc5c000c2899e4cbdb430c2899e42bdb430c2899d44ad7b60c2899d40c5c000c2899d40bdb430c2899d3ec5c000c2899d3ec5b000c2899d3ce22800c2899d3cd1c000c2899d3cc5d000c2899d3cc5c80 56 (i - 832)
            else
              unpack 0xc2cc9f44ad7800c2cc9e42ad7c30c2cc9d3c858800c2cc9d3c855b10c2c99f44ad7b60c2c99e42bdb430c2c99d44ad7b60c2c99d40c5c000c2c99d40c5b000c2c99d40bdb430c2c99d3c858b80c2c99d3c858b60c2c9133e895af0c2c9133a818800c2c8133e895af0c2c8133a818800c2c69f44add800c2c69f44ad7bd0c2c69e42addc30c2c69d44add800c2c69d44ad7bd0c2c69d40c5f800c2c69d40bdec30c2c69d40adf800c2c69d40addc30c2c69d3c858bf0c2c69d3c855bf0c2c6983e895af0c2c6973e895af0c2c69344ad7c40c2c69344ad7c30c2c6933e9d5af 56 (i - 864)
        else
          if Nat.blt i 960 then
            if Nat.blt i 928 then
              unpack 0x12349a046ad9c3123499d408d8b4123499d408d5b4122c6943e895af122c6943a81880122c69344915af122c6933e895b3122c6933a818b412287933e915af12286943e915af12286933e915b30e24c9d3c855800e2499d3c855b60e2469d3c855bd0e246933e895800c5cfa256bdb000c5cd9f44ad7800c4499e4cad7c30c4499d3c998800c4499d3c995b10c3cb9f44ad7800c34c1f44ad7800c34ba256be2000c34ba248ad7800c34b9f4ead7800c34b9f44ad9800c34b9f44ad8800c34b9f44ad72f0c34b983e895af0c2cea056d9d800c2ce9e42adb3b0c2ce9e42ad7c1 56 (i - 896)
            else
              unpack 0x1234ea046ad9bd1234ea046ad7be1234ea046ad73b1234a2256be2001234a2256be1801234a2254ad7801234a2248ad7801234a2246ad7801234a2052ad7c31234a2046ad7c31234a2044ad7c31234a1f44ade001234a1f44ad9801234a1f44ad8801234a1f44ad7be1234a1f44ad72f1234a1e42ade431234a1e428d5b11234a1d44ade001234a1d44ad8801234a1d44ad7be1234a1d40c61801234a1d40bdf431234a1d40ae0001234a1d40ade431234a1d40a55b11234a1d408d8801234a1d408d5b11234a1d40895b11234a1d3c855c01234a183e895af12349a046b97c3 56 (i - 928)
          else
            if Nat.blt i 992 then
              unpack 0x1634a1d3c855b116349a248ad780163499f44ad980163499f44ad72f163499e42ad9c3163499d44ad980163499d44ad72f163499d40c5a00163499d40b97c3163499d40ada00163499d40ad9c3163499d3c858b4163499d3c855b41434a1f46ad780143499d3c8d8b414306933a798b4142cc9d3cad980142c99d3ccdb00142c6933e915af142c6933a798b41250fa256bdb001250f2146ad7b61250ea046ad7b61250e9e42adb3c1250d1f44ad780124cea046b97b6124cea046ad9b61240a1f44ad780123ca1f44ad7801234ea052ade001234ea052ad7be1234ea046ade00 56 (i - 960)
            else
              if Nat.blt i 1024 then
                unpack 0x1a60ea056bdf001a60e9e42ade001a60e9e42ad7be1a50c1f44ad7801a50c1e42ad7c31a50c1d44ad7801a50c1d40ad8801a50c1d40ad7c31a50c1d3c855b11664e9e42ad9801664e9e42ad72f1650ea056bdb001650e9e42ad7b6164cea056cdb00164ce9e42ad9b61648a1d40ad7801640a1d40ad7801634ea056f00001634ea056cde801634ea056bdf001634ea056b9d801634e9e42ade001634e9e42ad9bd1634e9e42ad7be1634e9e42ad73b1634a1f44ad7801634a1e42ad7c31634a1d44ad7801634a1d40c40001634a1d40ad8801634a1d40ad7c31634a1d3c85880 56 (i - 992)
              else
                unpack 0x2860e9e42ad7b61a60ea056f0000 56 (i - 1024)))

def sLv6 : (Nat × Nat × (Nat → List Nat)) := (573, 7, fun i =>
  unpackKW sDict 7 7 (
    if Nat.blt i 288 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          if Nat.blt i 32 then
            unpack 0xa1849f6cf22050c24fb6790c286127d9c18814309367d8b40a1849948c63050c24ca4631028612651318c1430932898c40a184993ed23050c24c9f69142861264fb48814309327da350a184943ee23050c24a1f71142861250fb174143092689c460a1849344e22850c2499f73142861240fb180143091a91fc60a1848d48fe2050c2469f81182861234fc08a143091a7e0440a1848d3f021840c24fa256d8189287d12b6c0c3173e895b6061849f44ae0820a1859f56bc08b1a750ab660428b1a759c3 49 (i - 0)
          else
            unpack 0xa186983ec62050c34ba463102861a5d131881430d2e7da440a1859f6cee2050c2cfb6770c286167d7c1881430b387d8800a1859b3ec40050c2cc9f63182861664fb18a1430b327d8c40a185993ec5a850c2cc1f62e0286165cfb1701430b267dc460a185933ee22850c2c99f62e82861648fb17e1430b207d8bf0a1858d3efe3050c2c69f7f142861634fbf881430b1a7dfc30a1851f6cee1850c28c9f6314286144cfb88a1430948d9dc40a184a45f062050c2513677102861289b3b86143093edddc3 49 (i - 32)
        else
          if Nat.blt i 96 then
            unpack 0xa246aa56f220512352337b102891a917be881448d48b9dc40a246a456f22051234faa57002891a7d231801448d3e915c00a2469f46c60051234fa357002891a794c0861448d3c8e0450a2469e47021851234a2a63102891a512318c1448d28918c40a246943f022051234a1f810c2891a50fb4881448d2691a460a2469348d2205122cfb67800289167d236761448b327d8b40a18e1f50ad7850c6cfa556cc286307d7b688143183ea17b60a18ba45eda2050c5d12f6d102862e7d9b688143173e959b6 49 (i - 64)
          else
            unpack 0xa24fa456d9e05127d22b67042893e8d736761449f46adb3c0a24f296cf218512791b6790c2893c8d9c1861449b3e915b30a24ca45cbe205126522b6710289327d23168144993e915b40a24c9f46c5a051264f2369142892e7d2336c1449454bdb440a24a245eda2051250fb67910289287db3c86144943ecdb440a24a1f48c5c051250fa462d8289287d1b170144943e8d8b60a249a466da205124cfa468e0289267d2346c144933e8da380a2499f46d1b051240faa56f0289207d22b781448d54bdf44 49 (i - 96)
      else
        if Nat.blt i 192 then
          if Nat.blt i 160 then
            unpack 0xa2c81f56f00051640e9e630028b204cfb1681458d3ecdec40a2c69f66f61851634fb1800028b1a7d7be881458d3ebdf430a2c69f5cee2051634fae770c28b1a7d5c0001458d3eade440a2c69f56f21851634e9f630028b1a74fab801458d3a7a0450a2c69d3d021851634c1f62d028b1a5cfb1681458d287d8c60a2c6943ec62851634a1f631028b1a50fb1861458d267da460a2c6933ed2285163499f691028b1a4cfb4861458d267da350a24faa56d9e05127d23678002893e919b6821449f48b9b3b 49 (i - 128)
          else
            unpack 0xa2ce9e67061851670fab660028b387d22b5e1459c3a798b40a2cd9f56cc005166ce9e62d028b32912ab5e145993ec5a000a2cc9f5cbe2051664fab680028b327d5b388145993a7d8b40a2cc9d3eada051664e9e691428b3274f346a145983ecdb000a2cc1f48bdb05165cfb36c0028b287d8b800145943ec5b000a2ca1f5eda2051650faf6d0c28b2874fb170145943a7d8b60a2ca1d3ce2285164d2255ed828b267d9b688145933ecdb430a2c91f56f00051648fa456ec28b2474f318014592267d8b4 49 (i - 160)
        else
          if Nat.blt i 224 then
            unpack 0xa60e1f48ad785306cfab66002973e915b36c14b9b3e915b30a50c1f5eda2052860faf6d0c290307d5bc001469848955af0a34c1f5efa2051a60faf7d0c28d307d72f88146983eae0000a34c1f56f22051a60fab790c28d307d5b400146983ead9c40a34c1d3eae0051a60e9e810c28d2e9172f881469748ad9c40a34b9f48ada051a50c1f631028d2860fb1861459f6cf00000a2cfb36d04005167d5b6780028b3ead9c1001459f48d9d800a2ce9f66da0851674fab6cf028b3a7d5b3821459d3cd9e43 49 (i - 192)
          else
            if Nat.blt i 256 then
              unpack 0xc2471d40fe2861238ea07f0c3091c4d1318a1848e26898c30c246a25aee186123512b79103091a895bc861848d44918bf0c246a248adf86123512362fc3091a891ab7e1848d408dfc50c246a046fe1861234fa263003091a7d12b801848d3a898c00c2469d44ae0061234ea081143091a75040861848d28898c60c2469444c62861234a2263103091a51131861848d26899450c245193ec5a05307d5b678002983ead9b60014c1d3eadb3c0a60e9e6cf21853070fab7800298387d5b30014c1c3ea95af 49 (i - 224)
            else
              unpack 0xc24a225eda1861250fa262e0309287d1316c184943c85c450c24a1d44c5c061250ea262d830928750388a1849344e23000c249a27114006124d1336d1030926899b6861849344bdbc30c249a248c5c06124d12462d830926891b17018493448d8b60c249a144e2286124d022711430926810b88a184933e89a380c2499f44d1b06124cf217314309267513470184933a89a360c2499d44c5c86124cea07314309208922b76184903e895bc0c2481d40c6006123912b770c3091c751317e1848e3a895bf 49 (i - 256)
    else
      if Nat.blt i 416 then
        if Nat.blt i 352 then
          if Nat.blt i 320 then
            unpack 0xc2512456be08612891ab6cec3094289b3b86184a044d9dc30c250216cee186127d1387e003093e89b3f001849f44b9b3b0c24fa256d9e06127d12b67043093c85bbb861849e42d9e430c24ea270fc00612751367e003093a89736761849d44adbbb0c24ea256d9e061275037770c3093a81b3c861849b44915af0c24d9f44ad986126522756bc30932898c6001849944c62000c24ca256ce20612651246200309328922b62184993e9d5b30c24c9f44c5a061264fa256d03092a7d12b6c1849444bdb44 49 (i - 288)
          else
            unpack 0xc28c9d3cd1a86145cfb1700030a26897b686185133ee22800c2899f62e8006144cfa362e030a26793388a185133c85c450c2899d44c5c06144cea0711430a2674fb470185133a7d8b90c2899d3ce6286144499f631430a204cfb1681850e3a7d8bf0c2871d3cfe286143899f631430a1a895bb861850d3a898bf0c2869d44adf861434ea07f1430a1a7503f861850d2e7d8b40c2869344c628614349a2630c30a1a4cfb28a1850b327d8800c285933ec5c061289b3b880030944d9dc300184a248adb3b 49 (i - 320)
        else
          if Nat.blt i 384 then
            unpack 0xc2c99f44c5b06164cf21711430b267513170185933a898b60c2c99d40e22861648fa256ec30b24750317e185903e895bb0c2c81d40c5f86163512b771030b1a895bb861858d3e898bf0c2c69f44adf861634ea262fc30b1a7512b7e1858d3a81fc50c2c69d40fe18616349a2631830b1a4d1318a1858d26898c40c2c69344c618614790b6770c30a3a895b6761851d40d9dc30c28d9f6200006146ce9e62d030a327d8c500185193ec5a800c28c9f46c40061464f23631430a3274fb168185193a79a45 49 (i - 352)
          else
            unpack 0xc60fa256bdb063070fa256bc318367d12b5e18ba25eda2000c5cfa256cdb062e6d12456bc317367d12b66188933c998c50c3cb9f4ead7861a6112b5f1030d307d3ab5e186983e895b10c34ba44ead7861a5d131880030d2e895b388186973e9d5b30c34b9f44ada06167d12b6cec30b3e895af821859e42d9dc30c2cea256d9d861675036770c30b387d12b5e1859b3e895af0c2cca256be2061664fa756bc30b327d13100185993e895b10c2cc9e42c6286164d12f6d1030b26897b686185933e898b8 49 (i - 384)
      else
        if Nat.blt i 480 then
          if Nat.blt i 448 then
            unpack 0x1234c2254ad7891a6112456bc48d307d12b78246963e895801234a244ead7891a5112b791048d28895bc862469444ad9c41234a2248ad8891a5112356c448d28814b18624694408d8c51234a2046c61891a50fa2570048d287d12b68246943a895c01234a1d41021891a4d023691448d26811b4862459944915af122cc9f44ad9891650ea062e048b1a8922b762458d3e895bc122c69d40c60091464fa456cc4091a7d12b001c6973e895800e24e9e42ae0871264fa25600389267d12b6c1c48d3e895bd 49 (i - 416)
          else
            unpack 0x163499d40d228b1a4cea0690c5193a791b168287973e915af1434c1f48ad78a1a5cfa456cc50d26791b48a285993e915af142cc9d3cc5a093a811ae6cec49d408d5b67824a2248ad7b6125112356bdb09287d12b6cf04943e895b36c24a1e428d8b61250ea046c5c09287502362d84933a811b4702499d408da361240a2254ad789205112456bc490287d12b78246a052bdf43123502956f21891a811b37b0c48d408d7be86246a046b9dc3123502356f21891a75029570048d3a811b1802469d408d5c0 49 (i - 448)
        else
          if Nat.blt i 512 then
            unpack 0x1634ea256cde8b1a7512b5ef858d3a895ae762c69d40cdec31634ea0630000b1a7502f7d0c58d3a8173b862c69d40ae0001634ea056f218b1a74f21630058d3a790ab802c69844915af1634c1f44ad98b1a5d12456bc58d2e7d12b662c69444ad7c41634a2256be18b1a50fa2620058d287d12b622c6943c858c51634a1e42c618b1a50ea2620058d287512b622c6943a818c51634a1d40c618b1a4d22756bc58d26895b3882c69344ad9c3163499f44c5a0b1a4cfa256d058d2675131682c6933a895b4 49 (i - 480)
          else
            if Nat.blt i 544 then
              unpack 0x1664fa256b978b32790ab670c5993a790b1682cc9d3c855b41650fa256bdb0b28790af6d0c5943a895af6c2ca1d40c5c001650ea062d800b287502f6d0c5943a790b1702ca1d3c858b6164cfa256cdb0b26790b36d0c5933a895b36c2c99d40cdb431648a1f44ad78b2450ea06200592268922b5e2c9133e895b3164899d40c5a0b2050fa256bc5902875031002c8133e895b3164099d40c5a0b1a8922b760058d3e895bc002c69f44ad9bd1634fa256bdf0b1a7d12b5cec58d3c855bc862c69d44ade00 49 (i - 512)
            else
              unpack 0x60e9e42adb3c2860fa256bdb143070fa256bc814307d12b5e34c2254ad7801a6112456bc00d307d12b78006983e895b30034c1f44ad7be1a60fa256b978d30790ab790c6983a895bc0034c1d44ad7be1a60ea05efa18d307502b80006983a815bc8634c1d3c855c01a5cc2248ad78d2e60fa256cc69430895af8834a1844ad7c31a50c1f44ad88d2860ea256c46943075031862cea056d9e001674f2156d9e0b3a790ab670459944915af002cc9f44ad980 49 (i - 544)))

def sLv5 : (Nat × Nat × (Nat → List Nat)) := (117, 6, fun i =>
  unpackKW sDict 7 6 (
    if Nat.blt i 64 then
      if Nat.blt i 32 then
        unpack 0xa60fb6790c2983ecdb440a5d2336d1028d307e0440a34c1f810c28d307da440a34ba4691028b3ed9e440a2cfb6790c28b3ece0c40a2ce1f62d028b367d8b40a2cc9f691828b327da450a2cc9f691028b327da350a2ca1f711828b287dc450a2c69f811828b1a7e0450a2c69f811028b1a7e0430a25536791028948d9e440a2523383102893291a460a24ca469102891aaa0440a246a481182891a920440a1859f58bc286167d5b0 42 (i - 0)
      else
        unpack 0x1634a22631058d28898c31464f2369144963e895b612511336d1049444918b6125112362d848d40a60431235023811448d408e0431024fa256d83973e895b60e24fa2570431844bdb440c5d1336d1030b44d9dc40c2d136770c30b32898c60c2cca2631030b2689c460c2c9a2711430a44d9dc30c28d9f62d030a2689c450c2899f731430944dddc30c25136791030944d9e430c24a2271183092889c450c249a273142983ed9e44 42 (i - 32)
    else
      if Nat.blt i 96 then
        unpack 0x167112456bc59c3e895b3166cfa256cc599489d5af166512b67105993e898b41664fa256d059444bdb44165112f6d0c5943e898b81650fa262d85943c85c451650ea262e05943a898b61650ea0711459344cdb44164d1336d0c59244915bb1648fa256f05923a818c01640fa256f05903a818c0163512b791058d44ade431634fa2630058d3e895c01634ea2630058d3a895c01634ea0811458d3a820431634a22631858d28898c5 42 (i - 64)
      else
        unpack 0xc1f44adb3c307d12b66d8c1c44a95af307112456bcc1c3e895bc3070fa256ccc1b3e895b32060fa256f0698489d5af1a6112b791069844ade431a6112b67106983e895c01a60fa256d06983a895c01a60ea0810c59f44adb3c167d12b670459e42d9e43167512b6cf059d40d9e43 42 (i - 96)))

def sLv4 : (Nat × Nat × (Nat → List Nat)) := (5, 5, fun i =>
  unpackKW sDict 7 5 (
    unpack 0x1844cdb441689b3c882d136790c59444e230b2889c45 35 (i - 0)))

def sLevels : Nat → (Nat × Nat × (Nat → List Nat))
  | 11 => sLv11
  | 10 => sLv10
  | 9 => sLv9
  | 8 => sLv8
  | 7 => sLv7
  | 6 => sLv6
  | 5 => sLv5
  | 4 => sLv4
  | _ => (0, 0, fun _ => [])

def sMemo (_ : Nat) : Nat × Nat × (Nat → List Nat) := (0, 0, fun _ => [])

def sHt11 (i token : Nat) : Nat :=
  let off := 0x3e0
  let start := unpack off 5 (i - 0)
  let last := unpack off 5 (i - 0 + 1)
  kwHintFind 0x559400c11564004043d6c00a10f4d004843d3001610c6400784316801c1095a0098425600281093400a8418d401a1063400c0418a402410365003840d6c00810343001040cd40181033400c840ca40221031f000040c7402e1005b0018401340141004c00e04010c0021004200d8400a40201002800e8400780341001d00b04007003c1 6 start last token

def sHt10 (i token : Nat) : Nat :=
  let off := 0xf0753a3c0d7e972d8dbcdbab74f9d4be3b137fbb1c6cc5aaa9287c349588233158681c00
  let start := unpack off 9 (i - 0)
  let last := unpack off 9 (i - 0 + 1)
  kwHintFind 0x12590748449601d410c4f0740431041d61064e0798418a01e810337073840c741e4100370730400a41da1001d07804004c1c810c4106d0425381b81064f06c8449641941125806604313c19210c4306284310419c1095806b8425381ac1064e070840c741be1005906584013c190100370630400a41a61002807c0400741bc1001305f0400441ec1156506084559018611261000843d3819a10f4c0670431681a01096406a8425681a81065a0700418a01c41006506104016c180100350678400a41a41002807b8400741ba1001107a84559017010f4c05c8425601781093405e840cd01dc1032807884019416e1003505d0400a41761001107184496414e10c4f05304310415410c400558425641521094f0528424dc1441064e0580418a815e1032b050040ca816c1031d05704013c1461004007c0400d81ee1125904a04310012c1064e04d0418a81321035904a840d3c1261032b049040ca412e1031d04c04559410a11564043043d6c10810f4d043843d3011010c640460431681161095a047842560120109340488418d41141063404b8418a411c10364059840d6816410342058840cd01681032805a8401301ec1004207a8455940fa1156403f043d6c0f810f4d03f84319010210c5a040042568104109340418401301d8100420728400a01de112590380449600e410c4f0378431040e610c4003a0425380ee1062903b040d640e21034f037040cdc0d81032903a840c7c00c1031d04884013c0da100370358400d81c41001e05e8400741061001c07a0431040c810c400338425680f41094c03d8418a40d41034d031040cdc0b410329034840c7c00a1031d04804016c0bc1001e05e0449600c010c4d02f8431040c610c400330425900ee1095803c0425300f21062804d040d640b81034d02e840cdc0b210329034040ca01601031d0478401940b6100410328401001c21003702c0400d81c01001d0410400701e611564029843d300a810c6402b0424d00ec10365029040cd40aa10334057040ca40ae1031d0468401301be1001c07884559009810f5b025843d3409a10f4c0270431900a210c5a0280424d00ea106350278418d01301062902b840d0815810334056840c7813a1031c05a8401301bc1004206e8400781761001c07804559408c11564023843d6c08a10f4d02404319009410c5a0248425680b61004c06d8401081b01001c07784496407810c4f01d04310408010c400220425380f01094c03d8418a40ac1035901d840d3c06e1033701a840ca40a21031f002040c741181004f01b0401040841004006b8400dc0661003606a8400a40941001d04084559007810f6000004313407a10c4101f8431000861096403b8425300f21036501c040d640721033701a040ca40a01031d0458401040821004006b0400dc0641003606a0400a40921002806e04007410011564017843d30060109580350424d00ec10365017040cd406210329027840c741121001c07704559405411564015843d6c05210f4d016043d3005a10c6401d8431680701095a0340425600d21093403a8418d40621063404b8418a40aa10364054040d6814810342050840ca015a1031e04e040c701681004c0698401081a41001e05d0400701da1125901304496005010f4f01284316008810c4e0218425380cc1094c0338424d00e8106430110418d40601063404b0418a40a810359013840d3c04610343010840cd405a10334055840ca409c1031f001840c741101004300f8401081a21001e05c8455940341156400d843d6c03210f4d00e04319008410c5a0208425680ca1005a0638401081881002806d8400701d81156500b04559003010f5a01204319008010c5a01f8425680c6109580320424d00e61036500b840d6c02a10341010040cd405810334055040ca409a1031d04384016c0281004d00e04013019c100290240400a01b41001d03f8400701d610f5b009843d3403010f4c01404316807c1095a0308424d00e41065b0088418d405e10629029840d6c02010343005040cd405610329026040c7c0041031d04304016c01e1004d00d84013019810043004040108186100290238400781701001d03f0400701d411565006043d6c01610f4d00b843d3004e10c6401d8431680721095a02e0425600c4109340388418d405c1063404a8418a40a41034204f840cd01501031e04d840c701661004c0658401081841001e05b843d6402410f4d00b043d3004c10c6401e0425600c0109340380418d012810365006040d0c01210335015040cd014e1031d0428401340341004c06504010c00e100420608400a408c1001d03e8400701d211564009043d3004810c6401d04316007a1095802f8424d00de10365005840d6401c1034100f040cd405210334053040ca40961031d04204016401a1004d00c8401301921004100e8401001a0100290228400740f81001c0740461c001810f59007043d3402a10f4c0118431c006e10c6401c0425600ba109340370418d01261034204f040cd01481031c05904013019010042060043d6401a10f4d00a0431c006c1096402d8424d00da1033405184013018e1004205f8461c401211870005043d9803c10f4c0100431c006a10c6601a0425980b21096402d0424d00d81037004f840d9813c10334050840ca01581031c05884013018c100400678400701cc118710038461c00101125800e043d9803a10c700198431980641096602c0424d00d61006605f8401301881002806c0400701ca1187000104496000610f7000204319000a10c400030425000621093402b84190011210634046840dc01361034004e040cd013a1005805f0400701c61 6 start last token

def sHt9 (i token : Nat) : Nat :=
  if Nat.blt i 128 then
    if Nat.blt i 64 then
      if Nat.blt i 32 then
        let off := 0x12c91c6a2308803e5e0e26c32982bc5627d3088409e4e6672e948903f1b8c054250b02c0c00
        let start := unpack off 9 (i - 0)
        let last := unpack off 9 (i - 0 + 1)
        kwHintFind 0x156501084559004410f5a01a8431900ca10c5a03204256815a1093406b8418d0290103340be04559003e10c640310431600c6109580560424d01ac103640b4040d602d2103340bd04010042a1156400e843d3006810c640308425601561093406a840160416100401098400a04961001c1478455940361156400e043d6806810c640300431680be1095a0550401684061002812504007051c10f5b00d043d3403810c5a02f0425681521005a0fe8401083e81002812484007051a10f5900c843d3403610c6402e042560150100420f98400a04901001c14604559003210f4c01a0431900b610c5802e84256014e100580fd8401004261002812384007051610f5a0190431680b41095a0528424d01a81035b00c040d040481033501e040c742321005b00b8401340381004c1038400a40ee1001d0828400705141156500b043d6805010c6402c0431680ae1095a05084256014c10934069840d002d61031c0d804013040c10f580180431900b2109580520424d01a41036500b040d040461033501d840cd02f01031d08c0401340361004c1028400a40ec1001d0820400705121187000b043d6005810c7002a8431900ac109580510424d01a2103400b5040c7035e1004c102043d6005610c7002a0425901401093406804013040610f4c0190431600a61095804f8424d019e1035900a840d040401033501d040c7422e100590090401340341004c10004010403c100401068400a40ea1001d08184007051010f4c0180431600a41035900a040d0403e1033501c840cd02ec1031d08b0401340321004c0ff84010403a100401060400a40e81001d081043d3005e1096404d8424d019c10359009840cd40701031d08a84007050e10f5900a843d3403010f4c0170431900a01095804f0424d019a106590098418d408410629045840d082ce1031e0ad040c7035c1004c0ff0401083e41001e0f104007050c10f59009043d3402e1096404d0424d01981004c0fe8401083e21001c14284559002810f4c01604319009c10c580278424d0196103400b4840c7035a1004c0fe043d3005610c64026842560132109340650401303f610040105843d6402810f4d00b043d3005410c6402604256013a109340648418d028e103420b3040cd02e41031c0d60401303f4100420f804559002810f4c01404319009610c5802884256013810934064040d002d01031c0d58401303f210040105043d9804010f4c0120431980941096604c0424d018e103660b3840cd02e01031c0d50401303f01004010484007050410f6400f843d3004610c7002484259012e10934063040dc02cc103340b7840c703521004c0fb8401004101125800e043d9803c10c6602404259812c109340628401983e21004c0fa0400a048a1001c14084496003610f6400e8431c008e1096404a8424d01881004c0f98400a04881001c14004559001e10f4c0080424d01ce106340a0040d902c8103340b28400704fc10f4c0070431600221063409c840d602c4103340b18400704fa10f4c00604316002210634097040d902be103340b084559001410f6400604316001c10c4000804250008c1093404a041938234106400908418d025a103640ae040d382b6103400af040cd02c01004e0f78400704f811258005043d9801610c6600684310001e1066608a84190024010634096040d982b4103400ae8401603dc1001c13d84319800e109660040424d00121003411184004059610f4d001041964002106430000418d400610629002040d0800a1 6 start last token
      else
        let off := 0x175b3d56913c984862f0f83405eeec72379b6d06531562a54ba310472309548c37160841a00
        let start := unpack off 9 (i - 32)
        let last := unpack off 9 (i - 32 + 1)
        kwHintFind 0x55900b210c4c0388425901f01094c07d040d940ac1035902b840cd40cc10329043840c742501004102f84010047a1002903e8400a049c1001d0858431340a610c4102d0431000e6109580790425301ee10629049040d640a010337025040ca410c1031f005840c7424e1004102f040100474100370240400d84561002903e0400742141001c14d0449600a410f540010431000e210958078840d6409e1034d028840cd40c610329042840c7424c1004102e8401004721002903d84007421210c4d0290431040b210c40038040d6409810337024840c7424a1004102e040100470100370238400d84541002903d0400742101125902604313c09610c4102c0431000de1094e0770425301ec10629048840cd83181031e0af840c703801004011b8400d8452112580290431000da1094c07a840d640961034d027040cd40c410329042040c742481004d0268401040b61004011b0400d40c2100341208400a40f21001d08384559009810f600008431340a210c4102b8431000d810964076840cd83161031c0df84010046a1003611404559009810c4d0278431040ac10c40035840cd83141031c0df0401004681003611384559009810c4d0270431040aa10c400350425301e0103360c4840c7037a100401198400d844c10c4d0268431040a8109580778401004641003611284559409210c5a0310431000ce1095a075840d903181035a0c4840ca03261031c0de040100462100341200461c009210f6c0000431600c610c400330425c01d4103700c5040d90316103280c9040c70376100401180400d047e11565023843d300c010c5a0308425681d21005a11284010045a1002812684007053211870023843d300be109700740401004581002812604007053010f4c0230424d01ce1001c14b84496008a1094c0618424d01cc106420a5040d6408810343021840cd408c10329041840c742421004211204007052c10f4c02284256818210934072840d6c0841031d09004007052a10f4c02204256018410934072040c703721001c14a04496408011258020843d3c07e10c580378431380d61094e05f8425301801093407184190c07a106350230418d02a010629048040d6030c1034e0c0840d082fc103280c8840c782bc1031c0dc0401084441001e0f30455940761156401e043d6807c10c6402c0431680ac1095a05e84256017c10934071040d002fa1031c0db8401304401001c149843d6c07410f4d01e043d3008210c5a0280425681781093407084196c07010629047840d082e01031e0ae840c7036c1004c10f8401084381001c149043d6407210f4d01d843d3008010c64026042560176106340a7840d902e4103420b7840c7036a1004c10f0401084361156401c843d3007c10c6402584316009e1095805d0424d01c0103400bd040c703681004c10e84010044210f4f0198431380e61094e05c0424d01be1064f0178418d408a10629047040d3c05c10343013040cd408210329041040c7c0141031d08f84010c044100421088400783ca11259015043d3c05210c580378431380d81094e0598425301721093406f04190c04e106350220418d029c10629046840d082da103340c3040c782b81031c0d98401084201001e0f2043d3406210c5803804253016e1093406e8418d029a10359015040d0c04a10335020040cd030a1031d08f04010c0421004210784496006210c580370431300e41094c05b0424d01b8106340a6040d640521034d016840d0406e1033501f840cd030810329040840c7423a1004101a840100434112580180431600da10c4c03884253016a10359014040d340581033501f040cd030610329040040c742381004d0158401040681004010c8400a40f01001d08304559005410f4d0168431900d410c580358425301681093406d8418d0296103420b6040cd03021031c0d904010841c109580590424d01b4106340a50418a02a410365013840d0406c1033501e840cd02fe1032903f840c742341004c10904559404a11564013043d6806e10c640348431680d01095a0580425601621093406c84190406c106350218418d029210629046040d902da1035a0b6040cd02fc103280c8040c782b61031c0d88401004301001e0f1845594046115640120431900ce10c5a03304256815c109580578424d01b0103640b5840d682d4103340be840ca031e1004010b8400705221 6 start last token
    else
      if Nat.blt i 96 then
        let off := 0xefe0ded7cbc6c1b6aeaca9a2968d89827c7869645f5b554f47403b33261b130d00
        let start := unpack off 8 (i - 64)
        let last := unpack off 8 (i - 64 + 1)
        kwHintFind 0x310016a109580788425301ea1034d04e040cd41581032905d040ca03421031d099040164132100410538401004c6100350558400d04d21001d08684007055a10c410518425301e81125804e84310414410c4005a0425601e0103360cb8401004c41003612d04496013a10c4d04e04310414210c400598425901da109580770418a02aa103360cb040ca033e1031c0e58401004c21003612c84313413210c410500425601de100401300400d84b010c400578425981d8103580cc040ca033a1031c0e504559012e10c5805604310015c109700750425901d6103640cb040d6032e103280ce040c703921004012f8400d04d01156404a843d3015410c580558425c01d0109640748401c04b01004012e84007055610f4c04a0424d01ce10c40049840d641221031d09704559011e10f4c04804319012210934073840c7038c1004c12b84007054a11258047043160126109340730419082a410359046840d0c11810335048040cd032a1032904a040c7425a1004212b04007054810f4c0470431681241095a04d8424d01ca1035b045840cd411e1031d0960401304aa1001c151843d3011a10c640488424d01c81031c0e284313c10810c41044043100114103360c9840c782c21031c0e20400d84a810f6000184313410a10c41043843100112103360c90400d84a610f4c0418424d01ce1031c0e104007054411258041043d3c10210c580450431381121093407184190c0fe106350418418d02a21062904a040d08320103340c8840c782c01031c0e08401084a41001e0f3843d6810010c6404404316810e10934071040d0031e10f4c04104316810c109340708401304a21001c150843d3010010c6404204316010a109340700449640f410c4f03c8431040fc1094e0778401004a0100361268455900f410c4d03d8431040fa100401278400d84981001c1500455940ec1156403b843d680f010c6403f0431680fa1095a0500401304941001c14f843d6c0ea10f4d03b8431680f81095a04d0401304921004212284007053c10f5903a043d340ec10c6403d040130490100421220455900e810f4c03c0431900f210c5803d8425601321004c1238401004961001c14e843d340e010c430370425081fc109400808418a41261034d037840d0c0d410337034840ca41141031f006040c74256100370328400d8486112580380431040e41095807e8425001fe10359035840d340d810337034040ca41121031d0950400dc0c8100361210449640b810c4f02d8431040c01094e07e040138464100361168400a04a01001c14e0455900b810c4d02e8431040be100361160400a049e1001c14d8449640b210c4e0368425381f21035902c040d3c0aa10335033840ca41101031d09484013c0a81004103004010047c1002903f0400742181 5 start last token
      else
        let off := 0x1288fc5a2107813f5f2ec72379a8c55d2a53c954520d0075381b4ce5c299147c381407c1600
        let start := unpack off 9 (i - 96)
        let last := unpack off 9 (i - 96 + 1)
        kwHintFind 0x156508204559020a10f5a08304319021810c5a08584256821e1093408984013051c1002814f843d6c20610f4d0828431682141095a0870424d02241005a14284013051a100421408400a053c10f59081043d3420810c640840424d02221004c14604010850011564081043d3020c10c64083843160212109580868424d02201004c14584010051e1002814e8424d02021034d07b040c7c0221031d0a284010c1e81093507d8424d020010341079840cac1d81031d0a20424d41f41093407f8400d04f41002a13c0425041ea1093507c8424d01fc10359077040d041e01032b075840c742861004d0778400d41f81003413c8400ac1d21002a13b840074228109410788424d41f01093407e840d341da1032b075040c742841002b0740400a84ec112580728431001cc10359072040ca41ce1031d0a004007056e1125807084313c1c010c410710431001c610629073840cd834e1031e0b2840c703a41003613a8400783da10f4d06e843d301be10c4306e0425081fa1063706d0418a41cc1034d06f040d0c1b61033706c840ca41c61031f008040c7427e1003706b8400d84e81001e0f60449641a41125806a0425381f010359069840d3c1a21033506c040ca41c41031d09f04013c1a01001d08984007056c10c4f0678431041a810c4006f8425381e41064f0670418a41ca1034f066840cdc18e10329070840c7c01e1031d09e84013c198100370628400d84e21001e0f58400742241001c15a84496419210c4f0640431041a610c4006f0425381da10629072040cd834c1031e0b2040c703a2100361380400783d410c410690431001ba10359064840cdc18c1031d09e0400dc188100361378400742221001c15a0425301e210359064040d341961033506b040ca41c01031d09d8401341941003506a8400d04e61001d0880400705661156406484313419610c410688431001b6103360d2840c703a01003613704313419410c410680400d84da1156506304559018e10c5a06b0431001b01095a075040d9034c1035a0d2840ca034e1031c0e78400d04e41001c159045594188115640628431681aa1095a0740401684da10c40061840d341841031d09c84310417c10c400600425301ec103360ce840c782c61031c0e704496017610c4d05d04310417a10c4005f8425601dc106280ac840d6033e103360ce040c7039a100401360400d84d61094e080042500202106370590418a41861034105c840cdc16210329060040c7c01c1031d09c043d3016e10c4105b0425601fa1094c07f0425001fe106280ab040d341661034105a040cdc1601032905f840ca03461031d09b8400dc15a1003613504496015010c4d0538431041541095807e0401904c01003612e8400705621095a07d840d3414c10335057840ca417c1031d09b04016c1461125805204313016a1096407c0425601f21094c07d040d641421034d051040cd415c1032905e840ca03441031d09a840194140100410550401004ce1001d08784007056010c410530431001721095a0798425301ec10629061040cd83301031e0b1040c703981001e0f484313413e10c41052843100170109580790425301ee1065904d8418a41821034d04f040cdc1301032905e040c7c01a1031d09a040164134100410548401004ca1003704b0400d84b81001e0f404007421c1001c15784310414810c4005b840d3413a1033704b840ca41761031d099840104150100401320400dc12a1003612d84007055c1 6 start last token
  else
    if Nat.blt i 192 then
      if Nat.blt i 160 then
        let off := 0xf9f0e8e3dcd5d2cfccc5b9b3b0ada99d9589827b6e635d5745392c2015110c0600
        let start := unpack off 8 (i - 128)
        let last := unpack off 8 (i - 128 + 1)
        kwHintFind 0x55942cc10c5a0b40431002d6109640c60425683161065a0cb041960330106280d304010059c118700b30431602d210c400b50425c0312109640c504196032e106280d284010059a10f4c0b00431902c2109340b2840cd0384100101700455902ba10f4c0af0431902be109580b18424d02ca103280e304013059810f4c0ae0431902be109580b10424d02c8103340dc840ca038a1001016f8424d02ac1034d0aa840c742b210c400aa040d642a61031d0ab8431002a21032a0ee040ca03ba112590a78431002a01064e0ac8418a82b0103580ed040d383b01031c0ee843d3429a10c430a60419082ac1062a0aa040d3429c103430a5840cdc2921032b0a3040ca42a01031d0a88400dc2901003616484496428e10c400a70419382aa1062a0a9840ca83ae103280ed04310029a103590a3840ca429e115640a3843100296103280ec043d3028c106280ab840d903ae1031c0ee0449642781125809e84313c27610c4109f04310027e1094e0a10418a4282103580e8840d383a0103360e7840ca03a41003616404310426c10c4009c0425682881094c0a28418a42741034c0e6040cd8394103280e704496026610c4d09904310426a10c4009b842590284109580a18418a02b2103580e5840cd8392103280e684010058e1003616304559025e10f4c098043190262109340a0840d9038e103340e404013058a11564096043d3025a10c640970424d0280103640e2840cd038c1004c16204496424a10c4f09204310425210c400958425382861094c0a28418a4262103580e0040d3837a103360de040ca0388100401618400d858211564092843d8000810c4d09304310425010c40095042590284103640df040d6037e103360dd8401005841003616004559024410f4c091842560274109340a0840d90374103280e184559024010f4c090842560272109340a0040d90372103280e104496423c1125808f843d3c23a10c580958431382541094e09b8425302701093409f84190c236106350918418d02a010629098040d603661034e0d9040d08362103340dc040ca03821004215f8455942301156408c843d6823810c640948431682501095a09a84256026c1093409f040d903601035a0d7840cd036e1004c15e843d6c22e10f4d08c843d3023e10c5a0938425682681093409e8418d424410629097840d6835c103420d5040cd036c1004c15e04010857210f5908b043d3423010f4c08f04319024a109580998424d0278106340a7840d90358103420d4840cd036a1004c15d8401085701156408b043d3023810c6409204316024c109580990424d0276103640d5840d6035a103340da0401305741004015f0449642221125808904313c22010c4108984313421a10c41087842560228100401588400d85561125908404313c20e10c410860425382281004014e0400d85321156408404313421210c410858401005361003614c0400a05401 6 start last token
      else
        let off := 0xdad5d2cccac6c2b8b0aba09b8e80766f68615e5c584b4338342c221a1717100400
        let start := unpack off 8 (i - 160)
        let last := unpack off 8 (i - 160 + 1)
        kwHintFind 0xf4c101843160416109701128419904b0106281368455903dc103281620400d0598112580f58431003d81032815b8401643d4100290f68400444fc1004d0f48400444fa10f4c0f38424d03da103341510400405c010f4c0f30424d03da1033414b840ca054a112580f28424d03d810642109040cd052c103281520401643c8100430f18400d43cc100290f38400444f810f4c0f28425683d0109340f5840d6850e1033414a840ca05461005b0f10400444f610f4c0f20425603d2109340f5040cd05281001016f8449643a810c4f0e98431043aa10c400eb0419603b61064e0ec840d383c01032a0ef840c703c2100401748400d85d010c400e0842560388106280e9040ca4386103280ee84496436a112580db04313c36810c410db843100370109580e004253837c1064e0e684193039c106280e9040c74390100401738400d85cc112590d604313c35610c410d8043100366109580e004253837e1064e0e5841930398106280e8840ca4374103280ed040c7438e100401728400d85c6115640d604313435a10c410d7843100364109640de84256037c106280e8040ca03b0100401720400d85c4115650d4845590354109640de0425683761065a0e4841960394106280e7842504342109350d10424d03461064d0d00418ac33c1031e0f00400a85bc10c4f0cc84310433410c400cd8418d83501031d0d2040c703c21003616e84310032a109590ca040ca83bc10c400c8840ca03ba10c400c78425903261095a0c90418a034e10f4d0c284310c3081094d0c384250c304109370c00419083461062a0cd840cdc2fe1032b0b7040ca83ac1031d0ca8400dc2f81003616e0449642f010c4e0c18425642f21094f0bb8419383441062a0cd040ca83aa1004016c8449642e810c4f0b98431042f210c400c38424d831c1064e0d0040ca4310103280ed840c743281004016c0400d85a2112590b904310030c1064e0cf840ca03b410c4d0bb0431042f010c400c28425642e8109370b8840ca83a81004016b8400d85a0112580bb043100306109590b98425342ea109350bd8419303421062a0cc840ca83a61004016b0400d05b6115640ba0431342ea10c410bb843100304109360c6840ca03b21004016a8400d859e115640b9043100302103280ec0455942e210c5a0bd84259031c1095a0c684196833c106280d40401005a8115650b78455902e010c5a0bd0431002fa109640c60425683141065a0ce04196033a106280d38401005a61003416d0400405c210f4c0b7042590310106280d2040c703bc1 5 start last token
    else
      if Nat.blt i 224 then
        let off := 0xfffcfbf8f7f0eeede6ddd4cabeb3a9958b837771655d53473f3b312a241a120700
        let start := unpack off 8 (i - 192)
        let last := unpack off 8 (i - 192 + 1)
        kwHintFind 0x49604aa1002912b840044588112581288425904a81095a1298418a04ea109351270449644901125812484313c48e10c411250425604a01094e1278419384c01094e12704193c48c10c4112304559448811564122843d3049410c5a12584259049a1095a1260419684b010f4d11c04250c46c109371178424d447c1064213c84013446e100431198400ac462100111618449604701094111c8424dc45c1093511e8419004f41005911a04013446a1002b1180400445841125911504310847810c4011f0425384821064e13b8401644521004f1130400a44801001d12a04004458211564115043d5400e10c6000284310847610c4011e8419904ec1064c13c04019444e100591140400a447e1001d1298400445801125910f04496043e10c4f10e8431044401095811b8425384681064e136040c744ae10036169840048598100101738455944361156410e043d3044010c5a1108425904521095a1138419684d61062813a8400d05b41001017304496441e11258108843d5400c10c4e10d0425604861094e1210419384d41062813a040d0442410329112040ca05921031d12b0401644201004f1070400d4430100291110400a05b81001d12904004c3de1001115f84496041810c4210b043100432109581208419304d210628139840164414100291108400a05b61001115f0455944101156410484310042e1096412004256847e1065a1340418a04e41002816d04496440a112581038431384321095811f04253847a1064e13384016440c1004f1020400d442e100291100400a05b21001115e8455944021156410104316842c1096411e0425684761065a13304313c40010c430fb04310440e1094e11d0419384ca1031d12a84013c3fc100370fc0400a443e1001d12884004c3dc1001115e0449643f410c4f0fc84310440c1095811b84253846a1064e1308400d859c100101728431343fe10c430fa84310440a1095811c0419304c8100590fd0400dc3ee1002910f0400a05ae1001115d8449603fe10c4210a0431004321095811b0425304721064c1318401643f21004d0fe0400d442a1002910e8400a05ac1001115d0455903f410c4d0fe043104408109641198425604681064c1310400d859a100101720431343f610c41101842590464106581300455943ee115640fc04316842a10c4010b8425904621095a1180419684be1006416704016859a100281698455943ea115640fb0431684281096411784256845c1065a12f0400a05a4115650f98455903e810c5a10984259045a1095a1160419684ba10f4e101043d3040e10c5a1068425684561065a12e0418a04e21005b0f90400d44121002910e040044572115650f8043d3040c10c5a1050425904521095a1140419684b2106281380400405c610f4e100843d3040a10c581060425904541065812d8418a04de100650f80400d44101002910d8400a05a01001115c0461c03e010f4c1020425c044c109641138419604b4106281370400405c41 6 start last token
      else
        let off := 0xa69e968b807b77716d6c68625e5750443f3b36322b2a23190e00
        let start := unpack off 8 (i - 224)
        let last := unpack off 8 (i - 224 + 1)
        kwHintFind 0xf4d16b84250c5ac109371690424d45b21064d16c04190c5aa1062b16a0400785d2112591680431005b21094e16d8419645a21064f167840d385bc1031e16e8400785d01125915d84496057810c4f15d04310457a109581618425385841064e163840c7458a100581728401385c8100281738455945701156415c843d3057a10c5a15f0425905821095a16004196858c106281640401905c61005a1710400a05cc10f4d15a043d3056a109431598424d456c1002b159043d3055c109411568424d45601032b15604496454e1125815404313c54c10c41154840cd85941002915504496054610c401520418a056e100291528449605421125814f04313c53a10c4114f8425385401125814a84310052c1062815b8401645281002914b840074544112581490431045261031d1550400d85c21125914604496051a10c4f14584310451c1095814e0425385361064e158844964512112581450419385601062815b040c74552100351488400a452610c4f1440431045141094e14d04193855e1062815a840cdc5081031d15404013c50c100371410400a45241001d15084004c4fe10c4114484193055c1062815a040cdc5061031d15384193055a10628159840cd45201031d153045594506115641420431685201065a156040c7059411564141043100522106281590400a05c21156514004559050210f4c14704316851e1096414c8425685301065a1558455904fe1156413d843d304f81095813e8424d04fc1063414b8401905be100281700449644de11258138843d540121094e1398419384ec1005913804013c4dc100291390400744ea10011164043d304c8109411318424dc4bc109351338419304f21064013d0401344c2100411310400ac4be1001d13604004458e1125812d843d5401010c421330431004ce1094c1348419904ec1065813b8419304f01005912c8401344b4100291340400744d61001c16f04004458c1 5 start last token

def sHt8 (i token : Nat) : Nat :=
  if Nat.blt i 384 then
    if Nat.blt i 192 then
      if Nat.blt i 96 then
        if Nat.blt i 32 then
          let off := 0xa29e97938d88817c747069625d59545249443e38322e2624211f1814100d090500
          let start := unpack off 8 (i - 0)
          let last := unpack off 8 (i - 0 + 1)
          kwHintFind 0xc58018840d60278103340a304010048e10f4c00f8425600ca1093404484016047e100401220400a05341001c18b043d3003a100401218400a05321001c18a843d6803e10c5a0180425680c81005a11e8400a05301001c18a043d6003a10c640178425600c61002814b84007062610f4c00f84316005c10958031040160472100401220400a052c1001c189043d3003a10c580168401004861002814a84007062210f5800d843190058109580308424d01101034009f840c7035a1004c11f04007062010f5800b8425900be1004c11e84007061e10f5800c843190056109580300424d010e1034009f040c703581004c11e043d3003610c580150424d010c1034009e840c703561004c11d84007061c10f4c00c8431600521034009e040c703541004c11d043d3003010934042840c703521001c186843d3002e1095802f0401304721004011f84007061810c4000b040d602761125800a8424d01481064207f0418d02081035809c840d082701033409d0401084701001c184843d3002a1065a07d0418d02061035a09b84007061010c4c00b0419081e01063407b840d3026810342099840cd026c10f4c00a0419901d81063407b040cd026a1004c11b84007060e10c4c00b0418d01d010358098840d082601033409904010846c10f4c0098418d01ce1036409784013046a10f5a00984316802810c4000a8419681aa1064006d0418d01cc1035a09704007060c1095a007840040728109640078400a05be100101c984259001e100101c90431680181095a0068424d001c10634008040cd00221003413104004072210359004040cd401210329005040c7401610f4d00184196000e10642003040d0801610f4d00104190800a10342005041934000106410008418d400410629001843d34000106420020418a000e10342004043d60002106640020418d000a10628003040d000121 5 start last token
        else
          if Nat.blt i 64 then
            let off := 0xe1d5cfc9c3bdb6b0aea59f99938a7e746b6559514d4a4137312c251d16100c0600
            let start := unpack off 8 (i - 32)
            let last := unpack off 8 (i - 32 + 1)
            kwHintFind 0x496004a10c5801d0431300801094c03f8424d013c1063408e040d6029e1034c0aa040d002b6103280ba040c703741004013084496004810c5801c84313007e1094c03f040c70372100401300425600fa1093404e8418d023410628090840d002b41004c12f843d6804c10c5a0160425680f8103400a5840c703701004c12d043d6004810c640158425600f6103400a5040c7036e1004c12c843d3004c10c580150425600f4103400a3840c7036c1004c12c0401004b810f4c012043160052103400a3040c7036a1004c12b8401004b610f4c0118425900f21125801084316009410c4c0258425300f01093404e0418d0232103580a1040d30286103340ad8425600ee1093404d8418d0230103340ad040c703681004c12b04496003c10c580248425300ec1093404d0418d022e103340ac84496003a10c580240425300ea1004c1288400a05361001c18e04313008e1094c03a0424d01321034d00e040d0404410335013840c741b2100410100401004aa10c4c0230425300e61093404c040d3403610335013040c741b01004d00b84010403e1004012a0400a409a1001d06384007063610c4c0228424d012e1063408b040d3403410341010840cd404a103340ac040c741ae1004100f0401004a610c4c022040d3403210335012040cd02ae1031d06b04010403a100401290400a40981001d0630425600dc1093404b040d3403010335011840c741aa1001c18d043d3403810c580208425300e41093404a841934030106350140418a40b0103420a0840c7825c1031c0d98401084821001e11704496003410c5801f0431300801093404a0418d022a103400a1840cd02a81031c0d904496003210c5801e84313007e1031c0d88431600781094c0368401004a210f4d00d0431600761094c0388424d01261063408a040d08280103340a8040c703601004212004496003410c5801d0431300861094c0380424d012410634089840d00284103340a7840c7035e1004012804496003210c5801c8431300841094c037840c7035c100401278425600d8109340488418d02241062809004013048410f5a0110431680701095a0358424d01201035a0a0840cd029a10040127043d6004210c6401b8425600d4109340478418d0222103640a0040cd02981004012684316806c1095a0348424d011c1035a09f840cd02961004012604007063210c6401a8425600d010934046840d9027c103340a504010049610f5a0100431680681095a0338424d011810f5800f043190066109580330424d011610634088040cd029210c580190424d01141035809e840cd028e1004012404007062e1 5 start last token
          else
            let off := 0xc2bfbab7b2aba299938d88827f776f685f5a55514a433d37332f2a251e15110800
            let start := unpack off 8 (i - 64)
            let last := unpack off 8 (i - 64 + 1)
            kwHintFind 0x15640178400a05441001c19404313405c10c410180400d84d21002815084007064e112580168400a05401001c19304313405a10c410178400d84d01002814f84007064a112580168431000901094c0578401304e0100341450400a053c1001c19204313008c1094c057040d640581033501b040c741be100410180401004fe1002902884007419610c4c02204253015a10359015840cd406a1031d06f04010405e1004013f0400a40a01001d06504496405610c4e01c842538152103340b6840c7039c1004013e84559005610c4c021042590150103340b6040c7039a1004013e04559005610c4c01f840cd02d61031c0e60401004f61156401584313007a1094c055840cd02d41031c0e58401004f410c4c01e0425601541004013c84310008c1034d015040cd40641031d06e84010405c1004013b0400a409e1001d0648431000881034d014840cd40621031d06e04010405a1004013a8400a409c1001d06404496005210f5400004310008410958052840cd02ce1031c0e50401004e810c4d01504310405810c400208418a40b4103360b1040c7825e1031c0e48401004e61003613384496005210c4001f840cd02cc1031c0e40401004e41125801484310007a103340b2840c7038e100401388431000781094c0538401004e01003414184313405210c41015843100076103360b0840c7038c100401378400d84cc112580148431000721094c053040cd02c81031c0e28401004dc1003414104316006410c4001b040d902c41031c0e20401004da1003414084316006210c4001a840d902c21031c0e18401004d810034140043d30060100401348400a053a1001c191843d3005e100401340400a05381001c1910424d01481064208d040d082bc100421328400706421094e0418424d01461034f014040c741b41001c19004253010810934051041908224103420ae840c7037e1004213184007063e109580410424d01421064008c040d902ba103340af040ca02ea1031c0df0401004c81001c18f043d3005010934050040c7037a1001c18e843d3c04e10c4e0208425381021093404f84193c0461062902c840d0829a1031c0de0401084bc10f4d0128431600761094c0400418d023a103580a8040d082981031c0dd8401084ba1 5 start last token
      else
        if Nat.blt i 128 then
          let off := 0xb6b3afaca7a4a09b96918e88847a736e685f564b45403a2f28221c1917110c0600
          let start := unpack off 8 (i - 96)
          let last := unpack off 8 (i - 96 + 1)
          kwHintFind 0x93404e8418d023c1004c1528449640a010c4e029042538154100401518455900a01004015104007066010c4d0278431040a2100401508400d853a1001c19784496009c1004015004007065c10c4d0270431040a01004014f8400d8538112580270431000a41094c05384010053c1003415204496009810c580290425300da1004014d84007065a10f5a0268431680a21095a02f8401305301001c196043d6009810c6402804013052e10f4c02684316009e1095802f04013052c1004014d04007065610f4c02604316009c1004c14a84010053210c410238425301821062902e840d340821033701c040ca40ae1031f009840c741ca1003701a0400d851210f4c0228425301801034d020040d0408610335025840ca40ac1031d072043d300881034d01f840d040841032902a840c741c610c41022840d340761033701b840c741c4100370198400d851010f4d01d84310c0741094205f04250018a1062902e040cd82e21031e098840c703a610036143843d3008a10940062040d340741034101f040cd40941032902a040c741c2100350248400d052810f4c0220425001861034d01c840d0407a10329029840c741c01004101e0400d4090100341498400a40a41001d06604496007610c4102184256017a103360b8040c703a41003614304496007610c41020040cd82de1031c0e88400d850a1125801d84310407c1094005f840cd82dc1031c0e80400d85081125901b8431380941094e05d0425301781062902d840d602e21034e0b7040ca02f21031e098040c7039e1003414904559006e10c4c025842590172103640b7840d602e0103280bc0400d05221125901a84253816e103580b6840d382d4103280bb8400d05201156401a84259016c103640b5840d602d8103280bb0400d051e112590198431380921094e05a8455900661096405a04496006210c54000842560164103580b3040d302ce100341468449600621094c059840d602c81034c0b28400d051810c400240425301621004c1418400d051410028152040070654112590178431380901094e0580401384f2100281518400706521 5 start last token
        else
          if Nat.blt i 160 then
            let off := 0x8e847e79726e69655e585351504c48463e39322c27211c19171512100f09070200
            let start := unpack off 8 (i - 128)
            let last := unpack off 8 (i - 128 + 1)
            kwHintFind 0xc40039840ca40f41031d0768401340bc1004103104010057e100350328400d05961001d06684007068610c410308431000e4103360bf84010057c1003615984007068410c410300431000e2103360bf04010057a100361590431000de1095805284253014c103340c0040c703c81004015e0400d059410c40037040ca40f21031d07604007068210c4d02f0431040be1004015d8400d85621001c1a00431000da1094c053840100574100341648431000d2103580bf840ca03141031c0f18401005721003416404007067a10c40034040d602fc103280c4840c703c41004015c0400d058e10f4c0320431600ca1006415884010056a1001c19e043d300c61004015a0424d01481034d02e040cdc0b61031d0740400d856010c4002e840d640b41031d07384010055e10c4002e040c703b61125802c8431600b810934052041908242103420bd840c703b41004215704007066a10f4c02c8431680b41095a03c840c703b21004c1568431380ba1094e0370424d01461034f02c040cd40b21031d07304007066810c5802e0424d014410642090040d082f41031c0ec04010855610c6402d8424d0142103640bd040cd02f610040156043d300b010c6402d0424d01401031c0eb8401305541001c19984310c0a8103360bc840c782641031c0eb0400d855210c4102b040cd82f0100361540431380a6103340bb8431300aa103340bb0431000ae1004015384007066410f540010431000aa10c400298424d01481064208f040d082ea1031c0ea04010854c1001c1988431380ae1093404f8431600a810c4c02b0424d013c1063408f840cd02e810c580298431300aa1 5 start last token
          else
            let off := 0xc1b9b7b1a7a19b948882786f6b625d554c4a433d39342f2a282321160e0e0a0300
            let start := unpack off 8 (i - 160)
            let last := unpack off 8 (i - 160 + 1)
            kwHintFind 0x3d3010010c4103f84253017c10628096040d3032a103360c9040c703de1003616f040cd03221031c0f70449600f610c4c03f042560152103340c8040c703da1004016e0431340f410c4103e0431001021065903c840cd83141031e09a840c703d81004016d8400d85b01001c1a58431040f610c40040040cd83121031c0f58401005b41003616b8431000fc1094c053040cd031a1031c0f50401005b21003416e842538184109400628418dc0d810629042040cd830a1031e09a040c703d210c4103a0425301821064d0370418a410610341039040cdc0d610329040840c7c0281031d07a8400dc0ce1003616784007845e10341038840cdc0d410329040040c741e8100370330400d859c1094c06004250018810628094840d040e01033503c040ca40fe103280cc040c741e61003503b0400d05ac10940061840d040de1032903f040ca032e1031d0790401340da1003503a8400d05aa1001d067843d300e21094c05f840cd830810036166843d300e210c4103804256017a1094c05f0418a0250103360c1840ca032a1031c0f40400d859810628093840d340d81033503b840ca40fa1031d0780425681761094c05e0418d40ee10629041040d3030a103280c9840c782661031c0f38449600d410c4c03c0425901721095805d0418a024c103580c1840d30308103280c90400d05a81095a05c040ca03221125803404259016c1095805b840d603021034c0c1040ca0320100341698449600cc10c4c03b0425901681095805a8418a024a103280c78425601641094c059840d30300103280c68431000ea1094c05884016059210034168040070692112580318431300ea109580580401905841001c1a40431340c410c410320401605761003615a84007068e10c410318400d856810c4003a84253015e1005815d0400d05a01001c1a30425681581031c0f30431300e61094c057040d340c210335034840ca40f81031d0778401640be1004103204010058c1001d06704007068a1094c056840d340c010335034040ca40f61031d0770401040c61004016284007068811258030042560156103340c1040100588112580300431300de10964054042560152103340c0840c703ca100401618431300da109580550401005841 5 start last token
    else
      if Nat.blt i 288 then
        if Nat.blt i 224 then
          let off := 0x968a807a716c6659534f4c4c46433e3b3b332f242422221d19130f0e0e0a080500
          let start := unpack off 8 (i - 192)
          let last := unpack off 8 (i - 192 + 1)
          kwHintFind 0xc4304c8425081821064304b0418a41461034304a840cdc1201032904f840c7c02a1031d0810400dc1181003617484007846610f4d04984310c1241094205e8418dc12210629051040cd83401031e09c840c703fa1003617404007846410c4104b840d3412610337047840c74202100370458400d85ce10f4c04b8425001801034d049040d041281033504e040ca413c1031d0800400d41341003417604496012610c4104a040cd833e1031c0fe0400d85cc10628096840d641221033504d840ca413a1031d07f0401005d41125904784496012010c4e04e0425381721063504d8418a4142103580d0040d3833e103280d1040c782701031c0fd8400d05d61001e11884496411a1125804704253816c1034e0cf040ca03421001c1a9844964116112580460431381341094e05a042530164103580ce040d3033a10c4e04c040d3c11010335047040c741fa1001d0690400706a4112590438425381501031c0fd040d6410e10335046840c741f81001d0688400706a211564043840cd033c1031c0fc8431001301034d043040cd41141031d07d8400d4112100341728400741a01001c1a804310012c1034d042840c741f41001c1a784313410c10c4104404310012a1064d0428418a4140103360cd840c7826e1031c0fc0400d85c21001e11804007069c103340ce840c703ee10c41043843100126103360cd040c703ec1003617004253014a103340ce040c703ea1003417204316811410c40047040d683361031c0fa0400d05c61001c1a684310011a103640cd040c703e61003417104316811210636093840d0410810337041040c741ee10c40042040c703e210c40041840c741ec1001c1a604250018a1063703e840cd83261031e09b040c703e01 5 start last token
        else
          if Nat.blt i 256 then
            let off := 0x818079736e6b695f5c59564c4c4847443f3b342e2b241f1a1a19110d0b02010000
            let start := unpack off 8 (i - 224)
            let last := unpack off 8 (i - 224 + 1)
            kwHintFind 0xa860a10935062040d3417c1033505f840cac1741031d0868400ac16a1002a1820424d41801034105e840cac1721031d0860400ac1681002a18184250415e109350580401305f21002a17a8400706ae10341056040ca41701031d085843d6015a1003417f843d6015a10940061840d6415210341055840ca416e1031d085040134154100350580400d05fc1001d06a040d341501032905b040c74212109350570400d05f81002a17a0424d018a1031e09d840c7040e10934061840d3414c10329059840c74210100410538400d415e1003417d8400a4162100281810400741a6109350560424d01841032a0d3840c7040c10934060840d0414a10329059040c7420e109350558424d017e1032a0d30400d05f41002a17904250414e109350550400d05f21002a17884250414c109350548424d017c1032a0d2840c7040a1003417c0400a85e0109410528424d41501093405e840ca83481031c1020400a85de1093405c040d3034e1031c1018425301661093405b840d9034a1034c0d3040c704041003417b8400a06021094c0590424d016c103580d2040c70402100281800431001601094c0588401605e21003417a8400706ac10c40052043d3014610636096840d3414410337050840ca41481031d0820400d85dc1001c1aa8431001461034f050040c742061001c1aa0431001441031c0ff843d3013e10c4304f0418dc13a10629052040cd83441031e09d040c703fc10036176840078468103340d084310013e1 5 start last token
          else
            let off := 0x9c938b8179757069625a54504c4a484747443f3b37342f2c28231e17130b070300
            let start := unpack off 8 (i - 256)
            let last := unpack off 8 (i - 256 + 1)
            kwHintFind 0xf4f06c8431381ca1094e07a8424d02041063506d8418a41d21034e0d9840cd0378100421af843d341ae10c580710425301e8109340808418d023a103580d8040cd0376100421af0449601ae10c580708431301c81094c0798424d02001063408e040d6035e1034c0d9040cd0374100401b10449601ac10c580700431301c61094c079040d6035c1034c0d8840cd0372100401b08425601e21093407f8418d0236106280910425601e01093407f0418d0234103400da0401306c010f5a06c0431681be1095a0778424d01fa1035a0d6840cd03701004c1ad843d601ac10c6406f0425601dc1093407e040d90358103340db8401306b410f4c06c0431601ba109580768424d01f6103580d5840cd036c1004c1ac8401006ba10f4c06b0431601b8103580d5040cd036a1004c1ac0401006b810f4c06a8425901d81093407d040d60352109410698424d41a8100341ab8400a86ac112590688449601a410c4f0680431041a410c4106884313019e1095806a04010069010c4d06684310419c100581a004010068e1003619e04310019e1094c06984010068c100341a484496419410c4e0660425381a810040194845590194100401940400a066010c4d064843104196100401938400d864610028197844960190100401930400a065c10c4d064043104194100401928400d8644112580640431001981094c0698401006481003419504496018c10c5806604253019e1004018e0400a065a10f5a0638431681961095a0670424d01a41005a18784013062810028196043d6018c10c640650424d01a21004c189843d3018e10c5806484256019a109340680401606181004c18904010062c10028195843d3018c10c580640401306221004018a840d0418a1032b05e040c7c02c1031d087840cd41841032b05d840c7421c1 5 start last token
      else
        if Nat.blt i 320 then
          let off := 0xc1b6b1aaa5a19f9d968e8b847c766f6d655f5d575046403a342c251e170f0b0400
          let start := unpack off 8 (i - 288)
          let last := unpack off 8 (i - 288 + 1)
          kwHintFind 0x3d3420210f4c08104310c200109420860418dc1fe10629083040d303fa103420fe040cd83f6103280ff0400d86fe1125907e0449601fa1094e084840d603f41034e0fc84313c1f610c4107e84310020410629082840d383f0103360fa0400d86fa10c4107e043100202103580fb040cd83e6100361be04253020e103580fa840d303ee100341bf0431001f21034c0f90431001ee1034c0f884253821c109400878418dc1e21062907c840d003d2103360f3840ca03e010f4c07a0431041e61095808604253021a10628096040d303d0103280f78400d86f61095a085840d303cc103280f70449601dc10c4c07904259021210958085040d603ca103280f68401006f210c4d0768431041de10c4007a8418a41f0103360f1840ca03d8100401bc0400d86ea10c410770431001e8103360f1040ca03d6100401bb8400d86e810c4007904256020e1094c084040d303c8103280f50401006ec100341bd0431001d6103580f08449601d210c580758424d020c10642091040d603bc103420ee840cd03c0100421b9843d301d210c5a0750424d020a1035a0ee040cd03be1004c1b90431001d0103580ed8449601cc10c580740424d0208103580ec040cd03b4100421b8843d301cc10c5a0738425681d810934081840d683ae103340ec8401306e010f4d07104310c1c21094208684250021e10629075840d303a6103420e8040cd839e103280eb0400d86de112580710431041c810958086040d603a21034c0e90400d86dc1125906f0431381c01094e085040d6039c1034e0e58401006d81156406f0431301c610964084840d90398103580e68401006d610c4d06e8431041be10c400728418a41d4103580e4840cd8388100401b50400d86cc1125806e043d5000610c4007184256020e103580e4040d30394100401b48431341b810c4106f0431001c4103580e3040cd8386100401b40400d86ca1125806e0431001c01094c084040d6038a1034c0e38401006ce100341b68449601b61094c07c8424d020c1064208d840d60384103420e0840ca03aa100421b2043d301b61095a07c0424d020a1035a0e00449601b41094c07b8424d0208103580df840d0837c103280ea0401086c610f4c06d0425681ec10934081840d6837a1 5 start last token
        else
          if Nat.blt i 352 then
            let off := 0x9a97928e8880787674726c6a6664605b5250484239342d23201e1917130c060300
            let start := unpack off 8 (i - 320)
            let last := unpack off 8 (i - 320 + 1)
            kwHintFind 0xc40098842530276103280ed8431602621094c09b0424d0274103280ed04010873810c5a09784256826a103280ec84013073610c580988425302681093409c840cd037e103280ec04010873210c640980425602661093409c0418d02bc103400da040cd037c100401cd04004079a10f4c09704319025e1093409b840d60352103340de840ca03ae1004c1cc04004079810934096040d3045810c40095840d6045410c40095040d6045210935094840d042501032b093040c742581002b0928400a872010934094040c704581034d092040cdc2461031d0950400d871e10c40092040c7045210628096840d6424010329090840ca044410c4308f840cd843e1032a10f040ca0440100361c5843d3423a10c4308e0419082581062a095840d304381034210d040cd84301031c1100400d871410c4008e840d6042410f4d08a04310c226106420940418a824810336108840ca841e1032810e0400d870c10c4108b040d3422810337088840ca423a100370880400d870a10f4c08b0419002521034d089840d0422a1033508c840ca42381031d08f8400d422e100341c484496022810c4108a840cd84201032810d0400d87081064c0938418a025a10359089040cd42301032908d040c7423c100401c384496422210c4e08c84193824c1062a091840d604221034e108040ca841c1032810c040c7043e100341c404496422010c4e08b84193824a10c4008a040ca042410628095040d6041e10342107040c7043c100421c18424d021e1034c1038424d421610934087040d0040c1032a101842504210109350850424d021a10358102840ca8404100341c10400a8702109410838424d421210934086040d304081032a1008400a87001125808284310020c1035810004496020610c40082040d603fe1 5 start last token
          else
            let off := 0xa3a0928986817c77736f6a655e5755524d4741362f2b26211b140e0d0a08040300
            let start := unpack off 8 (i - 352)
            let last := unpack off 8 (i - 352 + 1)
            kwHintFind 0x18a830c1032a105040c70444112590a604496029a10c4e0ad8425602e21094e0b78419383241064c0c98418a0344103350ad040ca42bc1032810c040c742f6100341dc84004872c112590a5044960296109580b68425382d61064e0c8041930322106280d08400d0770100101e904496429210c4e0ac84193831e112580a40425602d01094c0b484193031c100341db84496028c109580b20425302cc1064c0c68400d076c112590a28431382a21064e0c6040ca042e100401d68431302ae109590a2840ca8412100401d604559028a10c4c0aa840ca042c100401d58431002ae1094d0a20424d42901032a104040100754112580a20431002aa109340b4840ca042a100401d484313428810c410a28431002a6109360b1840ca0428100401d40400d8744112580a20431002a2109340b40419303161032810984010074e100341d78431002a010328109043160290109640b184010074c10c5a0a38431002961095a0b1041968314100401d284316028c10c400a50425902c2106580c4840100748100341d70425602c0109420af8418a033210342105040c70442100421d084496428010c4e0a10425602e21094e0b80419383061064c0c28418a0340103290ae840ca04221031d0bd04004872a115640a0043130286109640b70425602de1064c0c20418a033e1032810804496427c109580b68425382d81064e0c084559027c109640b50425602d61064c0c10418a033c1125809e0425602ca1094c0b30418a033a100341d0044960278109580b20425302ce1064c0c00418a0338100341cf84316027a10c4009f8425902c4106580bf8418a0336100401cf0400407a210c5809e04310027c109640b08419602fc106280cd04010073a10c4009d043100272103280ff84004079e10c4009b04253027610c4009a042530276103280f884004079c10c400990431602641093409d040cd03a81 5 start last token
  else
    if Nat.blt i 576 then
      if Nat.blt i 480 then
        if Nat.blt i 416 then
          let off := 0x878583827c767574736f696462615f5c56534f4c47413d38362e29231a130e0a00
          let start := unpack off 8 (i - 384)
          let last := unpack off 8 (i - 384 + 1)
          kwHintFind 0x24d032a1031c11604253031c106580d40424d0322112580c484253031a109340c804196034a100341e48400a079410c430c40418d8346103370c3040c743321031c1140400d878e10c4e0c384310030e1065a0d38449602fc109340c104196034c100341e30449602fc1094c0c00424d0302106640d204196034a100341e28425342fa109370be040cd84441032a1108400d878810c400be840ca0446109340bb84318000a109340bb04310c2e8103281100400d8786109580bc8425382f0106280d1040ca42ea1032810f84004872e109580bb8425382ec106280d08449642c61094e0b4041938350100341e10455902c61094c0b48400d0782112590b08425382c8109340b684193834a100341e00455902c210c600020425302ce109340b6041990348100341df8455902c21094c0b30424d02d6100341df0455902c21094c0b28424d02d41064c0d30400d077a10c400b0040c7044610f4d0a984310c2a4109360b984190832c103290b0040ca043a1031d0be8400d876810f4d0a804310c29e106420ca840ca0438100361d98431042b01094d0a98424dc29c1032a1068400dc292100361d9043d302b01094d0a90425042ac109350ae0419003301062a0c4040ca8418100350ac8400d077810f4c0ab8425342a2109410aa84190032e1062a0c3840ca8416100341dd8449602a610c410ab0424d82e41032810d8400d8762112580a80431042a81032810d0400d8760112590a70431382b8109580b98425382e41064e0ca0418a0346103290af840ca04321031d0be0400d07741 5 start last token
        else
          if Nat.blt i 448 then
            let off := 0xaea6a09a9895928f857d756e675c554e4640373129211e1b1b1a1714130d0a0600
            let start := unpack off 8 (i - 416)
            let last := unpack off 8 (i - 416 + 1)
            kwHintFind 0x12580e304315000e109410e50424d439a109340e9041960408100341f68400a87d2112580e3042504390109350e60424d03a2100341f60400a87d0112580e304250438e109350e58424d03a0100341f58400a87ce112590e1841938404115640e184318000c106641008431003841064c0f90418a040010c400df8419303e2106280ff843d3437610f4c0de04310c3741094c0e98425083a2106420f78419003e0106280ff040c743c0100361f304496436e112580dc043138372109580e70425383981064e0f68419303dc100401f204313c36c10c410dc0431003781094e0e48419383d81031d0ef8401007c6100361f004313436a10c410db843100376109580e30419303d6100401f10400d87be112580da843100372109580e28425303901064c0f50401007c2100341f2843d3436010c430d78425303a6109420e90419083d0106400f48418a03fa103290e1040ca04381031d0ef0400d87ba112580d8043104364109580e80425303a2106280fe040ca0434100361ee04256039e1064c0f38418a03f6103290e0840ca04301031d0ee8400d07bc112590d604313835c109580e704253839a1064e0f28419303cc106280fd0401007b4115640d6043130362109640e5842560398106280fc8401007b210c4d0d584310435a10c400d9842560392106280fc040ca43801031d0ee0401007b0100361ea04496035410c400d884256038e1094c0e40418a03ee100401eb84313435410c410d6043100360109580e30418a03ec103281090401007ac100361e984496035410c400d704256038a1094c0e50419303c8106280fa8401007aa100341ed8425683881065a0f18418a03e8109640e18419603c4106280f98424d0342112590cd0425383381064e0d20455903341094c0ce8424d033c10c400cc8424d4330106410cb0418ac3281031e1138400ac31e1002a1e584250032e1064d0c6040c7844c109340cb841904316106290c7040c7844a109410c58424d4318109340cb0418a83501031c1168400a87901 5 start last token
          else
            let off := 0x817f7d7c7b736f6967655c56504948413c39362f2a22211e1a1713100f0e0d0900
            let start := unpack off 8 (i - 448)
            let last := unpack off 8 (i - 448 + 1)
            kwHintFind 0x310044810358115843100442106581118424d044010c4010f043d34428109431098424d442e1093410e840d0845a1031e1158400d08001002a1ff043d344241093410e040d084581031e1150449604281094110a8424d442c1093410d8400d07fe1002a1fe8449604241093410d04310041e1031c114843d3441a10c4310604193043a1064210d8418d843210342113840ca84481031c1140400d87f8112591048431384161065810b84193842c1034e1130401007f410c4d10404310441210c40106841960428100401fc8400d87ee112581040431004161065810984193042a1034c1128401007f0100341fd8424d03fc10f4d0fb04250c3ea109350fd0424d03fa10642102040c744001002a1fb0449603ec109410fb8424d43f2109340fe0400a87ea112590f98449603e81064e1008424d43dc109340f804190040e10f4c0f58425043d4109350f68424d03de1064c1028400d07e81002a1f98424d43cc109340f484193840c10640103840c743e4109410f20424d43ca109340f40419604081064c102840c70458100341f90400a87e21065a1018449603c410664100841960404112580ef8431003c0109580f08401007e010c400ef0425603c2106281000449603b210c400ed0425603b6100401f78431003b0109580ed8418a03fe109340eb0431003aa10c400ea0425303ac106280ff040ca43aa10328110043d3438c109430e28424d439c109340e984190840a10640103840c743c2100341f70400a87d41 5 start last token
      else
        if Nat.blt i 512 then
          let off := 0x978f87847f7c766f6963605c5956514e49403b3a332e2c2b27231e17130c060500
          let start := unpack off 8 (i - 480)
          let last := unpack off 8 (i - 480 + 1)
          kwHintFind 0x310848a10c401290425304ea1004d11d0400d448e1002912b8400a0754100111ac04313447610c4111f0425604e61064c15f040c74554100361cf040048730100101ec04313447210c4111e8419605761125811d0425604e21094c1390400d0740100101eb8431004a21095813804193057410c4d11d0431044781095813784193057a100361ce8400407ac1125811d04310049e109581370425304e81064c15e0400d073e100101ea84316849010c401260425684da1065a15c84016873c100281d284316048e10c401258425904d81065815c04019073a100281d204316848c1095a13584196856e10c581228425904d41065815b0400a074610c5a1220425684d21065a15a8431604861096413404196056810f4c11f0425904ce106581598418a05c2100101ea043d3047a10c5811f84199056210f4c11e0425904cc106581590418a05c0100101e984319046c1093411c0418d04ca1034c1b0040cd06c6103281b8840190732100401cd0400d073810c5a11a84256846e103281b8040168730100341cd84310046810f4c1198418d85d4103281aa840134464100371188400a4468100111848431004661034e1a7840ca06a81004f11804004461010c4011904004079e100101e704310045e103581a0840ca0698100111838424d046810642152840cd0662100421cb8424d04681064212f840cd06421032819a84010872c1094e1178424d04661034e18d040cd06401032819a04013c45c100111830424d046410642121040cd063e100421ca8424d04621064012b040cd063c100641ca8400d072c100281cb84004079a10f4c1170424d046010358186840cd063a103281998400407981093411404250444a109351130424d044e1034c1168400a88021 5 start last token
        else
          if Nat.blt i 544 then
            let off := 0xc7bfb9b2ada79e978a84817b77746d65584e46403c3934302b241e16110e0b0800
            let start := unpack off 8 (i - 512)
            let last := unpack off 8 (i - 512 + 1)
            kwHintFind 0x313c4b010c4112d0425384e61064e16d840c7455a100361d2840048736100101f18431344ae10c4112c8425604de1064c16d0400d8748100101f10449604ae10c401300425604dc1094c1390419305b2100341db0400407c210f4c12d0431684b81095a1338419685b0100101f0043d304b210c5812d8425904cc1065816b8400d075c100101ef843d304a61094c14a0419005ac10628176040ca07121004d1280400a44c2100281de0400446c410f4c1290425305261064016a84013449e100291300400a0776100111b084496449a112581270425605241094e1488419385a810628175840cd44ac10329132040ca07101031d1560400a0772100121cd0400407bc112591258449604981095814804253851e1064e1698400a07701125812484256051c1064c16904496048e1095814604253051a100581cf840130740100281db04496048a109581458419305a2100281da844960486109581450419305a010628175040ca070e100591210400d44ac1002912f84007454a100111b00431384aa1094e14484193859e1062817484013c482100351270400a44bc100111af84496448010c4e12804256050e1094e14304193859810628174040d0448410329131840ca070c1031d1558400a0766100121cc8400407ba10c4c1298425605101064c1670418a05ce103281c2840164480100351268400a44ba100281d90400446bc115641200425905081095814284193059a10628173040ca0708100281d80400407b810c421250431004a81064c1658418a05ca1002912e0400446ba10c421248431004a41002912d8400446b810c401288425605061064c16484310049e10958141041930594106281720400407b610c401260425685021065a1640418a05c610c40125842590500106581638418a05c4100281d70431384a81094e13f84193858c1004f11f0400d44981002912d0400446b61125911e04313849e1095813e8425384f81064e1618400407b410c4c1290425604fc1064c162840164478100351258400a44b2100281d60400446b41156411e0425904f41095813d841930588100101ec8431304a21096413c84196058410c5a1250425684f01065a1608431604921096413b84196058010c421230431004a81094c13b04193057e1004d11d8400d44901002912c0400446b21 5 start last token
          else
            let off := 0xa4a09993908f85807a746c67625c59534e4b4a4746403a35302d29261f1e0d0800
            let start := unpack off 8 (i - 544)
            let last := unpack off 8 (i - 544 + 1)
            kwHintFind 0x15641400425800121093414784199060010f4d13f0425085261064217f0401344fa1004313d0400a4520100111b60449604fc1064017f8401644f61004d13e0400a451e100111b58449644ee1094e1470419385fa1156413b8425044ec109371358424d44fe1064017e040c7455e1004d1398400ac4da1001d15384004c46a100111b5043d304ea1004d1390401044e8100291468400446d21094113a8424dc4d41093513f0401344de1002b1360400446d010f4d13784250c4dc1093513e8419085f01002a1e00400407dc10f4c13a8424d8516109341498419005f61004d1370401044e2100291460400446ce112581378425044e81093513e0400a877e100101f68449604de109411390424d44f61002a1df0400407d8112581378425044e21093513d0419005f41002a1de8400407d6109411380424d44f21064c17c8449644d81094e1460424d05201064e17b8401607801004e1de8455904d81094c1468424d051e100641df04016077e112591350425385161064e17b0455904d4112591340425385141064e17a8455904d010c4213c0431004fe1064c17a0401644ce100291408400446cc10c4213b8431004fc1064c1798401644cc100291400400446ca112591330431004fa1094e1410419385e0100101f50455904cc10c600040431004f8106641778400407d2115641330431004f6100101f40455904cc10c4013d0419305e4100101f38431004f21094c1418419605e210628177040d0070e100591318400d44c81002913284007454c100111b18419685be1125912e8449604bc10c4e13084256050e1094e1428419385bc10628176840d044be10329132840ca07141031d1570401607661004e1d80400d07721001c1e1840048738100101f30449604b610c401300425605041064c16e8400407ca1125912c8449604b410c4e1300425604fa1094e13d8419385b8100341dc0400407c81 6 start last token
    else
      if Nat.blt i 672 then
        if Nat.blt i 608 then
          let off := 0x837d7a776f68655f5c5a534f4f4e4746423f3f3b39352f2b2823231f1c11080300
          let start := unpack off 8 (i - 576)
          let last := unpack off 8 (i - 576 + 1)
          kwHintFind 0x4960570109341698419605ee100581e284013078c1001c1e484496056c1094c1688419605ec1125815a0425305a01065817a84310858210c401630425305961064c17a040134566100291640400745b0100111ba84310858010c401628419305e61004d1590400a458e1001d16b8400446e8112581590431005881065817904496056410c40161842530594106641778419605e0100101f88431005841094c1648419605e2112581568400407de109581580418a05dc100591558400d4558100291570400a0788100111b884253855e1004f1550400a455a100111b80431800141095815484253855010628176840d0454a10329153040ca0716100281e184253854e10f4d14f84250c53c109351518419085f21125814f8425045401093515104496453810c401518425385481064e17884559053810c4015104496053210c4014d8425605481064c16484496452e1125814c043138536109581518425385441064e16104313c52c10c4114c0425385421064e15d84313452a10c4114b84256053e1125814a8431005361095814f0425305401064c15d043d3053010c5a14d04256853a1065a158843d3052e10c5814c84259053810f4d1440431240241094214a0419086081031d15804013450e100431420400a45241001d15484004c46c100111b784496051010c490060419606061064018284016450a1004d1430400a45221001d1540400446dc109361470424d052610640181040134504100111b6844964500109341480419386021 5 start last token
        else
          if Nat.blt i 640 then
            let off := 0x979491908b87867f7d75717164625f5b575452524c4639332e252219130d090300
            let start := unpack off 8 (i - 608)
            let last := unpack off 8 (i - 608 + 1)
            kwHintFind 0x31686141095a1858401687a011258184043100612100581e784013079c112581830424d061210634190840d086c0100421e6843d3060c1095a1838424d06101005a1e60418a45fe1063517d8418ac5ec1062917f0401345f01003517d04007c5ee100111c1043d605e61093417f843d605e61093617e8424d05fc106401810401645e010041179040074602100111c084312401e1004d177840074600100111c0043d345ce10f4c17484312401c1094217604190860610335175040c745dc1004d17404010c5cc100291758400745da1001311c0400446fe1004d1720400446fc112591710449605c61064e1800425385ca1004f1708400a45c6100111be8449645c01094e1720419385de100101fb0401645c0100291710400446f8115641700400407ea10f4c16d0425045b21093516e0419305f01002a1e48400407e81125816b8431005b81094c16e8419605e0100281e50400407e610f4c16704312401a1094016b0419606061064c18204190060a1031c1c8040134598100411668400a45a81001d16f040070796100111bd8424d85a41093416a841900604100411650400745ba100111bd04496058e109341698419906001065818084007079410f4c1628425005aa1064c17f0419005fe1004d161840104588100291698400745b8100111bc8449605801094c1690419605fa1094115f8424dc56e109351630419005f81004115f0400ac5721001d16d84004c46e100111bc0424dc56c1093516284010457a1002b15c0400745b4100111bb8424d85a21093416a8419005f61004115e0400745b2100111bb043d3057a109351620419305f41002a1e3043d3057a1094115e0424d45861064c17c0400a878a100101f9042504574109351610419305f21 5 start last token
          else
            let off := 0x73e1b3566c782e5ab34a74d992a3c582edbb45ea531f365088e181c180
            let start := unpack off 7 (i - 640)
            let last := unpack off 7 (i - 640 + 1)
            kwHintFind 0x496065810c4e19684253866010c4f1958431046581094e19784193868010c4019684253065c10f4d19284250c648109351948419086ae1125819284250464c10935194040c746761001d19904004c614112591910431006521094e1950419386ac1156419104310065010c40190843d30640106281aa840cd870e1004d18f8400dc63c1002919084007466210c40190041938698106281aa04013c63a10c4018f8400d07a41064e1a5840c746741125818c8418a06a6100281e90419306941031c1c704496062a10c4018e0425606541064c1a48449646261125818a043138638109581948425386501064e1a404313c62410c4118a04253864e1064e1a384313462210c4118984256064a112581888431006381095819204253064c1064c1a30431386361064e1a28418a06a41031d19c84013c6201003518c841930688106281a8840c7467010c4018d841930686106281a8040cd46301031d19b84013461c1003518b843100634106581a08418a069e1004d18684313461c10c41188041930684106281a7040c7466c100361e88400487a010c4d18604310461e106581a00431686301065a19f840c7071a1065819f040c7071810c5a18b8431006321065a19e8418a069a1005a1e8843d3062810c5a18b0425686461065a19e043d3062610c5818a8425906441 4 start last token
      else
        if Nat.blt i 704 then
          let off := 0x78d58ed539b15f376ac972d5aad4274078e9b305ca8f1a30588080c100
          let start := unpack off 7 (i - 672)
          let last := unpack off 7 (i - 672 + 1)
          kwHintFind 0x12591af0449606be10c4e1b10425606de1094e1b70419386f6106281bf840ca46c8103281c5040c746e6100581ee8401387b8100341ef0400a07cc112581ae0431006c2109581b68419306f4106281bf0401607b6100281f28449646b4112581ad8431386c2109581b60425386d61064e1bc8401607b41004e1ec8400a07c810c4f1ac8431046b61094e1b50419386f01031d1b90401387b0100281f18431346b010c411ad0425606d01064c1bb8401607ac100281f10449606b010c401b08425606ce1094c1b48419306ec100581ea8401307ae100281f0843d306b610c5a1ae8425686cc1065a1ba8418a06fa1005a1ea0400a07c010f4c1ad0431606b8109641b28419606e8106281be0401907a6100281ef843d306a8109341aa843d346a210f4c1a90400a46a6109431a80424d46a4100431a70400ac69a109351a884496069a109341a984250468c109351a40419306ae10f4c1a2042504686109351a2840cac67e100411a10400ac67a1001d1a584004c616109351a2040cac67c103291a504496067c1094c1a50431006901094c1a48419606ac1125819d0449646701125819c84313c66e10c4119c842538676103361c684013c66c1002919d043104670103361c6040cd071c10c4019a843d30668106281aa8400a466a10c4019a041938682106281aa04013c66610c40198842538664109411970424d46601 5 start last token
        else
          if Nat.blt i 736 then
            let off := 0x9492909085827f7a756f68635f5856514e4b46413f3c392e28221b1917110c0600
            let start := unpack off 8 (i - 704)
            let last := unpack off 8 (i - 704 + 1)
            kwHintFind 0x64c1e70418a079e1034d1e404004880210f4d1d9043124022109421de041934768106431d88418a4774103421e5840c7878e1001f1d08400787f8100111e20424d07761064d1d78400787f6112591d70424d07701034e1e5043d34758109421dd84193475a106431d58400787f410f4d1d404250c74e109351d68418a87841001c200042504754109371d18424d47581064d1d40418ac74c1001e1fc843d30754109361da8424d07761064d1d3841904752106291db8400787f0112581d4042504752109351d58418a87821001c1ff84496474c1094e1db8419607841064e1e0844964748112581d284253876c109341dc0419607801064e1df040d38792112591d184253876a112591d104310075a1094e1d7840d387901001c1ff043100758106591d10400787ee115641d10431007561001c1fe84496473a1094e1cf8419607801064e1df840d3878a115641ce842530740106641de84196077c1034c1e30449607361001c1f78425687241065a1c98418a0728112591c604496071a1094e1c7043d3470a10c49008042508712103421c8040c7871e1004d1c304010c708100291c404007c7061001d1c5040044716112591be0449606fa1094e1bf041938700100581fb0401387ea10f4c1bb8425046ec109351bc8419307041004c1f90400707e8112581ba0431006f21094c1bd041990700106581c08401607e21001c1f98449606e4100281f80449606e0100281f7843d346d0109431b38424d46d8106421c10401307dc100421f58449606d0109411b48424d46d6100581f60401307da112591b28431006d81094e1b6841938702100581f50401387ce115641b284318001610c401b5841990700100641f40401607d21 5 start last token
          else
            let off := 0x32b677d848d181000
            let start := unpack off 6 (i - 736)
            let last := unpack off 6 (i - 736 + 1)
            kwHintFind 0xf4d1fc84250c7f0109351fd040d30800103421ff8449647ee10c401fd0425387f6103581ff040d387fa1004e200843d347c410f4c1f184250c7c2109351f20419307dc106421f6040d087e8100111f80449647be112581f00431007c81094e1f28419607d41064e1f4040d387e610f4d1eb04250c7aa109351ed0419307dc106421f6840d087e4112581eb0425047ae109351ec8419607d61064c1f60449647a610c401ed0425387b6106581f50419387d21034e1f8840c707ec115641e98431007b2106641f38419607d01031c1fa8424d07a41 5 start last token

def sHt7 (i token : Nat) : Nat :=
  if Nat.blt i 512 then
    if Nat.blt i 256 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          if Nat.blt i 32 then
            let off := 0x3ce36d30b6796381e6975944903cd206145144082082041040
            let start := unpack off 6 (i - 0)
            let last := unpack off 6 (i - 0 + 1)
            kwHintFind 0x94c0078401301d01002807e84007028e1093400c0418d007a1002807e04007028c10c4c0050424d002e10340026040c7011010c4c0048424d002c1031c0438431300101093400a8418d007810340025840cd009a1031c04304313000e1031c0428424d00281031c04204253001c1004007404007028a1034c025040cd80921064e0198418d006e1034e024040070288106580170418d00621001c0a18418d00581094e00304004034a1064e0028400a03781064e002040040348100100d1842538006100100d104256000610628002040ca000a100280908400403421095800184004034010358000840c7000210c41000040cd80021064c0000418a00001 4 start last token
          else
            let off := 0x5db762b54a12e3c482fdebd7aedcb76acd8ad529509e325478c161c100
            let start := unpack off 7 (i - 32)
            let last := unpack off 7 (i - 32 + 1)
            kwHintFind 0x3d3000e1031c04c043d300101033402e040c7012e10f4c003840c7012c109400100400d01f610c41004040cd80b01031c04a8400d81e210f4c00404250003e1033402d840c701281003407d043d3000e1094000f040c701261003407c8431300181035802c8400d01f010c4c005840d600b01003407b840d600ae1003407b040d600ac1003407a840d300a81003407a040d300a6100340798400a02021001c0a60400a02001001c0a58400a01fe1001c0a50400a01fc1001c0a48431300121033402b840c701241004007804313000e1033402b040c70122100400778431000121033402a040c701201004007704310000e10334029840c7011e100400768424d00381031c04684007029010c4c00504253002610340028840c70118100400760431300121094c009040c70116100400758431300101063401f840d3009a10340028040c701141004007504313000e1031c0448401001d2109580088431300181093400d840d30098103340288431300161093400d0418d007c1034c025840cd00a01094c0080424d00321 4 start last token
        else
          if Nat.blt i 96 then
            let off := 0x488b05fbc74ddab162c58b162bd6ac54a53254274e182a4c80e1420180
            let start := unpack off 7 (i - 64)
            let last := unpack off 7 (i - 64 + 1)
            kwHintFind 0xc4c00704010020e1001c0aa04310001c100400830400d02141001c0a9840d3401a1031d016040cd80c21031c04f8400d8208103580308400d020a10c40006840c7013c1004008184313801a1094e00884316001a1093400e040c7013a1001c0a8842500040100340810401002021001c0a80401002001004007f84007029e1004007f04253001c1004007e84007029c1004007e043d300161094c011840d300ba1034002f043d3001610940012040d300b61034002e042500044109400108401001f61002808104007029a10341005040cd40181031d015840d040121031d015040d0401010335005840c7405210341003840c7405010f4c00404253003a1033402f040c7013810f4c003840c7013610c410050418a401a1033602c840c7013410036079043d300101033402e840c701321 4 start last token
          else
            let off := 0x5daf52a509b264438501eb964c17274884f9e3660a1120406091214100
            let start := unpack off 7 (i - 96)
            let last := unpack off 7 (i - 96 + 1)
            kwHintFind 0x250003e10628022840d000d810334037840c701561003409004250003c1031c0550400d023e10c4c009040cd00d21031c05484010023610334034040c701501004008d0431000241031c0538401002321003408e0431000221094c01184250004810628021840d000ce10328037840c7014c109400110418a0084109400108401302281001c0ae840ca40261031d0180400d40201003408c040ca40241031d01784010401c100350078400d022e1001d0128400702b8103360330400d8218103360328400d82161094c00e84250003e10628020840cd00ce10328036040c7014a1003408b04250003c1031c0520400d022a10329008840c7405c1001c0ad8425000401003408a0418a00801034c033040ca00d610034089840d300ca103280350400d02241034c032040ca00d2100340888400702b41034c031840ca00d01003408804313002010c40007840130214100340868400702b010c4c00784016020e1001c0ab84310001e1004c0830400d021a1001c0ab040cd00c8100400848400702aa103340318401002101 4 start last token
      else
        if Nat.blt i 192 then
          if Nat.blt i 160 then
            let off := 0x54a952a509d364447ef1a315aa13234078f1d3868d162a4470b1220180
            let start := unpack off 7 (i - 128)
            let last := unpack off 7 (i - 128 + 1)
            kwHintFind 0xf4c00d0425000461034c03b040d000ee1031c05c84010025410f4c00c040d0402e1033500d840c7406c1003500c8400d02521034100b040c7406a1001d0130400702ca1034100a840cd40341031d01a0400d403010034094040d040281031d0198400702c810c4100b8419040281062900e040cd80ea1031e024040c70170100360918400781ce10f4c00a840cd00ee1031c05b84310402a1033603a040c7016c10036091043d3002a1094000e840cd00ec1031c05a8400d024e1062802304010024810c4e00d840d380ea100340930431300341035803a0400d024a1034e0398400702c610c4e00c8431300301034c0390400702c410c4c00b040cd00e61031c05a0400702c21031c05984310002c10334039040c701641001c0b00431000281031c0588400702be10636020040cd80e21031c057040c740621001c0af040d300e210c4100984193402210336035840c7015a1003608f040cd80d41031c0560400d823a1 5 start last token
          else
            let off := 0x488d09f3b74d99b360c17af5cb54a6448501f3a6cb96263860c1214180
            let start := unpack off 7 (i - 160)
            let last := unpack off 7 (i - 160 + 1)
            kwHintFind 0x32a0400400a82701093500f840ca80fe1031c0630400a826e1093500e840ca80fc1031c0628400a826c1034c041040c780921031c062040d0010210940012040d600fe103400400400a028010940011840d300fc1002809f840d600f81034003e8400a027c10940011040d300f41034003c8424d00421004009a8400a02761001c0b50425000421004c0980400702d21093401084010025c1002809d8400702d0100340998400d02641031c061840ca00fa100340988425000401003409804250003c1032803e040c7018410034097840c70182109340100400d025c1002809a8424d003c1032803d040c70180100340968400a02681032803c840c7017e1034300e040c7406e1001c0b38418d808c1033603c040c7017610036095840d600f0100340960431000381031c05d0400702cc1 4 start last token
        else
          if Nat.blt i 224 then
            let off := 0x5cb35a9d09b2a23e70d18af58ad5aa509509f3a70d19284c80b0a0c180
            let start := unpack off 7 (i - 192)
            let last := unpack off 7 (i - 192 + 1)
            kwHintFind 0xc4c015040d60124100400b9043130050103580488401002e210c40015040d30120100400b80431000501034c0478401002de1094e0190424d00701034e0470425380621093401b840d3811a10c4c0158425300601093401b040d30110103340460401002dc10c4c01504253005e1093401a840d3010e103340458401002da10c4c0148424d00681063401f840d3010c103340450401002d810c4c014040d3010a103340448401002d6109580170424d00661034c04204250004e100340b48424d004e100340b40400a02d410c4e01304310004c109400138400d02ba10c4c0128401602a8100400ab84310004a1004c0a98401002ac100340ac04250004e100340a6840100298100280a8040100296100400a50400a029e100400a484253004a1093401304013028a100400a38400a029c100400a3040ca81041031e025040c701901034100f840ca40481031d01d8400a4044100280a1040d0403c1031d01d0400d4040100290108400a02821001d013840ca81021031c063840cd403a10329011840c740721 4 start last token
          else
            let off := 0x57ad529519d324c88f1a14074d9ab462bd5aa4e9109f3860a101a28280
            let start := unpack off 7 (i - 224)
            let last := unpack off 7 (i - 224 + 1)
            kwHintFind 0x18a008e1033405c84010030c10c4e01a840d381681035805984310006a1034c0590400d030610c40019840d3016210636022040d00160103360578431000641034005704310006210c410180418a4064103280568400d8300103280560400d82fe1094c01c84250007610628022840d0014a103280558400d03041094001d040d00148103280550400d030210628022040cd014c10c4c017840ca0152100400be840ca0150100400be04310005e103280538401002f6100340bf04310005c1034c051840cd8144100360bd04310005a103580508401002f210c4e0168424d00701034e050040d3013e100360bc0431000581035804f0401002ee10c4e01604253805c1093401b840d3813a10c410158418a405a1034c04d0400d82e810f4c0148425300721034c04c840d0013810f4c014040d301301034004d8431040521034c04a8400d82e610f4c0148425000761034c04a040d0012e100340bb043d300501094001d040d301261034004b0400d02ea1 4 start last token
    else
      if Nat.blt i 384 then
        if Nat.blt i 320 then
          if Nat.blt i 288 then
            let off := 0x58b15ea4f9b2e3c586f9db764bd6ac54a5323447cf1a324c88e1820280
            let start := unpack off 7 (i - 256)
            let last := unpack off 7 (i - 256 + 1)
            kwHintFind 0x400cb84310407e1034c0688400d832810f4c01f84190008a1034c068040d001aa100340cb04193008810628023840cd01b0100400ca843d3007c10640021840d3019810340066840ca01b0100400c9843d3007a10640021040d040781033501f040ca407e1003501e8400d032410f4c01e040cd019a1032806a84310407810336065840ca01a2100360c7843d3007810640020840cd0198103280680400d03221064c0200418a008c100400c804313007c1035806584313007a10340064040ca8188103340638424d40761034c0630400a831c1093501c840d0018a1002a0c6840d001861094001d040d60184100340c5840d301821093401d040d30180100340c50400a03181034005f843d30070109320010418d808e1034c05f040cd817a100360c48431000701034e05e043d3006e1034c05d8400d831010c4001b840d3817410c4301b0418a40701034205c0400d830a10c4101a040d3016c100360c2043d300681094001c840d3016a1034005b8400d030e1 4 start last token
          else
            let off := 0x4380f9d386eddab25cb562a50a12a34274e192c5078b14203840404080
            let start := unpack off 7 (i - 288)
            let last := unpack off 7 (i - 288 + 1)
            kwHintFind 0x25600ae1064c0320418a00e61095802b0419300c61094c02a0418a00e4100340d70400403b21094c0298400d035a10934025040ca0176100360d5840cd0172100340d60400403b010c40024040d301621032805d0400403ae1094002504010035410940025040ca015c1094c024840cd014c10940025040ca013e100360d4042530092100340d4840ca013c100400d38424d00901034c042040cd011a1032804e840d3408c10935022840d001ca1002a0cf840d301c21033606f8400d833c1034c06f0400d833a10335020840ca40861031d0228400a4084100280ce0424d40821032a06e840c701ca1002a0cd840d0408010940021840d301ba10940021040cd81b81031c06f0400d83321035806e0400d0334106280238418a008c1 4 start last token
        else
          if Nat.blt i 352 then
            let off := 0x60bf72cd5a33e7cc951e2c37ee9b335eb5526488509f3a6cc141e24280
            let start := unpack off 7 (i - 320)
            let last := unpack off 7 (i - 320 + 1)
            kwHintFind 0x340df840cd01b0100340df0400403b61064c0388418a00f0100100ed043d300a41094c02f8425000c010640038043d300a01094c02d8425000ba10640037840ca01b0100400dd84250409e10935029040ca819410941027040ca819210f4c0278424d00c01032806b843d3009c1032806b043d3009a1032806a84310409e1093602d040ca01a8100360d9043d3009e1093402f8419000dc103280698400d037410f4c0270419000da103280690400d037210c41026840ca01a2100360d8843d3009a10640036040ca01a0100340dc0431300a41095802d0431380a21094e02c8419380d610c4c0280425600b01064c0350400d036e1094e02b8419380d21095802b0419300d0100340db0425300aa100340da8425300a8100340da0425300a6100340d984313009c1032806784010036010c400270424d00aa1032806704010035e10f4c0258425300b81094002e8418a00ee10328066843d300961094c02d8425000bc106400338418a00ec103280660431300981095802c8419300cc1062803a8431300961095802c0419300ca1062803a040ca01961 4 start last token
          else
            let off := 0x407cf1cb76acd9b366cd9325cb13a4447ce9c3664b94223c68a1014100
            let start := unpack off 7 (i - 352)
            let last := unpack off 7 (i - 352 + 1)
            kwHintFind 0x9340320400d039a109340318400d039810936031040ca01b2100360e48425600c4100340e58425600c2100340e50425600c21062803c0400403b810f4d02d0425080be10642041840c740c41125802d0425000c010f4d02c0425080b61064203f8419001041031d0308449600b01094002f0419600fc1125802c0425000ba1125802c0425000b810640040043d340ac1064203e0449600ac1125802b0449600ac1064003e843d300aa100280e4043d300aa1064003d8400a038e10f4c0298419300f2100280e3043d300a6100280e2843d300a6100280e2043d300a61064003d0400a03861094c02a8400d03841094c02a0424d00ae100340e08425300a61093402b0400d03801031c06c8400d837a1 4 start last token
      else
        if Nat.blt i 448 then
          if Nat.blt i 416 then
            let off := 0x38db6db5cb2cafb699a48df7dc71b69855341041034b184080
            let start := unpack off 6 (i - 384)
            let last := unpack off 6 (i - 384 + 1)
            kwHintFind 0x125803a0425000ee1064003c8425300e4109340398400403ba106350370418a40e01031e06d8418d40da1031e06d0424d40dc1062a041840c701cc1002a0e90424d40d81031c0728400a83a21094003804193010610640041043d300d4109400378419300fe100280ea043d300d01064c03e0400a03a61064003d8419000f410940036840c701c8109340368418a00f61031c0718424d00d2100340e78424d00d0100340e70400a03a01064e0408419001041031d038843d300ca1064c040043d300ca109400338419600fc1064c03f840c701ba10f4c0318419300fa10f4c0318419300f81064c03c8419000f41 4 start last token
          else
            let off := 0x69cd971dfb75a8cd931203c6cc57294474c95223860b16243050a14280
            let start := unpack off 7 (i - 416)
            let last := unpack off 7 (i - 416 + 1)
            kwHintFind 0x190015c1062805d8400d83e2100340f904310011a1062805d04310c1181094204d04190815a100360f70431041141094c04a841900158100360f6843d301141094c04a042500132106400558400d03e010f4c0448425301261094004c041900154100340f78431381161094e049041938152100400f504313011210958048841930150100400f48431001161094c04804193014e100400f40400d03d810c4004484253011e100400f38400d03d61064c0530418a01721032806c0401003cc10c410440425301341062805c040ca411c1031d0500400d83c610f4c04304253012e1094004c8418a016e1032806a843d3010a1094c04b04250013010c4104304253012a1062805b040ca01a2100360f1043d3010c1094c04a042500138106400528418a016a103280680400d03ca10f4c0428425301261094004d841900148100340f204313010e109580490418a0168100400f084313010a109580488418a0166100400f004310010e1094c0480418a0164100400ef84310010a1094c0478401003bc10c400420418a01621064003d8418a00fa100280eb0419000f41062803e0400a03aa1064003c843d340e81094203b0419080fc1031d03c04004834c1 4 start last token
        else
          if Nat.blt i 480 then
            let off := 0x5cb55ea509f365c889122447ce9bb462b54a64678c1524344081014100
            let start := unpack off 7 (i - 448)
            let last := unpack off 7 (i - 448 + 1)
            kwHintFind 0x94e05084010041c1094c0518418a017c100361060425601441062805e8400d041a10c400500425601421062805e0401004161093404f84253013e1003610504253813c1004010484253013e1062805d8400d841010c4004e84256013c1062805d04010040e10c4104a8424dc128106360630418d01901031d0518400a840a10f4c04a8424d41381064c0628400a840810f4c04a8424d41321002a101843d3012a1093504b8400a840410640062040c7414410028103043d3412210942049841908184100341000449601221094004d841960182100340ff8449601221094004c0400d03fc1125804884250012c100340fe843d3011e10c480000424d01361064c05f8400d03f8109410480424d41241093404d040c74142100340fd8400a83ec10f4c0478424d0130100340fd043d3011e1093404b0400d03f2109410478424d41221093404a8400d03f01002a0fa843d3011e10934049841900180100340fb8400a0402106400580418a017c100360f984193015e1062805e8400d03e810c400470418a01781 4 start last token
          else
            let off := 0x478d1a0be78e9cb468c57af5eb96ac50a121f365ca0f1a30403060c100
            let start := unpack off 7 (i - 480)
            let last := unpack off 7 (i - 480 + 1)
            kwHintFind 0x24d017610c4105b0424dc16a10636062840c7417c1002a110043d3016c1093505b8400a843e1031d05e8400a044210f4d059841908182112580598425041641093505a0424d01701031d05e0400a843a109350598424d016c1002a10e04190017e1002810f0424d0160109340570418d019010c400560424d4156106400630400a843610f4c0540425001541064c0610400d0432109410538424d4152109340568400d04301002a10a8424d4150109340560400d042e1002a10a0424d0154106400600400d042c1002810d04190818e10634064040c741601093505284193018a10640063040c701ca1002a1098419001881031d057841938186109400520419601821064c0610400d04221093405204193017e106400600400d0420100281090424d01461094c0518400d841e1 4 start last token
  else
    if Nat.blt i 768 then
      if Nat.blt i 640 then
        if Nat.blt i 576 then
          if Nat.blt i 544 then
            let off := 0x52a54a6c88b0a03e74dda2f54a52a34280e98264c80d18282810204080
            let start := unpack off 7 (i - 512)
            let last := unpack off 7 (i - 512 + 1)
            kwHintFind 0xc4106a0424dc1a610336073040c781c41002a11b0431041a210937068040cd81ca1031e0708400a846a10f4c06a0424d41ae1002a11a043d301a21093506a8400a84661031e0700400a04701031e06f8400a046e10f4d0678425081a4103420720400d0462112580678425001ac10034118043d3019c1093406b0400d045e109410670424d419e1093406a0400d045c1002a116043d3019c10934069040d001c6100341168400a046410934068843d3419610942066040d081ba1031e06e04496019610940066840c701bc100361150400d045610c410650419301a810036113843d301941064c0698419001ae1034006d8400d045210f4c0648419301a41064006b040d001b4100341140431301921065806784010044c10c4006484193019c100401128418a0190106290618418a018e106350600418a4184106280630400a04481001e1118418d417e106290608418a018a1001e1110424d017c1 4 start last token
          else
            let off := 0x4484fdeba6ed192e5aa94284888f9b30548901e3868d14203030408000
            let start := unpack off 7 (i - 544)
            let last := unpack off 7 (i - 544 + 1)
            kwHintFind 0xc4007404193021410958078041930212100100f08431301d0106580838425601de1064c0840400403c01094c0770400d035c100100ef8425301da100340d68400403bc10c4007404193020c103400c3040ca0310100580d58400d0358100280d5040ca02f0100580d40400d0352103280bb84016034e103420b2040ca02ce10043073840044288106360920400d834c1063409504016034c100100ec0431001ce1034c0af840ca02cc100100eb840d302b6103280af04004428610934073840cd0290103280a88418d41c6106290720418a01cc1001e11e0418a01ca109340710424d01c21093406f0424d41b6103400730400a84761094006d040d301c81093406d040d001c61034c071040cd81c01003611d0424d01b21064c06c8400d84721 4 start last token
        else
          if Nat.blt i 608 then
            let off := 0x61bf6ea519f2e3417ae5ab25cb15244278d182a50a111c3468c1828300
            let start := unpack off 7 (i - 576)
            let last := unpack off 7 (i - 576 + 1)
            kwHintFind 0xca032a100340dd8431381d81094e07904193823c100100f70431301d41095807884193023a103280ca040160362100340db8400403da10c40075841930238100100f60431001d2100100f58431381d61094e078041938236100100f50431301d210958077841930234100340db0400403d210c400758425301dc1064c08c8400d0368100100f40431001d21094c0768400d0366100100f38418a0254103280c98400a0376100100f3041900230106280948400a41d8100110b704190022e100290758400442da10628094040ca0324100290750400442d8100290748400442d61094c07d8419002281094c07d04190022c10628093840ca0322100280dc0400403ca1094c07c84190022a100100f20425381f01064e0898418a024c1095807b841930224106280928400a036e1094e07b0419382221095807a841930220100280db04193021e1094c07a04013035c100280da0425301e61004c0d68400a03661064c08704193021a10628092040ca032010958079041930218106280918400403c61095807884193021610628091040ca031e100280d88400403c41 4 start last token
          else
            let off := 0x54a1324468905fbf7ef1cb660b5528487ce193264c992e5498f1828200
            let start := unpack off 7 (i - 608)
            let last := unpack off 7 (i - 608 + 1)
            kwHintFind 0x6400998401341e01002907b0400442e4106400990401341de1002907a8400442e210f4d0778425081f210642097840040400112580778400403fe112580778400403fc11258077841900262100100fe8425001f61064c0980401041dc1002907a0400442e0100410768400a41e6100110b7843d301da100280e30400403f8109410770424d41e01031d0818400a8382100120d38400403f610f4c0768400a038a100100fd043d301da100280e20400403f21093407d84190025c109410768424d41de1002a0e00400403f010f4c0768424d01f2106400968400a0386100100fb8425301e81093407b0401603821094c0798424d01ea100580e00431001e0100100fb0431001de100100fa840d0032a100340df0418a0258103340c98400a037c100100f90418a0256103400c80400403e21064e0908400a037810f4c0750425301f410640090040ca032c1004c0dc0400403e010f4c0748425301f21064008f8400403de1 4 start last token
      else
        if Nat.blt i 704 then
          if Nat.blt i 672 then
            let off := 0x4d97223c6870603d76e1b3360ad4a74c9511f3c74c951e305070a08080
            let start := unpack off 7 (i - 640)
            let last := unpack off 7 (i - 640 + 1)
            kwHintFind 0x25041fc10935080043d301fc1093408104190025c10c4008084310020010f4c07e0425302041064008a0431001fa1064c0850431001f810c4e07e8425382021064e0838431301f8109580800431001fa1094c07f84193020c10c4007e0425301fc106340a10401041f4100110bb0418d02821004107c8400442ea10f4d07b8419082801031d082840048352100101030449601ee1065809f843d341ea1064209f0449601ea1064009e843d301e61004c0e284010038c10f4c079840130386100400e20419002781064009d8419002741004d0790400a41f0100110ba0419002721004d0788400a41ee100110b9843d341e21094207d04190826e1031d082040048350100101028449601e21065809b0400404081125807884004040611258078841900270100101010424d01f61064009a8424d01f21064009a0400404021093407b0424d01ea1 4 start last token
          else
            let off := 0x38d32c2dae99a38a286181f75a6154d034b2cb2ca247103040
            let start := unpack off 6 (i - 672)
            let last := unpack off 6 (i - 672 + 1)
            kwHintFind 0x9360870424d022e1001d08c8400442f6109350848400a839a109350840400a83981093408a84190025a1001010804250420c109350838424d0228106400970424d02221004c0e684007039e109340880401303981001c0e704253021c1094c08684310021210c4008404310020e1094c085040134208100290828400442f01004d0818400442ee109580820400d0394100101050425382061001010484256020a106280960400a0394109580820418a02561001010404256020610010103840d0032e103280cb8424d02041064009a843d3420010942081041908260112580800425041fe10935080843d301fc1 4 start last token
        else
          if Nat.blt i 736 then
            let off := 0x67cf82ed8a7426ca8f09f3a6ed9ab45ca53a03864b9628384870604000
            let start := unpack off 7 (i - 704)
            let last := unpack off 7 (i - 704 + 1)
            kwHintFind 0x3d3023a1094009004193026e1031c0cf8401303a2100280ea0400404361093408f8419002681001010d043d302341094008f84193025e100280e98400404321094108c8424d42361002a0e78400483541001010c0424d42341002a0e704004042e1093408f84190025a1001010b0431002361094c08e04004042a10c4008d0400a03a01001010a0418d02841031c0ce0400d422c1001d090040044304106340a08400d422a1001d08f84004430210f4c08904196027e1064c0a00400703a810f4c08804193027c1001c0e984190027a1064009e0419002761094008c041900274100410860400a42261001d08f0400443001064009c8401042161002908904007423a100110bf843d302161064c09c043d302161094008b04196026c1064c09b840c703361001c0e8840040426109360878424d022e1001d08e0400442fc1093408a841900268100101090424d02281064009a8424d0222109340880400703a01094008b841900266100410848400a42221001d08d8400442fa1064009904010421010029088040074234100110be043d302101064c098843d302101094008a84193025e100101088425002281064c09804253021e1 4 start last token
          else
            let off := 0x488f0603f76e5bb360bd72d58ad4a64a8911f305488a0c101820408080
            let start := unpack off 7 (i - 736)
            let last := unpack off 7 (i - 736 + 1)
            kwHintFind 0xc4c099043130264106340a084013425e1003509884007427c100110c584190027a106290998418a8278106280a084010425a100110c50418a42621001e0eb0418d425c106290980418d425a106290978400783aa100101120418a027c100580ea8401003ac1064009e041900276109340998424d0264109340988424d02601064009a8424d025e1064009a040040446100101110401342561002909604004431010c4009404010424e100110c3843d3424a10f4c09304190827e10329095040c74258100120d60400404421004d0920400a4254100110c3042508252100430918400a424c100110c2843d342441094209384190826c10335092040c74256100120d584004044010940094040134244100290928400443081125809104004043e100110c184004043c1001010e8400404381 4 start last token
    else
      if Nat.blt i 896 then
        if Nat.blt i 832 then
          if Nat.blt i 800 then
            let off := 0x4586fdeba6ed59b15eb56294e911203c70d993264b1426448090a04000
            let start := unpack off 7 (i - 768)
            let last := unpack off 7 (i - 768 + 1)
            kwHintFind 0xcd8320100360ed040cd0326100580ed0400a03b61001c0ee043100290106280b3043d3028c1094c0a68419002ba106400ae0418a02ca1031d0a90419302b6106280b20419382b4106280b18419302b21031c0cc0418a02c41004c0ec84310028e1064c0ac04310028c10c4e0a38425382981064e0ab84313028c109580a584310028e1094c0a50419302ac10c400a30425302921064c0aa8418a02c210c4c0a28419602a8106280b00400d03b2106280af84310028a1064c0a9843d30288103360c30400d83b010c400a20401383ae10c400a1842538286109340a204313027210c4c09c84252400c106340a104013426e1003509c040074280100110c70424f40061004109b04007427e100110c68418a827a106280a0840104268100110c60418a027c1 4 start last token
          else
            let off := 0x2baaaa679e79a69249217df75d6db6d855340f34c2871850c0
            let start := unpack off 6 (i - 800)
            let last := unpack off 6 (i - 800 + 1)
            kwHintFind 0x25302b2109340ad0431002ae1094c0ac0431382a410c400a9040cd0330106420ad8418a02ce100430a88431002a2106280b3040cd832e100360ee04250429e109350a804313829c1094e0a80419382a810c400a704253029e1064c0a98424d029a106400b5043d34296109420a68419082d2112580a5842504294109350a6043d30292109410a48424d429610f4c0a48424d029a106400b404310029810c400a5840cd832a100360ed8419082bc106280b384010c2901 3 start last token
        else
          if Nat.blt i 864 then
            let off := 0x4e9105ebb6cc56284c911a14074e9a3054911224478d1624306080c100
            let start := unpack off 7 (i - 832)
            let last := unpack off 7 (i - 832 + 1)
            kwHintFind 0xc4e0b70425382e81064e0c00418a030a1004e0f18400a03dc10c4c0b60425602e61064c0bf8418a0308103280ca0401603c4100280f68431002da1064c0bf0418a0306100280f60431002d6100280f58431382da1094e0b90419382fa1004e0f08400a03d410c4c0b58425602e21064c0be0401603c0100280f48431002da1094c0b80419302f61004c0ef8400a03d010c400b58425302de1004c0ef0400a03ce106350b40418a42d2109340b48419002d410c400b38424d02ce100430b3043d302c6109420b284010c2c2100290b18424d02ca100410b00400a42c4109340b20401042be109410b00424d42c21002a0ee8425382c4109340b18401383ba109340af0424d02ba106400b50425002ba1064c0b48425042ac109350ab8424d02ba106400b40425002b8100410aa8400a42b4109340ae040ca42b2109350aa8424d02b6109410a98424d42a81 4 start last token
          else
            let off := 0x77dfbb66bc982dd8ad4a7cd91160be6ecd82b509109e325ca921e20180
            let start := unpack off 7 (i - 864)
            let last := unpack off 7 (i - 864 + 1)
            kwHintFind 0x3d3430810f4c0c284250830e106420c6840c743121004c11004010843e1002811084013043c1094e0c184013843a1005810e043d302fe109400c104196031a1064c0c7040c7033e1004c109840070436109340c08419003181004010904007043410f4c0be0425003021064c0c58401304221001c10c8425042f6109350be840070430109350be04007042e109340c08419003141004010804007042c10c400be8425302fc1001c10a8431002f81001c10a0425602f4106280c4840160418100341068400a041e1094e0bc840138416100281070425602f0106280c4040160410100281050425382ee1004e1038400a041210f4d0b98425082ec106420c7040c742f41004c102840108404100281030449602e6106580c68401604061004c1020424d02ea106400c604013040210f4d0b88425082ea106420c5840130400100420fe8449602e2100580ff0401303fe109410b80424d42e41031d0bc8401303f610f4c0b78401303f4100400fe0425042de109350b88401303f010f4c0b78424d02ea106400c50401303ee100400fc8431002e4100580fb0431002e2100580fa8418a0312100580f98400d03e8106280c40401603e2100340f9043d302d81094c0bb041900304106280c3840ca032c1004c0f28400a03e010f4c0b58425302ea106400c08401303c8100280f78418a030c103280ca8400d03cc1 5 start last token
      else
        if Nat.blt i 960 then
          if Nat.blt i 928 then
            let off := 0x55a53e64a8f09f3c76e5bb66ad17ab50a13a74e80e192a3c60a0e10080
            let start := unpack off 7 (i - 896)
            let last := unpack off 7 (i - 896 + 1)
            kwHintFind 0x3d3035a1064c0e184190038c1094c0d70419603821034c0e684253035a106580e0040d30398109580d40400704141094e0d38419383541001c104842560352106280d6040ca037c100340f30400a03e4109580d40418a0356100280f8840070410109580d384007040e100280ee040cd0376100280ed8418a034c100280ed041938346106580d18419603461094e0d0041938342106280d1040ca0348100280de0424f4008106340ce040104336100110cf840134332100290cd04004433a1094e0cc043d34328109420cb040d0833e1031e0cf04013046a100421198400a046e10c400c9040cd0338100410c884007432c1031e0cd0400784561001c11b840134320100290c984007432a100110cb843d3431e109420c8840d083361031e0cc8400784541001c11a8425003241004d0c7840074328112580c78400704661031c0ce840160454100341158418d4314106290c5840130448109340c5841900318100581118401304441 4 start last token
          else
            let off := 0x56a94a7cd97221407ae9d3460b962a50991a13e70c95223c6081018180
            let start := unpack off 7 (i - 928)
            let last := unpack off 7 (i - 928 + 1)
            kwHintFind 0x12580e004190038c112580e004190038a112580e0041900388103400eb0419043741001e1148419043721001e11404007437e1001c11c04004439610f4d0db840d083a8100290dd84007437c1001c11b84004439410f4d0db040d083a610f4c0da84193038e106400e4043d303661064c0e184190038a10f4d0d9042508374103420e904007437a1001c11b04004439210f4d0d8842508370103420e884007046a1064d0d904007844e112580d9040070468112580d8840070466109340dc840070464109340db040d303a010f4d0d80425083721001c1188419343601001e1130449603601001c11804190435e106290da84007844a10f4c0d78418a03901001c11784250435e109350d80418a83841001c117043d3035e109340dc8418a038e1001c11684253036a106580e10425383681064e0e0840d3839e1094c0d98424d036c106580e0040d3039c10c400d8040070458106580de8418d037e1001011c843d3035a1064c0e204190038a1 4 start last token
        else
          if Nat.blt i 992 then
            let off := 0x55a3321be74d592e56a11a03a74d9b366cc17284878e1c305070e14180
            let start := unpack off 7 (i - 960)
            let last := unpack off 7 (i - 960 + 1)
            kwHintFind 0x31003d21094c0f58419603ea1034c10a04193040c1031c1108400743e81001c11b84004441a10f4d0f10425083ca1064c10284190840810342109840c704401001d0f984007046a100111060449603c4106581010419304061031c10f840070466109340f204193040210340109040c7043c10f4d0f00425083c81064c1000419083fe103421088449603c0106580fe8419303fc109410ef8424d43c21064c0fd84004441610f4c0ef0419303f2106400fd0425043bc109350f00419303f010f4c0ef0424d03c81064c0fb8419003f8103401080431003c2106580fb040c7043a10c400f00419603ea1031c10e0425303b21031c0ee8418a03b0103280ed8400d03cc106280eb8424f400a103410e904004847610f4c0e80418a03a610f4c0e70418a03a61034c0ea84004047810f4c0e6040d303ac10f4c0e6040d303aa1064d0e48418a43961001e11c843d34384106420e3844960384106400e4043d34380106420e1840d083aa1 5 start last token
          else
            if Nat.blt i 1024 then
              let off := 0x70dba73e0bd6abd3a33a6c98b09f3d78e1ab25ead3a54670c121a24200
              let start := unpack off 7 (i - 992)
              let last := unpack off 7 (i - 992 + 1)
              kwHintFind 0xf4c1170418d445e10629118043d34458109341188419084641004211e04496045810934118043d3444e10942114840d3046c1034211a040ca04701004211d84007847410934114040d3046410f4d1130425084501034c118840d08460109411128424d444c1034c117043d3044a10934114040d3045a1034011784310044c10358116043d344381064210f040d084441125810e04310042e1063510b0418a443210340112043d304281093410c8419004341034c1118418d442010629108840d004481093410884190042410358111040d3044610f4c107043d3041210c410fc0418dc3ee10629100040cd844810f4c0fc0418d43f8106290ff843d303f0106350fd0418a43fc10f4c0fc0418d43f2106290fe843d343ea10934100041908402103421118449603ea109540008424d03fe103581110449603ea109340ff0449603ea109340fe843d343da10f4c0f70425083e01064c1028419084061034210d84004441e10f4c0f58424d03de1064c100840d0043410f4d0f4843d303d4109420f7841930400106420ff040d08432109430f40424d43d4106420fd840d08430100111070425043ce109350f48419303f01034010b843d303ce109340f78419303ee106400fd040d0042c10c400f50425383d81064e0fb040d3842a1 4 start last token
            else
              let off := 0x118
              let start := unpack off 3 (i - 1024)
              let last := unpack off 3 (i - 1024 + 1)
              kwHintFind 0x4c11e04310445c106371168418a44621 3 start last token

def sHt6 (i token : Nat) : Nat :=
  if Nat.blt i 288 then
    if Nat.blt i 128 then
      if Nat.blt i 64 then
        if Nat.blt i 32 then
          let off := 0x2792281e75c71c6995d651249240e38d30a247185103080000
          let start := unpack off 6 (i - 0)
          let last := unpack off 6 (i - 0 + 1)
          kwHintFind 0xca00101031c00c0400a004a1031c00b8400a004810328003840c7002c1031c00a04007005210340003040d0000a10334003040c700261031c009040cd000a1031c008840c700201031c0078400d00461031c0070400d0044100400108400700501003401084007004e10340001840d0000410334001840c7001a1031c006040cd00041031c005840c700141001001a8400700781001001a0400400661004c0000401000021 3 start last token
        else
          let off := 0x2181f7dd6d96175944d141040e30c30c2ca2481c71440c3040
          let start := unpack off 6 (i - 32)
          let last := unpack off 6 (i - 32 + 1)
          kwHintFind 0xd000341034000c840cd00321032800d040d0003010028018040d0002e10028017840cd002c1034200a840d08028103400098400d005c10340009040d0002210034016840d00020103280078400d0058103280070400d005610340006840d0001810340005840d000141002801504010004e10034014040d00010103340038400d004c1001c0150400a004c1 3 start last token
      else
        if Nat.blt i 96 then
          let off := 0x2281e75c6996175d75955134913ce34b2082061861040c3000
          let start := unpack off 6 (i - 64)
          let last := unpack off 6 (i - 64 + 1)
          kwHintFind 0xc400020418d001210c4000104190000e10c4000104310000410c400010418d001010940002042500006109400010400a00701002801b8400a006c10940002042500006109400010424d00081032800e040ca00361032800d0425000061062800304250000410628002840ca003210340008040ca00281033400f0400a00641033400e840ca003a1031c00f0400a00621 3 start last token
        else
          let off := 0x15a4e739ce73941ee735ac5a506314a40842108420
          let start := unpack off 5 (i - 96)
          let last := unpack off 5 (i - 96 + 1)
          kwHintFind 0x18d00101063400384310000a10c400028418d000e1094000304250000a1001001e8418d0012106340040418a00121031c010040c7003e1031c00f0400a00761002801d0400a0072106400038418d00101031c00e8431000081 3 start last token
    else
      if Nat.blt i 192 then
        if Nat.blt i 160 then
          let off := 0x32c70bedb2aa689e692179c69859551138c288183081000000
          let start := unpack off 6 (i - 128)
          let last := unpack off 6 (i - 128 + 1)
          kwHintFind 0x2a0258400d00941062800a0431000161064000b043100014109350068400a808e10c4000584310001410c40005843100014109350058400a808c10c400058418d0030100280248431000141063400b8400a0090109400060400d008a109400050400d0088109340060400d0086109340050400d00841062800a8418a00281094000684190001e10034020842500018106400070400d0080109400058400d007e109400050400d007c109400068418a0026109400060418a0024109400058418a00221032800d042500014106280080418d00121 3 start last token
        else
          let off := 0x29a689e69648e07dd6996585d75d755449038d28a1840c2040
          let start := unpack off 6 (i - 160)
          let last := unpack off 6 (i - 160 + 1)
          kwHintFind 0xa80bc1002802f8424d002a1002a02e8424d00281003402e0424d40261031d00a8400a80b410c400088424d40221002a02c8431000221063400b0400a00b6109400090424d0024109340080424d401e1002a02b0400a80aa1063400c0400a00b01063400b8400a00ae109400070400d00a6100340290424d001c100340288400a00a81064000b0418d00301031c00f0400a00a01063400b8400a009e1002a0268400a009c100340260418a002a1 4 start last token
      else
        if Nat.blt i 224 then
          let off := 0x2aa689e79a59238a181e6d859344f38c2ca2492471451430c0
          let start := unpack off 6 (i - 192)
          let last := unpack off 6 (i - 192 + 1)
          kwHintFind 0x280388400a80dc1063400e840cd00401033400f8400a80da1003403604310003810c4000d8431000341093500e0400a80d010c4000e040cd0040100280358431000361033400f8400a00d41093500d0400a80ce10c4000d040cd003c10028034842500036100340330424d00361003403284310003210c4000c840cd003a1094000c8419000381064000d8418a40301001e0320418a402c1001e0318418d002e100280308418a002e100280300400700c41 3 start last token
        else
          if Nat.blt i 256 then
            let off := 0x218618207dd6db6db6da6585d655344f34c2ca2471440c2040
            let start := unpack off 6 (i - 224)
            let last := unpack off 6 (i - 224 + 1)
            kwHintFind 0x1900042106340130418d004a100100248418d00481001002404010006e1004001b04004008e1001002304004008a100100220400a006e100100218400a006c10010021041900046100100208419000441001002004004007e1001001f041900042103280148418a40401001e03a0418a403c1001e0398418d003e1062800f8400a80e01002a0378400a00e41 3 start last token
          else
            let off := 0x217dd6d95d54d13cb2482071c61861861851451030c2040000
            let start := unpack off 6 (i - 256)
            let last := unpack off 6 (i - 256 + 1)
            kwHintFind 0x18d00481001002b8425000461001002b0400a00741001002a8424d00441001002a042500044100100298400a0072100100290424d00441001002884007404610011016040074044100110158418d004a1031c018840070076100100280418d0048100100278418d004c1001c01d0400700721093401084250004210934010840040096100100250418d004c1 4 start last token
  else
    if Nat.blt i 416 then
      if Nat.blt i 352 then
        if Nat.blt i 320 then
          let off := 0x18c6318c6318b569294a517b98c5a92839ce731480
          let start := unpack off 5 (i - 288)
          let last := unpack off 5 (i - 288 + 1)
          kwHintFind 0x6340128400400c8100100318418a004c106280120400400c4106340130418d0048100100308418a004c106280120400400c01001002e8400400b81001101704004405a1001002d8400400b41001002c84007007810634012840c700641003401d8400400b01 4 start last token
        else
          let off := 0x10841ef7bdee6b18b529294a0e739ce62948420800
          let start := unpack off 5 (i - 320)
          let last := unpack off 5 (i - 320 + 1)
          kwHintFind 0x6340150424d0050109400140424d0050109400138424d004e1062801484190004e106340150418a00521064001404190004e100350128400440601003501204004405e1 3 start last token
      else
        if Nat.blt i 384 then
          let off := 0x2696386079c6da6575544d24503cc2881c61440c2082081040
          let start := unpack off 6 (i - 352)
          let last := unpack off 6 (i - 352 + 1)
          kwHintFind 0x1c02a8424d00561001c02a0425000561001c0298400700a4109340158400700a21004c0268400a009c1004c0260401300961004c0250418d0060100400248418d005e1004002404013008e1004c02304013008a1004c02204010008610040021041900058106280170400a0082106400158400a0080106280168400a007e1002801f0418a0054106340150418a0054100370148424d00521004001e8400a007a1 3 start last token
        else
          let off := 0x2eb2aa679659249228607df75d71a65755345038d2c9245080
          let start := unpack off 6 (i - 384)
          let last := unpack off 6 (i - 384 + 1)
          kwHintFind 0x6340190401000e61004c0378400a00e21004c0370400a4062100110190418d0062100100398400400dc103340190401000d2100280360401300ce1001c036040cd00621001c0348400700ce106340180401300c8100400318418a005e100400310418d005e1004c0308418a005e100400300401300bc1002802f8401300ba10c400168401000b61002802e04250805c1004202d04250005a1004c02c8418d00601031c0190400d00a01001c02c0418d005e100340278400700ae109400160400700ac1 4 start last token
    else
      if Nat.blt i 480 then
        if Nat.blt i 448 then
          let off := 0x1fffbbcdeb37b56939460f6b16a4a52839cc529020
          let start := unpack off 5 (i - 416)
          let last := unpack off 5 (i - 416 + 1)
          kwHintFind 0xa00d810010036840d080781001c0360400700d61001c035040cd00761001c034840d000741034001c8419000701064001b84190006c1001c0340400700ce1001c0330418a00701001c03284190006e1064001b0400a00b81001c02e8400700961001c02504190806a1034201a0419080661064c019840c700681001c01e0419300661 3 start last token
        else
          let off := 0x17b56949ce518c6307b98b5a94a52928398a418820
          let start := unpack off 5 (i - 448)
          let last := unpack off 5 (i - 448 + 1)
          kwHintFind 0x19000861064002104190007a10028036040c7007a1002802e04310007410c4001c8400400e81063401d8400400e61062801c8418a00721001c03684310007010c4001c04310006c10c4001b04310006c10c4001b0419000701064001b84190006c1 3 start last token
      else
        if Nat.blt i 512 then
          let off := 0x3cefae78d74cf1badb2baaaa668e075b6975113cd247142040
          let start := unpack off 6 (i - 480)
          let last := unpack off 6 (i - 480 + 1)
          kwHintFind 0xf4c022043d3008810f4c022043100084106350218418a408a1001102604310008410c400210418d40841062902204310008410628024040cd00c0109340228424d00881031c02f840c700bc1031c02e84310007e10640024840cd00b010c4001f0419000901033402b84250808210642023840d080ac1094001f84193008c1034002a8424d00801034002a0424d007c1094202004190808a1034202984250007c1064c022040d000a410934020041900086103400288424d007c10640021040c700b81001c03604190009210334028040c700b61001c0348419000901033402784193008e1031c02d04193008c1031c02c8400700ce1064c0228419300881 4 start last token
        else
          if Nat.blt i 544 then
            let off := 0x35d34d34c6fb2aa6796481e71a6585944d244f38d2471850c0
            let start := unpack off 6 (i - 512)
            let last := unpack off 6 (i - 512 + 1)
            kwHintFind 0x3d300b210c4002a8418d00b0103400320418a00ae103340310431000a41063402b840d000c2106350288418a40a6106290290418a00ae103340300424d00a61064002a0424d00a410634028040d300c6103400320400400e610628027840cd00c410634027840d000c210628027840cd00c01064c0268419080981064c027040c700be1064c026840c700bc1064c026041930096106420250419300961031c02e8419300941001102704310408c10636024840cd80c810011026843d3008c1034c031843d3008c10f4c0230418a00901033403104310408810636024040cd80c21 4 start last token
          else
            let off := 0xa69a269648df6da65859551240f3ce34c2ca247145100
            let start := unpack off 6 (i - 544)
            let last := unpack off 6 (i - 544 + 1)
            kwHintFind 0x1000e81004c0380400a00e41034c0368400480e4100120388431040d0106360358400d80e8100120380431040ce106360348400d80e610012037843d300d010f4c0338418a00d410c410330418d80d410f4c0330431000ca106350328418a40cc10c400328418a00d4109340330400400dc10340035840d000d41034c034040d300cc10340032840ca40c01031d0308418a00c2103340310400440be10c4102c8418d80b6103360318400440bc1 4 start last token

def sHt5 (i token : Nat) : Nat :=
  if Nat.blt i 64 then
    if Nat.blt i 32 then
      let off := 0x5b24923492492200000000000
      let start := unpack off 3 (i - 0)
      let last := unpack off 3 (i - 0 + 1)
      kwHintFind 0x700081001c001840070004100280008400a00001 2 start last token
    else
      let off := 0xbbbbbaaaaaaaaa9876665444444321000
      let start := unpack off 4 (i - 32)
      let last := unpack off 4 (i - 32 + 1)
      kwHintFind 0x4000810028002040040008100340018400d00041001c00084007000010010001840040004100100008400400001 2 start last token
  else
    if Nat.blt i 96 then
      let off := 0xddddddddcbaa988754444443222222210
      let start := unpack off 4 (i - 64)
      let last := unpack off 4 (i - 64 + 1)
      kwHintFind 0xca0006103280010418d0002106280000418d000010628000040ca000610010002040ca000410328001840ca000410334000840cd00001 3 start last token
    else
      let off := 0x36b6db6db64923688
      let start := unpack off 3 (i - 96)
      let last := unpack off 3 (i - 96 + 1)
      kwHintFind 0x3280020400a000810328001840c7000410328001040c700041 2 start last token

def sHints : Nat → Nat → Nat → Nat
  | 11 => sHt11
  | 10 => sHt10
  | 9 => sHt9
  | 8 => sHt8
  | 7 => sHt7
  | 6 => sHt6
  | 5 => sHt5
  | _ => fun _ _ => 0

theorem sAutos : ∀ f ∈ ([] : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))), KWAuto 4095 sStock f := by simp

noncomputable def sRoot (i : Nat) : Bool := kwClosed [] (sLevels 11) (sMemo 11) (rootState sStock 11 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB0 : treeBlock 0 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB64 : treeBlock 64 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB128 : treeBlock 128 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB192 : treeBlock 192 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB256 : treeBlock 256 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB320 : treeBlock 320 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB384 : treeBlock 384 64 sRoot = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rB448 : treeBlock 448 64 sRoot = true := by decide +kernel

theorem rOK : treeBlock 0 512 sRoot = true :=
  (@treeBlock_merge 0 256 256 sRoot (@treeBlock_merge 0 128 128 sRoot (@treeBlock_merge 0 64 64 sRoot rB0 rB64) (@treeBlock_merge 128 64 64 sRoot rB128 rB192)) (@treeBlock_merge 256 128 128 sRoot (@treeBlock_merge 256 64 64 sRoot rB256 rB320) (@treeBlock_merge 384 64 64 sRoot rB384 rB448)))

theorem sRoots : kwCheckRoots sStock [] (sLevels 11) (sMemo 11) 11 = true := rOK

noncomputable def sC11 := kwCheckNodeIn false sStock [] sLv11 sLv10 (0, 0, fun _ => []) (sHints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL11B0 : treeBlock 0 1 sC11 = true := by decide +kernel

theorem sL11OK : treeBlock 0 1 sC11 = true :=
  sL11B0

noncomputable def sC10 := kwCheckNodeIn false sStock [] sLv10 sLv9 (0, 0, fun _ => []) (sHints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL10B0 : treeBlock 0 12 sC10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL10B12 : treeBlock 12 12 sC10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL10B24 : treeBlock 24 7 sC10 = true := by decide +kernel

theorem sL10OK : treeBlock 0 31 sC10 = true :=
  (@treeBlock_merge 0 12 19 sC10 sL10B0 (@treeBlock_merge 12 12 7 sC10 sL10B12 sL10B24))

noncomputable def sC9 := kwCheckNodeIn false sStock [] sLv9 sLv8 (0, 0, fun _ => []) (sHints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B0 : treeBlock 0 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B12 : treeBlock 12 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B24 : treeBlock 24 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B36 : treeBlock 36 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B48 : treeBlock 48 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B60 : treeBlock 60 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B72 : treeBlock 72 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B84 : treeBlock 84 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B96 : treeBlock 96 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B108 : treeBlock 108 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B120 : treeBlock 120 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B132 : treeBlock 132 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B144 : treeBlock 144 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B156 : treeBlock 156 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B168 : treeBlock 168 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B180 : treeBlock 180 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B192 : treeBlock 192 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B204 : treeBlock 204 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B216 : treeBlock 216 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B228 : treeBlock 228 12 sC9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL9B240 : treeBlock 240 9 sC9 = true := by decide +kernel

theorem sL9OK : treeBlock 0 249 sC9 = true :=
  (@treeBlock_merge 0 120 129 sC9 (@treeBlock_merge 0 60 60 sC9 (@treeBlock_merge 0 24 36 sC9 (@treeBlock_merge 0 12 12 sC9 sL9B0 sL9B12) (@treeBlock_merge 24 12 24 sC9 sL9B24 (@treeBlock_merge 36 12 12 sC9 sL9B36 sL9B48))) (@treeBlock_merge 60 24 36 sC9 (@treeBlock_merge 60 12 12 sC9 sL9B60 sL9B72) (@treeBlock_merge 84 12 24 sC9 sL9B84 (@treeBlock_merge 96 12 12 sC9 sL9B96 sL9B108)))) (@treeBlock_merge 120 60 69 sC9 (@treeBlock_merge 120 24 36 sC9 (@treeBlock_merge 120 12 12 sC9 sL9B120 sL9B132) (@treeBlock_merge 144 12 24 sC9 sL9B144 (@treeBlock_merge 156 12 12 sC9 sL9B156 sL9B168))) (@treeBlock_merge 180 36 33 sC9 (@treeBlock_merge 180 12 24 sC9 sL9B180 (@treeBlock_merge 192 12 12 sC9 sL9B192 sL9B204)) (@treeBlock_merge 216 12 21 sC9 sL9B216 (@treeBlock_merge 228 12 9 sC9 sL9B228 sL9B240)))))

noncomputable def sC8 := kwCheckNodeIn false sStock [] sLv8 sLv7 (0, 0, fun _ => []) (sHints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B0 : treeBlock 0 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B12 : treeBlock 12 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B24 : treeBlock 24 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B36 : treeBlock 36 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B48 : treeBlock 48 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B60 : treeBlock 60 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B72 : treeBlock 72 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B84 : treeBlock 84 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B96 : treeBlock 96 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B108 : treeBlock 108 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B120 : treeBlock 120 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B132 : treeBlock 132 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B144 : treeBlock 144 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B156 : treeBlock 156 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B168 : treeBlock 168 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B180 : treeBlock 180 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B192 : treeBlock 192 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B204 : treeBlock 204 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B216 : treeBlock 216 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B228 : treeBlock 228 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B240 : treeBlock 240 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B252 : treeBlock 252 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B264 : treeBlock 264 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B276 : treeBlock 276 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B288 : treeBlock 288 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B300 : treeBlock 300 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B312 : treeBlock 312 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B324 : treeBlock 324 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B336 : treeBlock 336 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B348 : treeBlock 348 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B360 : treeBlock 360 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B372 : treeBlock 372 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B384 : treeBlock 384 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B396 : treeBlock 396 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B408 : treeBlock 408 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B420 : treeBlock 420 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B432 : treeBlock 432 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B444 : treeBlock 444 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B456 : treeBlock 456 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B468 : treeBlock 468 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B480 : treeBlock 480 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B492 : treeBlock 492 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B504 : treeBlock 504 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B516 : treeBlock 516 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B528 : treeBlock 528 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B540 : treeBlock 540 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B552 : treeBlock 552 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B564 : treeBlock 564 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B576 : treeBlock 576 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B588 : treeBlock 588 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B600 : treeBlock 600 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B612 : treeBlock 612 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B624 : treeBlock 624 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B636 : treeBlock 636 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B648 : treeBlock 648 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B660 : treeBlock 660 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B672 : treeBlock 672 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B684 : treeBlock 684 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B696 : treeBlock 696 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B708 : treeBlock 708 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B720 : treeBlock 720 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B732 : treeBlock 732 12 sC8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL8B744 : treeBlock 744 2 sC8 = true := by decide +kernel

theorem sL8OK : treeBlock 0 746 sC8 = true :=
  (@treeBlock_merge 0 372 374 sC8 (@treeBlock_merge 0 180 192 sC8 (@treeBlock_merge 0 84 96 sC8 (@treeBlock_merge 0 36 48 sC8 (@treeBlock_merge 0 12 24 sC8 sL8B0 (@treeBlock_merge 12 12 12 sC8 sL8B12 sL8B24)) (@treeBlock_merge 36 24 24 sC8 (@treeBlock_merge 36 12 12 sC8 sL8B36 sL8B48) (@treeBlock_merge 60 12 12 sC8 sL8B60 sL8B72))) (@treeBlock_merge 84 48 48 sC8 (@treeBlock_merge 84 24 24 sC8 (@treeBlock_merge 84 12 12 sC8 sL8B84 sL8B96) (@treeBlock_merge 108 12 12 sC8 sL8B108 sL8B120)) (@treeBlock_merge 132 24 24 sC8 (@treeBlock_merge 132 12 12 sC8 sL8B132 sL8B144) (@treeBlock_merge 156 12 12 sC8 sL8B156 sL8B168)))) (@treeBlock_merge 180 96 96 sC8 (@treeBlock_merge 180 48 48 sC8 (@treeBlock_merge 180 24 24 sC8 (@treeBlock_merge 180 12 12 sC8 sL8B180 sL8B192) (@treeBlock_merge 204 12 12 sC8 sL8B204 sL8B216)) (@treeBlock_merge 228 24 24 sC8 (@treeBlock_merge 228 12 12 sC8 sL8B228 sL8B240) (@treeBlock_merge 252 12 12 sC8 sL8B252 sL8B264))) (@treeBlock_merge 276 48 48 sC8 (@treeBlock_merge 276 24 24 sC8 (@treeBlock_merge 276 12 12 sC8 sL8B276 sL8B288) (@treeBlock_merge 300 12 12 sC8 sL8B300 sL8B312)) (@treeBlock_merge 324 24 24 sC8 (@treeBlock_merge 324 12 12 sC8 sL8B324 sL8B336) (@treeBlock_merge 348 12 12 sC8 sL8B348 sL8B360))))) (@treeBlock_merge 372 192 182 sC8 (@treeBlock_merge 372 96 96 sC8 (@treeBlock_merge 372 48 48 sC8 (@treeBlock_merge 372 24 24 sC8 (@treeBlock_merge 372 12 12 sC8 sL8B372 sL8B384) (@treeBlock_merge 396 12 12 sC8 sL8B396 sL8B408)) (@treeBlock_merge 420 24 24 sC8 (@treeBlock_merge 420 12 12 sC8 sL8B420 sL8B432) (@treeBlock_merge 444 12 12 sC8 sL8B444 sL8B456))) (@treeBlock_merge 468 48 48 sC8 (@treeBlock_merge 468 24 24 sC8 (@treeBlock_merge 468 12 12 sC8 sL8B468 sL8B480) (@treeBlock_merge 492 12 12 sC8 sL8B492 sL8B504)) (@treeBlock_merge 516 24 24 sC8 (@treeBlock_merge 516 12 12 sC8 sL8B516 sL8B528) (@treeBlock_merge 540 12 12 sC8 sL8B540 sL8B552)))) (@treeBlock_merge 564 96 86 sC8 (@treeBlock_merge 564 48 48 sC8 (@treeBlock_merge 564 24 24 sC8 (@treeBlock_merge 564 12 12 sC8 sL8B564 sL8B576) (@treeBlock_merge 588 12 12 sC8 sL8B588 sL8B600)) (@treeBlock_merge 612 24 24 sC8 (@treeBlock_merge 612 12 12 sC8 sL8B612 sL8B624) (@treeBlock_merge 636 12 12 sC8 sL8B636 sL8B648))) (@treeBlock_merge 660 48 38 sC8 (@treeBlock_merge 660 24 24 sC8 (@treeBlock_merge 660 12 12 sC8 sL8B660 sL8B672) (@treeBlock_merge 684 12 12 sC8 sL8B684 sL8B696)) (@treeBlock_merge 708 24 14 sC8 (@treeBlock_merge 708 12 12 sC8 sL8B708 sL8B720) (@treeBlock_merge 732 12 2 sC8 sL8B732 sL8B744))))))

noncomputable def sC7 := kwCheckNodeIn false sStock [] sLv7 sLv6 (0, 0, fun _ => []) (sHints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B0 : treeBlock 0 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B12 : treeBlock 12 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B24 : treeBlock 24 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B36 : treeBlock 36 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B48 : treeBlock 48 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B60 : treeBlock 60 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B72 : treeBlock 72 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B84 : treeBlock 84 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B96 : treeBlock 96 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B108 : treeBlock 108 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B120 : treeBlock 120 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B132 : treeBlock 132 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B144 : treeBlock 144 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B156 : treeBlock 156 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B168 : treeBlock 168 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B180 : treeBlock 180 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B192 : treeBlock 192 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B204 : treeBlock 204 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B216 : treeBlock 216 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B228 : treeBlock 228 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B240 : treeBlock 240 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B252 : treeBlock 252 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B264 : treeBlock 264 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B276 : treeBlock 276 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B288 : treeBlock 288 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B300 : treeBlock 300 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B312 : treeBlock 312 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B324 : treeBlock 324 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B336 : treeBlock 336 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B348 : treeBlock 348 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B360 : treeBlock 360 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B372 : treeBlock 372 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B384 : treeBlock 384 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B396 : treeBlock 396 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B408 : treeBlock 408 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B420 : treeBlock 420 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B432 : treeBlock 432 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B444 : treeBlock 444 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B456 : treeBlock 456 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B468 : treeBlock 468 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B480 : treeBlock 480 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B492 : treeBlock 492 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B504 : treeBlock 504 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B516 : treeBlock 516 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B528 : treeBlock 528 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B540 : treeBlock 540 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B552 : treeBlock 552 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B564 : treeBlock 564 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B576 : treeBlock 576 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B588 : treeBlock 588 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B600 : treeBlock 600 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B612 : treeBlock 612 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B624 : treeBlock 624 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B636 : treeBlock 636 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B648 : treeBlock 648 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B660 : treeBlock 660 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B672 : treeBlock 672 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B684 : treeBlock 684 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B696 : treeBlock 696 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B708 : treeBlock 708 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B720 : treeBlock 720 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B732 : treeBlock 732 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B744 : treeBlock 744 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B756 : treeBlock 756 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B768 : treeBlock 768 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B780 : treeBlock 780 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B792 : treeBlock 792 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B804 : treeBlock 804 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B816 : treeBlock 816 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B828 : treeBlock 828 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B840 : treeBlock 840 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B852 : treeBlock 852 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B864 : treeBlock 864 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B876 : treeBlock 876 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B888 : treeBlock 888 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B900 : treeBlock 900 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B912 : treeBlock 912 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B924 : treeBlock 924 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B936 : treeBlock 936 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B948 : treeBlock 948 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B960 : treeBlock 960 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B972 : treeBlock 972 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B984 : treeBlock 984 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B996 : treeBlock 996 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B1008 : treeBlock 1008 12 sC7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL7B1020 : treeBlock 1020 6 sC7 = true := by decide +kernel

theorem sL7OK : treeBlock 0 1026 sC7 = true :=
  (@treeBlock_merge 0 516 510 sC7 (@treeBlock_merge 0 252 264 sC7 (@treeBlock_merge 0 120 132 sC7 (@treeBlock_merge 0 60 60 sC7 (@treeBlock_merge 0 24 36 sC7 (@treeBlock_merge 0 12 12 sC7 sL7B0 sL7B12) (@treeBlock_merge 24 12 24 sC7 sL7B24 (@treeBlock_merge 36 12 12 sC7 sL7B36 sL7B48))) (@treeBlock_merge 60 24 36 sC7 (@treeBlock_merge 60 12 12 sC7 sL7B60 sL7B72) (@treeBlock_merge 84 12 24 sC7 sL7B84 (@treeBlock_merge 96 12 12 sC7 sL7B96 sL7B108)))) (@treeBlock_merge 120 60 72 sC7 (@treeBlock_merge 120 24 36 sC7 (@treeBlock_merge 120 12 12 sC7 sL7B120 sL7B132) (@treeBlock_merge 144 12 24 sC7 sL7B144 (@treeBlock_merge 156 12 12 sC7 sL7B156 sL7B168))) (@treeBlock_merge 180 36 36 sC7 (@treeBlock_merge 180 12 24 sC7 sL7B180 (@treeBlock_merge 192 12 12 sC7 sL7B192 sL7B204)) (@treeBlock_merge 216 12 24 sC7 sL7B216 (@treeBlock_merge 228 12 12 sC7 sL7B228 sL7B240))))) (@treeBlock_merge 252 132 132 sC7 (@treeBlock_merge 252 60 72 sC7 (@treeBlock_merge 252 24 36 sC7 (@treeBlock_merge 252 12 12 sC7 sL7B252 sL7B264) (@treeBlock_merge 276 12 24 sC7 sL7B276 (@treeBlock_merge 288 12 12 sC7 sL7B288 sL7B300))) (@treeBlock_merge 312 36 36 sC7 (@treeBlock_merge 312 12 24 sC7 sL7B312 (@treeBlock_merge 324 12 12 sC7 sL7B324 sL7B336)) (@treeBlock_merge 348 12 24 sC7 sL7B348 (@treeBlock_merge 360 12 12 sC7 sL7B360 sL7B372)))) (@treeBlock_merge 384 60 72 sC7 (@treeBlock_merge 384 24 36 sC7 (@treeBlock_merge 384 12 12 sC7 sL7B384 sL7B396) (@treeBlock_merge 408 12 24 sC7 sL7B408 (@treeBlock_merge 420 12 12 sC7 sL7B420 sL7B432))) (@treeBlock_merge 444 36 36 sC7 (@treeBlock_merge 444 12 24 sC7 sL7B444 (@treeBlock_merge 456 12 12 sC7 sL7B456 sL7B468)) (@treeBlock_merge 480 12 24 sC7 sL7B480 (@treeBlock_merge 492 12 12 sC7 sL7B492 sL7B504)))))) (@treeBlock_merge 516 252 258 sC7 (@treeBlock_merge 516 120 132 sC7 (@treeBlock_merge 516 60 60 sC7 (@treeBlock_merge 516 24 36 sC7 (@treeBlock_merge 516 12 12 sC7 sL7B516 sL7B528) (@treeBlock_merge 540 12 24 sC7 sL7B540 (@treeBlock_merge 552 12 12 sC7 sL7B552 sL7B564))) (@treeBlock_merge 576 24 36 sC7 (@treeBlock_merge 576 12 12 sC7 sL7B576 sL7B588) (@treeBlock_merge 600 12 24 sC7 sL7B600 (@treeBlock_merge 612 12 12 sC7 sL7B612 sL7B624)))) (@treeBlock_merge 636 60 72 sC7 (@treeBlock_merge 636 24 36 sC7 (@treeBlock_merge 636 12 12 sC7 sL7B636 sL7B648) (@treeBlock_merge 660 12 24 sC7 sL7B660 (@treeBlock_merge 672 12 12 sC7 sL7B672 sL7B684))) (@treeBlock_merge 696 36 36 sC7 (@treeBlock_merge 696 12 24 sC7 sL7B696 (@treeBlock_merge 708 12 12 sC7 sL7B708 sL7B720)) (@treeBlock_merge 732 12 24 sC7 sL7B732 (@treeBlock_merge 744 12 12 sC7 sL7B744 sL7B756))))) (@treeBlock_merge 768 132 126 sC7 (@treeBlock_merge 768 60 72 sC7 (@treeBlock_merge 768 24 36 sC7 (@treeBlock_merge 768 12 12 sC7 sL7B768 sL7B780) (@treeBlock_merge 792 12 24 sC7 sL7B792 (@treeBlock_merge 804 12 12 sC7 sL7B804 sL7B816))) (@treeBlock_merge 828 36 36 sC7 (@treeBlock_merge 828 12 24 sC7 sL7B828 (@treeBlock_merge 840 12 12 sC7 sL7B840 sL7B852)) (@treeBlock_merge 864 12 24 sC7 sL7B864 (@treeBlock_merge 876 12 12 sC7 sL7B876 sL7B888)))) (@treeBlock_merge 900 60 66 sC7 (@treeBlock_merge 900 24 36 sC7 (@treeBlock_merge 900 12 12 sC7 sL7B900 sL7B912) (@treeBlock_merge 924 12 24 sC7 sL7B924 (@treeBlock_merge 936 12 12 sC7 sL7B936 sL7B948))) (@treeBlock_merge 960 36 30 sC7 (@treeBlock_merge 960 12 24 sC7 sL7B960 (@treeBlock_merge 972 12 12 sC7 sL7B972 sL7B984)) (@treeBlock_merge 996 12 18 sC7 sL7B996 (@treeBlock_merge 1008 12 6 sC7 sL7B1008 sL7B1020)))))))

noncomputable def sC6 := kwCheckNodeIn false sStock [] sLv6 sLv5 (0, 0, fun _ => []) (sHints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B0 : treeBlock 0 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B12 : treeBlock 12 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B24 : treeBlock 24 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B36 : treeBlock 36 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B48 : treeBlock 48 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B60 : treeBlock 60 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B72 : treeBlock 72 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B84 : treeBlock 84 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B96 : treeBlock 96 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B108 : treeBlock 108 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B120 : treeBlock 120 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B132 : treeBlock 132 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B144 : treeBlock 144 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B156 : treeBlock 156 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B168 : treeBlock 168 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B180 : treeBlock 180 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B192 : treeBlock 192 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B204 : treeBlock 204 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B216 : treeBlock 216 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B228 : treeBlock 228 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B240 : treeBlock 240 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B252 : treeBlock 252 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B264 : treeBlock 264 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B276 : treeBlock 276 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B288 : treeBlock 288 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B300 : treeBlock 300 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B312 : treeBlock 312 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B324 : treeBlock 324 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B336 : treeBlock 336 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B348 : treeBlock 348 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B360 : treeBlock 360 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B372 : treeBlock 372 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B384 : treeBlock 384 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B396 : treeBlock 396 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B408 : treeBlock 408 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B420 : treeBlock 420 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B432 : treeBlock 432 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B444 : treeBlock 444 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B456 : treeBlock 456 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B468 : treeBlock 468 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B480 : treeBlock 480 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B492 : treeBlock 492 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B504 : treeBlock 504 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B516 : treeBlock 516 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B528 : treeBlock 528 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B540 : treeBlock 540 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B552 : treeBlock 552 12 sC6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL6B564 : treeBlock 564 9 sC6 = true := by decide +kernel

theorem sL6OK : treeBlock 0 573 sC6 = true :=
  (@treeBlock_merge 0 288 285 sC6 (@treeBlock_merge 0 144 144 sC6 (@treeBlock_merge 0 72 72 sC6 (@treeBlock_merge 0 36 36 sC6 (@treeBlock_merge 0 12 24 sC6 sL6B0 (@treeBlock_merge 12 12 12 sC6 sL6B12 sL6B24)) (@treeBlock_merge 36 12 24 sC6 sL6B36 (@treeBlock_merge 48 12 12 sC6 sL6B48 sL6B60))) (@treeBlock_merge 72 36 36 sC6 (@treeBlock_merge 72 12 24 sC6 sL6B72 (@treeBlock_merge 84 12 12 sC6 sL6B84 sL6B96)) (@treeBlock_merge 108 12 24 sC6 sL6B108 (@treeBlock_merge 120 12 12 sC6 sL6B120 sL6B132)))) (@treeBlock_merge 144 72 72 sC6 (@treeBlock_merge 144 36 36 sC6 (@treeBlock_merge 144 12 24 sC6 sL6B144 (@treeBlock_merge 156 12 12 sC6 sL6B156 sL6B168)) (@treeBlock_merge 180 12 24 sC6 sL6B180 (@treeBlock_merge 192 12 12 sC6 sL6B192 sL6B204))) (@treeBlock_merge 216 36 36 sC6 (@treeBlock_merge 216 12 24 sC6 sL6B216 (@treeBlock_merge 228 12 12 sC6 sL6B228 sL6B240)) (@treeBlock_merge 252 12 24 sC6 sL6B252 (@treeBlock_merge 264 12 12 sC6 sL6B264 sL6B276))))) (@treeBlock_merge 288 144 141 sC6 (@treeBlock_merge 288 72 72 sC6 (@treeBlock_merge 288 36 36 sC6 (@treeBlock_merge 288 12 24 sC6 sL6B288 (@treeBlock_merge 300 12 12 sC6 sL6B300 sL6B312)) (@treeBlock_merge 324 12 24 sC6 sL6B324 (@treeBlock_merge 336 12 12 sC6 sL6B336 sL6B348))) (@treeBlock_merge 360 36 36 sC6 (@treeBlock_merge 360 12 24 sC6 sL6B360 (@treeBlock_merge 372 12 12 sC6 sL6B372 sL6B384)) (@treeBlock_merge 396 12 24 sC6 sL6B396 (@treeBlock_merge 408 12 12 sC6 sL6B408 sL6B420)))) (@treeBlock_merge 432 72 69 sC6 (@treeBlock_merge 432 36 36 sC6 (@treeBlock_merge 432 12 24 sC6 sL6B432 (@treeBlock_merge 444 12 12 sC6 sL6B444 sL6B456)) (@treeBlock_merge 468 12 24 sC6 sL6B468 (@treeBlock_merge 480 12 12 sC6 sL6B480 sL6B492))) (@treeBlock_merge 504 36 33 sC6 (@treeBlock_merge 504 12 24 sC6 sL6B504 (@treeBlock_merge 516 12 12 sC6 sL6B516 sL6B528)) (@treeBlock_merge 540 12 21 sC6 sL6B540 (@treeBlock_merge 552 12 9 sC6 sL6B552 sL6B564))))))

noncomputable def sC5 := kwCheckNodeIn false sStock [] sLv5 sLv4 (0, 0, fun _ => []) (sHints 5) 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B0 : treeBlock 0 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B12 : treeBlock 12 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B24 : treeBlock 24 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B36 : treeBlock 36 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B48 : treeBlock 48 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B60 : treeBlock 60 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B72 : treeBlock 72 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B84 : treeBlock 84 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B96 : treeBlock 96 12 sC5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL5B108 : treeBlock 108 9 sC5 = true := by decide +kernel

theorem sL5OK : treeBlock 0 117 sC5 = true :=
  (@treeBlock_merge 0 60 57 sC5 (@treeBlock_merge 0 24 36 sC5 (@treeBlock_merge 0 12 12 sC5 sL5B0 sL5B12) (@treeBlock_merge 24 12 24 sC5 sL5B24 (@treeBlock_merge 36 12 12 sC5 sL5B36 sL5B48))) (@treeBlock_merge 60 24 33 sC5 (@treeBlock_merge 60 12 12 sC5 sL5B60 sL5B72) (@treeBlock_merge 84 12 21 sC5 sL5B84 (@treeBlock_merge 96 12 9 sC5 sL5B96 sL5B108))))

noncomputable def sC4 := kwCheckNodeIn false sStock [] sLv4 (0, 0, fun _ => []) (0, 0, fun _ => []) (sHints 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sL4B0 : treeBlock 0 5 sC4 = true := by decide +kernel

theorem sL4OK : treeBlock 0 5 sC4 = true :=
  sL4B0

theorem sCert : ∀ k ≤ 11, treeBlock 0 (kwTableSize (sLevels k)) (kwCheckNode false sStock [] sLevels sMemo sHints k) = true := by
  intro k h
  interval_cases k
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact sL4OK
  · exact sL5OK
  · exact sL6OK
  · exact sL7OK
  · exact sL8OK
  · exact sL9OK
  · exact sL10OK
  · exact sL11OK

theorem sMemoCert : ∀ k ≤ 11, treeBlock 0 (kwTableSize (sMemo k)) (kwCheckMemo sMemo k) = true := by intro k h; rfl

theorem sLower : MonoLower 16777215 [4201487, 8413296, 229760, 3932672, 4231696, 263329, 8923394, 1114180, 2244616] 4095 12 := by

  apply lowerKW sAutos _ _ _ _ _ sRoots sCert sMemoCert

  · simp only [sStock, List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Masked]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold sStock
    decide +kernel
  · simp only [sStock, List.mem_cons, List.not_mem_nil, or_false]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false, properWord]
    intro w h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def sRows (i : Fin 24) : Fin 4 × Fin 5 :=
  ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 3), (2, 1), (2, 2), (3, 0), (0, 1), (0, 2), (0, 0), (1, 2), (1, 4), (2, 0), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (3, 4), (0, 0), (1, 2)] : List (Fin 4 × Fin 5)).getD i.val (0, 0)

def sBase : List (BitVec 24) := [4201487, 8413296, 229760, 3932672, 4231696, 263329, 8923394, 1114180, 2244616]

theorem minorLower : ¬ PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (39294 : ℕ).testBit (5*u.val+v.val)) 11 := by
  intro h
  have size := repLowerOnRows sRows sBase (4095 : BitVec 24) 12 _ (by decide +kernel) (by decide +kernel) sLower 11 h
  omega

namespace Transfer.Restriction

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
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
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, ite_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem getD_ofFn' {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

end Transfer.Restriction

namespace Transfer.WireEval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt2 (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt2 gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt2 gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt2 _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma mono_ops {C : Circuit} (hM : Monotone2 C) :
    ∀ k < C.gates.length, (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  intro k hk
  exact (hM _ (gateAt_mem hk)).1

end Transfer.WireEval

namespace Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open L_meta_60478_aux.Transfer.Restriction L_meta_60478_aux.Transfer.WireEval

def pull {n m : ℕ} (source : Fin n → Option (Fin m)) (y : Fin m → Bool) (i : Fin n) : Bool :=
  ((source i).map y).getD false

def code {n m : ℕ} (source : Fin n → Option (Fin m)) (i : Fin n) : Stat :=
  match source i with
  | none => Sum.inl false
  | some j => Sum.inr j.val

theorem deleteInput {n m : ℕ} (C : Circuit) (mono : Monotone2 C) (source : Fin n → Option (Fin m))
    (p : Fin n) (removed : source p = none) (reader : ∃ g ∈ C.gates, p.val ∈ g.inputs)
    (rejects : ∃ y, circuitFun n C (pull source y) = false) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun m D = (fun y => circuitFun n C (pull source y)) ∧
      D.size < C.size := by
  let start : List Stat × List Gate := (List.ofFn (code source),[])
  let finish := elim m C.gates start
  have seed (y : Fin m → Bool) : Inv m (List.ofFn y) (List.ofFn (pull source y)) start := by
    refine ⟨by simp [start],?_⟩
    intro i
    by_cases inside : i < n
    · let t : Fin n := ⟨i,inside⟩
      change ((List.ofFn (code source)).getD t.val _).Valid (m+0) ∧
        ((List.ofFn (code source)).getD t.val _).val (List.ofFn y) = (List.ofFn (pull source y)).getD t.val _
      rw [getD_ofFn',getD_ofFn']
      cases h : source t with
      | none => simp [code,h,pull,Stat.Valid,Stat.val]
      | some u => simp [code,h,pull,Stat.Valid,Stat.val,u.isLt]
    · have a : start.1.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [start]; omega)
      have b : (List.ofFn (pull source y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [a,b]; exact ⟨trivial,rfl⟩
  have known : start.1.getD p.val (Sum.inl false) = Sum.inl false := by
    change (List.ofFn (code source)).getD p.val _ = _
    rw [getD_ofFn']; simp [code,removed]
  have limit := elim_count m p.val C.gates start mono (by simp [start]) ⟨false,known⟩
  have cost : finish.2.length + C.gates.countP (fun g => decide (p.val ∈ g.inputs)) ≤ C.size := by
    simpa [start,finish,Circuit.size] using limit
  obtain ⟨g,hg,read⟩ := reader
  have charge : 0 < C.gates.countP (fun h => decide (p.val ∈ h.inputs)) := by
    by_contra! zero
    exact (List.countP_eq_zero.mp (Nat.le_zero.mp zero) g hg) (decide_eq_true read)
  have short : finish.2.length < C.size := by omega
  let out := finish.1.getD C.output (Sum.inl false)
  have eval (y : Fin m → Bool) :
      out.val (wiresFrom finish.2 (List.ofFn y)) = circuitFun n C (pull source y) :=
    ((inv_elim m (List.ofFn y) (by simp) C.gates _ start mono (seed y)).2 C.output).2
  have legal : ∀ h ∈ finish.2, Ok h := elim_ok m C.gates start (by simp [start])
  cases result : out with
  | inr i =>
    refine ⟨⟨finish.2,i⟩,legal,?_,short⟩
    funext y
    have h := eval y
    rw [result] at h
    exact h
  | inl b =>
    have const (y : Fin m → Bool) : b = circuitFun n C (pull source y) := by
      have h := eval y
      rw [result] at h
      exact h
    obtain ⟨y,hy⟩ := rejects
    have off : b = false := (const y).trans hy
    refine ⟨⟨[],m⟩,by intro h mem; simp at mem,?_,by change 0 < C.size; omega⟩
    funext z
    change (List.ofFn z).getD m false = _
    rw [List.getD_eq_default _ _ (by simp)]
    exact off.symm.trans (const z)

theorem read_of_separation {n : ℕ} (C : Circuit) (mono : Monotone2 C) (p : Fin n)
    (out : C.output ≠ p.val) (x y : Fin n → Bool)
    (ordered : ∀ t, t ≠ p → x t = true → y t = true)
    (on : circuitFun n C x = true) (off : circuitFun n C y = false) :
    ∃ g ∈ C.gates, p.val ∈ g.inputs := by
  by_contra! unread
  have wires (w : ℕ) : w ≠ p.val → val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro ne
      by_cases raw : w < n
      · let t : Fin n := ⟨w,raw⟩
        rw [val_input List.length_ofFn raw,val_input List.length_ofFn raw]
        simpa [t,raw] using ordered t (fun eq => ne (congrArg Fin.val eq))
      by_cases past : n+C.gates.length ≤ w
      · rw [val_ge List.length_ofFn past]; simp
      obtain ⟨k,rfl⟩ : ∃ k, w=n+k := ⟨w-n,by omega⟩
      have valid : k < C.gates.length := by omega
      rw [val_gate List.length_ofFn valid,val_gate List.length_ofFn valid]
      apply opMono_imp _ (mono_ops mono k valid)
      intro i hi
      by_cases earlier : i < n+k
      · simp only [earlier,ite_true]
        exact ih i earlier (fun eq => unread _ (gateAt_mem valid) (eq ▸ hi))
      · simp [earlier]
  have contradiction := wires C.output out on
  change circuitFun n C y = true at contradiction
  simp [off] at contradiction
end Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace Transfer

def tableEntry {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
  t.testBit (m * u.val + v.val)

def cell {n m : ℕ} (u : Fin n) (v : Fin m) (w : Fin (n + m)) : Bool :=
  (oneEach u v).getD w.val false

theorem cell_toList {n m : ℕ} (u : Fin n) (v : Fin m) :
    List.ofFn (cell u v) = oneEach u v := by
  apply List.ext_getElem
  · simp [oneEach]
  · intro i hi hj
    simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def dropWire {n m : ℕ} (p : ℕ) (i : Fin n) : Option (Fin m) :=
  let j := if i.val < p then i.val else i.val - 1
  if i.val = p then none else if h : j < m then some ⟨j, h⟩ else none

theorem smaller {n m n' m' : ℕ} (t t' : ℕ)
    (row : Fin n' → Fin n) (col : Fin m' → Fin m) (p : Fin (n + m))
    (a b c : Fin n × Fin m)
    (cert : tableEntry t a.1 a.2 = true ∧ tableEntry t b.1 b.2 = false ∧
      tableEntry t c.1 c.2 = true ∧ cell c.1 c.2 p = false ∧
      (∀ i, i ≠ p → cell a.1 a.2 i = true → cell b.1 b.2 i = true) ∧
      (∀ u v, List.ofFn (DeleteInput.pull (dropWire (n := n+m) (m := n'+m') p.val) (cell u v)) =
        oneEach (row u) (col v)) ∧
      (∀ u v, tableEntry t (row u) (col v) = tableEntry t' u v) ∧
      (∃ (u : Fin n') (v : Fin m'), tableEntry t' u v = false)) {k : ℕ} :
    RepSizeAtMost (@tableEntry n m t) (k + 1) → RepSizeAtMost (@tableEntry n' m' t') k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨ha, hb, hc, cp, ordered, embed, table, u0, v0, off⟩ := cert
  have evalCell (u : Fin n) (v : Fin m) : circuitFun (n+m) C (cell u v) = tableEntry t u v := by
    change C.eval (List.ofFn _) = _
    rw [cell_toList]
    exact hr u v
  have out : C.output ≠ p.val := by
    intro eq
    have h := (hr c.1 c.2).trans hc
    change WireEval.val C (oneEach c.1 c.2) C.output = true at h
    rw [eq, WireEval.val_input (n := n+m) (by simp [oneEach]) p.isLt] at h
    exact Bool.noConfusion (cp.symm.trans h)
  have reads := DeleteInput.read_of_separation C hm p out (cell a.1 a.2) (cell b.1 b.2)
    ordered ((evalCell _ _).trans ha) ((evalCell _ _).trans hb)
  let src := dropWire (n := n+m) (m := n'+m') p.val
  have compute (u : Fin n') (v : Fin m') :
      circuitFun (n+m) C (DeleteInput.pull src (cell u v)) = tableEntry t' u v := by
    change C.eval (List.ofFn (DeleteInput.pull _ _)) = _
    rw [embed u v]
    exact (hr _ _).trans (table u v)
  obtain ⟨D, legal, eqv, size⟩ := DeleteInput.deleteInput C hm src p
    (by simp [src, dropWire]) reads ⟨cell u0 v0, (compute u0 v0).trans off⟩
  refine ⟨D, legal, by omega, ?_⟩
  intro u v
  rw [← cell_toList u v]
  change circuitFun (n'+m') D (cell u v) = _
  rw [eqv]
  exact compute u v

theorem dropTwin : RepSizeAtMost (@tableEntry 4 6 287486) 12 →
    RepSizeAtMost (@tableEntry 4 5 39294) 11 :=
  smaller 287486 39294 (id : Fin 4 → Fin 4) (Fin.castSucc : Fin 5 → Fin 6)
    9 (0,5) (0,0) (0,1) (by decide +kernel)

end Transfer

end L_meta_60478_aux

theorem L_meta_60478 : (¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (287486 : ℕ).testBit (6 * u.val + v.val)) 12)) := by
  intro h
  exact L_meta_60478_aux.minorLower (L_meta_60478_aux.Transfer.dropTwin h)

namespace L_meta_76080

def C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [14, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩], 26⟩

theorem basis : PEqualNP.MetaComplexity.Monotone2 C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt
  decide +kernel

theorem sz : C.size ≤ 15 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rep : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2357266767 (6 * i.val + j.val)) C := by
  unfold PEqualNP.Represents.Represents
  decide +kernel

end L_meta_76080

theorem L_meta_76080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2357266767 (6 * i.val + j.val)) C :=
  ⟨L_meta_76080.C, L_meta_76080.basis, L_meta_76080.back, L_meta_76080.sz, L_meta_76080.rep⟩

namespace PNP124138

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def collapse {n : Nat} (p : Fin n) (u : Fin (n+1)) : Fin n :=
  if h : u.val < n then ⟨u.val,h⟩ else p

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

theorem duplicateRow {n m s : Nat} (A : Fin n → Fin m → Bool) (p : Fin n) (rep : RepSizeAtMost A s) :
    RepSizeAtMost (fun u v => A (collapse p u) v) (s+1) := by
  obtain ⟨C,hC,sz,rep⟩ := rep
  let φ (i : Nat) := if i<n then (if i=p.val then n+1+m else i) else if i<n+m then i+1 else i+2
  let g : Gate := ⟨.or,[p.val,n]⟩
  let gs := C.gates.map fun k => ({op:=k.op, inputs:=k.inputs.map φ} : Gate)
  refine ⟨⟨g::gs,φ C.output⟩,?_,?_,?_⟩
  · intro k h
    rcases List.mem_cons.mp h with rfl | h
    · simp [g]
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      simpa using hC j hj
  · simpa [Circuit.size,gs] using Nat.succ_le_succ sz
  intro u v
  let old := oneEach (collapse p u) v
  let X := oneEach u v
  let flag := decide (p.val=u.val) || decide (n=u.val)
  let start := X ++ [flag]
  have sizeOld : old.length = n+m := by simp [old,oneEach]
  have sizeX : X.length = n+1+m := by simp [X,oneEach] <;> omega
  have sizeNew : start.length = n+m+2 := by simp [start,sizeX]; omega
  have shift (k i : Nat) : φ i = start.length+k ↔ i=old.length+k := by
    rw [sizeOld,sizeNew]
    simp only [φ]
    split_ifs <;> omega
  have reads (i : Nat) : old.getD i false = start.getD (φ i) false := by
    rw [show start = X++[flag] from rfl,L_lib_370_aux.getD_snoc,sizeX]
    by_cases h : i<n
    · rw [show old.getD i false = _ from readRow (collapse p u) v i h]
      by_cases hp : i=p.val
      · subst i
        simp only [φ,p.isLt,if_pos,ite_true]
        by_cases hu : u.val<n
        · simp [flag,collapse,hu,show n≠u.val by omega]
        · have hn : u.val=n := by omega
          simp [flag,collapse,hu,hn]
      · rw [show φ i = i by simp [φ,h,hp],if_neg (by omega),show X.getD i false = _ from readRow u v i (by omega)]
        by_cases hu : u.val<n
        · simp [collapse,hu]
        · simp [collapse,hu,hp,show i≠u.val by omega]
    · by_cases h' : i<n+m
      · rw [show φ i = i+1 by simp [φ,h,h'],if_neg (by omega)]
        rw [show old.getD i false = _ from readCol (collapse p u) v i (by omega) h']
        rw [show X.getD (i+1) false = _ from readCol u v (i+1) (by omega) (by omega)]
        simp
      · rw [show φ i = i+2 by simp [φ,h,h'],if_neg (by omega)]
        rw [List.getD_eq_default _ _ (by omega : old.length ≤ i),List.getD_eq_default _ _ (by omega : X.length ≤ i+2)]
  have first : g.op.eval (g.inputs.map fun i => X.getD i false) = flag := by
    change ((oneEach u v).getD p.val false || ((oneEach u v).getD n false || false)) = _
    rw [readRow u v p.val (by omega),readRow u v n (by omega)]
    simp [flag]
  have run := L_lib_370_aux.run φ C.gates old start (fun k _ i => shift k i) reads C.output
  have prior := rep (collapse p u) v
  change C.eval old = _ at prior
  change (⟨g::gs,φ C.output⟩ : Circuit).eval X = A (collapse p u) v
  rw [← prior]
  change ((g::gs).foldl (fun w (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) X).getD (φ C.output) false = _
  rw [List.foldl_cons,first]
  exact run.symm

theorem transpose {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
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

private def big (i j : Fin 6) : Bool := (2357266767 : Nat).testBit (6 * i.val + j.val)
private def archived (i : Fin 4) (j : Fin 6) : Bool := (287486 : Nat).testBit (6 * i.val + j.val)

private def rs : Fin 4 ↪ Fin 6 where
  toFun := ![0,1,4,3]
  inj' := by decide +kernel

private def cs : Fin 5 ↪ Fin 6 where
  toFun := ![5,2,3,0,1]
  inj' := by decide +kernel

private def small (i : Fin 4) (j : Fin 5) : Bool := big (rs i) (cs j)

theorem lowerFrom (low : ¬ RepSizeAtMost archived 12)
    (C : Circuit) (hm : Monotone2 C) (hr : Represents big C) : 15 ≤ C.size := by
  by_contra! hsmall
  obtain ⟨D,hd,ht,hs⟩ := L_meta_26027 6 6 4 5 big rs cs
    (by decide +kernel) (by decide +kernel) (by decide +kernel) C hm hr
  have count : D.size + 2 + 1 ≤ C.size := hs
  have pre : RepSizeAtMost small 11 := ⟨D,hd,by omega,ht⟩
  have turned := transpose small pre
  have enlarged := duplicateRow (fun (j : Fin 5) (i : Fin 4) => small i j) (4 : Fin 5) turned
  have full : RepSizeAtMost (fun (i : Fin 4) (j : Fin 6) => small i (collapse (4 : Fin 5) j)) 12 :=
    transpose _ enlarged
  have eq : (fun (i : Fin 4) (j : Fin 6) => small i (collapse (4 : Fin 5) j)) = archived := by
    funext i j
    exact (by decide +kernel : ∀ (i : Fin 4) (j : Fin 6), small i (collapse (4 : Fin 5) j) = archived i j) i j
  exact low (eq ▸ full)

theorem totalLower (C : Circuit) (hm : Monotone2 C)
    (hr : Represents (fun (i j : Fin 6) => (2357266767 : Nat).testBit (6 * i.val + j.val)) C) :
    15 ≤ C.size := lowerFrom L_meta_60478 C hm hr

end PNP124138
end PEqualNP.Outside.V_meta_124138__k15

theorem PEqualNP.Outside.V_meta_124138__k15 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2357266767 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2357266767 (6 * i.val + j.val)) C →
  15 ≤ C.size)) := by
  exact ⟨PEqualNP.Outside.V_meta_124138__k15.L_meta_76080, fun C hm _ hr => PEqualNP.Outside.V_meta_124138__k15.PNP124138.totalLower C hm hr⟩
