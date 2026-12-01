import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124579__k15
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


namespace SmallFloor

-- Projected lower bound from lean/PEqualNP/Outside/L_meta_60803.lean at 7c7f0676baa76b7382470397224474545443a827 (Apache-2.0).
section Projected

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

def full : ℕ := 22300745198530623141535718272648361505980415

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

def rowM : ℕ := 5445847423328601499764522166702896582657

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

def c0b0Stock : List Nat := [7492, 28675, 32828, 74248, 540816, 2392066, 4654272, 12061440, 13762593]

def c0b0Map0Rows (i : Fin 24) : Fin 24 := ([0, 1, 2, 4, 3, 5, 8, 9, 6, 7, 11, 10, 12, 14, 13, 15, 19, 20, 21, 16, 17, 18, 23, 22] : List (Fin 24)).getD i.val 0

def c0b0Map0 : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := ([([(0x9027, 0), (0x402408, 1), (0xc0, 2), (0x70000, 3)], [(0x804810, 1), (0x300, 2), (0x380000, 3)])], c0b0Map0Rows)

def c0b0Maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := [c0b0Map0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Autos : ∀ f ∈ c0b0Maps, KWAuto 4095 c0b0Stock f := by
  simp only [c0b0Maps, List.mem_cons, List.not_mem_nil, or_false]
  intro f h
  subst h
  · change MonoAuto 4095 c0b0Stock c0b0Map0Rows ∧ _
    refine ⟨by unfold MonoAuto Function.Surjective; decide +kernel, ?_⟩
    intro w h
    exact wordMoveAgreement (by unfold Masked; decide +kernel) (by decide +kernel) h

def c0b0Dictionary : Nat := 0xff0fe1fe8b23fa0b21f784e3f6803ff68023d704e1d2803dd27d67d21d65d20927d20023d20021bc8ffebc8b3ebc8b02b88ffeb88ffcb88b3eb88b3cb88b02b87fd7b87f47b84b90b80b02b80b006784fe6784c24784fe4784fc4784c2477dc7470dc64704c24704c02cc0be25a23e24fdff24fd7f24fd4724f03f249d7e2484fe2484c224803e24800208c0bc087dd7087093085dd40844d608409001a23c017fdf017f4f01720b013f4c01220800fdff00fd7f00f03f009d7c0084fe0084fc00803e00803c008002007dd7007d47007093007003001dd4001d440004d60004c20004c0000446000090000021000003000002

def c0b0LevelsRead11 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 7 9 (unpack 0x91640c1e48bdc45 63 (i - 0))

def c0b0LevelsAt11 : (Nat × Nat × (Nat → List Nat)) := (1, 9, c0b0LevelsRead11)

def c0b0LevelsRead10 (i : Nat) : List Nat :=
  if Nat.ble i 23 then
    unpackKW c0b0Dictionary 7 10 (unpack 0x12348183c917b88a0048b30792af7114000122cc1e48957b88a0048b206122f70ea280122c81842917b88a0048b20610245ee2280122c8183cbe145000048b2060f2f7116600122c8183cbdb388a0048b2060f255ee2280122c8183c917cf000048b2060f245f16780122c8183c917c28a0048b2060f245efa280122c8183c917b8960048b2060f245ee22ca122c8183c917b88b2048b2060f245ed1c45122c8183c912af711448b2060e9e48bdc45122c815307922f711448b2050c1e48bdc45122c690307922f71140891640c1e5ee2280 70 (i - 0))
  else
    unpackKW c0b0Dictionary 7 10 (unpack 0x690307922f711400016348183c917b88a00490308522f7114000 70 (i - 24))

def c0b0LevelsAt10 : (Nat × Nat × (Nat → List Nat)) := (27, 10, c0b0LevelsRead10)

def c0b0LevelsRead9 (i : Nat) : List Nat :=
  if Nat.ble i 95 then
    if Nat.ble i 47 then
      if Nat.ble i 23 then
        unpackKW c0b0Dictionary 7 10 (unpack 0x122c8183a79b388a0048b2060e9e5f0a280122c8183a7922f9e0048b2058c1e48bdc45122c815308122f711448b2054c1e5f0a280122c814308522f711448b2050c1e5f0a280122c81430797b88b3048b2050c1e48be780122c814307922f8b3c48b2044c1e5ee2280122c6983c957b88a0048b1a40c1e5f0a280122c69030792af711448b1a40c1e48bdf4508245903091a388a001092060f2f711400002348183cbdc4500000892054c1e5ee2280022469030797b88a000891640c205ee2280022459030797be8a000891640a183cbdc45 70 (i - 0))
      else
        unpackKW c0b0Dictionary 7 10 (unpack 0x122c8183cbdc48980048b2060f2f7118000122c8183cbdc459a0048b2060f2f6ee2280122c8183cbdb4f000048b2060f2f6cfa280122c8183cbda428a0048b2060f255f3c000122c8183c957c59e0048b2060f255f0e280122c8183c957c28a0048b2060f255efa280122c8183c957b8960048b2060f255ee22c8122c8183c925cf000048b2060f24690a280122c8183c91a3e8a0048b2060f245f3e880122c8183c917c89e0048b2060f245f0e280122c8183c917be9e0048b2060f245efa580122c8183c917be8b2048b2060f245ee244a 70 (i - 24))
    else
      if Nat.ble i 71 then
        unpackKW c0b0Dictionary 7 10 (unpack 0x122c81840957b88a0048b2061024712c000122c8184091c45960048b206102468e2280122c81840917cf000048b20610245f16780122c81840917be8a0048b20610245ee22ca122c8183cda780000048b2060f368b3c000122c8183cda145000048b2060f348514000122c8183cbe7d0000048b2060f2f8b40000122c8183cbe1c5000048b2060f2f853c000122c8183cbe14b000048b2060f2f8516500122c8183cbe145900048b2060f2f850e280122c8183cbdf45980048b2060f2f7d0e280122c8183cbdf428a0048b2060f2f7314000 70 (i - 48))
      else
        unpackKW c0b0Dictionary 7 10 (unpack 0x122cc1e48957c38a0048b30792255efa280122cc1d3c957b88a0048b3074f245efa280122ca983c957b88a0048b2860f255ee2280122ca183c917be8a0048b2860f245ee22ca122c8983cbdc45000048b20650a45ee2280122c8185eea145000048b20612af70ea280122c81848d1c3a8a0048b206122f753c000122c81848bdd3e8a0048b20611245ee2280122c81842d9c45000048b20610af8514000122c81842957b88a0048b20610a468e2280122c81842917be8a0048b20610367114000122c81840be145000048b206102f7116600 70 (i - 72))
  else
    if Nat.ble i 143 then
      if Nat.ble i 119 then
        unpackKW c0b0Dictionary 7 10 (unpack 0x123481844917b88a0048d20610a45ee228012348183cbe145000048d2060f2f711660012348183c957b88a0048d2060f245f3c00012348183c917c59e0048d2060f245efa28012348183c917b88b2848d2058c1e48bdc451234815307922f711448b30852af7114000122cc204abdc45000048b30792af8b3c000122cc1e4abe1c5000048b30792af8514000122cc1e4abdf45000048b30792af7116680122cc1e4abdc45940048b30792af7116400122cc1e4abdbb88a0048b30792ad5ee2280122cc1e4aa57b88a0048b30792a85ee2280 70 (i - 96))
      else
        unpackKW c0b0Dictionary 7 10 (unpack 0x163481844917b88a0058d20610245ee228016348183cbe145000058d2060f255ee228016348183c917be8a0058d2058c1e48bdc451634814307922f711449842957b88a000001240d2148bdc450000490328522f71140001240c2248bdc4500004903085b388a000001240c215ee22cc000049030852af71140001240c2148e2580000049030852388b2c0001240c2148d1c450000490308522f8b3c0001240c2148bdc459400490308522f71164001240c2144917b88a004902a610a45ee22801240a1842917b88a0048d30792af7114000 70 (i - 120))
    else
      if Nat.ble i 167 then
        unpackKW c0b0Dictionary 7 10 (unpack 0x1a40c1e5ee22cc000069030797b671140001a40c1e4abdc450000690307922f9e000001a40c1e48be2cf0000690307922f85140001a40c1e48bdf450000690307922f712c0001a40c1e48bdc459400690307922f71164801a40c1e48bdc459000690307922f68e22801a40c1e48bd9388a00690307922a5ee22801a40c1e48957b88a006903074f245ee22801a40c1b3c917b88a006902c60f245ee22801a40a983c917b88a006902860f245ee22801640ca048bdc45000059028610245ee22801640a183c917b88b2058d30792af7114000 70 (i - 144))
      else
        unpackKW c0b0Dictionary 7 10 (unpack 0x6983c957b88a000001a60f244abdc45000069030917b875140001a40c2248bdc450000690308522f71140001a40c2048bdc45000069030797c28a00000 70 (i - 168))

def c0b0LevelsAt9 : (Nat × Nat × (Nat → List Nat)) := (175, 10, c0b0LevelsRead9)

def c0b0LevelsRead8 (i : Nat) : List Nat :=
  if Nat.ble i 383 then
    if Nat.ble i 191 then
      if Nat.ble i 95 then
        if Nat.ble i 47 then
          if Nat.ble i 23 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x122c6903079a428a2458d2060f2f871430d206112471140041a40c2468e228008245984addc45001048b2061bb88a002091640c3485140031a40b183c917b8042481840bdc45000849030797be8a001092060f2f71200021240a183cbdc45023481844bdc45000469030817b88a0008d2060f2f7d140011a40b183cbdc45022c81940bdc450004590286102f71140892058c1e5ee22811240a9840bdc45022469030797be8a0448b2860f2f7d140891640c2068e2281122c81840bdf45 63 (i - 0))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x122c8183cbe1cf002459030797c38b2048b2060f2f87140091640c1e5f0a44a122c8183cbdfc5002459030797be913048b2060f2f7d180091640c1e5ee244d122c8183c965cf002459030792af9f4448b2060f255f227891640c1d3cda780122c81630797c28a245902a61036711448b2054c205f0a2891640a1842d9c45122c81430857c28a245902860f368b3c48b2050c1e5f3e8091640a183cbe2d0122c81430797b98a245902860f2f711848b2050c1e492e7891634c1e4abe1c5 63 (i - 24))
        else
          if Nat.ble i 71 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x122c81840d214500245903081a388b3048b206103071140091640c205f3e800122c81840be2d0002459030817c38a0048b206102f85165091640c205efa2cc122c81840bdcc5002459030817b88c0048b206102f71166891640c204ae2580122c8184095c45962459030812af9e0048b20610255f167891640c20492e780122c8183cde1c500245903079b438a0048b2060f3487140091640c1e690a780122c8183cd21459024590307983e8a0048b2060f2fa1440091640c1e5f22800 63 (i - 48))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x122c81942be145002459032852af711448b20650a468e22891640ca148bdf45122c81868ea145002459030bdd438a0048b20612af753c0091640c2468ea780122c81844d9c45002459030897c28a0048b20611255ee22891640c2248d1c45122c81844917be8a245903085bb88a0048b20610b67d140091640c21690a280122c81842be1c500245903082145960048b206103897380091640c207116700122c81840ddc4500245903081b459e0048b20610367d140091640c206ce22ca 63 (i - 72))
      else
        if Nat.ble i 143 then
          if Nat.ble i 119 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x122cc1e4ad214500245983c95a3e8a0048b30792af913c0091660f255f0e2c8122cc1e4abe1c500245983c957b8913448b30792ab5ee22891660f2550be2cf122cc1d3cd9f4500245983a797c38a0048b3074f255f3c0091658c1e4abdc45122ca9840957b88a2459430852af711448b28610a468e22891650c1e690a280122ca183cbe1c5002459430797c28b2848b2860f2f7d166091650c1e5ee22cd122ca183c957cf002459430792af8b3c48b2260f2f7f140091640ca16ce2280 63 (i - 96))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x12348183cbdc459a2469030792af9e0048d2060f255f167891a40c1e492e780123481630797c28a246902a60f2f851448c2061234711400916650a55ee2280122cc224abdc4500245984295bb88a0048b30852af871400916610a550bdc45122cc204ae22cb00245984095bb88a0048b30812af8b3c00916610255f0e280122cc204abdc459a2459840954af711448b30796af87140091660f285f0e280122cc1e50bdc459a245983c95bc38a0048b30792b687140091660f25690e280 63 (i - 120))
        else
          if Nat.ble i 167 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x1234c1e4abdc459a246983c955af711448d30792a95ee22891a58c1e4abdc451234a983c957b88a246903089b388a0048d206112f85140091a40c224abdc4512348184491a388a24690308922f7d1448d20610b671140091a40c215f0a280123481842957b88a246903085234711448d20610a45efa2891a40c1e6d1678012348183cd2145002469030797cfa00048d2060f2f8b400091a40c1e5f0e28012348183cbe145942469030797be8b3048d2060f2f73140091a40c1e5ee2300 63 (i - 144))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x1240c2148e25d100248184291c4896004903085234711640920610a45ee244a1240c2144d9c45002481842892af71144903085124712c00920610a248d1c451240b1844917b88a24816308522f71144902a650a45ee22892054c2248bdc451240a9842d9c45002481530797b88c0049028690a45ee22892050c216ce22801240a1842bdc4598248143085238960049028610a471165892050c2148be2cf1234c224abdc45002469842957b88a0048d30792af8b3c0091a60f255f0e280 63 (i - 168))
    else
      if Nat.ble i 287 then
        if Nat.ble i 239 then
          if Nat.ble i 215 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x1240ca148be2cf002481942917b88b284903089b388a00009206112f71166001240c224abdc4500248184491c4b000049030892388b2c009206112468e22801240c2248be2cf002481844917b88b284903085c4b9c0000920610b88b380001240c216ee2280002481842da2cf00004903085b388b2800920610b671164001240c2168e22cc002481842bdc48980049030857b88b3400920610a5712c0001240c214ae22cb002481842957c59e0049030852af711640920610a4973c000 63 (i - 192))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x12650a55ee22800024c224abdc4500004984295c45960000930852b7711400012610a55ee22cd0024c214abdc45900049842954af711400930852a85ee228012610a24abdc450024a9842957b88a0049430852af711400928610a468e22801250c2148bdc45942481b44917b88a00490348922f711400920690af85140001240d214abdc45002481a42917be8a004903285b388a0000920650af71166001240ca14abdc4500248194291c4b000049032852388b2c00920650a468e2280 63 (i - 216))
        else
          if Nat.ble i 263 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x1634c224abdc45002c69840957b88a0058d30792af871400b1a60f2556bdc451634c1e4aa17b88a2c69630792af711458d2860f255ee228b1a50c1e48bdf45163481844d9c45002c69030897c28a0058d20611255ee228b1a40c2248d1c45163481844917be8a2c6903081b388a0058d206102f851400b1a40c204abdc4516348184091a388a2c690308122f7d1458d2060f34851400b1a40c1e5f0e280163481630797c28a2c6902860f2f851450b2061234711400934852af7114000 63 (i - 240))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x1640da248bdc45002c81944917b88a0059032817c28a0000b206502f71166001640ca04abdc45002c81940917cf0000590328122f8b3c00b20650245efa2801640ca048bdc45942c816308922f71145902c610245ee228b2054ca048bdc451640a1942917b88a2c814308922f71145902861036711400b2050c205f0a2801640a1840bdc45982c814308123896005902861024711658b2050c2048be7801640a1840917c59e2c81430797c28b205902860f2f712260b2050c1e48be44f 63 (i - 264))
      else
        if Nat.ble i 335 then
          if Nat.ble i 311 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x1a40b183c917c59e34816307922f85146902c60f245efa28d2058c1e48bdc4b1a40b183c917b88a34815308922f71146902a610245ee228d2054c1e5f0a2801a40a1844917b88a34814308522f71146902860f2f851400d2050c1e5ee22cc1a40a183c917cf0034814307922f8b3c6902260f2f711400d1e40b183cbdc4516650255ee2280002cc204aa17b88a005983c9542f711640b28610255ee22801650c2048bdf45002ca1840917b88b2859430792af711640b2860f245ee244a 63 (i - 288))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x1a40c1e48bddbe8a348183c917b89328690307922f712250d2060f245ec9f451a40c1e48ad7b88a348183c9152f7d146903074f36711400d2060e9e5f0a2801a40c1d3c917cf00348183679b388a00690306cf2f851400d2060d9e4abdc451a40c1b3c91a388a34818367922f9e00690306cf245efa28d2058c245ee1d451a40b1844917b88a34816308522f71146902c610245ee228d2058c1e5f0a2801a40b183cbdc45983481630797b671146902c60f255ee228d2058c1e48be780 63 (i - 312))
        else
          if Nat.ble i 359 then
            unpackKW c0b0Dictionary 7 9 (unpack 0x1a40c1e5ed214500348183ca97c28a0069030792af9e0000d2060f255f167801a40c1e4abe1c500348183c957c28a0069030792af7d1400d2060f255ee25801a40c1e4abdc4592348183c957b88b2069030792af64e228d2060f2556bdc451a40c1e4aa97b88a348183c925cf00006903079234851400d2060f2468fa2801a40c1e48be7d100348183c917c99e00690307922f913c00d2060f245f0e2801a40c1e48bdf4f00348183c917be9600690307922f7d1648d2060f245efa2c8 63 (i - 336))
          else
            unpackKW c0b0Dictionary 7 9 (unpack 0x1a40c1e6d3c00000348183cda2cf00006903079b428a0000d2060f3485140001a40c1e5f3e80000348183cbe2d0000069030797c38a0000d2060f2f853c0001a40c1e5f0a58000348183cbe145940069030797c28b2400d2060f2f850e2801a40c1e5efa2cc00348183cbdf438a0069030797be851400d2060f2f770a2801a40c1e5ee628000348183cbdc49980069030797b8913000d2060f2f71180001a40c1e5ee22cd00348183cbdbb88a0069030797b69e0000d2060f2f6cfa280 63 (i - 360))
  else
    if Nat.ble i 431 then
      if Nat.ble i 407 then
        unpackKW c0b0Dictionary 7 9 (unpack 0x1a40c2248bdf45003481844917b89e00690308922f712c00d20611245ee22ca1a40c2248bdc45003481844917b87d14690308922f68e228d20611244abdc451a40c2246917b88a3481842d9c45000069030857c28a0000d20610a55ee22801a40c2148d1c45003481842917be8a006903081b388a0000d206102f85140001a40c205ee22cc003481840957b88a0069030812388b2c00d206102468e22801a40c2048be780003481840917c59e00690308122f7d1400d20610245ee22ca 63 (i - 384))
      else
        unpackKW c0b0Dictionary 7 9 (unpack 0x1a40da45ee1d45003481b44917b88a00690348922f711400d20651245ee22801a40ca148bdc4500348185eea145000069030957b8751400d206123470ea2801a40c245eea780003481848bdd3e8a0069030917b8791400d206113671140001a40c225f0a280003481844bdc45980069030897b8851400d206112f6ce22801a40c224abdc4500348184491c4b000069030892388b2c00d20611246ce22801a40c2248d1c45003481844917cf0000690308922f8b3c00d20611245f0a280 63 (i - 408))
    else
      if Nat.ble i 455 then
        unpackKW c0b0Dictionary 7 9 (unpack 0x1a60f255ee22c90034c1e4abdc4590006983c957b7711400d30792ad5ee22801a60f2556bdc450034c1e4aa97b88a006983c954af711400d30792a85ee22801a60f244abe1c50034c1e48957be8a006983c912ab5ee228d3074f255ee22801a60e9e48bdf450034c1b3c957b88a0069630792af711400d2c60f245efa2801a58c1e48bdc459434b183c917b4711469630792255ee228d2a60f255ee22801a50c1e4abdc450034a183c917be8a00694307922f711650d2260f2f7114000 63 (i - 432))
      else
        unpackKW c0b0Dictionary 7 9 (unpack 0x81b44917b88a00010328922f711400020650a248bdc450040c1b44917b88a00816308922f71140102c60f245ee22c92058c1e48bd9388a40b18367922f7114814328522f711401028611245ee22802050c2148bdc459040a18428922f711469844957b88a0000d30892255ee22801a610a55ee22800034c204abdc4500006983c957c59e0000d30792af87140001a60f255f0a2800034c1e4abdf4500006983c957b88b3400d30792af7116500 63 (i - 456))

def c0b0LevelsAt8 : (Nat × Nat × (Nat → List Nat)) := (478, 9, c0b0LevelsRead8)

def c0b0LevelsRead7 (i : Nat) : List Nat :=
  if Nat.ble i 383 then
    if Nat.ble i 191 then
      if Nat.ble i 95 then
        if Nat.ble i 47 then
          if Nat.ble i 23 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x834b1848d1c45083481b48d1c4508348186ee22800834818690a2800640b1844917b80634c1e4aad7b80634b183c957b8063481630797c20440ca05ee22800440a1840bdc450440a183cbdc480424a183cbdf45042481840d1c45042481840bdf4504248183cbdf480240da25ee22800240b1844bdc450240b1840bdc450240a9940bdc45023481844d1c45023481844bdf45023481840d1c45023481840bdf45022c81940bdf45 56 (i - 0))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x122ca183c965cf122c81942ddc45122c81942d9f45122c81942d2145122c81942be1c5122c81844ddc45122c81844d9f45122c81844d2145122c81844be1c5122c81840d1cc5122c81840d1c46122c81840c1f45122c81840bdf46122c81840965cf0e3481844e22800c40da248e22800c40b184491c450c34c224ae22800c34818450a2800c348184495c450c348184491f450a348183cddc450a348183cd1c450834c256ee2280 56 (i - 24))
        else
          if Nat.ble i 71 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1234c214abe1c5123481844ddc45123481844d9f45123481844d2145123481844be1c5123481842ddc45123481842d9f45123481842d2145123481842be1c512348183cc1f4512348183cbdf4612348183c965cf1230c256ee228012308186ee22801230818690a280122cca14addc45122cca14abe1c5122cc224addc45122cc224abe1c5122cc2150ddc45122ca1842ddc45122ca1842d2145122ca183cc1f45122ca183cbdf46 56 (i - 48))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1240c2171227001240c216ee22c81240c216ce244a1240c2168e244c1240c215ee244d1240c214b2e7801240c214ae25d11240c214ae244b1240c2144ddc451240c214495c4b1240b1844d9c451240b1842d9c451240b183cbdc461240a9942d9c451240a9844d9c451240a9840bdc461240a1a42be1451240a1842e25ce1240a1842e22ce1240a1842da2cf1240a1842925cf1234c224addc451234c224abe1c51234c214addc45 56 (i - 72))
      else
        if Nat.ble i 143 then
          if Nat.ble i 119 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1240d215f0e2801240ca1712e7001240ca171167001240ca16ee22801240ca16d167801240ca16ce22ca1240ca168e22cc1240ca15ee22cd1240ca14ae25801240ca14ae22cb1240ca14abe2cf1240ca1492e7801240c22712e7001240c2271167001240c226ee22801240c226d167801240c226ce22ca1240c2268e22cc1240c225ee22cd1240c224ae25801240c224ae22cb1240c224abe2cf1240c22492e7801240c21713a880 56 (i - 96))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x12610a556bdc4512610a550e22cb12610a24addc451258c224abdc451258c214abdc451254ca14abdc451254c224abdc451250d214abdc451250c216ee22801250c216ce22ca1250c2168e22cc1250c215ee22cd1250c214ae25801250c214ae22cb1250c214abe2cf1240da25f0a2801240da24abdc451240da248bdf451240d226ce22801240d225f0a2801240d224abdc451240d2248d1c451240d2248bdf451240d21690a280 56 (i - 120))
        else
          if Nat.ble i 167 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x163481840d9f45163481840d2145163481840be1c5142cc256ee2280142c8186ee2280142c818690a280126d1255ee228012691255ee228012690a55f0e28012690a550bdc4512650a5711658012650a56ee228012650a55ee22cd12650a552bdc451261125711658012611256ee228012611255ee22cd126112556bdc45126112552bdc4512610a86ee228012610a85ee22cd12610a5712258012610a56ee22c812610a55ee244d 56 (i - 144))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1640a9940be1451640a1942be1451640a1844d9c451640a1840e25ce1640a1840e22ce1640a1840da2cf1640a1840c1c451640a1840be7d01640a1840bdcc51640a1840bdc461640a1840925cf1640a183cbe4501634c224addc451634c224abe1c51634c204addc451634c204abe1c51634c1e50be1c51634a183cd21451634a183cbe1c5163481844ddc45163481844d9f45163481844d2145163481844be1c5163481840ddc45 56 (i - 168))
    else
      if Nat.ble i 287 then
        if Nat.ble i 239 then
          if Nat.ble i 215 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1650c1e4abe44f1640da25f0a2801640da24abdc451640da248bdf451640ca26ce22801640ca25f0a2801640ca24abdc451640ca248d1c451640ca248bdf451640ca06d167801640ca0690a2801640ca05f3e8001640ca05f168001640ca05f0e2801640ca05f0a2ca1640ca05efa2cc1640ca05ee62801640ca05ee23001640ca05ee22cd1640ca04abe7801640ca04abe2cf1640ca0492e7801640b1844d9c451640b1840d9c45 56 (i - 192))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x166d1255ee228016651255ee228016650255f1678016650255f0e28016650255ee22cd166502552bdc4516610285f0e2801660f285ee244d1660f2550be44f1658c224abdc451658c204abdc451654ca04abdc451650ca14abdc451650c224abdc451650c206cfa2801650c206ce22ca1650c205f0e2801650c205ee22cd1650c204ae25801650c204ae22cb1650c204abe7801650c204abe2cf1650c1e5f0a44a1650c1e5ee244d 56 (i - 216))
        else
          if Nat.ble i 263 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40b183cbe7d01a40b183cbe2d01a40b183cbe1c51a40b183cbe14f1a40b183cbe14b1a40b183cbe1451a40b183cbdec51a40b183cbdcc51a40b183cbdc461a40b183c925cf1a40a9844d9c451a40a9844be1451a40a9840be1451a40a1844d9c451a40a1844be1451a40a1842d9c451a40a1842be1451a40a183cda2cf1a40a183cbe7d01a40a183cbe2d01a40a183c925cf1a409184491c451a4089844bdc451a3881848d1c45 56 (i - 240))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c1e54be1c51a40c1e4b2e7801a40c1e4abe7d11a40c1e4abe4cf1a40c1e4abe44f1a40c1d3cda7801a40c1b3cddc451a40c1b3cda7801a40c1b3cd9f451a40c1b3cd21451a40c1b3cbe1c51a40c1b3c957cf1a40b185eea1451a40b1848bdd4f1a40b1844d9c451a40b1844be1451a40b1842d9c451a40b1842be1451a40b1840d9c451a40b1840be1451a40b183cda7801a40b183cda2cf1a40b183cda1451a40b183cd2145 56 (i - 264))
      else
        if Nat.ble i 335 then
          if Nat.ble i 311 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c20492e7801a40c1e6f0e2801a40c1e6d267801a40c1e6d0e2801a40c1e690e2801a40c1e690a7801a40c1e690a2c91a40c1e64d9f451a40c1e60fa2801a40c1e5f268001a40c1e5f0e7801a40c1e5f0e2c91a40c1e5f0e2801a40c1e5f0a4ca1a40c1e5efe2801a40c1e5efa4cc1a40c1e5efa44c1a40c1e5efa3001a40c1e5eee1c51a40c1e5ee24cd1a40c1e5ee244d1a40c1e56be1c51a40c1e56be1451a40c1e54d2145 56 (i - 288))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c2248bdf451a40c2246d9c451a40c2246be1451a40c224691c4b1a40c216ee22801a40c216cfa2801a40c21690a2801a40c215f0e2801a40c2085165801a40c206ee22801a40c206cfa2801a40c20690a2801a40c2068e22cc1a40c205f3e8001a40c205f168001a40c205f0e2801a40c205f0a2ca1a40c205efa2cc1a40c205ee62801a40c205ee23001a40c205ee22cd1a40c204ae22cb1a40c204abe7801a40c204abe2cf 56 (i - 312))
        else
          if Nat.ble i 359 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c224ae25801a40c224ae22cb1a40c224addc451a40c224ad9c451a40c224ad1c451a40c224abe7801a40c224abe2cf1a40c224abe1c51a40c224abe1451a40c224abdf451a40c224abdc4f1a40c224abdc4b1a40c224abdc451a40c22492e7801a40c2248ddc451a40c2248d9f451a40c2248d21451a40c2248d1f451a40c2248d1c4f1a40c2248d1c4b1a40c2248d1c451a40c2248be1c51a40c2248bdf4f1a40c2248bdf4b 56 (i - 336))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c2268e22cc1a40c2268e21451a40c2268ddc451a40c2268d9c451a40c2260e22801a40c225f3e8001a40c225f168001a40c225f0e2801a40c225f0a7801a40c225f0a5801a40c225f0a2ca1a40c225f0a2801a40c225f0a1c51a40c225efa2cc1a40c225efa1c51a40c225efa1451a40c225ee62801a40c225ee23001a40c225ee22cd1a40c225ee21c51a40c225eddc451a40c225ed9f451a40c225ed21451a40c224ce2280 56 (i - 360))
  else
    if Nat.ble i 575 then
      if Nat.ble i 479 then
        if Nat.ble i 431 then
          if Nat.ble i 407 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a40c34750a2801a40c2f790a2801a40c2f750e2801a40c255eea7801a40c255ee1e451a40c2468ea7801a40c2468e1e451a40c245ef1f451a40c22852c0001a40c2285165801a40c22712e7001a40c2271167001a40c226ee22801a40c226d3c0001a40c226d167801a40c226d0a2801a40c226cfa2801a40c226ce27801a40c226ce25801a40c226ce22ca1a40c226ce22801a40c226ce1f451a40c226cddc451a40c22690a280 56 (i - 384))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a44c225ee22801a44c1e5efe2801a44b183cbdc451a40daf750a2801a40da55ee1d451a40da468e1d451a40da45ee9f451a40da25f0a2801a40da24abdc451a40da248bdf451a40d226ce22801a40d225f0a2801a40d224abdc451a40d2248d1c451a40d2248bdf451a40ca26ce22801a40ca25f0a2801a40ca24abdc451a40ca248d1c451a40ca248bdf451a40ca16ce22801a40ca14abdc451a40ca148d1c451a40ca148bdf45 56 (i - 408))
        else
          if Nat.ble i 455 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a58c1e5ed21451a58c1e4abe7801a58c1e4abe2cf1a58c1e4abe1c51a58c1e4abe1451a58c1e4abdf451a58c1e4abdc4b1a58c1e4abdc451a58c1e48d1f451a58c1e48bdf4f1a54c224abdc451a54c204abdc451a50c224abdc451a50c2248d1c451a50c214abdc451a50c2148d1c451a50c1e690a2801a50c1e5f0e2801a50c1e5f0a2ca1a50c1e5efa2cc1a50c1e5ee22cd1a50c1e4abe7801a50c1e4abe2cf1a48c2248e2280 56 (i - 432))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a60f2556be1c51a60f2556be1451a60f2556bdf451a60f2556bdc451a60f2554be1c51a60f2550be2cf1a60e9e6cfa2801a60e9e5f0e2801a60e9e4abe7801a60d9e4addc451a60d9e4abe1c51a58c255ee1d451a58c245ee9f451a58c224abdc451a58c214abdc451a58c204abdc451a58c1e690a2801a58c1e5f0e2801a58c1e5f0a2ca1a58c1e5f0a1c51a58c1e5efa1c51a58c1e5efa1451a58c1e5ee22cd1a58c1e5eddc45 56 (i - 456))
      else
        if Nat.ble i 527 then
          if Nat.ble i 503 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a610255ee22cd1a6102556bdc451a6102552bdc451a60f2d5f0e2801a60f2b5f0e2801a60f2b5ee22cd1a60f2b5eddc451a60f285f0e2801a60f285ee22cd1a60f256f0e2801a60f256d0e2801a60f25690e2801a60f25690a2801a60f2568fa2801a60f255f267801a60f255f227801a60f255f0e2c91a60f255f0e2c81a60f255f0e2801a60f255efa2c91a60f255ee24cd1a60f255ee24ca1a60f255ee244d1a60f2556be2cf 56 (i - 480))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x1a611255efa2801a611255ee22cd1a611255ee22ca1a611255ee22801a611255ee21c51a611255eddc451a611255cbdc451a6112556bdc451a6112552bdc451a6112550bdc451a611244addc451a611244ad1c451a611244abe1c51a611244abdf451a611234abdc451a6112348d1c451a610a56ee22801a610a55f0e2801a610a556bdc451a610a550bdc451a6102571165801a610256ee22801a610255f167801a610255f0e280 56 (i - 504))
        else
          if Nat.ble i 551 then
            unpackKW c0b0Dictionary 7 8 (unpack 0x2050ca148be2cf2050c226ce22802050c225ee22cc2050c2248e25802050c2248e22cb2050c2248be2cf2050c216ce22c82050c215ee244c2050c2148e244b2050c2144d9c452050c214491c4b1e40b1844bdc451c40c2468e22801a6d1255ee22801a691255ee22801a651255ee22801a650a55ee22801a6112571165801a611256ee22801a611256ce22801a6112568e22801a611255f167801a611255f0e2801a611255f0a280 56 (i - 528))
          else
            unpackKW c0b0Dictionary 7 8 (unpack 0x2058c224abdc452058c2248e25802058c2248e22cb2058c2248d9c452058c2248d1c452058c2248be7802058c2248be2cf2058c2248bdc4f2058c2248bdc4b2058c2248bdc452058c1e5f0a2c92058c1e5eee1452058c1e5ee24cc2058c1e48be4cf2058c1b3cd9c452058c1b3cbe1452058c1b3c917cf2054da248bdc452054ca248bdc452050da248bdc452050d2248bdc452050ca15ee22cc2050ca148e25802050ca148e22cb 56 (i - 552))
    else
      if Nat.ble i 623 then
        if Nat.ble i 599 then
          unpackKW c0b0Dictionary 7 8 (unpack 0x206512468e228020651245f1678020651245ee22ca20650a26ce228020650a24abdc4520650a248e258020650a248d1c452060da26ce22802060da25f0a2802060da24abdc452060da248d1c452060da248be7802060da248bdf452058da45ee1d452058da248bdc452058d2248bdc452058ca248bdc452058ca148bdc452058c245ee1e452058c226ce22802058c225f0a2802058c225ee22cc2058c225ee21452058c225ed9c45 56 (i - 576))
        else
          unpackKW c0b0Dictionary 7 8 (unpack 0x2c60d9e48d1c4528650a45ee22ca28611255ee228028611245ee22ca28610a55ee22c828610a45ee244a28610a24abdc45206d12f8514000206d12f7116600206d12f6ce2280206d1255ee2280206d1245f3c000206d1245f16780206d1245f0a280206d1245efa280206d1245ee22ca206d1245ee2280206d1245ed1c45206d1244abdc4520651367114000206512f711660020651255ee22802065124712c00020651247116580 56 (i - 600))
      else
        unpackKW c0b0Dictionary 7 8 (unpack 0x36892af711400036892255ee228032892af711400032851255ee228030892ab5ee228030892a85ee228030852a85ee22c8308512550bdc4530792ab5ee22c9306d1255ee2280306cf2556bdc452c611255ee22802c611245efa2802c611245ee22ca2c611245ee1f452c611244abdc452c60f255ee22c92c60f255ec9c452c60f245eedf452c60f245ee24ca2c60d9e4abdc45 56 (i - 624))

def c0b0LevelsAt7 : (Nat × Nat × (Nat → List Nat)) := (645, 8, c0b0LevelsRead7)

def c0b0LevelsRead6 (i : Nat) : List Nat :=
  if Nat.ble i 191 then
    if Nat.ble i 95 then
      if Nat.ble i 47 then
        if Nat.ble i 23 then
          unpackKW c0b0Dictionary 7 7 (unpack 0xe40da271140072058c22711438d206113e8a18da24ae22800c6112556e22862c611257114316308923e8a1881b450a2800c40da24ae2286206d1247d143102c611428a1869844961c50c34818450e2842c6d234711420d3695bb88a1069856ddc450834b186ee22841a58c34851420d206dbb88a1069036d21450658c224abdc032058c226ce011032817be8a0481b44bdf45 49 (i - 0))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x1640da25f0e28b206513771145903289b3e8a2c81944d21451640ca25f0e28b20650307d1459032817be8c2c81940965cf126d1255f0e28934892b7711449a44957c38a24a1842965cf1240da2690a289206d12f87144903489bb88a2481a44d9f451240d22690a289206912f871449032852cb9e2481844965cf103481871140081a40c37711440d2061a388a206903095c45 49 (i - 24))
      else
        if Nat.ble i 71 then
          unpackKW c0b0Dictionary 7 7 (unpack 0x1a40c225efa30d20611277114690308933e8a3481844965cf1a40c22470a58d206103473146903081a388c3481840bdf461a40c204b2e78d2060fb7711469030798c38a348183cc5f451a40c1e5f0e38d2060f2f7d1c69026611388a34812308a1451a38c256ee228d1c40c37711468e2061a428a2cda24abe1c516651256ee228b32892af871459430812cb9e2c81b44d2145 49 (i - 48))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x1a40ca2690a28d206512f87146903285bb88a3481942d9f451a40c34790a28d20617bc87146903089bc38a3481844de1451a40c226efa28d2061137712c6903089bb88a3481844da1c51a40c226cfa58d20611367d146903089ab88a3481844d21c51a40c22690a78d206113485146903089a398a3481844d1c461a40c2260fa28d206112f873c69030897c38a3481844bdfc5 49 (i - 72))
    else
      if Nat.ble i 143 then
        if Nat.ble i 119 then
          unpackKW c0b0Dictionary 7 7 (unpack 0x1a58c1e690e28d2c60f2f873c69630792cb9e34a1844ddc451a50c22690a28d28610b7711469430792cb9e3499844e22801a48c22851400d2461127711469230892b88a3491844920451a44c226ae228d226112f7f1469036d1d428a3481b5eea1c51a40da2690a28d206d12f87146903489bb88a3481a44d9f451a40d22690a28d206912f87146903289bb88a3481944d9f45 49 (i - 96))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x1a650a55f0e28d3089737711469844a1bb88a34c224ee22801a611256f0e28d30892b785146984495bbe8a34c224addc451a611256d0e28d30892b67d146984495a438a34c224ad21451a6112568fa28d30892af871469844953b88a34c2246ddc451a61123690a28d30891a5712c69842a1bb88a34c1e56de1c51a60f2b690e28d2c617ba871469630957ba9e34b183cde1c5 49 (i - 120))
      else
        if Nat.ble i 167 then
          unpackKW c0b0Dictionary 7 7 (unpack 0x2050da25f0a290286913671148143285c4b9c40a1942925cf2050c22712e71028611388b388143089b459e40a1844925cf2050c217122710246d124711481136897b88a38c256ee22801c5cc2468e228e2c6123471147103891a388a3881b48d1c451c40c37711400e2061a428a0069b44957c38a34d224addc451a691255f0e28d32892b7711469944957c38a34ca14addc45 49 (i - 144))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x2058c22852c0102c6113897388163089c459c40b1844ddc452058c226d3c0102c611368b3c8163089b389e40b1844d9c4b2058c226ce22902c61133711481630898388a40b1844be7d02058c225f0a7902c6112f731481630897b88c40b184499c452058c22492e7902c6102f71188163079b499e40b183cbe4d02058c1b3cda7902a6d12f85148153289b388a40a9940bdc46 49 (i - 168))
  else
    if Nat.ble i 287 then
      if Nat.ble i 239 then
        if Nat.ble i 215 then
          unpackKW c0b0Dictionary 7 7 (unpack 0x206513897380103289c459c0081944ddc450040ca26d16780206513671165103289a388b3081944bdc459a40ca24ae25802065125711659032892af8b3c81944925cf0040ca144ddc4520650a24ae2590306d13771148183689b4f0040c1b44d9f452060da2690a290306d12f871481836892af9e40b1b5eea1452058da25f0a2902c6913671148163289b388a40b185ef2145 49 (i - 192))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x206d12f851651036897c28a0081b44be1438a40da25efa2cc206d12f7d0e29036897be851481b44bdcc50040da25ee2300206d12f711669036897b7711481b44bdb3e8a40da25ed2145206d126711401036892af9e0081b44957c59e40da24abe1c5206d1255f0a29036892af7d1481b44957b88a40da2492e780206d124690a29036892347d1481b44917c38a40da248bdf45 49 (i - 216))
      else
        if Nat.ble i 263 then
          unpackKW c0b0Dictionary 7 7 (unpack 0x2c60d9e690a29536892af7114a9944957b88a50da24abdc4528691255ee22943089b388b28a1844bdc459a50c224ae25802861125711659430892af8b3ca1842d9c489450c215ee244d28610a5712259236892388a0091730892388a44da25ee22802258c225ee22903689b4f000081b44da2cf0040da26d0a280206d134851401036897cfa00081b44be2d00040da25f0e280 49 (i - 240))
        else
          unpackKW c0b0Dictionary 7 7 (unpack 0x2c6113671165163089b387d14b1844be1c50058c225f0a1c52c6112f7d0e29630897be8514b1844bdc459a58c225ee21c52c61125712c01630892b88b2cb184495bb88a58c224ad9c452c6112568e229630892af9e00b1844957c59e58c224abdc4f2c611255ee259630892af7114b1844917be9e58c1e5f0a4ca2c60f2f770e29630797b89334b183c957c99e58c1b3cddc45 49 (i - 264))
    else
      if Nat.ble i 311 then
        unpackKW c0b0Dictionary 7 7 (unpack 0x36892255f0e29b44912af7d14ca24ae22cb00651256ee228032892af711669944955af7114ca24aa57b88a650a24addc4530895af871401844ad7b88714c2150bdc489a610a550e244b30795af71266983c955af933cc1b4495bb88a60da24abe1c5306cf2b6ee229636892af7114b1a44957b88a58ca24abdc452c650a55ee229630957b87914b1848bde3e8a58c226cfa280 49 (i - 288))
      else
        unpackKW c0b0Dictionary 7 7 (unpack 0x1b44957c59e00da24abe1c5006d1255f0a28036892af7d1401b44957b88b34da24abdc45946d1255ee228036892af6ee229b44955af7114da24aa57b88a6d12550bdc45 49 (i - 312))

def c0b0LevelsAt6 : (Nat × Nat × (Nat → List Nat)) := (323, 7, c0b0LevelsRead6)

def c0b0LevelsRead5 (i : Nat) : List Nat :=
  if Nat.ble i 47 then
    if Nat.ble i 23 then
      unpackKW c0b0Dictionary 7 6 (unpack 0x204cda27114812368a1451c712b7711471b4addc451c61637711471730ddc451c5cc34851471630ddc451c40e37711471038d21451c40db7711471036d21451a611278914693308a0c51a48c2289143963089f450e40da27d1431b44961c50c6112b8714316308a1c50c40da2871421b56ddc450858db7711421636d2145 42 (i - 0))
    else
      unpackKW c0b0Dictionary 7 6 (unpack 0x2c6112f873cb184499f452c61125973ca1844965cf266d1388a009973089c45246d1428a0091b449dc45246d125711491b4492045245cc22851489b44bdfc5206d137871481b44da1c5206d134871481b44d2145206d1307d1481b44be1c5206d12f7f1481b44bdf46206d127711481b4499f45206d125973c81944965cf 42 (i - 24))
  else
    unpackKW c0b0Dictionary 7 6 (unpack 0xda24ee228036892b78714da24ada1c536892b48714da24ad214536892b47d14da24abe1c536892a77114c224eb1c452e712347114b98449dc452e611248114b185ef21c5 42 (i - 48))

def c0b0LevelsAt5 : (Nat × Nat × (Nat → List Nat)) := (61, 6, c0b0LevelsRead5)

def c0b0LevelsRead4 (i : Nat) : List Nat :=
  unpackKW c0b0Dictionary 7 5 (unpack 0x1c58ddc4536893c48a6112c8914b9c6ee229738d21452e611448a5cc22831499b4506292368a245 35 (i - 0))

def c0b0LevelsAt4 : (Nat × Nat × (Nat → List Nat)) := (9, 5, c0b0LevelsRead4)

def c0b0Levels : (Nat → (Nat × Nat × (Nat → List Nat)))
  | 11 => c0b0LevelsAt11
  | 10 => c0b0LevelsAt10
  | 9 => c0b0LevelsAt9
  | 8 => c0b0LevelsAt8
  | 7 => c0b0LevelsAt7
  | 6 => c0b0LevelsAt6
  | 5 => c0b0LevelsAt5
  | 4 => c0b0LevelsAt4
  | _ => (0, 0, fun _ => [])

def c0b0Memo : (Nat → (Nat × Nat × (Nat → List Nat))) := fun _ => (0, 0, fun _ => [])

def c0b0Hints : (Nat → Nat → Nat → Nat)
  | 11, i, token =>
    let offset := unpack 0xa00 6 i
    let ending := unpack 0xa00 6 (i + 1)
    kwHintFind 0x1566006045594012215640068449980182126500484499001a20f66008043d6801e20f59005843d6002210f4e007843d3401620f4c0088831680281094e00a08199c0101065b0030819640141064f0030419340142064300284190802a1064100704190002c106370020818ac0081033d000040cd40261033400c040ca40262032800c080c7c006100670038400d40241002900908007c004100130008400480321001100b8400400341 7 offset ending token
  | 10, i, token =>
    let offset := unpack 0xca5c2c7559fca6491e88bedc8d667ab14093469c8d65f2892c883e198741a00 9 i
    let ending := unpack 0xca5c2c7559fca6491e88bedc8d667ab14093469c8d65f2892c883e198741a00 9 (i + 1)
    kwHintFind 0x125a05184496414021258052043d6814620f59050043d6014820c5a05384313814c20c4d05104313015010c4205304310414420c4005408253815810642056080d6c13e1034f04e080d341421034304e040d041422033704c840cd815a10335052840cd015c1032b04c080c7c1301005b04f04013c1362004304d8400dc134100310028400ac12e2002905584007c12e1001d05588004c12c10f58046843d3011a206590458419341162064104604190012010335047840ca411e2031f0450400f000a100340550400a01542001e04a8449680fc10f5a040043d6010210c5a0418431001081035b03e840d040fe10335041040cd01101005b03e0400ac0f61002904284007410c1001303c8455980e2115640390449980e221264039083d980e810f5803a843d300ea206670378419640e01064d0380819040e61064003c040cf40061033503b840cd010a1032903b880ca010a2031f03704019813a100340548400a01522001e04a0449680d410f5a03508316c0cc10c4f0318831340d210c430318431040d2209370310818dc0c410337030840ca40d810328044040c740d82031c04408016c0c8100370300400a40d61001d03588004c016100120480400440f010010057043d640be10f4d02f8831600d010c4c03408004015a112640290431300aa1064d0288419040a61063502a04004015810f58027043d3009e10659025841934098106410268419000d810328043840c780f4100350280400a40ac1001f0088400440ec100100550455980841156402184499808a11264023043d9809010f58024843d30094106670200419640821064d02204190408e10640035840cf400410335028040cd010a1032902b080ca010c2031f0098400a01261001e04904004811c1001005484496807410f5a01f083d6406e10f5801f88196c06c1064f01a041934072106430148419040781063700b8818ac02c10335027040ca409e20328042080c7c0241005b01a8400d40921002902508007c0201001300504004811a1001103a8400401501126401d043d900742066501684193406610641019880d8000c10334041840ca0106200590178400d40901002902408007c01e1001103a04004014e11564015843d900702094002a8819640541064d0160419040622001005304559804e115650118855900501126601388499404611264014083d9805a10f5a016083d6404c10f5801c843d3805810f4d013083d3007220c5a02a0425380a820666032841964048106580338419340482064c0338818d80ba2062a02e840cd409a10334041040ca409a20328041080c740b6100670110400d408e100290238800740b4100130048400481181001103984004014a1125b00f043d6807610f4e015843d3007e106410140418ac02a103280408800d40861002902308007c01c1001103904004014811258010843d9007410f4c01f04190404e10640035040cd00fc1032804008016403a100350210400a408a2001f0068400440e210010051843d3007a1065900e041934040106410128419000d01001005104499403410f66019843d6806410f5900e043d6007210f4e015043d3404020f4c01e08255800e2094e02988193403e1064202f041904048106400338418a80b81033d000840cd409610329026080ca00fe2006700c8400d4082100290220800740b2100130040400481161001103804004014210f5801b843d300702094c0290819640341064d00d88190404610010050043dc005a10f5801b043d3006c20640032840cd00fa1032803e880194030100350200400a40802001d02c0400440de1001004f84559003a1126400e883d9005e10f5801a843d3006a2066500c0419640321064d00c88190404410640032040cd00f81032803e0800781221001004e8449c003620f64014843d6005810f4c0188825300a22001004e0449900381125800e083d9004a10f580128819900bc1065802f0800401321187000a84499002c1125800b8419900b81064c02e840040130112640090449600242064c02d840d200081034003d040cd00f4200410098400d40262002900a0400440da1001004a8461c801a118700070455c801a215700070849c801e112640080449600202067202c0419900b21065802c8819300b410349000040d040221034003c840cd40222033403c880ca402810072048840100124100340490800481121001004a04499001411258005082594010109590040825340121094c0058419000a0106340280818a802810348001840d000ec1033403b080ca80da100400470400d011c2002a0448425640021094d0008818a800810341001040cd40042032b000040c740061031c00284019005c100580180401300602002a0060400a00ae1 7 offset ending token
  | 9, i, token =>
    let offset := unpack 0xb6d69ecfd97aef5baaf54da894ea8d510a0f3fa72cdc9a932660cb89652ae5049a9211aa324548850ca14c2182d02a013fa7e6fadf0bd97a0f11dcbb0752e7dcc390712e0dbeb756dcda5aeb4f68ace997323626c3981af85deb9d6fad6590b0559ab055aa955229b534a6148a825009f53d2774e097d2b24d4948fd1e23946c8cd18a2643a855062043fa7c0f19d839070cdc9af35267cca18c314610c09742da598ac1552a8534a394627c4f09d1332524848c91622a448889092003f47c0f41e23a0700dd1b2354678cc19431c610bb1702d8598aa14226c490840f01c8340650b413c2203a06a0bc1282103204004000 11 i
    let ending := unpack 0xb6d69ecfd97aef5baaf54da894ea8d510a0f3fa72cdc9a932660cb89652ae5049a9211aa324548850ca14c2182d02a013fa7e6fadf0bd97a0f11dcbb0752e7dcc390712e0dbeb756dcda5aeb4f68ace997323626c3981af85deb9d6fad6590b0559ab055aa955229b534a6148a825009f53d2774e097d2b24d4948fd1e23946c8cd18a2643a855062043fa7c0f19d839070cdc9af35267cca18c314610c09742da598ac1552a8534a394627c4f09d1332524848c91622a448889092003f47c0f41e23a0700dd1b2354678cc19431c610bb1702d8598aa14226c490840f01c8340650b413c2203a06a0bc1282103204004000 11 (i + 1)
    kwHintFind 0xf4e0e684313839a2094f0e484250c38a209410e60424dc38a109350e60818ac3882032b0e204013c38e1002b0e184007c3742001d0e884004c374100110e888313437e10c410df882530396109400e58800dc37a100290e10400743a0100110e8083d6034e109400d5040d0434c103350d4040ca43521004d0d284007435e100130a0044968332112590cb04496033410f5a0ce843d6432a10f580cf04316834410c4e0d084313433010c4c0d184310834010c410ce0431003481094e0d28424f402a1093100584190835e2035b0ca040d3c3241034d0cb840d0c322103410cd840cdc320103360e8040cd433e103340e88400c40161001e0ed04007435c1001c0ee84004c27e100120ec84313031a10c400c7040d34314103410c5840cd4318103340e78400a43261001d0d688004c27c1125a0c104496030610f5a0c284316830e10c4c0c40431003121035b0c0040d34302103410c2040cd430c103340e70400c4014100290c98400743582001c0ee08004c27a10f4e0bd0431382fc20c4d0bb8431302fe2034f0bb040d0c2e8103410bc840cdc2ce103350be040cac2922031f0a404013c2ea1002b0a30800a43461001f0a28400743482001309e043d602f410c580bd080d642d6103410b9840cd42e62004d0b70400a43441001d0d108004c276112580b48431602f0206340d5080d342d0103410b5040cd42e2200350b80800a43401001d0d088004c2741125a0b20449642c0212580b2843d682c820f590b0043d602ca20c5a0b58431382d420c4d0b18431302f210c420b50431042c620c400bc882538352106420d4880d683901034d0b0840d30394103410b0880d003942032a0de080c783781005b0af84013c2ba200430ae8400dc2b81002b0a20800a433e1001f0a204007433e2001309c84004437210f4f0ab8431382f610c420b48431002fe103350b2840c7c28e100290cd04007c2841001d0cf08004c27010f4c0ad0431602f410c400bf040cd42c8103340e68401342ac100290cc84007433a2001309b8431002fa1034d0aa040d042b2103350b1040cd0396100350b30400a43301001d0ce08004c26c10f590a90431682e610c4e0b90431342a810c4c0bc8431082d010c410ac8831002f82064a00a081908350203410ac040cd837c103350b0840cd03941031e0dd84016c2a2100430a60400dc294100310048400ac286200290cb84007c2821001d0cd88004c26a100110dc0431302ee10c400bc08190034e2034d0a9040d042a6203350b00400a432a1001d0cb08004c26810c640b58431302ec10c400bb080cd0390100590a70400a43281001d0ca08004436e112580ab043d602ac20c580b70431302ea10c400ba880d6429c1034d0a8840d042a2203350af840cd038e100120ec0449602aa10f580aa8831602da103590a6840d342a0103410a8080cd42bc103340e3043d902a620c580b38431302d410c400b888190034c200410a78800a43221001d0c908004436c10c400b808193034a203590a6040d0429e203350ae8400483ae10c580b30431302cc203590a5040d34294203410a5840cd42b6103340e1043d602a810f4c0aa0831602c410c4c0b1080d6037c1034c0df080104296100350ad8400a43201001d0c808004436a115640a3843d6029010f4c0a4840d60376103400de04007431e215640a1043d6028a10f4c0a3040d642821034d0a1840d04288103400dd040c7431e200340ed0400483ac1156609b8455942682156409c04499826e2126509a04499027020f6609d843d6827420f5909b043d6027810f4e09d043d3426c20f4c09e0831682801094e0a0081984020106420a58418f4250103660db840d6836c2035909a840d603701034e0db040d3426a2034c0dc080d0836a1034109c840d00372100660ec0401683ae2004e0eb8400f4010100360eb0800d427e100340ec8400a83ac1002909f8800a03b220f58098043d30260203400da0400d426410029099080074266115660950455902561126609508499025620f66096043d6025a10f4c096880d98362103580d9040d30364203400d98400d425e100340ea0400a425e200280ea0800742661125a08c84496023410f5a08c883d6023420c5a08e04313023a10c4008e880d6c22e1034d08c040d042302033508d840cd024e100310038400a423c100280ee04007423c2001c0ee08004c228115660858455902181126608684499021c10f66087843d6022010f4c088840d9824410358091840d002481003d0030400d4224100340ea0400a4226200280ea88007422a1156408404499021020f64084843d6021410f4c085080d90240103400908400d03a6100280e988313420a10c41082880cdc20810329083840c7420e200360e08400a039e1001c0e7883d601fc10f4c07f8419641f61064d07e0419041fa10640083840ca023e1031e08b0400f0016100280d684007826410f5807c843d301f41065907b0419341ee1064107c04190020c1032808f080c7822a1003c0050400d0326100280d58800782621064d07a0419041ea1033507f040ca41fe2031f0798400d031a100280c708007826010f5807a043d301e82033507e840ca41fa2031d0810400d0318100280c608007036810f5807a043d301ea2033507d840ca41f82003c0048400d0314100280c58849901e6112580798819302041034008b040cd022c2004800404010027c1003409f0849901e4112580790819902001065808008193020210340089040cd0224200400970400d025c200280998431381da1094f0758424d41d81004f0750400ac1d01001f0738400741dc100110778431301c010c40070080d341bc1034106f080cd41be103340780400a41c21001d07088004c1621125a06b843d681b210f5806d0431681b810c4006e840d6c1ac1034106c040cd41b6103340778400a83b6100280ee0400483aa1125a067843d681a210f580690431681a810c4006a840d6c19c10341068040cd41a6103340770400703b8100120ea043d3819410c4e066040d3c1921033506584013c1901002b05d8400a41aa1001d06e84004c16010c58066040d6418a1033506384013418c1002906a0400741b81001305784496818410f5a061843d6018810c5a0628431001961005b0608400ac174100290698400741b610011072843d3c17e10c4e066840cd41881002b05c8400a41a41001d06d04004c15c10f4c06004316019810335061840cd01da1004d05f0400a41a21001d06c84004c15a10c5a0638431001961005b05e8400ac170100290680400741b010011072043d3018010c40065040cd4184100290678400741ae1001305604319018a10c40064840164178100290670400741ac10011071843d6017c10c580630431001901035905e040d0417a10335060840cd01d4100120e984499017210f4c05d840d341701034105d040d001ce1001c0ed8400483a410f4c059840d001cc1003505a0400a416a1001d05b0455981581126605684499015c10f66057843d3016010366071840d301c8103400728401983a6100360e90400d03a8100280ea84496815210f5a05488316c14e10c4d05404310415020337053040ca415610328077040c741562031c07708016838c100360e00400a039c1001c0e7083d6014210f4c05104196413c1064d04f84190414010640055840ca01c41031e05b8400a03581001e097843d6013810f4c04e8419641321064d04d04190413610640055040ca01c22031e05b0400d0326100280d584007825c1125a04a843d681302065b0498419341281064104b840cd414210329051080ca01aa2031f0458400d0310100280c488007825a1126404a843d9012a2066504784193412410641049080cd01a81032806a0801602da100340c38400a030e2001e09604559811a1156404704499811a21264047083d9811e10f5804a043d3012820335050040cd01a610329050080ca01a62031d0520401982bc100340c30400a030c2001c0d9843d6812c10641047040ca01a4200340c184007825611258046043d9012a10f4c04c04190411a10640054840cd019e103280688801602aa100340c10400a030a2001e095043d9812410f5804a043d3012e2033d001840cd413c1032904f880ca01a0200660a80400d0302100280c208007036410f70047843d6012610f4c049880cd019c1032806708019029a100340c00400a03002001c0d88449901161125804588193014810348002840d0016e1033405b88010027a1003409e884990114112580450819301461034005a040cd0168200400988400d02622002809984313410a10c41043040cd81d21031c0780400dc108100290438400741101001105504004039e1125a040843d6810610c5b03f84313410010c41041040cdc0fc10329043840ca01dc1031d044080c701de2003609304007024e1001208304004039c1031c0768801340ea100370380400a41021001d041880044152100100e68431040f41064a0098818d40fa10329042840c7410c2031c07608016c0e81003503e0400a41001001d04108004c03010012082840044150100100e60431340e610c4103c88004039610c4d0398431040f0200100e5040ca01d61031c0758801640e41003503d8400a40fe1001d03f88004414e100100e48400403901125803a843d600ea20c590390431340e810c4103a080ca01d41031c0750800d824a100100e304004038a10c5803e84004038810328074840c701d2200410388400a40fc1001d03f08004414a100100e08455980e0112660380831980f610c5803e0431300f820341038840ca410810328074040c741082031c07408019824a1002809304007024c2001208184004038010c4c03c84004037e10c580398431300ee200100df0455900da10f5803704004037810f58037043d300de100100dd840cd01cc103280730800d40d6100290358800740d810011051840040368115660310455900c6112660310849900c620f66032043d600ce10f4c033880cd40d410334072840ca40d420328072880c740d8100660908400d024810028092080048202100100d9843d980ca10f58033843d300d02033d001040ca40d2203280720800d02461001208004004036410f70032043d600cc10f4c033080cd01c610328071880190240100340910400a0244200100d88419340c21064103088004036010f5802f843d300c01065902e0419340ba1064102f04190011010328070880c7816a1003408f040078226100100d58419340b41063502d8400403541126402c8431300b4100100d48449900b010c4c02d8400403501064102c0418d40b2100100d38431600b4100100d3043d600ac10f4c02b8419640a61064d02a0419040aa10640043840ca01c21031e05a0400a023c1001e0890400403261064d0288419040a410328070080c781661003502b8400a40c01001f01004004413a100100c704193409e10641028040ca01c01003502b0400a40be1001f00f840044138100100c6843d6009e10f4c029040ca01be1031c0730400d40aa1002902f0400740d41001104d84004031810f58028043d300a41032806f0800d40a81002902e8400740d21001104d04004031610f58027843d300a21032806f0400d40a61002902e040044132100100c504496809410f5a02604196c0901064d0248419040961033502b840cd01aa1032902f880c7c0441002808e8800782221001207d0400403121125a021843d6809c1065b02084193408410641023840cd40ac10329030080ca01ba2031f0108400a023a1001e0880400481f2100100c404499008610f6402604199407a1064d02004190408c10360007840cd01a81032806e0800a02381001e08784004030e1156601c8455900741126601d84499007810f6601e843d6008410f4c025840cd40aa10334069840ca40bc2032806d880c740d61002808d8400702481001207c04004030c10f5a026841904078103340690400a02342001e08704496007010f64026043d3009c1064101d84190010610334068840ca01ae2002808c88007821a100100c2843d9808c10f58023843d300961033d000840cd40a810334068040ca40b82002808c0800481ee100100c2043d680881064101d040ca01b42002808d040078218100100c184496007010f64021843d300941064101c84190010210334067840ca01b22002808c840078216100100c1043d9808010f58021043d300921033d000040cd40a61032902e880ca01b02002808c0400702461001207b04004030210f7001e843d6008210f4c024040cd019c1032806b0800a022e1001c0910400403001062b0120400402fe103340650400d40941002902708007c03c1001104c0400402fc1064d01b04190406c200100be8430f80221064d01a8418d80de20335028040ca40a22005b0198400d408e100290248800740d01001300b8400481ea1001104b8400402f810f4d018840ca019a200350220400a409a2001f00e84004412c100100bd840ca01982004d0180400d40861002902608007c0381001104a8400402f41094a00908190406a1062a037040cd409e10329029080ca01962005b0170400d4084100290258800740ce1001300b0400481e81001104a0400402f21064d017841904068100100bc0400402ee10328064880164058100350208400a40902001d033040044126100100bb0449600601065901604193405c10641019840ca01902001e0850400402e810360007040ca018e200590150400d4080100290230800740ca100110490400402e6109480090800402e4112580168400402e21064d0158419040642003501f8400a408a2001f00d840044122100100b784499006010f640180819940501064d01504190405420360006840cd018c10328063080078212100100b684193405210641014880c781641003501f0400a407c2001f00d040044120100100b6040cd018a103280628801640501003501e8400a407a2001d03204004411e100100b5843d9005e2094002d0800402d4100100b4843d900682094002d8800402d0100100b384496c04c1062a036840ca01882003501d0400a40782001d03184004411c100100b284496004e10334061040ca0186200590128400d40721002901d8800740c4100110468400402c810f4c01b8419300f0100100b1843d6005a10f4c01b0819600e61064c03b8400402c410f58016843d3006a2064c03b0400402c210f4c0178825300b2200100b004559004a11264012883d9005010f58017043d3005c20334060840ca01822001c0908400402bc10641013840cd0180103280600800d40701002901c08007c032100110460400402b410f4c01b0819000ee100100ac843d6006a10f4c01a8819000ec100100ac043d6006210641013040ca017e200100ab843d90060106410128419000ea1032805f080078210100100aa843d3006c106400398400402a810f580178400402a610f4c01a0825300b0200100a9043d9005410f58017043d300662032805e8800402a010f70014043d6005810f4c016080cd01781032805e080070240100100a68455900481065803784004029210658037040040290112580120419300da100100a3844990046112580118819300d810348002840d0016c1033405b08010022a1003408a880040266112640108449600441064c035840d200081034005a040cd016a2003408a0400a022a10010098840cd0166200410108400d4044200290118400441141001009804499003e112580100419600d21064c035040cd01621032805b0401002241003408984004025c1156600e04499803c206660330419600ce1064c034040d0403e10335010080cd016020329011840198214100400880400d02222001207904004025a1157000e0449c0038206700320419600ca1064c032880db001810340057840cd015e2006408484010021e100340878800402581126600e8419300c610334057080100218100340870800402561156400c8449c00381125800f0419300c410340056040cd015a20064084040100216100340868800402541095801584253005620010094843d6403010f4d00c0819080e2106340438418a010e20342052840cd015410328055080108206100340830400a020c2095900b04253402e1064002b0418d00ae2062a011840d001381033404e880ca81141004007c8400d01f42002a07904499002c1125800b0819000aa1063402a8818a00d81034004d840cd0136203280518401001f01003407c0800a02021126400b04496002e206400298418d00a820348001840d001321033404d0801001ec1003407b8800a020010f58008843d300241031c00a0400701121001007884193401c10641007080d6401a10335007840ca401e2031f00604193401210641004880cd401610329005880c7c010100580b60401302de100400b78800782521001c0d8040d0400810335002080ca400a100640590425640061094d0018818a800a10340005040cd0014200640480401601221004c0488825640001094d0008418a800810334003840ca800c1031c00504019007c1005801f84013008a10341000040cd400220329001040c740061031c004840190052100580158401300641096400104256000420634002840d3000c103400030801c00341006400d8401600362 7 offset ending token
  | 8, i, token =>
    let offset := unpack 0x95894093793292b91290b9079028fd8f68f18ee8e18dc8d78ce8ca8c08bb8b58b18ae8a88a38a089e88d88a88787d87987587387086d86884d84784183a83583282682281d81881380b8037fb7f57f07eb7e77e47e07db7cc7bd7b67af7a878d78878177a76776175a75473f73973372d72571e71871070b7067016fc6f86f46ef6e66e16d76d26cc6c96c46bd6ba6b56b16ac6a269f69b69068b68868467e67b67867366f66b66666065d65865464e64e64964664363d63863262a62461f61661361060c6096056005fa5f95f45f25ed5e95e55e15e05dd5d85d75d55d25d05cd5cb5c85c25bd5b75b35ae5aa5a459f59a59458157b57456e56856155d55855154c54754454153b53652d52652351d5185135095075024f84f64f24ed4e84e04d84cf4c74bb4b84b14aa4a54a149c49649248e48648548047d47847547046d46746445f45945545344e44a44344043a43542f42a42542041a41340d4074033ff3fc3f63f33ee3e93e43e03db3d73d33d03ca3c73c43bc3ba3b53ae3a63a139c39839238d38638137b37737236e36836335c35835234f34a34634233e33933633232e32a32632231d31831431030c30a3063043012fe2fa2f72f52f22ee2ea2e62e32e02db2d42ce2c92c32be2b82b12ac2a529f29b29629228d28728227c27727326c26726025a25525224d24a24724123e23923723222c22922221c21921621320d2072011fc1f81f51ef1ec1e51e11dd1dc1d71d31d21d11d01cf1ce1cb1c91c81c41c11be1bd1bc1bb1b61b11ab1a81a419f19b19819218e18718618017b17416f16a16916816716615f15a15314e14914313e13813313012d12a12412111b11811310f10c1081050fe0fb0f70f30ed0e80e50df0db0d50cf0ce0cd0cc0cb0cb0c60c50c30c20c10c00be0bd0ba0b50b10aa0a80a50a40a109e09b09609208f08b08708407f07907206b06405b05505204f04c04704303f03c03702e02902401e01801401100e00a008004000 12 i
    let ending := unpack 0x95894093793292b91290b9079028fd8f68f18ee8e18dc8d78ce8ca8c08bb8b58b18ae8a88a38a089e88d88a88787d87987587387086d86884d84784183a83583282682281d81881380b8037fb7f57f07eb7e77e47e07db7cc7bd7b67af7a878d78878177a76776175a75473f73973372d72571e71871070b7067016fc6f86f46ef6e66e16d76d26cc6c96c46bd6ba6b56b16ac6a269f69b69068b68868467e67b67867366f66b66666065d65865464e64e64964664363d63863262a62461f61661361060c6096056005fa5f95f45f25ed5e95e55e15e05dd5d85d75d55d25d05cd5cb5c85c25bd5b75b35ae5aa5a459f59a59458157b57456e56856155d55855154c54754454153b53652d52652351d5185135095075024f84f64f24ed4e84e04d84cf4c74bb4b84b14aa4a54a149c49649248e48648548047d47847547046d46746445f45945545344e44a44344043a43542f42a42542041a41340d4074033ff3fc3f63f33ee3e93e43e03db3d73d33d03ca3c73c43bc3ba3b53ae3a63a139c39839238d38638137b37737236e36836335c35835234f34a34634233e33933633232e32a32632231d31831431030c30a3063043012fe2fa2f72f52f22ee2ea2e62e32e02db2d42ce2c92c32be2b82b12ac2a529f29b29629228d28728227c27727326c26726025a25525224d24a24724123e23923723222c22922221c21921621320d2072011fc1f81f51ef1ec1e51e11dd1dc1d71d31d21d11d01cf1ce1cb1c91c81c41c11be1bd1bc1bb1b61b11ab1a81a419f19b19819218e18718618017b17416f16a16916816716615f15a15314e14914313e13813313012d12a12412111b11811310f10c1081050fe0fb0f70f30ed0e80e50df0db0d50cf0ce0cd0cc0cb0cb0c60c50c30c20c10c00be0bd0ba0b50b10aa0a80a50a40a109e09b09609208f08b08708407f07907206b06405b05505204f04c04704303f03c03702e02902401e01801401100e00a008004000 12 (i + 1)
    kwHintFind 0xf4e131843d304c810c4e1318831304c82094e1338425084cc209411310425004d0109361330424d44c4209341340818c404010625004040cf40402032500404013c4c01004312f0801044c21003712f0400d44c22002b12e8400a8506100291328400a050810f4e12b0431384b010c4c12c8425384b61093412e04013c4aa1003512b8400a44b410028141043d604a410c4012a0401044a2100351298400d05021125812604313049e10c40128040134496100411268400d449c1003413d8449684721125911c04496047410f5a11e843d6446e10f5811f04316848410c4e12084313048610c4212004310447810c4012204253848a1093d00f8424c400e10642125080d540261033110e0401684ee1004e13b0401304f01004111d8400d84ea1003511f8400d04f211258119043d6046420c5811984313046a10c4011a8801604e21003413a0431004682064c1228801004e42003413984559045e10f58118043d304621004c1378401004e01125a113843d6845010f581148431684541005a13704496844410f5a111843d6044810c5a11284310044c1005a1360400d04da10f5810f84316044010c401108401604d41003413584499043a10f4c10f0401004d210f4e10904313842c1094f10704250c416109411088424dc4141093510a8418c403c1002b1040400a85001001213d8400444341001014204313440610c411028425304201094010a040040506109410ff0424d43fe1002b0fe8400744181001110c883d383f210c4e0fd84253c3ee109410fc0424d43f41002b0fb0400744181001110c080040504200410f48400ac3c01001d10904004442c209350f7040cf8030203290fa04013c3ce1002b0ef8400a43e61001f0eb080074422100130ea84004442a209410f28424d43da2002b0ef0400744201001110a0825043ca109350f608013c3c81002b0ee84007441e100111098801343c6100290f904007441c100111070801343c41001d10684004441a20f4c0f48431303d22094d0f18425043ce109350f38800a84f810f4c0f40431303d02094d0f08425043cc109350f30800a43e21001d1050400444162094c0fa0400444122125a0f0043d683c020c550090425683e41094e0f88825343be1094c0f98425083e2109410ef8825003e62005a13e0400784f42001d1040400705001001213d040044410200101400825343b6109410ed8824d43b8100350ee04007440e100111038849683b410f5a0ed0825683de1094c0f80425003e0200350ee04007440c1001c13f84004440c2001013f8825003da100290ed840074406100111028825303ca109400f5880074404100111020825603bc1094c0ef0849603ae10c4c0ec04004440220c4c0ec0431003b2100111000831343aa10c410eb040cd84122003613d0400a04f61125a0e2844964382212580e3043d6838a20f590e0843d6038c20c5a0e484313839020c4d0e204313039c10c420e404310438820c400e70825383a8106420ea080d54022103360ee040cc435a1005a13a0401384e6200421398400a84e0200290e90400a04f21001e1380400743a42001c13c88313839610c4c0e704310039e2064a00b8800a84de2002813c04319039210c4c0e684310039a200581388400a04ee1001c13b883d9037c20c580e384313039010c400e50819003a6200401390800704ec20c580e1843130386203340ee0400a04ea1001c13a8800a437a1001d0de8800443801125a0d884496036410f5a0d8883d6036420c5a0d984313036c10c400db0800a4376100281368400743762001c13688004438010c5a0da04313036c10c400db88007437420c640d984313036a10c400da8800a04d81001c136080d0435c103350d70800a435e1001d0d788004c35a109400d6040d04352103350d5040ca43561001212504313035010c400d4080d3434c103410d3080cd434e1033410d0400c00101001212484313034810c400d2840d34342103410d1040cd43461033410c8400704be1001212404313033e10c400d0040d34338103410ce840cd433c1033410c0400704be100121238431003361034d0cc040d04332103350cd040cd042e10012123040d0432a103290cb8400d432c1001d0d604004c22610f580ca04250032a1004d0c9840074356100110ea043d60324109400cb8401343221001d0d5040cd4324103290ca04004c2241094c0ca8401043201001d0d48400443a6109400cb040d04320103350c8840ca432610012122843d3831210f4d0c3043d3031410c4e0c60424c40421034f0c2040d0c304103410c3840cdc302103350c58400784a01001d0d40800704d02001308884004848810f4e0bc84313831c10c4d0bb04313031e1093100e840d3c2ea103430b9840d042f0103370b4840cd43001001e1278400743501001c13404004c22010012121843d602f210c580c6040d642da103410b9040cd42fe1001c13384004848410f580bb84250032c1034d0b6040d042e0103350bf0400704cc2001212084316030a106340d6080d342d4103410b5840cd42f81001c1330400484801125a0b08449642ba112580b1043d682cc10f590ae043d602ce10c5a0b68431382d810c4d0b00431302f010c420b58431042ca10c400c58425383261093d00e0419083562035a106840d342bc1034c107840d042c61034010984007849c1001d0d38400704ca1001211f8400443a41001013c84313831a10c400c7840cd42ce1001c13208004847c10f4c0ad04316031810c400c7040cd42cc1033410b0400704c62001211e8431303101034d0ac040d042b2103350b2040cd04281001c131080048478112590aa8431682fe10c4e0bf0431342ae10c4c0c00431082fa10c410ac8431003161094e0c88424c40081034d0ab040cd8408103350b1840cd04261003100204007849a1001d0d30800704c22001211d8431382f410c400c5040cd42c41001e1260400704c81001211d043d302b410c580bc843100312103350b0840cd04241001c13184004847210c400c4040d342a4103410ab840cd42be103341080400704c410f590a80431682e410c4e0b88431342a410c4c0bc0431082d410c410ac04310030e1093d00d8424c40061064a00b081908354203410ab040cd8404103350af040cd041e100310018400784961001d0d30400704c21001013c0431302ee10c400c3040d342a2103410aa840cd42ba1001211c0431302ec10c400c2840d342a0103410aa040cd42b81001211b8431902da10c4c0ba843100308103341068400704c01001013b8431302e810c400c1840d3429e103410a9840cd42b6103341060400704be1001211b0449902a210c580b60431302e010c400c10425303201001c12f0800404ec10f640aa0431602d210c4c0b58431002f8106400d48800704bc10f580a9043d302b210c580af8431302c810358101040d304081001c12e8400404ea112640a6043d6029a10f4c0a7040d3040010340100840d04294103350a58400a43061001d0d208004c21e103410a4040cd4292100290ba04007434a2001308704313029010c400a58400a42b61001d0d18800443a210c4c0a4843100296100290a984007434220c4c0a4043100294100290a7840074344203410a2840cd428c100290c184007433e20013086843d3828210c4e0a3840d3c27e103410a0040cd4288100290ba0400743402001c12e08004c21810f580a0840d642761034109f040cd42861001c12d8849682701125809c843d6827410c5a09d84313028010c400a30400a42b61001d0cf0800704b4200110e8043d3026e10c400a3840cd4274103340fd8400704ac20c5a0a184313028810c400a30400c4004100290a984007433820c4e0a1040cd42721001c12c883d3026e10c580a0840cd4270103340fc8400704b020c5a09f04313028010c400a28400c4002100290a784007433a2001c12b88319027610c4c09f8400704aa2031f08d0400a43141001f08c04007431e2001308584010426a100290c484007431c20013085040d042681033509a0800a43101001d0c408004c2121093200a040d042661032a0ec88013c2621002b08b8800a43001001f08b04007430e2001308404004439e100290bd04007431a2001308384010425c100290bc840074318200130830418f802a20335099840c783b01004f0960400fc0342002b08c8800a42f01001f08a8400743162001308284004439c10341096840cd4264100290bb84007430a200130820400a42ec1001d0c308004c2061004d0950400a42ea1001d0c208004439a10f4c09704313026a2034d095040d042581033509884004846a100290b9840074302200110e6040134250100290b90400742fe2063c00a880124032200290b88400742fa200110e5843d30256100290b80400742f8200110e504250032c1034d092840cd42602001211a040d04252103350978800a42de1001d0bd88004c20010f5809704316025c20359092040d042501033509408004846610359091840d0424e10335093880d0424c103350930800a42dc1001d0b708004c1fe1004d0920400a42da1001d0b688004439210c580968818d032a200350928800a42d61001d0b608004439010c580990818d032e200350980400a42d41001d0bf0800a42d21001d0c108004438e1034d08f840d0424010335090843d3c23a1031e0eb8400a42c41001f08a0400742ce200110e3043d3023c1004d08e0400a42c21001d0b308004438a10c4009b040d003d8100350910400a42c01001d0b288004438810c4c0958431002682034c0f2840d003d6100350908400a42be1001d0b208004438610c4c095843100266203400f50400a42bc1001d0b188004438410c40096881900328200290ae0400742ba200110e084496023810f5808e08316024810c4c096043100258203580f1040d303c8103400f20800404e81125808d843d6023620c5809184310024a2064c0c98800404e610c58091043130244203580ee840d303ba20c5808f84313023e203400ee040cd423c100290ad0400742b42001307f043100268203340f58400d4240100290ab8400742b020c4c099843100266203340f50400a42ac1001d0ab08004437e1033508e84316025c10c4009a840cd4238103340f48400484641033508d840cd03d010c4009a040cd03ca1003508f8400a42a41001d0ac88313025a100290a88400742a8200110df043100264206400c90800a42a01001d0aa88316025010c4c096043100262203340f204316024e10c580928425303201001013904319024810c4c095043100254203340f10400404e210c640918431002601064c0c888316024210c4c090880cd03b810c5808f8431302402125808d040d303b21001d0a6880d303b01001d0a7083d30234103400eb8400742982125808c040d3422e1034108c840c7429a200341280400484621034d08a840d0422c1031d0a70800d049e1001211804559022810f5808a843d302321031c1008800d049c10010138043d6022c10f4c08c8400d049a10010137843d302301034108a040c742982003412604004845e10f5808a843d3022e1031c1000800d0496112640890431302261034c0e9840cd03a8100581228400a049410f58088043d30222103400e90400f000e10028124843d6021c10f4c087840d003a21003411b0400a049020f58086043d3021a103400e80400f000c1003411b0400a048e2125a083043d6821420f59081843d6021620655008040d6839a1034e0e6040d3420a1034c0e7040d0838e10341084040d0039e1005a11a8400d8462200350880400d04861002a1180400a42222002812208499020c10f64083080d90392100581198400d048410028121083d9020820940089880d30390103400e5080100468200341200400a048220f58082843d3020a203580e1040d303842003411f8400a047e20f5a083843d30216103400e30400d04741002a1178400a047c2125807f043d9020c10f4c085040d0038a100581190400d04721002811e883d3021210640090840d003861002811e083d6020a10f4c084080d3037e103400e10400a047620f58081843d302082094c089080d3037c203400e08400d046e1002811c083d6020410f4c081080d003801003411b0400a046c20f5807e043d301fa103400de8400a045c1001c11b043d601f6103400de0400a045a2003507e0400a41fa2001d081043d601f210f4c07d040d30374103400dd8400a04581001c11b043d601ee10f4c07c040d30370103400dc8400a04562125a07a043d681ec2035a0da840d3036c103400db8400d41f21002907d0800a044c2001d0810449901e810f6407a080d903661034c0da040d00368200341128400a044a20f5a07a840d00364100281120849601e610f6407a043d301ec103400d88400d044410028111881930252106400948800d41e21002907888004435a10358080840d302022031c0d68401004381003410e083d381da10c4e07688253c1d6109410760424d41d82002b0750400741dc1001c1410400441dc200101410825301d21001c13f8449601ce10f580738825601d01001c13f0400404fc2125a06d0449601b610f5a06e043d601ba10c5a06f0431301be100290710400a04da1001d0718800441ca10c4c06f8431001c210c6406f0431001c0100281360400704dc2125806b843d601ae20c5806c0400a04d61001c1358831901b010c4c06c8431001b2200281350400704d420c4c06b0431001ac2034d06a040d041a82033506a840cd01de1003000404004845c10c4c0690431001a61034d067840d041a010335068840cd01dc1001c12f84004845a10f4e06584313819c2034f064840d04194103350668400a41a41001d0698800704b82001305f843d6019610c58065880d6418a10341064040cd4190200540078400a04b61001c12d88496818611258062043d6818620f5806208316818a10c4c065043100194200290688400a04b41001d0688800704b420011072043138198103350620400704b220f4c06104316019610c40067040cd4186103340768400a04ac1001c12c08316819010c4c06504310019a200310000400a419e1001d0680800704ae20c6406284313019210c400648800a04aa1001c12a883d30182103400730400f000e10028124043d30180103400728400f000c1003411b0400a048c20f5805f843d3017e203400720400f000a100341168400a045a20f5805f040d001c61002811588007048c10f4c05e840d001c41002811584007046c1125a05d043d681761035a070040d301c21003505e8400d044c1002905f0800741801034c06f843d901761036406f04018001c100341128400a045420f5a05e040d001ba1003411204496016a10f6405d840d001b8100341118400a044e20f5a05c040d001b61002811488496016a10f4c05d040d001b4100341110400a04502125805a040d601b21002811088499016810f6405a080d901b0100600068400d044010028110083d901681034006b8400a043e20c4d0590431041661031c0778400d840e1001c10c84313416010c41058840c701dc200360fa8400a04181001c10b880ca41641031d0598800a03fc1001c0ff8800a03fa1001c0fe88316015e10c4c0578801003b8100280fe0400703f820334073040ca01cc200340e88400a03a220f58056843d3015a20334071040ca01c4200340dc8400a03722001c0e0043d6015a10f4c0570800a03702064d0558419041581032806b080c78182100280d28400781fa1064d0548419041541032806b0400a03481001e07e043d6015210f4c056040ca01aa1031c0730400a03461001c0de843d6015410f4c056040ca01a82003c0020400a034410f58054843d301561032806a0400f0006100280d084193414e10641054040ca01a42031e0600400d03061064d05284190414c103280698800d02e8100280cd8800781f610f58052843d3015010328068880c701ca100340ad8400a03342001c0de043d6014c10f4c054040ca019e2003c0010400d02a6100280cc083d6014a10f4c053840ca01a02003c0008400d029e100280cc880cd4154103290558800d0292100280a5080cd4152103290560800d0290100280a5880cd0182200400870400d021e2065805684193015c1033405e8801001ee1003407c0800a020410c4c0510431001461001010d84250413e1093504f8800ac13c1001d05004004414020c4e04e84253c1361093504e0400785021001c1410431381321094f04b8424d41301002a13f840040504100410490400ac11c1001d04c84004413a1004f0488400a41281001f0468400741301001104e0401341201002904984007412e1001104d8431301241094d0480424d41221002a13f0400d411e1001d04a84004413410f5a0470425681261094004a0401684fc1001e13e8400704fe10c410468400d84fa100101408400a41121001d0450400441161125a040843d6810410f5804184316810810c400438401684d61002a1348400a04da10c5a04284310010e10c6404204310010c100581350400a04d81001c13704313010010c40040080d340fc1034103f080cd40fe1033405084004845810c4c03e0431000fa1034d03c840d040f41033503d840cd01401001c12f8400484561034103b840cd40f01002903e0400740fa200130278431300ee10c4003b8800a40f61001d03d88004411010c4c03b8431000f02002903c8400740f420f4e0398431380ea1034f039040cd40e81002a12a0400a04b810c5803a840d640e0103350388400a04b6100121150449680da10f5a037043d600de10c5a0380431000e81002a1298400a04b410c4e03b040cd40de1002a1290400a04b210012114843d300d810c5803a840cd40dc1033404e8400a04b0100121140431680e210c4003a0400a84a21002812b843d300d810c40039840cd40da1002812b04004844e10c640380431000e41002812a8400404dc10f4e0340431380d41034f033840cd40d21001c12e04004844c10c58035040d640ca103350330400704b6100121128449680c410f5a031843d600c810c5a0328431000d21001c12d0400404da10c4e035840cd40c81001c12c84004844810f4c0308431600d410335031840cd01321001c12c04004844610c5a0330431000d21001c12b843d300c210c40034040cd40c41001c12b04004844410c640328431000ce1001c12a8400404d810c410300400a40d61001d03b04004c09c1004102f8400a40d41001d03a84004c09a1004f02f0400ac0ae100290348400740e8100110438400a40d01001d03984004c0981004d02e8400a40ce1001d03904004410c10c4c02f840d340ba1033502f0400484421004d02e0400a40cc1001d03884004410a10c5802f840d640b61033502e0400484401004d02d8400a40ca1001d03804004410810f4f02c8400ac0ac100290320400740de10011041843d300b41004d02c0400a40c61001d03704004410410f4c02d0400a40c41001d03684004410210f5802c0431600b610c4002f0400404d61033502d0400a40c21001d03604004c09610c4c030040cd40b210c5802f840cd40b01033404904004843e10c5802e0431000bc10c6402d8431000ba10010135040d040ae1001c12a04004843c1126402b043d300ae1001c1298400404d21034102b0400704a41001210e843d300ae1001c128843d300aa103400460400a048e10f4c02a040d001161003411b0400a048c10f4c029040d001141003411684007048c10f4c028840d001121002811684007046c100350288400a40a41001d02a0400d40a0100290280800740a610f58027843d3009e203400440400d04561002811588496809810f5a026840d6810c103400438401684421003610f0400d044c10f64026840d9010810340042840160440100341128400a045410f5a027040d001061003610e8400d04481002811484496009610f64026840d001041005810f8400d04461002811404496009610f4c026040d00102100341110400a044e10c4d0248431040941033604b040c701421003610304007043010c4d02384310409010336047840c70140200360fe0400a04181001c10b840c701322004c0f40400d83b4100280fc8400703f620329024840c740942031c04c0801683cc100340f80400a03f01001c0fd080ca012e1031c04b8801603c2100340f78400a03ee1001c0fb880ca012c1031c04b0800a03ec1001c0fb080ca012a1031c04a8801003b8100280fa8400703ea20334046040ca0118200340e80400a03a020334044840ca0112200340de0400a03782001c0e004193408a10641023040ca01002031e02a8400a03401001e07d04193408610641022040ca0100100280cf8400781f210f58021843d3008c1032803f840c70118100280cf04007037610f58022043d3008c1032803f0800a033a1001c0dd043d6008610f4c022840ca00fc100280ce04193408210641021040ca00f82031e02a0400d0306100280cd8400781f01064d01f8419040801032803e8800d02e81001e07b843d6007e10f4c021040ca00f62031c0458400d02b6100280cd04007037210f58020043d300841032803c8800d02a6100280cc84007037010f5801f843d300821032803d0800d029e100280cc040cd00d0100280a38800781ec10335022040ca408a200340a20400a028a2001c0db840ca00d6200340a10400781ea103280350800d02821001e07a040cd408610329023080ca00d2200340a00400a028c2001c0db040ca00ce2003409f84007036a1032803308016024e1003409f0400a02862001c0da04190407c2003409e84193407a1064101e880c780a61003409e0400a027820334032840ca00ca200580918400d02761002809d880070366103280320800d02721001c0d904496007810334031040ca00c62005808d8400d02701002809d0800703621064101e040cd00c2103280308800d026e1002809b8800781e61033402a88010021810034086880cd00a22004007d8400a020410c4c01c8431000741001010d84313406e10c4101c040cd81341031c0500800a01dc1001010b84313406a10c4101b040cd812a1031c0500400701dc10010106040c7013e2003501a0400a406c1001d01c040044090100100ff840c7013e1002901a84007406e100110238400403fc10c4c01a040d0011e1031c04f0400403f81032804c8400701da200100fd840ca406c1032804c040c7406e2001c076080048162100100fd040c7013a2001c0768400403f21032901a840c740702031c04e0800d01d21001c076040048160100100fc040ca012e1031c04d8800701d6100100fb840ca012a1031c04d0800701d4100100fa8400403e81031d01a080c701282002807484004815e100100f8040ca01261031c0498801601d0100100f78400403dc100100f68400403d8100100f58400403d41031c0490800d81ce100100f4040c70122200100f30400403ca10328048040c70120200340740400403c210328047840c7011e200100ee040c7011c200580738400403b4100100ec8400403b0100100eb840cd0116103280458800d01ca1002807288004038010334044840ca0114200280720400701ca100100de043d3006610328044040c70116100340710400a01c6100100dc843d6006410f4c019840040370103350190400a01c22001205704004036e10329019880ca010e2003406f84004815a100100db040ca010c2005806c8400a01c0200100da840d800181032804288004036810334042040ca01082005806c0400d01bc1002806f080040366103280418800d01b61002806e88004036411258017840cd0102103280410801601ae1003406d0400a01b8200100d884004035c1064d01684190405c1032803e080c780a4100340698400403361064d0158419040581032803e8800d01a41001e05f043d6005610f4c017040ca00f62031c0450400d01a21001c07184004033410f58016043d3005c1032803c8800d01a0100100cc843d6005610f4c016840ca00f420034067840040330100100cb84004032a100100ca0400403241064d0148419040541032803e840c780a21002806984007817a100100c184193404e10641014040ca00f8100280690400402e810f58013843d300541032803d840c70112100280688400701c4100100ad843d6005010f4c015040ca00f4100280680400402a610f58013843d300521032803c8400a019e100100a7840ca00ee200350150400a405c1001d019840044084100100a5840ca00f0200350148400a405a100110208400402941032803c0400d405010029016040074064100110200400402921032803b8400d404e1002901584004407e100100a4040ca00e62002806708004028e103340358400a01982001e05e040cd00d41002806588007817610335015040cd00d2103290158800a01942001205404004028c103340340400a019c1001e05d040cd4052103290160800a019a2001c07084004814e100100a2840cd00ce100280648800701c010335014040ca405a2002806684004814c100100a2040d80016103340330400a0190200100a1841934048100280638800781721032803b0800a01981001e05c0400402841032803a8800a0196100100a0840cd404e10329017080ca00e8200280650400701be10012052840040280103280390800a01921001009f840d80014103280388800a01901001009f04190404c1002806384007816e1001009e84193404610641012840c780a01002806304007816c1001009e040cd00ca103280380800a018a1001c06f040040276103340320400a01882001c06e84496004410334031840ca00da200280618800701b81001009d040ca00de200280620400701b61001009c84496004410334031040ca00dc200280618400701b41001009c04190404410334030840ca00d82002806104007816a1001009b84004026c1001009a040040266100100990400d4048100290130800740621001101f04004025e10328030080ca00be2001e05a04004025a1032802f0800402561032802e8800701b210010094840d800121032802e08004024e100350118400a404a2001d01804004407a10010093040cd00b61032802d8800701b010010091840cd00b41032802d0800d40441002901108007405e1001101e04004023c1032802c88004023a1032802c0800701ae1001008d8400402341033402a0800d018020010081040d000a21003405f8800a0180103340290800d017e1001007d84193006610334027880ca00a81004005e8400401f01064c019040cd009e1003405f0400401ee103400260401001741001007b040cd009c2004005c0400d01782001007a840cd009a2005805a0400d01762001007a0419300622004005b8400d0172206580180419300602032802984010016c1003405b08193005e10340025840cd00962004005a8400d016a200100798418d006a1062801b080cd008e1032802408010015e100340580400a0162206400140418d005220340020040cd0082200400530400d014e2002805704190004e10634015080d0007e1033402108010014a100340540800a015a10f4c00e8419340361064100e04190003c10328010040c7803e100400b40400781e41001c0d804313002810c4000a840ca402c1031d00b8400481e01001010d840c700301001c01d8400401481031c00a84007007410010051840c700281001c01c840040144112640080449600202064c008840d000261033400988193401410641005840ca001e1031e007040d6401210335005040ca40162031d00604193401210641004880c7801a1065800604193001820364006840d0001c1033400708193400610641002040ca00101031e0038401602dc1004c0b78401002f61001e07884007035e1064d0008419040041031e0030401602781004c09e840cd40061032900208016024c1004c09484010025e10340003840cd000e2006407f8401602001004c08008007035a1064d0000419040002031e00284016018c1004c06384010018e2032800304019016c1005805b84013017210340003040cd000c20064029840cd000a103280030401900a010340000840cd00042006401e84013007c1006401804013006210334000080c700041006401284016004c10334000040c70002100640118401300481 6 offset ending token
  | 7, i, token =>
    let offset := unpack 0x2b4d60ab9566ac555aab54ea9d50a9d5369fd3aa714ce9952fa5b4ae94527a4b49690d1fa3b46e8dd11a194267bcf49df3aa6e4d89a533e64cc59852f65dcb796b2ca584af95b2b255ca894d28e50c9f93b2724cc9792b25248c879072063ec7b8f31da39c728e11b6354668c918a2fc5d8b515e2ac548a71422744b8931262444788d10e20c3f8790e61bc358670ce19c3185b0aa13c238430820e41982d0560740b81101e03403803001ffbfe7fafedfcbf67e8fc5f7bed7d6fa5f4be87d0f99f2be27c2f81efbde7b6f69ecbd87b0f55e9bd079cf31e5bcb796f2de4bc9790f21e43c778cf19e2bc578af15e23c3784f01df3bb772ee1db3b4762eb9d63ab752ea1d2ba1740e79cd39872ee55c8b8f71ae2dc4b8870ae0dc0b806fedf9beb7d6f6de9bbb716dadadb4b666cad91b1b606bad69ab35369ed31a4b45684cf99db3866ccd199b32660cb59532964ec9d93324644c858fb1d62cc4d88b0e60ec1981b015fabed7d2f65eabc9782ee5d4ba173ae05bab756e2d95aeb5969ad0598b21632c257eaf15dab6568ac5562a6542a794da98526a3d46a8b50ea1140a7e4f69dd3b2754e49bd36a6c4d29a1332644c49812f25c4b69652ba554aa95129a5049e93926a4a49291d232444848fd1f23c4728dd1ba364688cd1823045c8b515a2b4568a513a2644c89512a2544a889112214428810f21b43285d0aa1342083d0720d41882d0520940c811022034027fcfe9fa3f27e0fb9f53e67c0f71ed3d87a4f39e63ca790f19e23be76ceb9d33a0730e59c838c710e21c2382700df1bc3746e0dc1b736e6d8da9b33666c4d81ae35a6a8d39a4340674cc996326648c818f31c62cc518830e610c11812fc5ecbd1792f05dcba9742e65c8b91712e25c0b696c2d45a0b29622c2584b015e2b8568ac1562a8544a714d29852ca414528650ca114027e4f89e93c2764e89c9392704dc9b93626c4d49a1332624bc9692b2564a49492724c48c9091e2364648a91221c42c84106208408808ff1fc3f47e0fb1f23dc7a8f21e03b8768eb1d23a0730e41c23786d8db1b43686c8d91b03546a8d41a6348688d019c334658c9190318620c31802f45d8b71682c4578ac154298518a113e2784e09712c2544a09111c22c4408710c218430861021f83d8790ee1d03886e0d61a4338660c817c2d05309e128228400780e41b83305e0ac138230420840f81e0380700e01c0360680d01301e0380680900a00c01000 11 i
    let ending := unpack 0x2b4d60ab9566ac555aab54ea9d50a9d5369fd3aa714ce9952fa5b4ae94527a4b49690d1fa3b46e8dd11a194267bcf49df3aa6e4d89a533e64cc59852f65dcb796b2ca584af95b2b255ca894d28e50c9f93b2724cc9792b25248c879072063ec7b8f31da39c728e11b6354668c918a2fc5d8b515e2ac548a71422744b8931262444788d10e20c3f8790e61bc358670ce19c3185b0aa13c238430820e41982d0560740b81101e03403803001ffbfe7fafedfcbf67e8fc5f7bed7d6fa5f4be87d0f99f2be27c2f81efbde7b6f69ecbd87b0f55e9bd079cf31e5bcb796f2de4bc9790f21e43c778cf19e2bc578af15e23c3784f01df3bb772ee1db3b4762eb9d63ab752ea1d2ba1740e79cd39872ee55c8b8f71ae2dc4b8870ae0dc0b806fedf9beb7d6f6de9bbb716dadadb4b666cad91b1b606bad69ab35369ed31a4b45684cf99db3866ccd199b32660cb59532964ec9d93324644c858fb1d62cc4d88b0e60ec1981b015fabed7d2f65eabc9782ee5d4ba173ae05bab756e2d95aeb5969ad0598b21632c257eaf15dab6568ac5562a6542a794da98526a3d46a8b50ea1140a7e4f69dd3b2754e49bd36a6c4d29a1332644c49812f25c4b69652ba554aa95129a5049e93926a4a49291d232444848fd1f23c4728dd1ba364688cd1823045c8b515a2b4568a513a2644c89512a2544a889112214428810f21b43285d0aa1342083d0720d41882d0520940c811022034027fcfe9fa3f27e0fb9f53e67c0f71ed3d87a4f39e63ca790f19e23be76ceb9d33a0730e59c838c710e21c2382700df1bc3746e0dc1b736e6d8da9b33666c4d81ae35a6a8d39a4340674cc996326648c818f31c62cc518830e610c11812fc5ecbd1792f05dcba9742e65c8b91712e25c0b696c2d45a0b29622c2584b015e2b8568ac1562a8544a714d29852ca414528650ca114027e4f89e93c2764e89c9392704dc9b93626c4d49a1332624bc9692b2564a49492724c48c9091e2364648a91221c42c84106208408808ff1fc3f47e0fb1f23dc7a8f21e03b8768eb1d23a0730e41c23786d8db1b43686c8d91b03546a8d41a6348688d019c334658c9190318620c31802f45d8b71682c4578ac154298518a113e2784e09712c2544a09111c22c4408710c218430861021f83d8790ee1d03886e0d61a4338660c817c2d05309e128228400780e41b83305e0ac138230420840f81e0380700e01c0360680d01301e0380680900a00c01000 11 (i + 1)
    kwHintFind 0x3108284109420a108190c27c1063709d8818d42821062b09d8418a42822032500a0400c40282094109b8424d426e206400a00418d02802094209a84190c2661062909a0424d42601064209704190025e103310098431302581064c096843d3025410c4c095081930256109410940424d425210940093843d3822210f4d088043d3022410c4e08b04313421e10c4c08b8425382321094208c04250023a1093508a841908244106310090401240061002507b8425082361094008e8424d024010631008840cf80142095808c8424d023e10f580868425302301094008d0424d023c1064009084250022810f4c0848431302122094c0850424d02162034009108253021610640090842560214109400860424d021820c4008404313020e10c40084043d381fc10c4e07f8431302001094e080842560202109340810431301f61094c07e0425601f81093407e8431081e21094207a8825001ec20625008040cc402e200430778400dc1da100350780400ac1c8100290798431301e21094c0788801341ce100350760400a41d8200410728400d41cc10029075083d381c210f4c0710431381c220c4c0710825381ce109420730825041c0109400780424d81cc109350700824d01e020631007840cf401e2004e09e8401041bc1004009f8400d41bc2003409f8825081e41093407b0400a41c410c4006e0425301e21093407a8400a41c2100280a10424d01e81004106c8400d41b61002906f8400a02801094e0760425081d61094106c8425001e0109360728424d41b6209340798818c401c10625000040c940001003506d0400a826c1002906f0400a027e109580738425001de109340778800a027a109400770424d01dc2004106c0400d41b02002906e8400a02781094c0720425001cc109340750831301b210c4006c8825301be1094006f88013026c1004009b0831081a81094206b04010c1a61002906a8425301ac1004d0688400a41a410f4e06704313819e10c4c0680425381a21093406a8425081ae1002906804310019a1094c06b0400a419e1002809a8425381a41093406a84310019a1093406a0400a419c109580688424d01a610035066043d6019610c400660400d419610c40066043d30192100410640400d4194100410630400d418e1125806284313018c10c4006504313018e10c400650431001921003506284313018c10c4006404250018810c4c0618431001862003409304310018410034092843100182100340920400d02461094006004010024210028091043d3817410f4d05c843d3017610c4e05e8424c402c1034900104013823e1004208f0401002401003505e04313017e109310068401082381004008e84316017a1005808c843d60166109400600401302301004008d043160170106340620831001781004008984313817c10c4005f8400d022e10f4c05784316017a1003408b0400d022810c4005e0400d022610c4e05a04310017610034089043d3015e10c4005d0400d022210c4c0598431001721004c0868400d022010c4005c0400d021e10c4005b8400d021c10f4c05604313015a2004c0860425001801004c085843d6015810c5805608016021410c5805604310015a100340848449601561004008404010020e10f4c05584313015410c400550800d020c10c400548400d020a10c4c05384310014e2003408204310014c1003408184313814a10f4c052043d3014810f4e0508431381441004e0810431601441005808084313814610034080043d3014010c580510400d01fe10f4c0500431001421003407f04313013e1004c07e84316013e1005807e04316013e1003407d84010016c1001007b84250012c1093404b8400741321001104d84250412a1093504a8800a8274109410498424d41281001009e042504122109350490400a82641001009e04250411e10935048040040284209410458400482521001104a880040282209410438424d4110100100a008250410a1093504404004027e200100a10424d411610631006040cf8012200280978400482501001104a840040282109410410424d4114100100a00425041041093504484004027e1001009f04004027a109410410424d41101001009e0400a025c1001009d880040276109400470400402741001009c84250011a1001009c0425301141001009b8825301081094004404004026c2094004384004026e1094c04104250010c1001009b043d600fc10c400400431300fe10c40040040074110100110498800741041001104a0825000fa1001d0440400441222001009a88007410410011049080040268200100998800402642001009888004411c2033e00408007824e2001c0978401302561001009708004411a2002903e0400741161001104588007410e100110450800a40f61001d0428400441122001d04204004410c2001d0418400441062002a095040074104100110440800a02561004c0950425000f81094003d8800440fe200110400800440fc200340938400a0252103340470800a025010f5803c8425000f41004c0910425300f41004009084007024c1002808704007024a200280870400702482093200304007820e1001c0900818f800e2002a0840800a023a1004c08604007023e2002808e0418f000e2002808d8400a02341004c0850400a02321001c08c8831600ec2063403d0800d02162001c08c08007023c2002808904007022e20f4c03a8401302121002808884007022c20c4003c04007022a2001c08a0831000ee2001c0898831000ec2064003c8800a021e1001c0880800a021c1001c0870831300ee10c4003b8831300ec1002808684007020c1001008704007020a20c4003a040070208100100870431300e610c4003a0431000e41001c0818831000e4100290398400740e82001c0810800a02021001c08088007020020f4c0388400a01fc1001c07f8831000de10341036040cd40dc103340460400701f41001207c840d040d4103350358400701f01001207b8400a40d41001d0358800d01ee1002807b880d040d010329034840048188109400340425000d21094c034040d040cc1033503384004818610c4c0330431000cc200100930431300cc10c400338800c000010341032040cd40ca1001c07708004818410341031040cd40c61001c0770431300c410c400328400701ba100100928431300c610c400328400701b020c4c0310431000c81001c06c040d040c0103350308400701dc20012060840d040bc1033502f8400701dc10c4c02f0431000c21001c06e84004024810c4c02f8431000c21001c06c0831300bc10c400300400701b01034102e040cd40ba10c4002e84004024610c4002e8431000b81003502d8400740d21034102d040ca40b6100120600400d40b41001d0340400440f41001103c8425000b4100100910425000b61094c02d0400402421001c07b08004817e1001c07a8800701e42001205f0400701e22001205e8424c80341093000d840d040ae1001e0650400740cc2001c0780800481781001e0648400701ec1001205d8400701ea1001205d040d040a81033502c0400701e81093100a8418f80082033502b8400781901001d0338800701e62001009004004817210341029840cd40ac1001205c0400701de2001008f840d040a41033502a8400701dc2001205b8400701c82001008f0400701da2034102804007818e1001d0338400701e61001c076083d6009e1094002d8400701ca2093c00c8400701d620c4002a8400701d420341025840cd40a21001c07488004816a1001c0790400481681001c0788424c40161063e002880cd40a01001e0630400740cc1001c07804004023a10341025040cd409e100120598400701de10341024840cd409c1001c0770400701da1001008e0400701d81063c0028800701d61001008d843d300921001c07504004023410341024040cd409a1001c07484004816410341023840cd40981001c0740400481621001c07384004023210f580250425000b41001c07308004023010c5802b0418d00d02001c0730431600a6106340348800701ca1001c072040d0408a10335023040cd01181001c0718400481601001c07108004022e10f4c0220400701c22001008b0431300b21093c00c040d301121001c07008004022a10c4c02a0431000aa1034c043040d001101001c06f88004022810c4c0280431000aa1034c0418400701bc2001008984007818a1001c07104004022410f4c0220400701c2100100888431000b2103400428400701c010c4c0248431000b01034c041040d001081001c06f84313009210c4002b840d001061001c06f043130094100100880431000ac1001008784313009210c4002a8400701ba10010087040cd40881001c06e04004815e10c4c02c040cd01101001c06c8831300a8103340430400701b620c4002c040cd01081001c06d8431300a010c4002b840cd01061001c06d04313009e10c4002b04313009c10c4002a8400701b020c4002a040cd01041001c06c843130094100100868431000a610c4c0248431000a41001c06c040d0010010f58021840d000fe10f4c021840d000fc1002902a8400740c4200290290400740c6200290270400740c8200290248400740ca2001c06a0800a40aa1001d02f0800a40a41001d02f8800a409c1001d0300800701ae2001c06b0800a40921001d0308800701aa2001c0698800701a420335021040d040801033502084004815c1001c068883d3007e1001c0670800701a020f4c01f84007019e2033501f84007019a2002902c8400740b22001103c04004815a1002902a0400740b0200290280400740ae2001103b8400a409e1001d0298818d00b62002902584007409a200120560400a40941001d02b0800440ec100290248400740aa200100860400a40901001d0288800a408e1001d0260825000b4100100858400402141034003d8400a40881001d0220800440ea10010084840074086200340650400402101031d0218800d019210012055840c700fe200340640400d018e10010083840c7010020034063040c700fc20034062840d300f4100400600400a01881033403c8400a0186200280618400d016e100280610800d016e100280608800d01761002a0558400a017e2004c0568400d01741034c03b8400d01681002805f0801301581002805e880d000ee1002805e080d300ec100340598400a01702002805c8800a016e2002805b0800d01641002805a8800d016210028058880d000ea100340578400a015e2002805508007016e100280550400a01522034003a0400a014e2001c05b840d000e610028053840d000e4100280530800d0142100280518800a0144203400388400d014010028050083d3007010640023040d000da1002804f041930090106400288400a013a1001007b84313006a10c4001b0400a01301001c04d0425040681093501a0800a8272109410190424d40661002a0988400402781001009a880074064100110198800402682001c0998400402662001c0988400402622001c09684004025a2001009608007024a100280870400702462002808284007020a2001c0818800402461001c08184004021c100280810400a020210028080043d300621002807f843d300621002807f0400701fa2002807e0400701f82001c07d880d0405e1033501804004815410c4c01784310005e2001008304313005e10c400180800c000010341016840cd405c1001c07708004815210341015840cd40581001c07704313005610c400170400701ba1001008284313005810c400170400701b020c4c01584310005a1001c06c0400a01a81002901604007405a2001c06b8800701ac2002901584007405c2001c06a8800701a6200540008400701a420335015080d0405210335014880048150100280688400701a22001c068083d300501002806704007019e203350140400a019a1001c0668800a01841003405b8400a0152200280530800a014c1001c05b8400d0146100340510400d01421002805288007015c103400188400d0140100280520800a013e2031c01a0800701281031c01a0400701261031c0190800a01101001c047880c70066200280410400701202001c03e8800a00e4203280178800a00ca103280180800a00c8103280180400a00c6103280178400a00c4103280158800d00aa103280160800d00a4103280168800d009c1002802e080ca005c200340248400a00ba2001004e04004012e1001004b04250404e109350138800a8270109410128424d404c1001009e04007404a1001101308007026a1001e0980400702681001c0998400702621001009a840040268100100998400402641001009884013025a1002a0960400a025a1004c0960400402601001c0920400a021c1001c0918400a020a1001009184007020a100100870400a02061001c0818801301fa100280810401301f8100280808400a020010f4c0120401301f61002807f843d300481002807f040d040441033501184004814e10c4c0110431000442001008204313004410c40011880d04040103350108400701dc20012053040d0403c1033500f8400701dc10c4c00f0431000421001c06e84004020610c4c00f8431000421001c06c08313003c10c400100400701b01002900f8400740402002900f0400740422002806b84004814a1002806b0400a81981002806a8400a01a8100280698400a01a4100280688400a819610028068043d3003a10028067843d3003a10028067040cd403a100280668400481481001c06b8400481461001c06b0400481441001c06a8400701a8100120508400701a6100100810400701a41001c0688400402021001c06804004020010f4c00e04007019e1001007f843d300381001c0670400401fc1033500e04007019a1001205004004813e1001007e8400401f81002900e04007403a100110120400401f61001c066040070196100280608400d016e100340570400a015c200340548400a01521001c05b8400a01501001c0570400a014c200340518400a014a1004c04f8400d014410034050840d00048100340500400a01481031c0138800d011a1001c049040c7004e1001c048840c7004a2003403e8400a01101001c048040c7004c2002804104007011e103280110800a00c21001c03a040ca004620028030040ca00461002802f8400700e6103280110400a00bc1032800f0800d00aa1002802e8400700e41032800f8800d00a41002802e040ca004020034027040ca0042200340248400a0084200340200400a00822033400e040ca00382003401f8400a007e2001c0388400401381001004b84004012c1031c0128800a006610010048040c7004c2002801904004011e1031c01304007006610010044040c7004a1001c0190400401041001003e8400400e410334012040ca0048200340188400a006220010038840ca003c200340170400400ba1032800f8800d005a1001002e040ca004020034016040ca004220034015840ca0042100280170400400aa103280100400a005a10010029040ca003e1002801604004009c1032800f0400a0056100100248400a0054200100210400a0052200100208400a0054100280148400400801033400e040ca003a200280140400700621001001f84190402a1032800b840c7802c1001e01c8400700e010c40008040d0401c10335007840cd00281003407184004813c1001007d043d3001a1034c008840d000241004005804310401810336009840c70028100360408400d011810641005840ca00201031e0068400780701001c037843d3001610328007840c70024100400230400700da10f4c005840ca001c1031c00884010008a1005801d88013007a2003401f0401600742004c01e080ca40101031d00484004806e1001004e04313000c10c40003840ca00141001004d04313000810c40002840c700141001004c040ca400a1031d00384004806c1001004b840ca40081031d00304004806a1001004b043d3000410340001840cd000610328001880cd000420341000840cd400220328000880ca000210341000040cd40002004c0740401001d21003407488004813a1001007c0401601621004c05904010016a1001007b84016015c10058054040ca00002005802604013009a10040028840ca000010058023840130090100400258401600821004c021040160080100580148401000541 6 offset ending token
  | 6, i, token =>
    let offset := unpack 0xf0f0eeeceaeaeae8e8e8e8e8e7e5e5e5e5e5e5e5e3e3e3e3e3e3e3e3e3e3e3e3e3e2e1dfdfdfdddddcdcdcdadad9d9d9d9d9d8d7d7d7d6d6d5d5d5d5d5d5d5d5d5d5d5d5d4d3d3d3d3cfcccacacacac8c6c6c6c4c4c2c2c2c2c1bfbdbdbdbdbdbabab9b7b3b0aeadaba8a6a4a4a4a4a4a4a4a4a4a3a2a1a1a1a1a1a1a1a1a1a1a1a1a1a0a0a0a0a0a0a0a0a0a0a0a0a09f9f9f9e9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9c9c99979592918e8c8a8888878685848484848481807f7e7d7c7b7a79787776767676767676757575757472727272706d6a676663626161616161605f5e5d5c5b5a595959595857565555545353525150504f4e4d4c4b4a49484745434343434342424242424241403f3d3c3c3b3a393939383736353535333332313030302f2e2d2c2b2929292929262523201f1e1c19161413110f0d0b0a0807050303030300 8 i
    let ending := unpack 0xf0f0eeeceaeaeae8e8e8e8e8e7e5e5e5e5e5e5e5e3e3e3e3e3e3e3e3e3e3e3e3e3e2e1dfdfdfdddddcdcdcdadad9d9d9d9d9d8d7d7d7d6d6d5d5d5d5d5d5d5d5d5d5d5d5d4d3d3d3d3cfcccacacacac8c6c6c6c4c4c2c2c2c2c1bfbdbdbdbdbdbabab9b7b3b0aeadaba8a6a4a4a4a4a4a4a4a4a4a3a2a1a1a1a1a1a1a1a1a1a1a1a1a1a0a0a0a0a0a0a0a0a0a0a0a0a09f9f9f9e9d9d9d9d9d9d9d9d9d9d9d9d9d9d9d9c9c99979592918e8c8a8888878685848484848481807f7e7d7c7b7a79787776767676767676757575757472727272706d6a676663626161616161605f5e5d5c5b5a595959595857565555545353525150504f4e4d4c4b4a49484745434343434342424242424241403f3d3c3c3b3a393939383736353535333332313030302f2e2d2c2b2929292929262523201f1e1c19161413110f0d0b0a0807050303030300 8 (i + 1)
    kwHintFind 0x62901d840c9400c1063501b0418a40742063501b0418a40722063501b0418a406c2063401d04190006c1063401c080c9400a100320010818d0060106400180418940101033200008189400810332000880cc000220c4c0178418d006010c4001684310005a1094001784250005e1063401804310005810c400160424d0052100350130400a40501002801e04310004a100400188400d0064100350120400a4048200350110400a4044203310038800d4042106250018400a40421003500f0400a404010c4000f0400d403a1002900f8800d40381002900e0800d40341002900d8400a007810c4000c8424d00461003401c84250003c1093401108010006c1003401c04250003c109340108800d006e1094000f0424d003c2002900c8424d00442002801c042500042109340108800a006e109340110400a006c1094000f0424d004020c4000c0431000301002900c0401000601004001784010005c100340168400d005810c4000b040cd003610034013840d0003a1033400e8800740261001100a842500022109340090400700661093400804250001c10934007840040066109400060424d001a1001d0078400440241001d0070400440221001001b08004006c1001001b08004006c109350058400a80681001001e0400400761001001d0800400722001001b0800400741001001c0800400721001001c04004006e1001001b04004006a100340180400a005e1002801684007005a200280160400700582033500504007005610012015040cd40121001c01484004804a10c400048400700501001001904007004e10c4000484007004c100100188400700482001c01204007003c2001c0100800700401001c00f04007003c2001c0100800700401001c00f0400400601001c0118400700442001c01088007003c2001c0110400700402001c00e8800700421001c01004007003e2001c00e08007003e1001001784007003c1001c00e8400700381001c00d84007003410010017040070032100100168400700302002800b8400a002c1001c00a0400a001a1001c0080400a00181001001b08004006c1002801604007003c2001c0100800700401001c00f0400a00301001c00c08004006c2001001b0400a00581001c00f0800700402001c01004007003c1002800c04007003010010016040cd400e1001200b84004005610340004040ca000e1031c0040424d400c1002a01a8400a00781094000284310000810c400020400d005c1033500184004802c100100148431000061003400d84004004e10c400018400d003410340002040cd000a1031c003040ca00061031c00204250000010934000840ca00041001000a040c700041032800084004002010328000040c7000210010006840c70000100100060401300381004000e8400d003e1 4 offset ending token
  | 5, i, token =>
    let offset := unpack 0x317bdef7bdef6a4e5294a528c1ee7358c6318c6318c6318c6316b52508398c6208000000000000 5 i
    let ending := unpack 0x317bdef7bdef6a4e5294a528c1ee7358c6318c6318c6318c6316b52508398c6208000000000000 5 (i + 1)
    kwHintFind 0x6290038418d000c106340020418a000a109340018424d0006100290008400d0004100290000424d0000109340000400d00061001c0040400400101001c002840070008100100028400400081002800304004000e1001c0008400400041001c0000400400061 3 offset ending token
  | _, _, _ => 0

noncomputable def c0b0RootCheck (token : Nat) := kwClosed c0b0Maps (c0b0Levels 11) (c0b0Memo 11) (rootState c0b0Stock 11 token)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock0 : treeBlock 0 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock64 : treeBlock 64 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock128 : treeBlock 128 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock192 : treeBlock 192 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock256 : treeBlock 256 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock320 : treeBlock 320 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock384 : treeBlock 384 64 c0b0RootCheck = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0RootsBlock448 : treeBlock 448 64 c0b0RootCheck = true := by
  decide +kernel
theorem c0b0RootsVerified : treeBlock 0 512 c0b0RootCheck = true :=
  (@treeBlock_merge 0 256 256 c0b0RootCheck (@treeBlock_merge 0 128 128 c0b0RootCheck (@treeBlock_merge 0 64 64 c0b0RootCheck c0b0RootsBlock0 c0b0RootsBlock64) (@treeBlock_merge 128 64 64 c0b0RootCheck c0b0RootsBlock128 c0b0RootsBlock192)) (@treeBlock_merge 256 128 128 c0b0RootCheck (@treeBlock_merge 256 64 64 c0b0RootCheck c0b0RootsBlock256 c0b0RootsBlock320) (@treeBlock_merge 384 64 64 c0b0RootCheck c0b0RootsBlock384 c0b0RootsBlock448)))

theorem c0b0Roots : kwCheckRoots c0b0Stock c0b0Maps (c0b0Levels 11) (c0b0Memo 11) 11 = true := c0b0RootsVerified

noncomputable def c0b0Check11 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt11 c0b0LevelsAt10 (0, 0, fun _ => []) (c0b0Hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level11Block0 : treeBlock 0 1 c0b0Check11 = true := by
  decide +kernel
theorem c0b0Level11Verified : treeBlock 0 1 c0b0Check11 = true :=
  c0b0Level11Block0

noncomputable def c0b0Check10 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt10 c0b0LevelsAt9 (0, 0, fun _ => []) (c0b0Hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block0 : treeBlock 0 12 c0b0Check10 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block12 : treeBlock 12 12 c0b0Check10 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level10Block24 : treeBlock 24 3 c0b0Check10 = true := by
  decide +kernel
theorem c0b0Level10Verified : treeBlock 0 27 c0b0Check10 = true :=
  (@treeBlock_merge 0 12 15 c0b0Check10 c0b0Level10Block0 (@treeBlock_merge 12 12 3 c0b0Check10 c0b0Level10Block12 c0b0Level10Block24))

noncomputable def c0b0Check9 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt9 c0b0LevelsAt8 (0, 0, fun _ => []) (c0b0Hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block0 : treeBlock 0 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block12 : treeBlock 12 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block24 : treeBlock 24 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block36 : treeBlock 36 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block48 : treeBlock 48 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block60 : treeBlock 60 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block72 : treeBlock 72 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block84 : treeBlock 84 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block96 : treeBlock 96 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block108 : treeBlock 108 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block120 : treeBlock 120 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block132 : treeBlock 132 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block144 : treeBlock 144 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block156 : treeBlock 156 12 c0b0Check9 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level9Block168 : treeBlock 168 7 c0b0Check9 = true := by
  decide +kernel
theorem c0b0Level9Verified : treeBlock 0 175 c0b0Check9 = true :=
  (@treeBlock_merge 0 84 91 c0b0Check9 (@treeBlock_merge 0 36 48 c0b0Check9 (@treeBlock_merge 0 12 24 c0b0Check9 c0b0Level9Block0 (@treeBlock_merge 12 12 12 c0b0Check9 c0b0Level9Block12 c0b0Level9Block24)) (@treeBlock_merge 36 24 24 c0b0Check9 (@treeBlock_merge 36 12 12 c0b0Check9 c0b0Level9Block36 c0b0Level9Block48) (@treeBlock_merge 60 12 12 c0b0Check9 c0b0Level9Block60 c0b0Level9Block72))) (@treeBlock_merge 84 48 43 c0b0Check9 (@treeBlock_merge 84 24 24 c0b0Check9 (@treeBlock_merge 84 12 12 c0b0Check9 c0b0Level9Block84 c0b0Level9Block96) (@treeBlock_merge 108 12 12 c0b0Check9 c0b0Level9Block108 c0b0Level9Block120)) (@treeBlock_merge 132 24 19 c0b0Check9 (@treeBlock_merge 132 12 12 c0b0Check9 c0b0Level9Block132 c0b0Level9Block144) (@treeBlock_merge 156 12 7 c0b0Check9 c0b0Level9Block156 c0b0Level9Block168))))

noncomputable def c0b0Check8 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt8 c0b0LevelsAt7 (0, 0, fun _ => []) (c0b0Hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block0 : treeBlock 0 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block12 : treeBlock 12 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block24 : treeBlock 24 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block36 : treeBlock 36 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block48 : treeBlock 48 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block60 : treeBlock 60 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block72 : treeBlock 72 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block84 : treeBlock 84 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block96 : treeBlock 96 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block108 : treeBlock 108 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block120 : treeBlock 120 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block132 : treeBlock 132 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block144 : treeBlock 144 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block156 : treeBlock 156 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block168 : treeBlock 168 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block180 : treeBlock 180 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block192 : treeBlock 192 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block204 : treeBlock 204 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block216 : treeBlock 216 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block228 : treeBlock 228 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block240 : treeBlock 240 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block252 : treeBlock 252 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block264 : treeBlock 264 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block276 : treeBlock 276 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block288 : treeBlock 288 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block300 : treeBlock 300 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block312 : treeBlock 312 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block324 : treeBlock 324 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block336 : treeBlock 336 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block348 : treeBlock 348 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block360 : treeBlock 360 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block372 : treeBlock 372 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block384 : treeBlock 384 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block396 : treeBlock 396 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block408 : treeBlock 408 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block420 : treeBlock 420 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block432 : treeBlock 432 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block444 : treeBlock 444 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block456 : treeBlock 456 12 c0b0Check8 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level8Block468 : treeBlock 468 10 c0b0Check8 = true := by
  decide +kernel
theorem c0b0Level8Verified : treeBlock 0 478 c0b0Check8 = true :=
  (@treeBlock_merge 0 240 238 c0b0Check8 (@treeBlock_merge 0 120 120 c0b0Check8 (@treeBlock_merge 0 60 60 c0b0Check8 (@treeBlock_merge 0 24 36 c0b0Check8 (@treeBlock_merge 0 12 12 c0b0Check8 c0b0Level8Block0 c0b0Level8Block12) (@treeBlock_merge 24 12 24 c0b0Check8 c0b0Level8Block24 (@treeBlock_merge 36 12 12 c0b0Check8 c0b0Level8Block36 c0b0Level8Block48))) (@treeBlock_merge 60 24 36 c0b0Check8 (@treeBlock_merge 60 12 12 c0b0Check8 c0b0Level8Block60 c0b0Level8Block72) (@treeBlock_merge 84 12 24 c0b0Check8 c0b0Level8Block84 (@treeBlock_merge 96 12 12 c0b0Check8 c0b0Level8Block96 c0b0Level8Block108)))) (@treeBlock_merge 120 60 60 c0b0Check8 (@treeBlock_merge 120 24 36 c0b0Check8 (@treeBlock_merge 120 12 12 c0b0Check8 c0b0Level8Block120 c0b0Level8Block132) (@treeBlock_merge 144 12 24 c0b0Check8 c0b0Level8Block144 (@treeBlock_merge 156 12 12 c0b0Check8 c0b0Level8Block156 c0b0Level8Block168))) (@treeBlock_merge 180 24 36 c0b0Check8 (@treeBlock_merge 180 12 12 c0b0Check8 c0b0Level8Block180 c0b0Level8Block192) (@treeBlock_merge 204 12 24 c0b0Check8 c0b0Level8Block204 (@treeBlock_merge 216 12 12 c0b0Check8 c0b0Level8Block216 c0b0Level8Block228))))) (@treeBlock_merge 240 120 118 c0b0Check8 (@treeBlock_merge 240 60 60 c0b0Check8 (@treeBlock_merge 240 24 36 c0b0Check8 (@treeBlock_merge 240 12 12 c0b0Check8 c0b0Level8Block240 c0b0Level8Block252) (@treeBlock_merge 264 12 24 c0b0Check8 c0b0Level8Block264 (@treeBlock_merge 276 12 12 c0b0Check8 c0b0Level8Block276 c0b0Level8Block288))) (@treeBlock_merge 300 24 36 c0b0Check8 (@treeBlock_merge 300 12 12 c0b0Check8 c0b0Level8Block300 c0b0Level8Block312) (@treeBlock_merge 324 12 24 c0b0Check8 c0b0Level8Block324 (@treeBlock_merge 336 12 12 c0b0Check8 c0b0Level8Block336 c0b0Level8Block348)))) (@treeBlock_merge 360 60 58 c0b0Check8 (@treeBlock_merge 360 24 36 c0b0Check8 (@treeBlock_merge 360 12 12 c0b0Check8 c0b0Level8Block360 c0b0Level8Block372) (@treeBlock_merge 384 12 24 c0b0Check8 c0b0Level8Block384 (@treeBlock_merge 396 12 12 c0b0Check8 c0b0Level8Block396 c0b0Level8Block408))) (@treeBlock_merge 420 24 34 c0b0Check8 (@treeBlock_merge 420 12 12 c0b0Check8 c0b0Level8Block420 c0b0Level8Block432) (@treeBlock_merge 444 12 22 c0b0Check8 c0b0Level8Block444 (@treeBlock_merge 456 12 10 c0b0Check8 c0b0Level8Block456 c0b0Level8Block468))))))

noncomputable def c0b0Check7 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt7 c0b0LevelsAt6 (0, 0, fun _ => []) (c0b0Hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block0 : treeBlock 0 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block12 : treeBlock 12 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block24 : treeBlock 24 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block36 : treeBlock 36 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block48 : treeBlock 48 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block60 : treeBlock 60 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block72 : treeBlock 72 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block84 : treeBlock 84 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block96 : treeBlock 96 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block108 : treeBlock 108 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block120 : treeBlock 120 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block132 : treeBlock 132 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block144 : treeBlock 144 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block156 : treeBlock 156 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block168 : treeBlock 168 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block180 : treeBlock 180 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block192 : treeBlock 192 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block204 : treeBlock 204 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block216 : treeBlock 216 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block228 : treeBlock 228 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block240 : treeBlock 240 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block252 : treeBlock 252 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block264 : treeBlock 264 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block276 : treeBlock 276 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block288 : treeBlock 288 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block300 : treeBlock 300 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block312 : treeBlock 312 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block324 : treeBlock 324 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block336 : treeBlock 336 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block348 : treeBlock 348 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block360 : treeBlock 360 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block372 : treeBlock 372 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block384 : treeBlock 384 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block396 : treeBlock 396 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block408 : treeBlock 408 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block420 : treeBlock 420 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block432 : treeBlock 432 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block444 : treeBlock 444 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block456 : treeBlock 456 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block468 : treeBlock 468 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block480 : treeBlock 480 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block492 : treeBlock 492 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block504 : treeBlock 504 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block516 : treeBlock 516 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block528 : treeBlock 528 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block540 : treeBlock 540 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block552 : treeBlock 552 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block564 : treeBlock 564 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block576 : treeBlock 576 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block588 : treeBlock 588 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block600 : treeBlock 600 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block612 : treeBlock 612 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block624 : treeBlock 624 12 c0b0Check7 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level7Block636 : treeBlock 636 9 c0b0Check7 = true := by
  decide +kernel
theorem c0b0Level7Verified : treeBlock 0 645 c0b0Check7 = true :=
  (@treeBlock_merge 0 324 321 c0b0Check7 (@treeBlock_merge 0 156 168 c0b0Check7 (@treeBlock_merge 0 72 84 c0b0Check7 (@treeBlock_merge 0 36 36 c0b0Check7 (@treeBlock_merge 0 12 24 c0b0Check7 c0b0Level7Block0 (@treeBlock_merge 12 12 12 c0b0Check7 c0b0Level7Block12 c0b0Level7Block24)) (@treeBlock_merge 36 12 24 c0b0Check7 c0b0Level7Block36 (@treeBlock_merge 48 12 12 c0b0Check7 c0b0Level7Block48 c0b0Level7Block60))) (@treeBlock_merge 72 36 48 c0b0Check7 (@treeBlock_merge 72 12 24 c0b0Check7 c0b0Level7Block72 (@treeBlock_merge 84 12 12 c0b0Check7 c0b0Level7Block84 c0b0Level7Block96)) (@treeBlock_merge 108 24 24 c0b0Check7 (@treeBlock_merge 108 12 12 c0b0Check7 c0b0Level7Block108 c0b0Level7Block120) (@treeBlock_merge 132 12 12 c0b0Check7 c0b0Level7Block132 c0b0Level7Block144)))) (@treeBlock_merge 156 84 84 c0b0Check7 (@treeBlock_merge 156 36 48 c0b0Check7 (@treeBlock_merge 156 12 24 c0b0Check7 c0b0Level7Block156 (@treeBlock_merge 168 12 12 c0b0Check7 c0b0Level7Block168 c0b0Level7Block180)) (@treeBlock_merge 192 24 24 c0b0Check7 (@treeBlock_merge 192 12 12 c0b0Check7 c0b0Level7Block192 c0b0Level7Block204) (@treeBlock_merge 216 12 12 c0b0Check7 c0b0Level7Block216 c0b0Level7Block228))) (@treeBlock_merge 240 36 48 c0b0Check7 (@treeBlock_merge 240 12 24 c0b0Check7 c0b0Level7Block240 (@treeBlock_merge 252 12 12 c0b0Check7 c0b0Level7Block252 c0b0Level7Block264)) (@treeBlock_merge 276 24 24 c0b0Check7 (@treeBlock_merge 276 12 12 c0b0Check7 c0b0Level7Block276 c0b0Level7Block288) (@treeBlock_merge 300 12 12 c0b0Check7 c0b0Level7Block300 c0b0Level7Block312))))) (@treeBlock_merge 324 156 165 c0b0Check7 (@treeBlock_merge 324 72 84 c0b0Check7 (@treeBlock_merge 324 36 36 c0b0Check7 (@treeBlock_merge 324 12 24 c0b0Check7 c0b0Level7Block324 (@treeBlock_merge 336 12 12 c0b0Check7 c0b0Level7Block336 c0b0Level7Block348)) (@treeBlock_merge 360 12 24 c0b0Check7 c0b0Level7Block360 (@treeBlock_merge 372 12 12 c0b0Check7 c0b0Level7Block372 c0b0Level7Block384))) (@treeBlock_merge 396 36 48 c0b0Check7 (@treeBlock_merge 396 12 24 c0b0Check7 c0b0Level7Block396 (@treeBlock_merge 408 12 12 c0b0Check7 c0b0Level7Block408 c0b0Level7Block420)) (@treeBlock_merge 432 24 24 c0b0Check7 (@treeBlock_merge 432 12 12 c0b0Check7 c0b0Level7Block432 c0b0Level7Block444) (@treeBlock_merge 456 12 12 c0b0Check7 c0b0Level7Block456 c0b0Level7Block468)))) (@treeBlock_merge 480 84 81 c0b0Check7 (@treeBlock_merge 480 36 48 c0b0Check7 (@treeBlock_merge 480 12 24 c0b0Check7 c0b0Level7Block480 (@treeBlock_merge 492 12 12 c0b0Check7 c0b0Level7Block492 c0b0Level7Block504)) (@treeBlock_merge 516 24 24 c0b0Check7 (@treeBlock_merge 516 12 12 c0b0Check7 c0b0Level7Block516 c0b0Level7Block528) (@treeBlock_merge 540 12 12 c0b0Check7 c0b0Level7Block540 c0b0Level7Block552))) (@treeBlock_merge 564 36 45 c0b0Check7 (@treeBlock_merge 564 12 24 c0b0Check7 c0b0Level7Block564 (@treeBlock_merge 576 12 12 c0b0Check7 c0b0Level7Block576 c0b0Level7Block588)) (@treeBlock_merge 600 24 21 c0b0Check7 (@treeBlock_merge 600 12 12 c0b0Check7 c0b0Level7Block600 c0b0Level7Block612) (@treeBlock_merge 624 12 9 c0b0Check7 c0b0Level7Block624 c0b0Level7Block636))))))

noncomputable def c0b0Check6 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt6 c0b0LevelsAt5 (0, 0, fun _ => []) (c0b0Hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block0 : treeBlock 0 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block12 : treeBlock 12 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block24 : treeBlock 24 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block36 : treeBlock 36 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block48 : treeBlock 48 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block60 : treeBlock 60 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block72 : treeBlock 72 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block84 : treeBlock 84 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block96 : treeBlock 96 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block108 : treeBlock 108 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block120 : treeBlock 120 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block132 : treeBlock 132 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block144 : treeBlock 144 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block156 : treeBlock 156 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block168 : treeBlock 168 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block180 : treeBlock 180 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block192 : treeBlock 192 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block204 : treeBlock 204 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block216 : treeBlock 216 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block228 : treeBlock 228 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block240 : treeBlock 240 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block252 : treeBlock 252 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block264 : treeBlock 264 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block276 : treeBlock 276 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block288 : treeBlock 288 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block300 : treeBlock 300 12 c0b0Check6 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level6Block312 : treeBlock 312 11 c0b0Check6 = true := by
  decide +kernel
theorem c0b0Level6Verified : treeBlock 0 323 c0b0Check6 = true :=
  (@treeBlock_merge 0 156 167 c0b0Check6 (@treeBlock_merge 0 72 84 c0b0Check6 (@treeBlock_merge 0 36 36 c0b0Check6 (@treeBlock_merge 0 12 24 c0b0Check6 c0b0Level6Block0 (@treeBlock_merge 12 12 12 c0b0Check6 c0b0Level6Block12 c0b0Level6Block24)) (@treeBlock_merge 36 12 24 c0b0Check6 c0b0Level6Block36 (@treeBlock_merge 48 12 12 c0b0Check6 c0b0Level6Block48 c0b0Level6Block60))) (@treeBlock_merge 72 36 48 c0b0Check6 (@treeBlock_merge 72 12 24 c0b0Check6 c0b0Level6Block72 (@treeBlock_merge 84 12 12 c0b0Check6 c0b0Level6Block84 c0b0Level6Block96)) (@treeBlock_merge 108 24 24 c0b0Check6 (@treeBlock_merge 108 12 12 c0b0Check6 c0b0Level6Block108 c0b0Level6Block120) (@treeBlock_merge 132 12 12 c0b0Check6 c0b0Level6Block132 c0b0Level6Block144)))) (@treeBlock_merge 156 84 83 c0b0Check6 (@treeBlock_merge 156 36 48 c0b0Check6 (@treeBlock_merge 156 12 24 c0b0Check6 c0b0Level6Block156 (@treeBlock_merge 168 12 12 c0b0Check6 c0b0Level6Block168 c0b0Level6Block180)) (@treeBlock_merge 192 24 24 c0b0Check6 (@treeBlock_merge 192 12 12 c0b0Check6 c0b0Level6Block192 c0b0Level6Block204) (@treeBlock_merge 216 12 12 c0b0Check6 c0b0Level6Block216 c0b0Level6Block228))) (@treeBlock_merge 240 36 47 c0b0Check6 (@treeBlock_merge 240 12 24 c0b0Check6 c0b0Level6Block240 (@treeBlock_merge 252 12 12 c0b0Check6 c0b0Level6Block252 c0b0Level6Block264)) (@treeBlock_merge 276 24 23 c0b0Check6 (@treeBlock_merge 276 12 12 c0b0Check6 c0b0Level6Block276 c0b0Level6Block288) (@treeBlock_merge 300 12 11 c0b0Check6 c0b0Level6Block300 c0b0Level6Block312)))))

noncomputable def c0b0Check5 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt5 c0b0LevelsAt4 (0, 0, fun _ => []) (c0b0Hints 5) 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block0 : treeBlock 0 12 c0b0Check5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block12 : treeBlock 12 12 c0b0Check5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block24 : treeBlock 24 12 c0b0Check5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block36 : treeBlock 36 12 c0b0Check5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block48 : treeBlock 48 12 c0b0Check5 = true := by
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level5Block60 : treeBlock 60 1 c0b0Check5 = true := by
  decide +kernel
theorem c0b0Level5Verified : treeBlock 0 61 c0b0Check5 = true :=
  (@treeBlock_merge 0 36 25 c0b0Check5 (@treeBlock_merge 0 12 24 c0b0Check5 c0b0Level5Block0 (@treeBlock_merge 12 12 12 c0b0Check5 c0b0Level5Block12 c0b0Level5Block24)) (@treeBlock_merge 36 12 13 c0b0Check5 c0b0Level5Block36 (@treeBlock_merge 48 12 1 c0b0Check5 c0b0Level5Block48 c0b0Level5Block60)))

noncomputable def c0b0Check4 := kwCheckNodeIn false c0b0Stock c0b0Maps c0b0LevelsAt4 (0, 0, fun _ => []) (0, 0, fun _ => []) (c0b0Hints 4) 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0b0Level4Block0 : treeBlock 0 9 c0b0Check4 = true := by
  decide +kernel
theorem c0b0Level4Verified : treeBlock 0 9 c0b0Check4 = true :=
  c0b0Level4Block0

theorem c0b0Certified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Levels fuel)) (kwCheckNode false c0b0Stock c0b0Maps c0b0Levels c0b0Memo c0b0Hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact c0b0Level4Verified
  · exact c0b0Level5Verified
  · exact c0b0Level6Verified
  · exact c0b0Level7Verified
  · exact c0b0Level8Verified
  · exact c0b0Level9Verified
  · exact c0b0Level10Verified
  · exact c0b0Level11Verified

theorem c0b0MemoCertified : ∀ fuel ≤ 11, treeBlock 0 (kwTableSize (c0b0Memo fuel)) (kwCheckMemo c0b0Memo fuel) = true :=
  fun _ _ => rfl

theorem c0b0Lower : MonoLower 16777215 [28675, 32828, 4654272, 12061440, 7492, 74248, 540816, 13762593, 2392066] 4095 12 := by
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
  ([(0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 2), (3, 0), (3, 1), (2, 0), (3, 0), (0, 0), (0, 1), (0, 2), (1, 4), (2, 1), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (2, 3), (3, 3)] : List (Fin 4 × Fin 5)).getD i.val (0, 0)

def twinBase : List (BitVec 24) := [28675, 32828, 4654272, 12061440, 7492, 74248, 540816, 13762593, 2392066]

theorem projectedLower : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (103928 : ℕ).testBit (5 * u.val + v.val)) 11) := by
  intro existsCircuit
  have lower := repLowerOnRows twinRows twinBase (4095 : BitVec 24) 12 _
    (by decide +kernel) (by decide +kernel) c0b0Lower 11 existsCircuit
  omega

end Projected

-- Restriction adapted from the checked L_meta_25661 at 7c7f0676baa76b7382470397224474545443a827 (Apache-2.0).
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

open SmallFloor.Transfer.Restriction SmallFloor.Transfer.WireEval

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

def mask {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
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
    (cert : mask t a.1 a.2 = true ∧ mask t b.1 b.2 = false ∧
      mask t c.1 c.2 = true ∧ cell c.1 c.2 p = false ∧
      (∀ i, i ≠ p → cell a.1 a.2 i = true → cell b.1 b.2 i = true) ∧
      (∀ u v, List.ofFn (DeleteInput.pull (dropWire (n := n+m) (m := n'+m') p.val) (cell u v)) =
        oneEach (row u) (col v)) ∧
      (∀ u v, mask t (row u) (col v) = mask t' u v) ∧
      (∃ (u : Fin n') (v : Fin m'), mask t' u v = false)) {k : ℕ} :
    RepSizeAtMost (@mask n m t) (k + 1) → RepSizeAtMost (@mask n' m' t') k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨ha, hb, hc, cp, ordered, embed, table, u0, v0, off⟩ := cert
  have evalCell (u : Fin n) (v : Fin m) : circuitFun (n+m) C (cell u v) = mask t u v := by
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
      circuitFun (n+m) C (DeleteInput.pull src (cell u v)) = mask t' u v := by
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

theorem dropTwin : RepSizeAtMost (@mask 4 6 807928) 12 →
    RepSizeAtMost (@mask 4 5 103928) 11 :=
  smaller 807928 103928 (id : Fin 4 → Fin 4) (Fin.castSucc : Fin 5 → Fin 6)
    9 (0,5) (0,0) (0,3) (by decide +kernel)

end Transfer

end SmallFloor

theorem SmallFloor : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (807928 : ℕ).testBit (6 * u.val + v.val)) 12) := by
  intro h
  exact SmallFloor.projectedLower
    (SmallFloor.Transfer.dropTwin h)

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
  have hi : i - n < m := by omega
  simp [List.getD_eq_getElem?_getD, hi, Fin.ext_iff]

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


private def rowEmbedding : Fin 6 ↪ Fin 6 where
  toFun i := ![4, 2, 5, 3, 0, 1] i
  inj' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide
private def colEmbedding : Fin 4 ↪ Fin 6 where
  toFun i := ![2, 4, 0, 5] i
  inj' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

private def target := (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19115221260 (6 * i.val + j.val))
private def circuit : Circuit := ⟨[⟨.or, [9, 2]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [14, 11]⟩, ⟨.or, [13, 1]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [6, 17]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [16, 19]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩], 26⟩

private theorem lowerBound (C : Circuit) (hc : Monotone2 C) (hr : Represents target C) : 15 ≤ C.size := by
  by_contra! h
  obtain ⟨D, hm, ht, hs⟩ := L_meta_26027 6 6 6 4 target rowEmbedding colEmbedding
    (by decide +kernel) (by decide +kernel) (by decide +kernel) C hc hr
  have lim : D.size ≤ 12 := by omega
  let M := fun i j => target (rowEmbedding i) (colEmbedding j)
  have hb : RepSizeAtMost M 12 := ⟨D, hm, lim, ht⟩
  have rotated := transposeRep M hb
  have same : (fun i j => M j i) = (fun (i : Fin 4) (j : Fin 6) => Nat.testBit 807928 (6 * i.val + j.val)) := by
    funext i j
    exact (by decide +kernel : ∀ i j, M j i = (fun (i : Fin 4) (j : Fin 6) => Nat.testBit 807928 (6 * i.val + j.val)) i j) i j
  exact SmallFloor (same ▸ rotated)

end PEqualNP.Outside.V_meta_124579__k15

open PEqualNP.Outside.V_meta_124579__k15 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124579__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19115221260 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19115221260 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨circuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => lowerBound C hf hr⟩
  · simp [circuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
