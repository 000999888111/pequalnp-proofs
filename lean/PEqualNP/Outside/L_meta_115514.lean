import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115514_aux

open PEqualNP.CircuitLowerBounds
namespace CircuitSatBridge

def source (n i : Nat) : Nat := if i < n then i+1 else 0

def read (w : List Bool) : Nat → Bool
  | 0 => false
  | i+1 => w.getD i false

theorem read_source (w : List Bool) (i : Nat) :
    read w (source w.length i) = w.getD i false := by
  by_cases h : i < w.length
  · simp [source, h, read]
  · simp [source, h, read]

inductive Op where | and | or | neg
structure Choice where
  op : Op
  left : Nat
  right : Nat

def Choice.eval (c : Choice) (w : List Bool) : Bool :=
  match c.op with
  | .and => read w c.left && read w c.right
  | .or => read w c.left || read w c.right
  | .neg => !read w c.left

def binary (op : Op) (a b : Nat) : Choice := ⟨op, min a b, max a b⟩

def normalize (n : Nat) (g : Gate) : Choice :=
  match g.op, g.inputs with
  | .and, [] => ⟨.neg, 0, 0⟩
  | .and, a :: xs => binary .and (source n a) (source n (xs.headD a))
  | .or, [] => ⟨.or, 0, 0⟩
  | .or, a :: xs => binary .or (source n a) (source n (xs.headD a))
  | .not, [] => ⟨.neg, 0, 0⟩
  | .not, a :: _ => ⟨.neg, source n a, 0⟩
  | _, _ => ⟨.or, 0, 0⟩

def Supported (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

private theorem binary_and (a b : Nat) (w : List Bool) :
    (binary .and a b).eval w = (read w a && read w b) := by
  rcases le_total a b with h|h <;>
    simp [binary, Choice.eval, h, Bool.and_comm]

private theorem binary_or (a b : Nat) (w : List Bool) :
    (binary .or a b).eval w = (read w a || read w b) := by
  rcases le_total a b with h|h <;>
    simp [binary, Choice.eval, h, Bool.or_comm]

private theorem neg_eval (l r : Nat) (w : List Bool) :
    (Choice.mk .neg l r).eval w = !read w l := rfl

theorem normalize_correct (w : List Bool) (g : Gate) (h : Supported g) :
    (normalize w.length g).eval w = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  change xs.length ≤ 2 at hlen
  change op = _ ∨ op = _ ∨ op = _ at hop
  cases xs with
  | nil => rcases hop with rfl|rfl|rfl <;> rfl
  | cons a xs =>
    cases xs with
    | nil => rcases hop with rfl|rfl|rfl <;>
               simp [normalize, binary_and, binary_or, neg_eval, GateOp.eval, read_source]
    | cons b xs =>
      have : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst xs
      rcases hop with rfl|rfl|rfl <;>
        simp [normalize, binary_and, binary_or, neg_eval, GateOp.eval, read_source]

def compile (n : Nat) : List Gate → List Choice
  | [] => []
  | g :: gs => normalize n g :: compile (n+1) gs

theorem compile_wires (gs : List Gate) (w : List Bool) (h : ∀ g ∈ gs, Supported g) :
    (compile w.length gs).foldl (fun v c => v ++ [c.eval v]) w =
      gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [compile, List.foldl_cons, normalize_correct w g (h g List.mem_cons_self)]
    apply Eq.trans _ (ih _ (fun a ha => h a (List.mem_cons_of_mem _ ha)))
    simp

def Choice.Legal (n : Nat) (c : Choice) : Prop :=
  c.left ≤ n ∧ c.right ≤ n ∧
    match c.op with
    | .neg => c.right = 0
    | _ => c.left ≤ c.right

private theorem source_le (n i : Nat) : source n i ≤ n := by
  unfold source
  split <;> omega

theorem normalize_legal (n : Nat) (g : Gate) : (normalize n g).Legal n := by
  obtain ⟨op, xs⟩ := g
  cases op <;> cases xs <;>
    simp [normalize, Choice.Legal, binary, source_le]

theorem compile_length (gs : List Gate) (n : Nat) : (compile n gs).length = gs.length := by
  induction gs generalizing n with
  | nil => rfl
  | cons g gs ih => simp [compile, ih]

def operatorClauses (sa so sn a b y : Bool) : List Bool :=
  [!sa || !a || !b || y, !sa || a || !y, !sa || b || !y,
   !so || a || b || !y, !so || !a || y, !so || !b || y,
   !sn || a || y, !sn || !a || !y]

def selectors : Op → Bool × Bool × Bool
  | .and => (true, false, false)
  | .or => (false, true, false)
  | .neg => (false, false, true)

theorem operatorClauses_iff (c : Choice) (w : List Bool) (y : Bool) :
    (operatorClauses (selectors c.op).1 (selectors c.op).2.1 (selectors c.op).2.2
      (read w c.left) (read w c.right) y).all id = true ↔ y = c.eval w := by
  obtain ⟨op, l, r⟩ := c
  cases op <;> simp only [Choice.eval, selectors] <;>
    cases read w l <;> cases read w r <;> cases y <;> decide

def muxClauses (pick operand upstream : Bool) : List Bool :=
  [!pick || operand || !upstream, !pick || !operand || upstream]

theorem muxClauses_correct (w : List Bool) (selected candidate : Nat) :
    (muxClauses (decide (selected = candidate)) (read w selected) (read w candidate)).all id =
      true := by
  by_cases h : selected = candidate
  · subst candidate
    cases read w selected <;> simp [muxClauses, *]
  · simp [muxClauses, h]

theorem gate_rows (n : Nat) (g : Gate) (hg : Supported g) :
    ∃ c : Choice, c.Legal n ∧ ∀ w : List Bool, w.length = n →
      (∀ i, (muxClauses (decide (c.left = i)) (read w c.left) (read w i)).all id = true ∧
            (muxClauses (decide (c.right = i)) (read w c.right) (read w i)).all id = true) ∧
      (operatorClauses (selectors c.op).1 (selectors c.op).2.1 (selectors c.op).2.2
        (read w c.left) (read w c.right)
        (g.op.eval (g.inputs.map fun i => w.getD i false))).all id = true := by
  refine ⟨normalize n g, normalize_legal n g, ?_⟩
  intro w hw
  subst n
  exact ⟨fun i => ⟨muxClauses_correct _ _ _, muxClauses_correct _ _ _⟩,
    (operatorClauses_iff _ _ _).2 (normalize_correct w g hg).symm⟩

theorem compile_circuit (c : Circuit) (hc : PEqualNP.MetaComplexity.FanInTwo c) (n : Nat) :
    ∃ cs : List Choice, cs.length = c.size ∧ ∀ w : List Bool, w.length = n →
      (cs.foldl (fun v gate => v ++ [gate.eval v]) w).getD c.output false = c.eval w := by
  refine ⟨compile n c.gates, compile_length _ _, ?_⟩
  intro w hw
  subst n
  rw [compile_wires _ _ hc]
  rfl

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)]) w

def runChoices (gs : List Choice) (w : List Bool) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval v]) w

def Valid : Nat → List Choice → Prop
  | _, [] => True
  | n, c :: cs => c.Legal n ∧ Valid (n+1) cs

def copyWire (n i : Nat) : Choice := ⟨.or, source n i, source n i⟩

private theorem copy_legal (n i : Nat) : (copyWire n i).Legal n := by
  simp [copyWire, Choice.Legal, source_le]

private theorem copy_eval (w : List Bool) (i : Nat) :
    (copyWire w.length i).eval w = w.getD i false := by
  simp [copyWire, Choice.eval, read_source]

private theorem append_at_end (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by simp

private theorem append_elsewhere (w : List Bool) (b : Bool) (i : Nat) (hne : i ≠ w.length) :
    (w ++ [b]).getD i false = w.getD i false := by
  by_cases hi : i < w.length
  · exact List.getD_append _ _ _ _ hi
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have hi' : w.length ≤ i := by omega
    rw [List.getD_eq_default _ _ hi', List.getD_eq_default _ _ (by simp; omega)]

theorem fixed_slots (k n output : Nat) (gs : List Gate) (hs : ∀ g ∈ gs, Supported g)
    (hlen : gs.length ≤ k+1) :
    ∃ cs : List Choice, cs.length = k+1 ∧ Valid n cs ∧
      ∀ w : List Bool, w.length = n →
        (runChoices cs w).getD (n+k) false = (run gs w).getD output false := by
  induction k generalizing n output gs with
  | zero =>
    cases gs with
    | nil =>
      refine ⟨[copyWire n output], rfl, ⟨copy_legal _ _, trivial⟩, ?_⟩
      intro w hw
      subst n
      exact (append_at_end _ _).trans (copy_eval _ _)
    | cons g gs =>
      have : gs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst gs
      by_cases hout : output = n
      · refine ⟨[normalize n g], rfl, ⟨normalize_legal _ _, trivial⟩, ?_⟩
        intro w hw
        subst n
        subst output
        change (_ ++ [_]).getD _ _ = (_ ++ [_]).getD _ _
        rw [normalize_correct w g (hs _ List.mem_cons_self)]
        rfl
      · refine ⟨[copyWire n output], rfl, ⟨copy_legal _ _, trivial⟩, ?_⟩
        intro w hw
        subst n
        exact (append_at_end _ _).trans ((copy_eval _ _).trans
          (append_elsewhere w _ output hout).symm)
  | succ k ih =>
    cases gs with
    | cons g gs =>
      obtain ⟨cs, hsize, hvalid, heval⟩ := ih (n+1) output gs
        (fun a ha => hs a (List.mem_cons_of_mem _ ha)) (by simpa using hlen)
      refine ⟨normalize n g :: cs, by simp [hsize], ⟨normalize_legal _ _, hvalid⟩, ?_⟩
      intro w hw
      subst n
      change (runChoices cs (w ++ [_])).getD _ _ = (run gs (w ++ [_])).getD _ _
      rw [normalize_correct w g (hs _ List.mem_cons_self)]
      simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1 k] using
        heval (w ++ [_]) (by simp)
    | nil =>
      obtain ⟨cs, hsize, hvalid, heval⟩ := ih (output := n) (n+1) [] (by simp) (by simp)
      refine ⟨copyWire n output :: cs, by simp [hsize], ⟨copy_legal _ _, hvalid⟩, ?_⟩
      intro w hw
      subst n
      change (runChoices cs (w ++ [_])).getD _ _ = w.getD output false
      have h := heval (w ++ [(copyWire w.length output).eval w]) (by simp)
      simpa [run, copy_eval, Nat.add_assoc, Nat.add_comm 1 k] using h

end CircuitSatBridge

namespace CircuitSatBridge

def before (cs : List Choice) (w : List Bool) (j : Nat) : List Bool :=
  runChoices (cs.take j) w

private theorem runChoices_append (xs ys : List Choice) (w : List Bool) :
    runChoices (xs ++ ys) w = runChoices ys (runChoices xs w) := by
  simp [runChoices, List.foldl_append]

theorem before_length (cs : List Choice) (w : List Bool) (j : Nat) :
    (before cs w j).length = w.length + min j cs.length := by
  have len : ∀ (gs : List Choice) (x : List Bool), (runChoices gs x).length = x.length + gs.length := by
    intro gs
    induction gs with
    | nil => simp [runChoices]
    | cons g gs ih =>
      intro x
      change (runChoices gs (x ++ [g.eval x])).length = _
      rw [ih]
      simp
      omega
  simp [before, len]

theorem before_step (cs : List Choice) (w : List Bool) (j : Nat) (hj : j < cs.length) :
    before cs w (j+1) = before cs w j ++ [cs[j].eval (before cs w j)] := by
  rw [before, List.take_add_one, List.getElem?_eq_getElem hj]
  exact runChoices_append _ _ _

private theorem keeps_prefix (cs : List Choice) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (runChoices cs w).getD i false = w.getD i false := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    change (runChoices cs (w ++ [_])).getD i false = _
    rw [ih _ (by simp; omega), List.getD_append _ _ _ _ hi]

theorem before_keeps (cs : List Choice) (w : List Bool) {a b i : Nat} (hab : a ≤ b)
    (hi : i < (before cs w a).length) :
    (before cs w b).getD i false = (before cs w a).getD i false := by
  have h : cs.take b = cs.take a ++ (cs.take b).drop a := by
    have ht : (cs.take b).take a = cs.take a := by simp [List.take_take, hab]
    rw [← ht]
    simp
  unfold before at *
  rw [h, runChoices_append, keeps_prefix _ _ _ hi]

def gateValue (cs : List Choice) (w : List Bool) (j : Nat) : Bool :=
  (before cs w (j+1)).getD (w.length+j) false

theorem gateValue_eq (cs : List Choice) (w : List Bool) (j : Nat) (hj : j < cs.length) :
    gateValue cs w j = cs[j].eval (before cs w j) := by
  rw [gateValue, before_step _ _ _ hj]
  have h := before_length cs w j
  rw [Nat.min_eq_left (by omega)] at h
  rw [← h, append_at_end]

theorem read_earlier_gate (cs : List Choice) (w : List Bool) {a b : Nat}
    (hab : a < b) (hb : b ≤ cs.length) :
    read (before cs w b) (w.length+a+1) = gateValue cs w a := by
  apply before_keeps _ _ (Nat.succ_le_of_lt hab)
  rw [before_length, Nat.min_eq_left (by omega)]
  omega

theorem read_input (cs : List Choice) (w : List Bool) (j i : Nat) (hi : i < w.length) :
    read (before cs w j) (i+1) = w.getD i false :=
  keeps_prefix _ _ _ hi

end CircuitSatBridge

namespace CircuitSatBridge

def agrees (s : Finset Nat) (x y : List Bool) := ∀ i ∈ s, x.getD i false = y.getD i false

theorem bounded_support (cs : List Choice) (n out : Nat) :
    ∃ s : Finset Nat, s ⊆ Finset.range n ∧ s.card ≤ cs.length+1 ∧
      ∀ x y : List Bool, x.length = n → y.length = n → agrees s x y →
        (runChoices cs x).getD out false = (runChoices cs y).getD out false := by
  induction cs generalizing n with
  | nil =>
    by_cases h : out < n
    · exact ⟨{out}, by simpa, by simp, fun x y _ _ ha => ha out (by simp)⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro x y hx hy _
      change x.getD out false = y.getD out false
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  | cons c cs ih =>
    obtain ⟨s, hs, hcard, he⟩ := ih (n+1)
    by_cases h : n ∈ s
    · let t := ({c.left-1, c.right-1} : Finset Nat).filter (· < n)
      refine ⟨s.erase n ∪ t, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h₁|h₂
        · obtain ⟨hne,his⟩ := Finset.mem_erase.mp h₁
          have hh := Finset.mem_range.mp (hs his)
          exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp h₂).2
      · have ht : t.card ≤ 2 := (Finset.card_filter_le _ _).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        have hb := Finset.card_union_le (s.erase n) t
        rw [Finset.card_erase_of_mem h] at hb
        have hp := Finset.card_pos.mpr ⟨n,h⟩
        simp only [List.length_cons]
        omega
      · intro x y hx hy ha
        apply he _ _ (by simp [hx]) (by simp [hy])
        intro i hi
        have readEq (q : Nat) (hq : q = c.left ∨ q = c.right) : read x q = read y q := by
          cases q with
          | zero => rfl
          | succ q =>
            change x.getD q false = y.getD q false
            by_cases hq' : q < n
            · apply ha
              apply Finset.mem_union_right
              apply Finset.mem_filter.mpr
              refine ⟨?_, hq'⟩
              rcases hq with hq|hq <;> simp [← hq]
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        by_cases hi' : i = n
        · subst i
          have ev : c.eval x = c.eval y := by
            unfold Choice.eval
            rw [readEq _ (Or.inl rfl), readEq _ (Or.inr rfl)]
          convert ev using 1
          · rw [← hx]; simp
          · rw [← hy]; simp
        · have hh := Finset.mem_range.mp (hs hi)
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
          exact ha _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hi',hi⟩))
    · refine ⟨s, ?_, by simp; omega, ?_⟩
      · intro i hi
        have hh := Finset.mem_range.mp (hs hi)
        have hn : i ≠ n := fun e => h (e ▸ hi)
        exact Finset.mem_range.mpr (by omega)
      · intro x y hx hy ha
        apply he _ _ (by simp [hx]) (by simp [hy])
        intro i hi
        have hh := Finset.mem_range.mp (hs hi)
        have hn : i ≠ n := fun e => h (e ▸ hi)
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact ha _ hi

end CircuitSatBridge

namespace CircuitSatBridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def IsMonotone (c : Choice) : Prop := c.op = .neg → c.left = 0

private theorem normalization_mono (n : Nat) (g : Gate) (h : g.op = .and ∨ g.op = .or) :
    IsMonotone (normalize n g) := by
  obtain ⟨op,xs⟩ := g
  rcases h with h|h <;> dsimp at h <;> subst op <;> cases xs <;> simp [normalize,binary,IsMonotone]

private theorem compile_mono (gs : List Gate) (n : Nat)
    (h : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) :
    Valid n (compile n gs) ∧ ∀ c ∈ compile n gs, IsMonotone c := by
  induction gs generalizing n with
  | nil => exact ⟨trivial, by simp [compile]⟩
  | cons g gs ih =>
    obtain ⟨hv,hm⟩ := ih (n+1) (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨⟨normalize_legal _ _,hv⟩, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact normalization_mono _ _ (h g List.mem_cons_self)
    · exact hm _ hc

def falseGate : Choice := ⟨.or,0,0⟩

private theorem pad_eval (k : Nat) (x : List Bool) (o : Nat) :
    (runChoices (List.replicate k falseGate) x).getD o false = x.getD o false := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change (runChoices _ (x ++ [false])).getD o false = _
    rw [ih]
    by_cases ho : o < x.length
    · exact List.getD_append _ _ _ _ ho
    · have hh : x.length ≤ o := by omega
      rw [List.getD_append_right _ _ _ _ hh, List.getD_eq_default _ _ hh]
      cases o - x.length <;> rfl

private theorem pad_valid (cs : List Choice) (n k : Nat) (h : Valid n cs) :
    Valid n (cs ++ List.replicate k falseGate) := by
  induction cs generalizing n with
  | nil =>
    induction k generalizing n with
    | zero => trivial
    | succ k ih => exact ⟨by simp [falseGate,Choice.Legal], ih (n+1) trivial⟩
  | cons c cs ih => exact ⟨h.1, ih _ h.2⟩

theorem monotone_slots (n k : Nat) {c : Circuit} (hm : Monotone2 c) (hs : c.size ≤ k) :
    ∃ cs : List Choice, cs.length = k ∧ Valid n cs ∧ (∀ g ∈ cs, IsMonotone g) ∧
    ∀ w : List Bool, w.length = n → (runChoices cs w).getD c.output false = c.eval w := by
  obtain ⟨hv, hmono⟩ := compile_mono c.gates n (fun g hg => (hm g hg).1)
  let padded := List.replicate (k-c.size) falseGate
  refine ⟨compile n c.gates ++ padded, ?_, pad_valid _ _ _ hv, ?_, ?_⟩
  · simp [padded, compile_length, Circuit.size] at *
    omega
  · intro g hg
    rcases List.mem_append.mp hg with h|h
    · exact hmono _ h
    · have he := (List.mem_replicate.mp h).2
      subst g
      simp [falseGate, IsMonotone]
  · intro w hw
    subst n
    change (List.foldl _ w (_ ++ _)).getD _ _ = _
    rw [List.foldl_append]
    change (runChoices padded (runChoices _ w)).getD _ _ = _
    rw [pad_eval]
    unfold runChoices
    rw [compile_wires]
    · rfl
    · intro g hg
      obtain ⟨hop, hb⟩ := hm g hg
      rcases hop with hop|hop
      · exact ⟨Or.inl hop,hb⟩
      · exact ⟨Or.inr (Or.inl hop),hb⟩

end CircuitSatBridge

namespace CircuitSatBridge

def remapGate (f : Nat → Nat) (c : Choice) : Choice :=
  match c.op with
  | .and => binary .and (f c.left) (f c.right)
  | .or => binary .or (f c.left) (f c.right)
  | .neg => ⟨.neg,f c.left,0⟩

def liftMap (f : Nat → Nat) (n m q : Nat) := if q = n+1 then m+1 else f q

def transfer (f : Nat → Nat) (n m : Nat) (cs : List Choice) : List Choice × (Nat → Nat) :=
  match cs with
  | [] => ([],f)
  | c :: rest =>
    let (gs,last) := transfer (liftMap f n m) (n+1) (m+1) rest
    (remapGate f c :: gs,last)

def BoundedMap (m : Nat) (f : Nat → Nat) := f 0 = 0 ∧ ∀ q, f q ≤ m

private theorem lift_bounded {f : Nat → Nat} {n m : Nat} (h : BoundedMap m f) :
    BoundedMap (m+1) (liftMap f n m) := by
  refine ⟨by simp [liftMap, h.1], ?_⟩
  intro q
  have := h.2 q
  unfold liftMap; split <;> omega

private theorem remap_legal (c : Choice) {f : Nat → Nat} {m : Nat} (h : BoundedMap m f) :
    (remapGate f c).Legal m := by
  obtain ⟨op,l,r⟩ := c
  cases op <;> simp [remapGate, Choice.Legal, binary, h.2]

private theorem remap_mono {c : Choice} {f : Nat → Nat} {m : Nat} (h : BoundedMap m f)
    (hc : IsMonotone c) : IsMonotone (remapGate f c) := by
  obtain ⟨op,l,r⟩ := c
  cases op <;> simp_all [IsMonotone, remapGate, binary, h.1]

theorem transfer_valid (cs : List Choice) (f : Nat → Nat) (n m : Nat) (h : BoundedMap m f) :
    Valid m (transfer f n m cs).1 ∧ (transfer f n m cs).1.length = cs.length := by
  induction cs generalizing n m f with
  | nil => exact ⟨trivial,rfl⟩
  | cons c cs ih =>
    obtain ⟨hv,hl⟩ := ih _ _ _ (lift_bounded (n := n) h)
    exact ⟨⟨remap_legal _ h,hv⟩, congrArg Nat.succ hl⟩

theorem transfer_mono (cs : List Choice) (f : Nat → Nat) (n m : Nat) (h : BoundedMap m f)
    (hc : ∀ c ∈ cs, IsMonotone c) : ∀ g ∈ (transfer f n m cs).1, IsMonotone g := by
  induction cs generalizing n m f with
  | nil => simp [transfer]
  | cons c cs ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl|hm
    · exact remap_mono h (hc _ List.mem_cons_self)
    · exact ih _ _ _ (lift_bounded (n := n) h) (fun a ha => hc _ (List.mem_cons_of_mem _ ha)) _ hm

def ReadsAs (f : Nat → Nat) (x y : List Bool) : Prop := ∀ q, read x q = read y (f q)

private theorem remap_eval {f : Nat → Nat} {x y : List Bool} (hr : ReadsAs f x y) (c : Choice) :
    (remapGate f c).eval y = c.eval x := by
  obtain ⟨op,l,r⟩ := c
  cases op <;> simp only [remapGate, Choice.eval, binary] <;>
    rcases le_total (f l) (f r) with h|h <;> simp [h, hr l, hr r, Bool.and_comm, Bool.or_comm]

private theorem read_append (x : List Bool) (q : Nat) (b : Bool) :
    read (x ++ [b]) q = if q = x.length+1 then b else read x q := by
  cases q with
  | zero => simp [CircuitSatBridge.read]
  | succ i =>
    simp only [CircuitSatBridge.read, Nat.add_right_cancel_iff]
    split
    · next h => subst i; simp
    · next h =>
      by_cases hi : i < x.length
      · exact List.getD_append _ _ _ _ hi
      · have he : x.length ≤ i := by omega
        rw [List.getD_append_right _ _ _ _ he, List.getD_eq_default _ _ he,
          List.getD_eq_default _ _ (by simp; omega)]

private theorem extend_reads {f : Nat → Nat} {x y : List Bool} (h : BoundedMap y.length f)
    (hr : ReadsAs f x y) (c : Choice) :
    ReadsAs (liftMap f x.length y.length) (x ++ [c.eval x]) (y ++ [(remapGate f c).eval y]) := by
  intro q
  have hq := h.2 q
  by_cases he : q = x.length+1
  · simp [read_append, liftMap, he, remap_eval hr]
  · simp [read_append, liftMap, he, show f q ≠ y.length+1 by omega, hr q]

theorem transfer_eval (cs : List Choice) (f : Nat → Nat) (x y : List Bool)
    (h : BoundedMap y.length f) (hr : ReadsAs f x y) :
    ReadsAs (transfer f x.length y.length cs).2 (runChoices cs x)
      (runChoices (transfer f x.length y.length cs).1 y) := by
  induction cs generalizing x y f with
  | nil => exact hr
  | cons c cs ih =>
    have hd := ih _ _ _ (show BoundedMap (y ++ [(remapGate f c).eval y]).length
        (liftMap f x.length y.length) by simpa using lift_bounded (n := x.length) h) (extend_reads h hr c)
    simpa [transfer, runChoices] using hd

end CircuitSatBridge

namespace CircuitSatBridge

def pull (f : Nat → Nat) (n : Nat) (y : List Bool) :=
  List.ofFn fun i : Fin n => read y (f (i.val+1))

theorem pull_len (f : Nat → Nat) (n : Nat) (y : List Bool) : (pull f n y).length = n := by
  simp [pull]

theorem pull_at (f : Nat → Nat) (n : Nat) (y : List Bool) (i : Nat) (hi : i < n) :
    (pull f n y).getD i false = read y (f (i+1)) := by
  simp [pull, List.getElem?_eq_getElem, hi]

def SourceMap (n m : Nat) (f : Nat → Nat) := BoundedMap m f ∧ ∀ i, n ≤ i → f (i+1) = 0

theorem pull_reads {n m : Nat} {f : Nat → Nat} (h : SourceMap n m f) (y : List Bool) :
    ReadsAs f (pull f n y) y := by
  intro q
  cases q with
  | zero => rw [h.1.1]; rfl
  | succ i =>
    by_cases hi : i < n
    · exact pull_at _ _ _ _ hi
    · rw [h.2 i (by omega)]
      change (pull f n y).getD i false = false
      exact List.getD_eq_default _ _ (by rw [pull_len]; omega)

theorem transfer_pull (cs : List Choice) {f : Nat → Nat} {n m : Nat} (h : SourceMap n m f)
    (y : List Bool) (hy : y.length = m) (out : Nat) :
    read (runChoices (transfer f n m cs).1 y) ((transfer f n m cs).2 (out+1)) =
      (runChoices cs (pull f n y)).getD out false := by
  have he := transfer_eval cs f (pull f n y) y (hy ▸ h.1) (pull_reads h y) (out+1)
  rw [pull_len,hy] at he
  exact he.symm

end CircuitSatBridge

namespace CircuitSatBridge

private theorem and_le (a b c d : Bool) (ha : a ≤ c) (hb : b ≤ d) : (a && b) ≤ (c && d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
private theorem or_le (a b c d : Bool) (ha : a ≤ c) (hb : b ≤ d) : (a || b) ≤ (c || d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

def belowOn (s : Finset Nat) (x y : List Bool) := ∀ i ∈ s, x.getD i false ≤ y.getD i false

theorem bounded_monotone_support (cs : List Choice) (n out : Nat) (hm : ∀ c ∈ cs, IsMonotone c) :
    ∃ s : Finset Nat, s ⊆ Finset.range n ∧ s.card ≤ cs.length+1 ∧
      ∀ x y : List Bool, x.length = n → y.length = n → belowOn s x y →
        (runChoices cs x).getD out false ≤ (runChoices cs y).getD out false := by
  induction cs generalizing n with
  | nil =>
    by_cases h : out < n
    · exact ⟨{out}, by simpa, by simp, fun x y _ _ ha => ha out (by simp)⟩
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro x y hx hy _
      change x.getD out false ≤ y.getD out false
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  | cons c cs ih =>
    obtain ⟨s, hs, hcard, he⟩ := ih (n+1) (fun g hg => hm _ (List.mem_cons_of_mem _ hg))
    by_cases h : n ∈ s
    · let t := ({c.left-1, c.right-1} : Finset Nat).filter (· < n)
      refine ⟨s.erase n ∪ t, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h₁|h₂
        · obtain ⟨hne,his⟩ := Finset.mem_erase.mp h₁
          have hh := Finset.mem_range.mp (hs his)
          exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (Finset.mem_filter.mp h₂).2
      · have ht : t.card ≤ 2 := (Finset.card_filter_le _ _).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        have hb := Finset.card_union_le (s.erase n) t
        rw [Finset.card_erase_of_mem h] at hb
        have hp := Finset.card_pos.mpr ⟨n,h⟩
        simp only [List.length_cons]
        omega
      · intro x y hx hy ha
        apply he _ _ (by simp [hx]) (by simp [hy])
        intro i hi
        have readEq (q : Nat) (hq : q = c.left ∨ q = c.right) : read x q ≤ read y q := by
          cases q with
          | zero => exact le_rfl
          | succ q =>
            change x.getD q false ≤ y.getD q false
            by_cases hq' : q < n
            · apply ha
              apply Finset.mem_union_right
              apply Finset.mem_filter.mpr
              refine ⟨?_, hq'⟩
              rcases hq with hq|hq <;> simp [← hq]
            · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        by_cases hi' : i = n
        · subst i
          have hl := readEq c.left (Or.inl rfl)
          have hr := readEq c.right (Or.inr rfl)
          have hmono := hm c List.mem_cons_self
          have ev : c.eval x ≤ c.eval y := by
            unfold Choice.eval
            cases he : c.op with
            | and => exact and_le _ _ _ _ hl hr
            | or => exact or_le _ _ _ _ hl hr
            | neg => rw [hmono he]; exact le_rfl
          convert ev using 1
          · rw [← hx]; simp
          · rw [← hy]; simp
        · have hh := Finset.mem_range.mp (hs hi)
          rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
          exact ha _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hi',hi⟩))
    · refine ⟨s, ?_, by simp; omega, ?_⟩
      · intro i hi
        have hh := Finset.mem_range.mp (hs hi)
        have hn : i ≠ n := fun e => h (e ▸ hi)
        exact Finset.mem_range.mpr (by omega)
      · intro x y hx hy ha
        apply he _ _ (by simp [hx]) (by simp [hy])
        intro i hi
        have hh := Finset.mem_range.mp (hs hi)
        have hn : i ≠ n := fun e => h (e ▸ hi)
        rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
        exact ha _ hi

end CircuitSatBridge

namespace GraphSupport
open CircuitSatBridge

abbrev Word := BitVec 100
abbrev Wire := Word × Word

def sample (ws : List Wire) (t : Fin 100) (side : Bool) : List Bool :=
  ws.map fun (l,r) => (if side then r else l).getLsbD t.val

def wire (ws : List Wire) : Nat → Wire
  | 0 => (0,0)
  | i+1 => ws.getD i (0,0)

def evalW (c : Choice) (ws : List Wire) : Wire :=
  let (l,r) := wire ws c.left
  let (l',r') := wire ws c.right
  match c.op with
  | .and => (l &&& l',r &&& r')
  | .or => (l ||| l',r ||| r')
  | .neg => (~~~l,~~~r)

def extend (c : Choice) (ws : List Wire) := ws ++ [evalW c ws]

private theorem sample_read (ws : List Wire) (t : Fin 100) (s : Bool) (q : Nat) :
    read (sample ws t s) q = (if s then (wire ws q).2 else (wire ws q).1).getLsbD t := by
  cases q with
  | zero => cases s <;> simp [CircuitSatBridge.read, wire]
  | succ i =>
    cases s <;> simp [CircuitSatBridge.read, sample, wire, List.getElem?_map] <;>
      cases ws[i]? <;> simp

theorem sample_extend (ws : List Wire) (t : Fin 100) (s : Bool) (c : Choice) :
    sample (extend c ws) t s = sample ws t s ++ [c.eval (sample ws t s)] := by
  obtain ⟨op,l,r⟩ := c
  have hl := sample_read ws t s l
  have hr := sample_read ws t s r
  cases op <;> cases s <;> simp_all [extend, sample, evalW, Choice.eval, Fin.is_lt]

def delta (ws : List Wire) (i : Nat) : Word :=
  let w := ws.getD i (0,0)
  w.1 &&& ~~~w.2

def unionD (ws : List Wire) (ix : List Nat) : Word :=
  (ix.map (delta ws)).foldr (· ||| ·) 0

theorem bit_union (ws : List Wire) (ix : List Nat) (t : Fin 100) :
    (unionD ws ix).getLsbD t = true ↔ ∃ i ∈ ix, (delta ws i).getLsbD t = true := by
  induction ix with
  | nil => simp [unionD]
  | cons i ix ih =>
    change ((delta ws i ||| unionD ws ix).getLsbD t = true) ↔ _
    simp only [BitVec.getLsbD_or, Bool.or_eq_true, ih, List.mem_cons, exists_eq_or_imp]

def cover (ws : List Wire) (k : Nat) : Bool :=
  decide (∃ s ∈ (Finset.range ws.length).powerset,
    s.card ≤ k ∧ unionD ws ((List.range ws.length).filter (fun i => i ∈ s)) = BitVec.allOnes 100)

def distinguished (cs : List Choice) (ws : List Wire) (out : Nat) : Prop :=
  ∀ t : Fin 100, (runChoices cs (sample ws t false)).getD out false = true ∧
                  (runChoices cs (sample ws t true)).getD out false = false

theorem suffix_cover (cs : List Choice) (ws : List Wire) (out : Nat)
    (hm : ∀ g ∈ cs, IsMonotone g) (h : distinguished cs ws out) : cover ws (cs.length+1) = true := by
  obtain ⟨s, hs, hcard, determ⟩ := bounded_monotone_support cs ws.length out hm
  have hbits (t : Fin 100) : ∃ i ∈ s, (delta ws i).getLsbD t = true := by
    by_contra! hn
    have he := determ (sample ws t false) (sample ws t true) (by simp [sample]) (by simp [sample])
    have hbnd : belowOn s (sample ws t false) (sample ws t true) := by
      intro i hi
      have hb := hn i hi
      have hii := Finset.mem_range.mp (hs hi)
      simp [delta, List.getElem?_eq_getElem hii] at hb
      simp [sample, List.getElem?_eq_getElem hii]
      cases hl : (ws[i].1).getLsbD t <;> cases hr : (ws[i].2).getLsbD t <;> simp_all
    have bad := he hbnd
    rw [(h t).1, (h t).2] at bad
    exact (by decide : ¬ true ≤ false) bad
  have hu : unionD ws ((List.range ws.length).filter (fun i => i ∈ s)) = BitVec.allOnes 100 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain ⟨x,hx,hd⟩ := hbits ⟨i,hi⟩
    simpa only [BitVec.getLsbD_allOnes, decide_eq_true hi] using (bit_union ws ((List.range ws.length).filter (fun i => i ∈ s)) ⟨i,hi⟩).mpr
      ⟨x, by simp [hx, Finset.mem_range.mp (hs hx)], hd⟩
  exact decide_eq_true ⟨s, Finset.mem_powerset.mpr hs, hcard, hu⟩

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def scan (k : Nat) (acc : Word) (xs : List Word) : Bool :=
  match k, xs with
  | 0, _ | _, [] => acc == BitVec.allOnes 100
  | k+1, x :: rest => scan (k+1) acc rest || scan k (acc ||| x) rest

private theorem scan_complete (ws : List Wire) (s : Finset Nat) (ix : List Nat)
    (k : Nat) (acc : Word) (hk : (ix.filter (· ∈ s)).length ≤ k)
    (hu : acc ||| unionD ws (ix.filter (· ∈ s)) = BitVec.allOnes 100) :
    scan k acc (ix.map (delta ws)) = true := by
  induction ix generalizing acc k with
  | nil => cases k <;> simpa [scan, unionD] using hu
  | cons i ix ih =>
    cases k with
    | zero =>
      have hnil : ((i :: ix).filter (· ∈ s)) = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [scan, hnil, unionD] using hu
    | succ k =>
      simp only [List.map_cons, scan, Bool.or_eq_true]
      by_cases h : i ∈ s
      · right
        apply ih k _ (by simpa [h] using hk)
        simpa only [List.filter_cons_of_pos (p := fun a => decide (a ∈ s)) (by simpa using h),
          unionD, List.map_cons, List.foldr_cons, BitVec.or_assoc] using hu
      · exact Or.inl (ih _ _ (by simpa [h] using hk) (by simpa [h] using hu))

def fastCover (ws : List Wire) (k : Nat) : Bool :=
  scan k 0 ((List.range ws.length).map (delta ws))

theorem fast_of_cover {ws : List Wire} {k : Nat} (h : cover ws k) : fastCover ws k := by
  obtain ⟨s, hs, hk, hu⟩ := of_decide_eq_true h
  apply scan_complete ws s
  · have hl : ((List.range ws.length).filter (· ∈ s)).toFinset = s := by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact and_iff_right_of_imp (fun hi => Finset.mem_range.mp (Finset.mem_powerset.mp hs hi))
    have hn := (List.nodup_range (n := ws.length)).filter (p := fun i => decide (i ∈ s))
    rwa [← List.toFinset_card_of_nodup hn, hl]
  · simpa using hu

def candidates (n : Nat) : List Choice :=
  (List.range (n+1)).flatMap fun l =>
    [(Choice.mk .neg l 0)] ++ ((List.range (n+1)).filter (l ≤ ·)).flatMap fun r =>
       [⟨.and,l,r⟩,⟨.or,l,r⟩]

theorem candidate_mem {c : Choice} {n : Nat} (h : c.Legal n) : c ∈ candidates n := by
  obtain ⟨op,l,r⟩ := c
  obtain ⟨hl, hr, ho⟩ := h
  change l ≤ n at hl
  change r ≤ n at hr
  apply List.mem_flatMap.mpr
  refine ⟨l,List.mem_range.mpr (by omega),?_⟩
  cases op <;> simp_all [List.mem_flatMap, List.mem_filter]

def pass (ws : List Wire) (k : Nat) : List (List Wire) :=
  ((candidates ws.length).map (extend · ws)).filter (fastCover · k)

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def residuals (k : Nat) (xs : List Word) (need : Word) : List Word :=
  match k, xs with
  | 0, _ | _, [] => [need]
  | k+1, x :: rest => residuals (k+1) rest need ++ residuals k rest (need &&& ~~~x)

private theorem scan_as_residual (xs : List Word) (k : Nat) (acc : Word) :
    scan k acc xs = ((residuals k xs (~~~acc)).any (· == 0)) := by
  have he (a : Word) : (a == BitVec.allOnes 100) = (~~~a == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · rintro rfl; decide
    · intro h
      have hh := congrArg (fun x : Word => ~~~x) h
      simpa [BitVec.not_not] using hh
  induction xs generalizing k acc with
  | nil => cases k <;> simp only [scan,residuals,List.any_cons,List.any_nil,Bool.or_false,he]
  | cons x xs ih =>
    cases k with
    | zero => simp only [scan,residuals,List.any_cons,List.any_nil,Bool.or_false,he]
    | succ k =>
      simp [scan,residuals, ih, BitVec.not_or]

private theorem resid_append (xs : List Word) (x : Word) (k : Nat) (need : Word) :
    (residuals (k+1) (xs ++ [x]) need).any (· == 0) =
    ((residuals (k+1) xs need).any (· == 0) ||
      (residuals k xs need).any (fun m => m &&& ~~~x == 0)) := by
  induction xs generalizing k need with
  | nil => cases k <;> simp [residuals]
  | cons y ys ih =>
    cases k with
    | zero => simp only [List.cons_append, residuals, List.any_append, ih, List.any_cons, List.any_nil, Bool.or_false]; ac_rfl
    | succ k => simp only [List.cons_append, residuals, List.any_append, ih, List.any_cons, List.any_nil, Bool.or_false]; ac_rfl

def oldCols (ws : List Wire) : List Word := ws.map fun w => w.1 &&& ~~~w.2

private theorem cols_eq (ws : List Wire) :
    (List.range ws.length).map (delta ws) = oldCols ws := by
  apply List.ext_getElem
  · simp [oldCols]
  · intro i h₁ h₂
    have hi : i < ws.length := by simpa [oldCols] using h₂
    simp [oldCols, delta, List.getElem?_eq_getElem hi]

def monoCandidates (n : Nat) : List Choice :=
  (candidates n).filter fun g => match g.op with
  | .neg => g.left == 0
  | _ => true

private theorem mono_mem {c : Choice} {n : Nat} (hc : c.Legal n) (hm : IsMonotone c) :
    c ∈ monoCandidates n := by
  apply List.mem_filter.mpr
  refine ⟨candidate_mem hc,?_⟩
  cases he : c.op with
  | and => rfl
  | or => rfl
  | neg => simp [hm he]

def next (ws : List Wire) (k : Nat) : List (List Wire) :=
  let cols := oldCols ws
  let already := (residuals (k+1) cols (BitVec.allOnes 100)).any (· == 0)
  let rest := (residuals k cols (BitVec.allOnes 100)).eraseDups
  (((monoCandidates ws.length).map (evalW · ws)).eraseDups.filter fun w =>
    already || rest.any (fun m => m &&& ~~~(w.1 &&& ~~~w.2) == 0)).map (ws ++ [·])

theorem next_mem {c : Choice} {ws : List Wire} {k : Nat} (hc : c.Legal ws.length) (hm : IsMonotone c)
    (h : fastCover (extend c ws) (k+1)) : extend c ws ∈ next ws k := by
  let w := evalW c ws
  apply List.mem_map.mpr
  refine ⟨w,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨c,mono_mem hc hm,rfl⟩
  · unfold fastCover at h
    rw [cols_eq, scan_as_residual] at h
    change (residuals (k+1) (oldCols (ws ++ [w])) (~~~(0 : Word))).any (· == 0) = true at h
    have he : oldCols (ws ++ [w]) = oldCols ws ++ [w.1 &&& ~~~w.2] := by simp [oldCols]
    rw [he,resid_append] at h
    have hz : ~~~(0 : Word) = BitVec.allOnes 100 := rfl
    rw [hz] at h
    simpa only [Bool.or_eq_true, List.any_eq_true, List.mem_eraseDups, BitVec.not_zero] using h

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def attainable (k : Nat) (ws : List Wire) := ∃ cs : List Choice, ∃ o : Nat,
  cs.length = k ∧ Valid ws.length cs ∧ (∀ c ∈ cs, IsMonotone c) ∧ distinguished cs ws o

def wireMap (old new : List Wire) : Nat → Nat
  | 0 => 0
  | i+1 =>
    if hi : i < old.length then
      if old[i] ∈ new then new.idxOf old[i] + 1 else 0
    else 0

private theorem wireMap_ok (old new : List Wire) : SourceMap old.length new.length (wireMap old new) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · intro q
    cases q with
    | zero => simp [wireMap]
    | succ i =>
      simp only [wireMap]
      split
      · split
        · next h => have := List.idxOf_lt_length_iff.mpr h; omega
        · omega
      · omega
  · intro i hi
    simp [wireMap, Nat.not_lt.mpr hi]

private theorem pull_sample {old new : List Wire} {i : Nat} (hi : i < old.length)
    (hm : old[i] ∈ new ∨ old[i] = (0,0)) (t : Fin 100) (s : Bool) :
    (pull (wireMap old new) old.length (sample new t s)).getD i false =
      (sample old t s).getD i false := by
  rw [pull_at _ _ _ _ hi]
  by_cases hin : old[i] ∈ new
  · cases s <;> simp [wireMap, hi, hin, CircuitSatBridge.read, sample,
      List.getElem?_idxOf hin]
  · have hz := hm.resolve_left hin
    have hmap : wireMap old new (i+1) = 0 := by simp only [wireMap, dif_pos hi, if_neg hin]
    rw [hmap]
    cases s <;> simp [CircuitSatBridge.read, sample, hi, hz]

theorem project_suffix {cs : List Choice} {old new : List Wire} {out : Nat} {s : Finset Nat}
    (hs : s ⊆ Finset.range old.length) (hm : ∀ c ∈ cs, IsMonotone c)
    (hd : distinguished cs old out)
    (det : ∀ x y : List Bool, x.length = old.length → y.length = old.length → belowOn s x y →
      (runChoices cs x).getD out false ≤ (runChoices cs y).getD out false)
    (hnew : ∀ i, (hi : i ∈ s) → old[i]'(Finset.mem_range.mp (hs hi)) ∈ new ∨
      old[i]'(Finset.mem_range.mp (hs hi)) = (0,0)) : attainable cs.length new := by
  let f := wireMap old new
  let moved := transfer f old.length new.length cs
  let q := moved.2 (out+1)
  have hf := wireMap_ok old new
  have he (t : Fin 100) (b : Bool) :
      read (runChoices moved.1 (sample new t b)) q =
      (runChoices cs (sample old t b)).getD out false := by
    rw [show read (runChoices moved.1 (sample new t b)) q =
      (runChoices cs (pull f old.length (sample new t b))).getD out false from
      transfer_pull cs hf _ (by simp [sample]) out]
    have hcol (i : Nat) (hi : i ∈ s) := pull_sample (Finset.mem_range.mp (hs hi)) (hnew i hi) t b
    apply le_antisymm
    · apply det _ _ (pull_len ..) (by simp [sample])
      exact fun i hi => le_of_eq (hcol i hi)
    · apply det _ _ (by simp [sample]) (pull_len ..)
      exact fun i hi => le_of_eq (hcol i hi).symm
  have hn : q ≠ 0 := by
    intro hz
    have bad := (he 0 false).trans (hd 0).1
    rw [hz] at bad
    contradiction
  obtain ⟨hv,hl⟩ := transfer_valid cs f old.length new.length hf.1
  refine ⟨moved.1,q-1,hl,hv,transfer_mono cs f old.length new.length hf.1 hm,?_⟩
  intro t
  have hq (x : List Bool) : x.getD (q-1) false = read x q := by
    cases h : q with
    | zero => contradiction
    | succ i => rfl
  exact ⟨(hq _).trans ((he t false).trans (hd t).1), (hq _).trans ((he t true).trans (hd t).2)⟩

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def key (w : Wire) : Nat := (w.1.toNat <<< 100) + w.2.toNat

def live (ws : List Wire) : List Wire :=
  ((ws.filter (· != (0,0))).dedup).insertionSort (fun a b => key a ≤ key b)

theorem mem_live (ws : List Wire) (w : Wire) :
    w ∈ live ws ↔ w ∈ ws ∧ w ≠ (0,0) := by simp [live]

theorem live_nodup (ws : List Wire) : (live ws).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (List.nodup_dedup _)

def coversAll (ws : List Wire) : Bool := ((oldCols ws).foldr (· ||| ·) 0) == BitVec.allOnes 100

theorem covers_of_attainable {k : Nat} {ws : List Wire} (h : attainable k ws) :
    coversAll ws = true := by
  obtain ⟨cs,out,_,_,hm,hd⟩ := h
  obtain ⟨s, _, _, hu⟩ := of_decide_eq_true (suffix_cover cs ws out hm hd)
  apply beq_iff_eq.mpr
  have he : (List.range ws.length).map (delta ws) = oldCols ws := by
    apply List.ext_getElem
    · simp [oldCols]
    · intro i _ hi
      have hj : i < ws.length := by simpa [oldCols] using hi
      simp [oldCols,delta,hj]
  rw [← he]
  change unionD ws (List.range ws.length) = _
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_allOnes, decide_eq_true hi]
  apply (bit_union _ _ ⟨i,hi⟩).mpr
  have hb := congrArg (fun (v : Word) => v.getLsbD i) hu
  simp only [BitVec.getLsbD_allOnes, decide_eq_true hi] at hb
  obtain ⟨j,hj,hd⟩ := (bit_union _ _ ⟨i,hi⟩).mp hb
  exact ⟨j,(List.mem_filter.mp hj).1,hd⟩

def projections (ws : List Wire) (k : Nat) : List (List Wire) :=
  let pool := live ws
  (List.sublistsLen (min (k+1) pool.length) pool).filter coversAll

theorem project_complete {ws : List Wire} {k : Nat} (h : attainable k ws) :
    ∃ ys ∈ projections ws k, attainable k ys := by
  obtain ⟨cs,out,hk,hv,hm,hd⟩ := h
  obtain ⟨s, hs, hcard, det⟩ := bounded_monotone_support cs ws.length out hm
  let needed := (s.image (fun i => ws.getD i (0,0))).erase (0,0)
  let pool := live ws
  have hinc : needed ⊆ pool.toFinset := by
    intro w hw
    obtain ⟨hne,him⟩ := Finset.mem_erase.mp hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp him
    have hb := Finset.mem_range.mp (hs hi)
    apply List.mem_toFinset.mpr
    apply (mem_live ..).mpr
    exact ⟨by simp [List.getElem?_eq_getElem hb],hne⟩
  have hcard' : needed.card ≤ k+1 :=
    (Finset.card_erase_le ..).trans (Finset.card_image_le.trans (hk ▸ hcard))
  have hpool : pool.toFinset.card = pool.length := List.toFinset_card_of_nodup (live_nodup ws)
  obtain ⟨larger,h₁,h₂,h₃⟩ := Finset.exists_subsuperset_card_eq hinc
    (le_min hcard' (hpool ▸ Finset.card_le_card hinc)) (by rw [hpool]; exact min_le_right _ _)
  let ys := pool.filter (fun w => w ∈ larger)
  have hy : ys.toFinset = larger := by
    ext w
    simp only [ys,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun hw => List.mem_toFinset.mp (h₂ hw))
  have hat : attainable k ys := by
    rw [← hk]
    apply project_suffix hs hm hd det
    intro i hi
    by_cases hz : ws[i]'(Finset.mem_range.mp (hs hi)) = (0,0)
    · exact Or.inr hz
    · left
      apply List.mem_toFinset.mp
      rw [hy]
      apply h₁
      refine Finset.mem_erase.mpr ⟨hz,Finset.mem_image.mpr ⟨i,hi,?_⟩⟩
      simp [List.getElem?_eq_getElem (Finset.mem_range.mp (hs hi))]
  refine ⟨ys,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,
    covers_of_attainable hat⟩,hat⟩
  rw [← List.toFinset_card_of_nodup ((live_nodup ws).filter _),hy,h₃]

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def children (ws : List Wire) (k : Nat) : List (List Wire) :=
  ((((monoCandidates ws.length).map (evalW · ws)).eraseDups).flatMap
    (fun w => projections (ws ++ [w]) k)).eraseDups

theorem next_attainable {ws : List Wire} {k : Nat} (h : attainable (k+1) ws) :
    ∃ ys ∈ children ws k, attainable k ys := by
  obtain ⟨cs,out,hl,hvalid,hm,hd⟩ := h
  cases cs with
  | nil => simp at hl
  | cons c cs =>
    have hcs : cs.length = k := by simpa using hl
    have hmono := hm c List.mem_cons_self
    have htail : attainable k (extend c ws) := by
      refine ⟨cs,out,hcs,?_,fun a ha => hm _ (List.mem_cons_of_mem _ ha),?_⟩
      · simpa [extend] using hvalid.2
      · intro t
        simpa only [sample_extend, runChoices, List.foldl_cons] using hd t
    obtain ⟨ys,hys,hy⟩ := project_complete htail
    refine ⟨ys,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨evalW c ws, ?_, hys⟩),hy⟩
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨candidate_mem hvalid.1,by
      cases he : c.op with
      | and => rfl
      | or => rfl
      | neg => simp [hmono he]⟩,rfl⟩

def step (states : List (List Wire)) (k : Nat) : List (List Wire) :=
  (states.flatMap (children · k)).eraseDups

theorem step_complete {states : List (List Wire)} {k : Nat}
    (h : ∃ ws ∈ states, attainable (k+1) ws) :
    ∃ ys ∈ step states k, attainable k ys := by
  obtain ⟨ws,hw,ha⟩ := h
  obtain ⟨ys,hy,hb⟩ := next_attainable ha
  exact ⟨ys, List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨ws,hw,hy⟩),hb⟩

end GraphSupport

namespace GraphSupport
def explore (k : Nat) (states : List (List Wire)) : Nat → List (List Wire)
  | 0 => states
  | d+1 => explore (k-1) (step states (k-1)) d

theorem explore_complete (d k : Nat) (states : List (List Wire)) (hd : d ≤ k)
    (h : ∃ ws ∈ states, attainable k ws) : ∃ ws ∈ explore k states d, attainable (k-d) ws := by
  induction d generalizing k states with
  | zero => exact h
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k =>
      simpa [explore] using ih k (step states k) (by omega) (step_complete h)

theorem exclude_from_empty {k d : Nat} {ws : List Wire} (hd : d ≤ k)
    (h : explore k [ws] d = []) : ¬ attainable k ws := by
  intro a
  obtain ⟨y,hy,_⟩ := explore_complete d k [ws] hd ⟨ws,by simp,a⟩
  rw [h] at hy
  exact List.not_mem_nil hy
end GraphSupport

namespace GraphSupport
open CircuitSatBridge

def choose (n : Nat) (ws : List Wire) := List.sublistsLen (min n (live ws).length) (live ws)

private theorem pick_support {ws : List Wire} {indices : Finset Nat} {k : Nat}
    (hi : indices ⊆ Finset.range ws.length) (hk : indices.card ≤ k) :
    ∃ ys ∈ choose k ws, ∀ i, (h : i ∈ indices) →
      ws[i]'(Finset.mem_range.mp (hi h)) ∈ ys ∨ ws[i]'(Finset.mem_range.mp (hi h)) = (0,0) := by
  let pool := live ws
  let need := (indices.image (fun i => ws.getD i (0,0))).erase (0,0)
  have hh : need ⊆ pool.toFinset := by
    intro v hv
    obtain ⟨hn,hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hv
    have hl := Finset.mem_range.mp (hi h)
    apply List.mem_toFinset.mpr
    apply (mem_live ..).mpr
    exact ⟨by simp [hl],hn⟩
  have hn : need.card ≤ k := (Finset.card_erase_le ..).trans (Finset.card_image_le.trans hk)
  have hp : pool.toFinset.card = pool.length := List.toFinset_card_of_nodup (live_nodup ws)
  obtain ⟨big,ha,hb,hc⟩ := Finset.exists_subsuperset_card_eq hh
    (le_min hn (hp ▸ Finset.card_le_card hh)) (by rw [hp]; exact min_le_right _ _)
  let ys := pool.filter (fun v => v ∈ big)
  have hy : ys.toFinset = big := by
    ext v
    simp only [ys, List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => List.mem_toFinset.mp (hb h))
  refine ⟨ys, List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩, ?_⟩
  · rw [← List.toFinset_card_of_nodup ((live_nodup ws).filter _),hy,hc]
  · intro i h
    by_cases hz : ws[i]'(Finset.mem_range.mp (hi h)) = (0,0)
    · exact Or.inr hz
    · left
      apply List.mem_toFinset.mp
      rw [hy]
      exact ha (Finset.mem_erase.mpr ⟨hz,Finset.mem_image.mpr
        ⟨i,h,by simp [Finset.mem_range.mp (hi h)]⟩⟩)

def wordDelta (w : Wire) := w.1 &&& ~~~w.2
def covered (ys : List Wire) : Word := (ys.map wordDelta).foldr (· ||| ·) 0

private theorem covered_live (ws : List Wire) : covered (live ws) = covered ws := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mem (ys : List Wire) :
      (covered ys).getLsbD i = true ↔ ∃ w ∈ ys, (wordDelta w).getLsbD i = true := by
    induction ys with
    | nil => simp [covered]
    | cons w ys ih =>
      change (wordDelta w ||| covered ys).getLsbD i = true ↔ _
      simp only [BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
  apply Bool.eq_iff_iff.mpr
  rw [mem,mem]
  constructor
  · rintro ⟨w,hw,hd⟩
    exact ⟨w,((mem_live ..).mp hw).1,hd⟩
  · rintro ⟨w,hw,hd⟩
    refine ⟨w, (mem_live ..).mpr ⟨hw,?_⟩,hd⟩
    rintro rfl
    simp [wordDelta] at hd

def gateValues (ws : List Wire) := ((monoCandidates ws.length).map (evalW · ws)).eraseDups

def fastChildren (ws : List Wire) (k : Nat) : List (List Wire) :=
  let gs := gateValues ws
  let keep := (choose (k+1) ws).filter coversAll
  let added := (choose k ws).flatMap fun ys =>
    let old := covered ys
    (gs.filter (fun w => (wordDelta w ||| old) == BitVec.allOnes 100)).map
      (fun w => live (w :: ys))
  (keep ++ added).eraseDups

end GraphSupport

namespace GraphSupport
open CircuitSatBridge

theorem fast_complete {ws : List Wire} {k : Nat} (h : attainable (k+1) ws) :
    ∃ zs ∈ fastChildren ws k, attainable k zs := by
  obtain ⟨all,out,hl,hv,hm,hd⟩ := h
  cases all with
  | nil => simp at hl
  | cons c cs =>
    have hk : cs.length = k := by simpa using hl
    let v := evalW c ws
    let old := ws ++ [v]
    have hmono : ∀ g ∈ cs, IsMonotone g := fun g hg => hm _ (List.mem_cons_of_mem _ hg)
    have hd' : distinguished cs old out := by
      intro t
      simpa only [show old = extend c ws from rfl,sample_extend,runChoices,List.foldl_cons] using hd t
    obtain ⟨s,hs,hcard,det⟩ := bounded_monotone_support cs old.length out hmono
    have hlen : old.length = ws.length + 1 := by simp [old]
    have hs' : s.erase ws.length ⊆ Finset.range ws.length := by
      intro i hi
      obtain ⟨hn,hi⟩ := Finset.mem_erase.mp hi
      have hb := Finset.mem_range.mp (hs hi)
      exact Finset.mem_range.mpr (by omega)
    have hval : v ∈ gateValues ws := by
      apply List.mem_eraseDups.mpr
      refine List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨candidate_mem hv.1,?_⟩,rfl⟩
      cases he : c.op with
      | and => rfl
      | or => rfl
      | neg => simp [(hm c List.mem_cons_self) he]
    have hread (i : Nat) (hi : i < ws.length) :
        old[i]'(by omega) = ws[i] := List.getElem_append_left hi
    have last : old[ws.length]'(by omega) = v := by simp [old]
    by_cases use : ws.length ∈ s
    · have small : (s.erase ws.length).card ≤ k := by
        rw [Finset.card_erase_of_mem use]; omega
      obtain ⟨ys,hys,hy⟩ := pick_support hs' small
      let zs := live (v :: ys)
      have hat : attainable k zs := by
        rw [← hk]
        apply project_suffix hs hmono hd' det
        intro i hi
        by_cases hz : old[i]'(Finset.mem_range.mp (hs hi)) = (0,0)
        · exact Or.inr hz
        · left
          apply (mem_live ..).mpr
          refine ⟨?_,hz⟩
          by_cases eq : i = ws.length
          · subst i; simp [last]
          · have ins := Finset.mem_erase.mpr ⟨eq,hi⟩
            rw [hread i (Finset.mem_range.mp (hs' ins))] at hz ⊢
            exact List.mem_cons_of_mem _ ((hy _ ins).resolve_right hz)
      have covered' : covered zs = BitVec.allOnes 100 := eq_of_beq (covers_of_attainable hat)
      rw [show zs = live (v :: ys) from rfl, covered_live] at covered'
      refine ⟨zs,List.mem_eraseDups.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨ys,hys,List.mem_map.mpr ⟨v,List.mem_filter.mpr ⟨hval,?_⟩,rfl⟩⟩)),hat⟩
      exact beq_iff_eq.mpr covered'
    · have small : (s.erase ws.length).card ≤ k+1 :=
        (Finset.card_erase_le ..).trans (hk ▸ hcard)
      obtain ⟨ys,hys,hy⟩ := pick_support hs' small
      have hat : attainable k ys := by
        rw [← hk]
        apply project_suffix hs hmono hd' det
        intro i hi
        have neq : i ≠ ws.length := fun e => use (e ▸ hi)
        have ins := Finset.mem_erase.mpr ⟨neq,hi⟩
        rw [hread i (Finset.mem_range.mp (hs' ins))]
        exact hy _ ins
      exact ⟨ys,List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_filter.mpr
        ⟨hys,covers_of_attainable hat⟩)),hat⟩

end GraphSupport

namespace GraphSupport
def advance (states : List (List Wire)) (k : Nat) := (states.flatMap (fastChildren · k)).eraseDups
theorem advance_complete {states : List (List Wire)} {k : Nat}
    (h : ∃ ws ∈ states, attainable (k+1) ws) : ∃ ys ∈ advance states k, attainable k ys := by
  obtain ⟨ws,hw,ha⟩ := h
  obtain ⟨ys,hy,hb⟩ := fast_complete ha
  exact ⟨ys,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨ws,hw,hy⟩),hb⟩

def fastExplore (k : Nat) (states : List (List Wire)) : Nat → List (List Wire)
  | 0 => states
  | d+1 => fastExplore (k-1) (advance states (k-1)) d

theorem fastExplore_complete (d k : Nat) (states : List (List Wire)) (hd : d ≤ k)
    (h : ∃ ws ∈ states, attainable k ws) :
    ∃ ws ∈ fastExplore k states d, attainable (k-d) ws := by
  induction d generalizing k states with
  | zero => exact h
  | succ d ih =>
    cases k with
    | zero => omega
    | succ k => simpa [fastExplore] using ih k (advance states k) (by omega) (advance_complete h)

theorem fast_exclude {k d : Nat} {ws : List Wire} (hd : d ≤ k)
    (h : fastExplore k [ws] d = []) : ¬ attainable k ws := by
  intro a
  obtain ⟨y,hy,_⟩ := fastExplore_complete d k [ws] hd ⟨ws,by simp,a⟩
  rw [h] at hy
  exact List.not_mem_nil hy
end GraphSupport

namespace GraphSupport

def stateHash (ws : List Wire) : Nat :=
  ws.foldl (fun acc w => (acc * 65599 + key w) % 4294967291) 1

inductive Frontier where
  | nil
  | node (pivot : Nat) (ws : List Wire) (left right : Frontier)

def Frontier.member (ws : List Wire) : Frontier → Prop
  | .nil => False
  | .node _ x left right => ws = x ∨ left.member ws ∨ right.member ws

def Frontier.seek (h : Nat) (ws : List Wire) : Frontier → Bool
  | .nil => false
  | .node p x left right =>
    if h < p then left.seek h ws else if p < h then right.seek h ws else ws == x

private theorem seek_sound (f : Frontier) (h : Nat) (ws : List Wire) (hh : f.seek h ws) :
    f.member ws := by
  induction f with
  | nil => contradiction
  | node p x l r il ir =>
    unfold Frontier.seek at hh
    split at hh
    · exact Or.inr (Or.inl (il hh))
    · split at hh
      · exact Or.inr (Or.inr (ir hh))
      · exact Or.inl (eq_of_beq hh)

def checkState (k : Nat) (dst : Frontier) (ws : List Wire) :=
  (fastChildren ws k).all fun ys => dst.seek (stateHash ys) ys

def link (k : Nat) (dst : Frontier) : Frontier → Bool
  | .nil => true
  | .node _ ws l r => checkState k dst ws && link k dst l && link k dst r

theorem combine {k : Nat} {dst l r : Frontier} {p : Nat} {ws : List Wire}
    (h : checkState k dst ws) (hl : link k dst l) (hr : link k dst r) :
    link k dst (.node p ws l r) := by simp [link,h,hl,hr]

private theorem link_member {k : Nat} {dst : Frontier} {ws : List Wire} (src : Frontier)
    (hl : link k dst src) (h : src.member ws) : checkState k dst ws := by
  induction src with
  | nil => contradiction
  | node p x l r il ir =>
    simp only [link, Bool.and_eq_true] at hl
    rcases h with rfl|h|h
    · exact hl.1.1
    · exact il hl.1.2 h
    · exact ir hl.2 h

theorem propagate {k : Nat} {src dst : Frontier} (hl : link k dst src)
    (ha : ∃ ws, src.member ws ∧ attainable (k+1) ws) :
    ∃ ys, dst.member ys ∧ attainable k ys := by
  obtain ⟨ws,hw,hv⟩ := ha
  obtain ⟨ys,hy,hb⟩ := fast_complete hv
  exact ⟨ys,seek_sound _ _ _ (List.all_eq_true.mp (link_member src hl hw) ys hy),hb⟩

end GraphSupport

open GraphSupport CircuitSatBridge PEqualNP.Represents PEqualNP.MetaComplexity
def col0 : Wire := (((962072675327 <<< 0) + (16383 <<< 40) + (524288 <<< 80)),((2164293743 <<< 0) + (562781274112 <<< 40) + (592929 <<< 80)))
def col1 : Wire := (((523264 <<< 0) + (4294950912 <<< 40) + (0 <<< 80)),((416612039808 <<< 0) + (51539608624 <<< 40) + (143558 <<< 80)))
def col2 : Wire := (((267911168 <<< 0) + (1095216660480 <<< 40) + (1023 <<< 80)),((558454276352 <<< 0) + (830671041 <<< 40) + (311296 <<< 80)))
def col3 : Wire := (((268434432 <<< 0) + (1099511611392 <<< 40) + (1023 <<< 80)),((975066316160 <<< 0) + (52370279665 <<< 40) + (454854 <<< 80)))
def col4 : Wire := (((963953298435 <<< 0) + (545462927375 <<< 40) + (588800 <<< 80)),((0 <<< 0) + (0 <<< 40) + (0 <<< 80)))
def col5 : Wire := (((135291469824 <<< 0) + (0 <<< 40) + (458752 <<< 80)),((0 <<< 0) + (0 <<< 40) + (0 <<< 80)))
def col6 : Wire := (((135291469824 <<< 0) + (0 <<< 40) + (458752 <<< 80)),((702263399461 <<< 0) + (571643874384 <<< 40) + (545890 <<< 80)))
def col7 : Wire := (((1097364145151 <<< 0) + (16383 <<< 40) + (983040 <<< 80)),((702280209519 <<< 0) + (580238036048 <<< 40) + (613475 <<< 80)))
def col8 : Wire := (((135291993088 <<< 0) + (4294950912 <<< 40) + (458752 <<< 80)),((977141447845 <<< 0) + (606003612784 <<< 40) + (685286 <<< 80)))
def col9 : Wire := (((135559380992 <<< 0) + (1095216660480 <<< 40) + (459775 <<< 80)),((702335751461 <<< 0) + (572197653713 <<< 40) + (840802 <<< 80)))
def col10 : Wire := (((135559904256 <<< 0) + (1099511611392 <<< 40) + (459775 <<< 80)),((977213799845 <<< 0) + (606557392113 <<< 40) + (980198 <<< 80)))
def col11 : Wire := (((1099244768259 <<< 0) + (545462927375 <<< 40) + (1047552 <<< 80)),((0 <<< 0) + (0 <<< 40) + (0 <<< 80)))
def col12 : Wire := (((14708764 <<< 0) + (549887935472 <<< 40) + (31 <<< 80)),((17456709648 <<< 0) + (69793484802 <<< 40) + (256 <<< 80)))
def col13 : Wire := (((252149760 <<< 0) + (4160749568 <<< 40) + (992 <<< 80)),((35047899210 <<< 0) + (146067202308 <<< 40) + (67593 <<< 80)))
def col14 : Wire := (((962324825087 <<< 0) + (4160765951 <<< 40) + (525280 <<< 80)),((37195382895 <<< 0) + (700254314756 <<< 40) + (592937 <<< 80)))
def col15 : Wire := (((992 <<< 0) + (15360 <<< 40) + (0 <<< 80)),((344743619456 <<< 0) + (312007066281 <<< 40) + (434836 <<< 80)))
def col16 : Wire := (((524256 <<< 0) + (4294966272 <<< 40) + (0 <<< 80)),((486477610880 <<< 0) + (329186936505 <<< 40) + (438998 <<< 80)))
def col17 : Wire := (((267912160 <<< 0) + (1095216675840 <<< 40) + (1023 <<< 80)),((903125543808 <<< 0) + (312283957993 <<< 40) + (451220 <<< 80)))
def col18 : Wire := (((268435424 <<< 0) + (1099511626752 <<< 40) + (1023 <<< 80)),((1044859535232 <<< 0) + (329463828217 <<< 40) + (455382 <<< 80)))
def col19 : Wire := (((137170518016 <<< 0) + (0 <<< 40) + (523264 <<< 80)),((122281017872 <<< 0) + (484360073998 <<< 40) + (792 <<< 80)))
def col20 : Wire := (((137185226780 <<< 0) + (549887935472 <<< 40) + (523295 <<< 80)),((122281017872 <<< 0) + (484360073998 <<< 40) + (792 <<< 80)))
def col21 : Wire := (((137422667776 <<< 0) + (4160749568 <<< 40) + (524256 <<< 80)),((122297827930 <<< 0) + (492954235662 <<< 40) + (68377 <<< 80)))
def col22 : Wire := (((137170519008 <<< 0) + (15360 <<< 40) + (523264 <<< 80)),((397231418256 <<< 0) + (519273591727 <<< 40) + (435100 <<< 80)))
def initial : List Wire := [col0,col1,col2,col19,col4,col6,col12,col13,col15]
def pairs : List (Nat × Nat) := [(0,1),(0,3),(2,1),(2,3),(2,17),(4,1),(4,3),(4,9),(4,14),(4,19),(5,6),(5,9),(7,6),(7,9),(7,17),(8,3),(8,6),(8,9),(8,18),(10,11),(10,14),(12,11),(12,14),(12,17),(13,3),(13,11),(13,14),(13,18),(15,17),(15,18),(15,19),(16,1),(16,6),(16,11),(16,17),(16,18),(16,19),(0,6),(0,9),(0,11),(0,14),(0,17),(0,18),(0,19),(2,6),(2,9),(2,11),(2,14),(2,18),(2,19),(4,6),(4,11),(4,17),(4,18),(5,1),(5,3),(5,11),(5,14),(5,17),(5,18),(5,19),(7,1),(7,3),(7,11),(7,14),(7,18),(7,19),(8,1),(8,11),(8,14),(8,17),(8,19),(10,1),(10,3),(10,6),(10,9),(10,17),(10,18),(10,19),(12,1),(12,3),(12,6),(12,9),(12,18),(12,19),(13,1),(13,6),(13,9),(13,17),(13,19),(15,1),(15,3),(15,6),(15,9),(15,11),(15,14),(16,3),(16,9),(16,14),(0,1)]
def pairIndex (t : Fin 100) (b : Bool) : Nat :=
  if b then (pairs.getD t (0,0)).2 else (pairs.getD t (0,0)).1
def row (t : Fin 100) (b : Bool) : Fin 4 := Fin.ofNat 4 (pairIndex t b / 5)
def col (t : Fin 100) (b : Bool) : Fin 5 := Fin.ofNat 5 (pairIndex t b % 5)
def graph (i : Fin 4) (j : Fin 5) := (112053 : Nat).testBit (5 * i.val + j.val)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem samples : ∀ t : Fin 100, ∀ b : Bool, sample initial t b = oneEach (row t b) (col t b) ∧ graph (row t b) (col t b) = !b := by decide +kernel
theorem reachable (hh : RepSizeAtMost graph 8) : attainable 8 initial := by
  obtain ⟨cc,hm,hsize,hr⟩ := hh
  obtain ⟨cs,hl,hv,hmono,he⟩ := monotone_slots 9 8 hm hsize
  refine ⟨cs,cc.output,hl,hv,hmono,?_⟩
  intro t
  have side (b : Bool) : (runChoices cs (sample initial t b)).getD cc.output false = !b := by
    obtain ⟨hrow,hv⟩ := samples t b
    rw [hrow]
    exact (he _ (by simp [oneEach])).trans ((hr _ _).trans hv)
  exact ⟨side false,side true⟩
def f0 : Frontier := .node 18865405 initial Frontier.nil Frontier.nil
def f1lll : Frontier := .node 92439987 [col15,col1,col12,col13,col9,col19,col0,col4] Frontier.nil Frontier.nil
def f1ll : Frontier := .node 155763163 [col15,col12,col13,col2,col8,col19,col0,col4] f1lll Frontier.nil
def f1lrl : Frontier := .node 1058354451 [col16,col12,col13,col2,col6,col19,col0,col4] Frontier.nil Frontier.nil
def f1lr : Frontier := .node 1114240389 [col1,col12,col13,col2,col6,col22,col0,col4] f1lrl Frontier.nil
def f1l : Frontier := .node 332275439 [col15,col1,col12,col2,col6,col21,col0,col4] f1ll f1lr
def f1rll : Frontier := .node 2837936997 [col15,col1,col12,col2,col6,col19,col14,col4] Frontier.nil Frontier.nil
def f1rl : Frontier := .node 3459927736 [col15,col1,col13,col2,col6,col20,col0,col4] f1rll Frontier.nil
def f1rrl : Frontier := .node 3942460801 [col15,col12,col13,col3,col6,col19,col0,col4] Frontier.nil Frontier.nil
def f1rr : Frontier := .node 4137671367 [col15,col1,col12,col13,col2,col5,col0,col4] f1rrl Frontier.nil
def f1r : Frontier := .node 3673451382 [col1,col12,col13,col17,col6,col19,col0,col4] f1rl f1rr
def f1 : Frontier := .node 2417824470 [col15,col1,col12,col13,col2,col19,col4,col7] f1l f1r
def f2llll : Frontier := .node 8974867 [col16,col12,col13,col9,col19,col0,col4] Frontier.nil Frontier.nil
def f2lll : Frontier := .node 63834322 [col1,col12,col13,col2,col22,col4,col7] f2llll Frontier.nil
def f2llrl : Frontier := .node 349359644 [col15,col12,col3,col6,col19,col14,col4] Frontier.nil Frontier.nil
def f2llr : Frontier := .node 360984008 [col12,col13,col17,col8,col19,col0,col4] f2llrl Frontier.nil
def f2ll : Frontier := .node 334477851 [col15,col1,col13,col9,col20,col0,col4] f2lll f2llr
def f2lrll : Frontier := .node 971350383 [col15,col13,col3,col6,col20,col0,col4] Frontier.nil Frontier.nil
def f2lrl : Frontier := .node 1310176067 [col15,col1,col12,col9,col21,col0,col4] f2lrll Frontier.nil
def f2lrrl : Frontier := .node 1588470653 [col12,col13,col3,col6,col22,col0,col4] Frontier.nil Frontier.nil
def f2lrr : Frontier := .node 1892656577 [col15,col12,col13,col3,col19,col4,col7] f2lrrl Frontier.nil
def f2lr : Frontier := .node 1479620036 [col15,col13,col2,col8,col20,col0,col4] f2lrl f2lrr
def f2l : Frontier := .node 764879556 [col1,col12,col13,col17,col5,col0,col4] f2ll f2lr
def f2rlll : Frontier := .node 2407099578 [col15,col12,col13,col10,col19,col0,col4] Frontier.nil Frontier.nil
def f2rll : Frontier := .node 2646935030 [col15,col12,col2,col8,col21,col0,col4] f2rlll Frontier.nil
def f2rlrl : Frontier := .node 2754471877 [col16,col12,col2,col6,col19,col14,col4] Frontier.nil Frontier.nil
def f2rlr : Frontier := .node 3043157842 [col1,col12,col17,col6,col19,col14,col4] f2rlrl Frontier.nil
def f2rl : Frontier := .node 2659862334 [col15,col1,col13,col2,col20,col4,col7] f2rll f2rlr
def f2rrll : Frontier := .node 3391343005 [col12,col13,col18,col6,col19,col0,col4] Frontier.nil Frontier.nil
def f2rrl : Frontier := .node 3566101714 [col15,col1,col12,col2,col5,col14,col4] f2rrll Frontier.nil
def f2rrr : Frontier := .node 4054206247 [col16,col12,col13,col2,col5,col0,col4] Frontier.nil Frontier.nil
def f2rr : Frontier := .node 3612503474 [col15,col12,col13,col3,col5,col0,col4] f2rrl f2rrr
def f2r : Frontier := .node 3145230794 [col15,col1,col12,col13,col2,col0,col11] f2rl f2rr
def f2 : Frontier := .node 2138665377 [col15,col12,col3,col6,col21,col0,col4] f2l f2r
def f3lll : Frontier := .node 257751099 [col1,col12,col17,col5,col14,col4] Frontier.nil Frontier.nil
def f3llr : Frontier := .node 1194951309 [col15,col13,col10,col20,col0,col4] Frontier.nil Frontier.nil
def f3ll : Frontier := .node 680508308 [col15,col13,col3,col20,col4,col7] f3lll f3llr
def f3lrl : Frontier := .node 2170649525 [col15,col12,col10,col21,col0,col4] Frontier.nil Frontier.nil
def f3lr : Frontier := .node 2865425698 [col15,col1,col12,col2,col14,col11] f3lrl Frontier.nil
def f3l : Frontier := .node 1586747688 [col15,col12,col3,col5,col14,col4] f3ll f3lr
def f3rll : Frontier := .node 3104324189 [col1,col12,col13,col17,col0,col11] Frontier.nil Frontier.nil
def f3rlr : Frontier := .node 3898074916 [col12,col13,col3,col22,col4,col7] Frontier.nil Frontier.nil
def f3rl : Frontier := .node 3683025240 [col16,col12,col13,col2,col0,col11] f3rll f3rlr
def f3rrl : Frontier := .node 4123324838 [col15,col12,col13,col3,col0,col11] Frontier.nil Frontier.nil
def f3rr : Frontier := .node 4157650335 [col12,col18,col6,col19,col14,col4] f3rrl Frontier.nil
def f3r : Frontier := .node 4103896160 [col16,col12,col2,col5,col14,col4] f3rl f3rr
def f3 : Frontier := .node 2907481158 [col12,col13,col18,col5,col0,col4] f3l f3r
def f4ll : Frontier := .node 806568038 [col16,col12,col2,col14,col11] Frontier.nil Frontier.nil
def f4l : Frontier := .node 2123030107 [col12,col18,col5,col14,col4] f4ll Frontier.nil
def f4rl : Frontier := .node 3945030947 [col12,col13,col18,col0,col11] Frontier.nil Frontier.nil
def f4r : Frontier := .node 4065823828 [col1,col12,col17,col14,col11] f4rl Frontier.nil
def f4 : Frontier := .node 2188796918 [col15,col12,col3,col14,col11] f4l f4r
def f5 : Frontier := .node 4028401672 [col12,col18,col14,col11] Frontier.nil Frontier.nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf0 : link 7 f1 f0 := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1ll : link 6 f2 f1ll := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1lr : link 6 f2 f1lr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1l : link 6 f2 f1l := combine (by decide +kernel) okf1ll okf1lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1rl : link 6 f2 f1rl := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1rr : link 6 f2 f1rr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1r : link 6 f2 f1r := combine (by decide +kernel) okf1rl okf1rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf1 : link 6 f2 f1 := combine (by decide +kernel) okf1l okf1r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2lll : link 5 f3 f2lll := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2llr : link 5 f3 f2llr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2ll : link 5 f3 f2ll := combine (by decide +kernel) okf2lll okf2llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2lrl : link 5 f3 f2lrl := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2lrr : link 5 f3 f2lrr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2lr : link 5 f3 f2lr := combine (by decide +kernel) okf2lrl okf2lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2l : link 5 f3 f2l := combine (by decide +kernel) okf2ll okf2lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rll : link 5 f3 f2rll := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rlr : link 5 f3 f2rlr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rl : link 5 f3 f2rl := combine (by decide +kernel) okf2rll okf2rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rrl : link 5 f3 f2rrl := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rrr : link 5 f3 f2rrr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2rr : link 5 f3 f2rr := combine (by decide +kernel) okf2rrl okf2rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2r : link 5 f3 f2r := combine (by decide +kernel) okf2rl okf2rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf2 : link 5 f3 f2 := combine (by decide +kernel) okf2l okf2r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3ll : link 4 f4 f3ll := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3lr : link 4 f4 f3lr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3l : link 4 f4 f3l := combine (by decide +kernel) okf3ll okf3lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3rl : link 4 f4 f3rl := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3rr : link 4 f4 f3rr := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3r : link 4 f4 f3r := combine (by decide +kernel) okf3rl okf3rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf3 : link 4 f4 f3 := combine (by decide +kernel) okf3l okf3r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf4l : link 3 f5 f4l := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf4r : link 3 f5 f4r := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf4 : link 3 f5 f4 := combine (by decide +kernel) okf4l okf4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem okf5 : link 2 Frontier.nil f5 := by decide +kernel
theorem lower : ¬ RepSizeAtMost graph 8 := by
  intro h
  have a0 : ∃ ws, f0.member ws ∧ attainable 8 ws := ⟨_,Or.inl rfl,reachable h⟩
  have a1 := propagate okf0 a0
  have a2 := propagate okf1 a1
  have a3 := propagate okf2 a2
  have a4 := propagate okf3 a3
  have a5 := propagate okf4 a4
  have a6 := propagate okf5 a5
  obtain ⟨_,hh,_⟩ := a6
  exact hh
end PEqualNP.Outside.L_meta_115514_aux

theorem PEqualNP.Outside.L_meta_115514 : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (112053 : ℕ).testBit (5 * u.val + v.val)) 8) := PEqualNP.Outside.L_meta_115514_aux.lower
