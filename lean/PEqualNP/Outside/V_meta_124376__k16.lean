import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_124376__k16_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def targetNat : Nat := 11484298330

def gates16 : List Gate := [
  ⟨.or, [0, 11]⟩,
  ⟨.or, [1, 9]⟩,
  ⟨.or, [12, 5]⟩,
  ⟨.or, [14, 6]⟩,
  ⟨.or, [13, 3]⟩,
  ⟨.or, [16, 7]⟩,
  ⟨.and, [15, 17]⟩,
  ⟨.or, [4, 10]⟩,
  ⟨.or, [12, 13]⟩,
  ⟨.or, [20, 8]⟩,
  ⟨.and, [19, 21]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.or, [23, 8]⟩,
  ⟨.and, [2, 24]⟩,
  ⟨.or, [18, 22]⟩,
  ⟨.or, [26, 25]⟩
]

def circuit16 : Circuit := ⟨gates16, 27⟩

def inputs36 : List Nat := [
  0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000,
  0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820
]

def valid2 (g : Gate) : Bool :=
  match g.op, g.inputs with
  | .and, [_, _] | .or, [_, _] => true
  | _, _ => false

def nstep (cols : List Nat) (g : Gate) : List Nat :=
  cols ++ [match g.op, g.inputs with
    | .and, [a, b] => cols.getD a 0 &&& cols.getD b 0
    | .or, [a, b] => cols.getD a 0 ||| cols.getD b 0
    | _, _ => 0]

def bstep (wires : List Bool) (g : Gate) : List Bool :=
  wires ++ [g.op.eval (g.inputs.map fun j => wires.getD j false)]

theorem read_bit (cs : List Nat) (i k : Nat) :
    (cs.map (fun c => c.testBit k)).getD i false = (cs.getD i 0).testBit k := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> simp

theorem option_bit (c : Option Nat) (k : Nat) :
    (c.map (fun j => j.testBit k)).getD false = (c.getD 0).testBit k := by
  cases c <;> simp

theorem bstep_of_nstep (cs : List Nat) (k : Nat) (g : Gate) (h : valid2 g = true) :
    (nstep cs g).map (fun c => c.testBit k) = bstep (cs.map (fun c => c.testBit k)) g := by
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    simp_all [valid2, nstep, bstep, GateOp.eval, option_bit, Nat.testBit_and, Nat.testBit_or]

theorem fold_bit (gs : List Gate) (cs : List Nat) (k : Nat) (hg : ∀ g ∈ gs, valid2 g = true) :
    (gs.foldl nstep cs).map (fun c => c.testBit k) =
      gs.foldl bstep (cs.map (fun c => c.testBit k)) := by
  induction gs generalizing cs with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih _ (fun h hh => hg h (List.mem_cons_of_mem _ hh))]
      rw [bstep_of_nstep cs k g (hg g List.mem_cons_self)]

theorem all_valid16 : gates16.all valid2 = true := by decide +kernel

theorem mono16 : Monotone2 circuit16 := by
  intro g hg
  have h := List.all_eq_true.mp all_valid16 g hg
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all [valid2]

set_option maxRecDepth 20000 in
theorem input_bits36 : ∀ (u : Fin 6) (v : Fin 6),
    inputs36.map (fun c => c.testBit (6 * u.val + v.val)) = oneEach u v := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem packed_output16 : (gates16.foldl nstep inputs36).getD 27 0 = targetNat := by
  decide +kernel

theorem rep16 : Represents (fun (u : Fin 6) (v : Fin 6) =>
    Nat.testBit targetNat (6 * u.val + v.val)) circuit16 := by
  intro u v
  change ((gates16.foldl bstep (oneEach u v)).getD 27 false) = _
  rw [← input_bits36 u v, ← fold_bit gates16 inputs36 (6 * u.val + v.val) (List.all_eq_true.mp all_valid16)]
  rw [read_bit, packed_output16]

theorem readsBack16 : NestedCover.ReadsBack 12 circuit16 := by
  have ordered : ∀ j : Fin gates16.length,
      ((NestedCover.gateAt circuit16 j.val).inputs.all
        fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (ordered ⟨j, hj⟩) i hi)

theorem upper16 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 16 ∧
    Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit targetNat (6 * i.val + j.val)) C :=
  ⟨circuit16, mono16, readsBack16, by decide, rep16⟩

abbrev Sig (n : Nat) := BitVec n
abbrev Row (n : Nat) := Fin n

def zero {n : Nat} : Sig n := 0
def one {n : Nat} : Sig n := BitVec.allOnes n
def proper {n : Nat} (a : Sig n) : Prop := a ≠ zero ∧ a ≠ one

def bin {n : Nat} (d : Nat) (a b : Sig n) : Sig n :=
  if d = 0 then a &&& b else a ||| b

theorem bin_comm {n : Nat} (d : Nat) (a b : Sig n) : bin d a b = bin d b a := by
  unfold bin
  split_ifs <;> simp [BitVec.and_comm, BitVec.or_comm]

def bit {n : Nat} (i : Row n) (a : Sig n) : Bool := a.getLsbD i.val

theorem bit_ext {n : Nat} {a b : Sig n} (h : ∀ i : Row n, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

theorem bit_zero {n : Nat} (i : Row n) : bit i (zero (n := n)) = false := by simp [bit, zero]
theorem bit_one {n : Nat} (i : Row n) : bit i (one (n := n)) = true := by
  unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
theorem bit_bin {n : Nat} (i : Row n) (d : Nat) (a b : Sig n) :
    bit i (bin d a b) = (if d = 0 then bit i a && bit i b else bit i a || bit i b) := by
  unfold bin bit
  split_ifs <;> simp

def Live {n : Nat} (target : Sig n) : Nat → Finset (Sig n) → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset (Sig n)) (a b : Sig n) (d : Nat), (d = 0 ∨ d = 1) ∧
      S = insert a (insert b U) ∧ proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live target k (insert (bin d a b) U)

theorem Live.stop {n : Nat} {target : Sig n} (hp : proper target) : Live target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {n : Nat} {target : Sig n} {k : Nat} {U : Finset (Sig n)} {a b : Sig n} {d : Nat}
    (hd : d = 0 ∨ d = 1) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live target k (insert (bin d a b) U)) :
    Live target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {n : Nat} {target : Sig n} {motive : ∀ (k : Nat) (S : Finset (Sig n)), Live target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset (Sig n)} {a b : Sig n} {d : Nat} (hd : d = 0 ∨ d = 1)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset (Sig n)} (h : Live target k S) : motive k S h := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hp⟩ := h; exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

theorem live_proper {n : Nat} {target : Sig n} {k S} (h : Live target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary _ ha hb _ _ _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem live_size {n : Nat} {target : Sig n} {k S} (h : Live target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop _ => simp
  | @binary k U a b d _ _ _ _ hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def prime {n : Nat} (isOr : Bool) (a b : Sig n) : Sig n :=
  if isOr then a ||| b else a &&& b

theorem bit_prime {n : Nat} (i : Row n) (d : Bool) (a b : Sig n) :
    bit i (prime d a b) = (if d then bit i a || bit i b else bit i a && bit i b) := by
  cases d <;> simp [prime, bit]

def gv {n : Nat} (w : List (Sig n)) (g : Gate) : Sig n :=
  match g.op with
  | .and => (g.inputs.map fun i => w.getD i zero).foldr (prime false) one
  | .or => (g.inputs.map fun i => w.getD i zero).foldr (prime true) zero
  | _ => zero

def execute {n : Nat} : List Gate → List (Sig n) → List (Sig n)
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented {n : Nat} (w : List (Sig n)) (a : Sig n) : Prop :=
  a ∈ w ∨ ¬proper a

def witness {n : Nat} (w : List (Sig n)) (z : Sig n) : Prop :=
  ∃ d a b, (d = 0 ∨ d = 1) ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

theorem operand_cases {n : Nat} {w : List (Sig n)} {a : Sig n} (h : represented w a) :
    a = zero ∨ a = one ∨ (a ∈ w ∧ proper a) := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

theorem bin_laws {n : Nat} (a : Sig n) :
    a &&& one = a ∧ a ||| zero = a ∧ a &&& zero = zero ∧ a ||| one = one ∧
    a &&& a = a ∧ a ||| a = a ∧ zero &&& a = zero ∧ zero ||| a = a ∧
    one &&& a = a ∧ one ||| a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply bit_ext; intro i; simp [bit, zero, one, i.isLt])

theorem prime_rep {n : Nat} {w : List (Sig n)} {a b : Sig n} (isOr : Bool)
    (ha : represented w a) (hb : represented w b) :
    represented w (prime isOr a b) ∨ witness w (prime isOr a b) := by
  have rz : represented w zero := Or.inr fun h => h.1 rfl
  have ro : represented w one := Or.inr fun h => h.2 rfl
  obtain ⟨a1, a2, a3, a4, a5, a6, _, _, _, _⟩ := bin_laws a
  obtain ⟨_, _, _, _, _, _, b7, b8, b9, b10⟩ := bin_laws b
  by_cases he : a = b
  · subst b; left; cases isOr <;> simp [prime, a5, a6, ha]
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left; cases isOr <;> simp [prime, b7, b8, rz, hb]
  · left; cases isOr <;> simp [prime, b9, b10, ro, hb]
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left; cases isOr <;> simp [prime, a3, a2, rz, ha]
  · left; cases isOr <;> simp [prime, a1, a4, ro, ha]
  right
  cases isOr
  · exact ⟨0, a, b, Or.inl rfl, ham, hbm, hap, hbp, he, rfl⟩
  · exact ⟨1, a, b, Or.inr rfl, ham, hbm, hap, hbp, he, rfl⟩

theorem get_rep {n : Nat} (w : List (Sig n)) (i : Nat) : represented w (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact Or.inr fun hp => hp.1 rfl
  | some a => exact Or.inl (List.mem_of_getElem? h)

theorem gate_rep {n : Nat} (w : List (Sig n)) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    represented w (gv w g) ∨ witness w (gv w g) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : represented w ((l.map fun i => w.getD i zero).foldr (prime d) (if d then zero else one)) ∨
      witness w ((l.map fun i => w.getD i zero).foldr (prime d) (if d then zero else one)) := by
    have unit (v : Sig n) : prime d v (if d then zero else one) = v := by
      apply bit_ext; intro i; cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => left; cases d; exact Or.inr fun hp => hp.2 rfl; exact Or.inr fun hp => hp.1 rfl
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons _ _ => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl
  · exact prim false
  · exact prim true

theorem pull_gate {n : Nat} {target : Sig n} {w : List (Sig n)} {z : Sig n} {k S}
    (h : Live target k S) (hz : represented w z ∨ witness w z) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + 1 ∧ Live target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      rcases (by simpa using sub a ha : a ∈ w ∨ a = z) with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨d, a, b, hd, ha, hb, pa, pb, hab, rfl⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · let U := S.erase (bin d a b)
        have ht : Live target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm'⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm'
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨k + 1, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

theorem extract {n : Nat} {target : Sig n} (gs : List Gate) (w : List (Sig n))
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper target) (hout : target ∈ execute gs w) :
    ∃ k S, k ≤ gs.length ∧ Live target k S ∧ ∀ a ∈ S, a ∈ w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha])) hout
    have rep := gate_rep w g (legal g (by simp))
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep hs
    exact ⟨l, T, by simp; omega, hu, hT⟩

theorem b_read {n : Nat} (i : Row n) (w : List (Sig n)) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero i).symm
  | some _ => rfl

theorem run_bit {n : Nat} (i : Row n) (g : Gate) (w : List (Sig n))
    (hg : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl
  · induction l with
    | nil => exact bit_one i
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero i
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih

theorem execute_bits {n : Nat} (gs : List Gate) (i : Row n) (w : List (Sig n))
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def combine {R : Type} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def comb {R : Type} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else combine true a b

def Constant {R : Type} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R : Type} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R : Type} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R : Type} (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v

def supply {R : Type} (pool xs : List (Wire R)) : Prop := ∀ a ∈ xs, Available pool a

def Reach {R : Type} (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),
      Reach roots p bank ∧ Available bank a ∧ Available bank b ∧ c = combine op a b :: bank

theorem Reach.start {R : Type} {roots : List (Wire R)} : Reach roots 0 roots := rfl
theorem Reach.two {R : Type} {roots : List (Wire R)} {p bank a b} (op : Bool)
    (h : Reach roots p bank) (ha : Available bank a) (hb : Available bank b) :
    Reach roots (p + 1) (combine op a b :: bank) := ⟨op, bank, a, b, h, ha, hb, rfl⟩

theorem Reach.ind {R : Type} {roots : List (Wire R)} {motive : ∀ p bank, Reach roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach roots p bank) (ha : Available bank a)
      (hb : Available bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih =>
    obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h
    exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R : Type} (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),
      (op = 0 ∨ op = 1) ∧ (a :: b :: rest).Perm zs ∧
      Run goal s (comb op a b :: kept ka a (kept kb b rest))

theorem Run.stop {R : Type} {goal : Wire R} : Run goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R : Type} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run goal s xs) : Run goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h
    exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩

theorem Run.two {R : Type} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)}
    (op : Nat) (hd : op = 0 ∨ op = 1) (ka kb : Bool)
    (h : Run goal s (comb op a b :: kept ka a (kept kb b rest))) : Run goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩

theorem Run.ind {R : Type} {goal : Wire R} {motive : ∀ s ws, Run goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : op = 0 ∨ op = 1) (ka kb : Bool)
      (h : Run goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R : Type} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R : Type} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept, mass_cons]

theorem both_constant {R : Type} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩

theorem from_constant {R : Type} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available bank a) (hb : Available bank b) :
    Available bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr ⟨false, by funext x; simp [combine]⟩
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr ⟨true, by funext x; simp [combine]⟩
  · cases op <;> cases v
    · exact Or.inr ⟨false, by funext x; simp [combine]⟩
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr ⟨true, by funext x; simp [combine]⟩

theorem available_cons {R : Type} {bank v} (w : Wire R) (h : Available bank v) :
    Available (w :: bank) v := h.imp (List.mem_cons_of_mem _) id

theorem extend_two {R : Type} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach roots p bank)
    (ha : Available bank a) (hb : Available bank b) :
    ∃ q next, Reach roots q next ∧ Available next (combine op a b) ∧
        (∀ v, Available bank v → Available next v) ∧
        q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h,
      by simp [cost, ca, cb]⟩

theorem extend_comb {R : Type} (roots : List (Wire R)) {p bank a b} (d) (hd : d = 0 ∨ d = 1)
    (hp : Reach roots p bank) (ha : Available bank a) (hb : Available bank b) :
    ∃ q next, Reach roots q next ∧ Available next (comb d a b) ∧
        (∀ v, Available bank v → Available next v) ∧
        q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  rcases hd with rfl | rfl
  · exact extend_two roots false hp ha hb
  · exact extend_two roots true hp ha hb

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R : Type} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach roots p bank) (hs : supply bank ws) :
    ∃ q next, Reach roots q next ∧ Available next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)

theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]

theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb; split_ifs <;> rfl

theorem restrict_run {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws) :
    Run (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} (rows : S → R) {goal s ws} (h : Run goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach roots p bank) (hs : supply bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach roots q bs → Available bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe {n : Nat} (a : Sig n) : Wire (Row n) := fun r => bit r a
def table {n : Nat} (f : Wire (Row n)) : Sig n :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)

theorem bit_table {n : Nat} (f : Wire (Row n)) (r : Row n) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [r.isLt]

theorem table_observe {n : Nat} (v : Sig n) : table (observe v) = v :=
  BitVec.eq_of_getLsbD_eq fun j hj => bit_table (observe v) ⟨j, hj⟩

theorem obs_bin {n : Nat} (d : Nat) (a b : Sig n) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl

theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl

theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]

theorem kept_fin {α : Type} [DecidableEq α] (k : Bool) (a : α) (l : List α) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem erase_insert_two {α : Type} [DecidableEq α] (a b : α) (U : Finset α) :
    ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
  ext j
  simp only [Finset.mem_erase, Finset.mem_insert]
  by_cases hja : j = a <;> by_cases hjb : j = b <;> simp [hja, hjb]

theorem kept_erase_fin {α : Type} [DecidableEq α] (a b : α) (U : Finset α) (rest : List α)
    (er : rest.toFinset = (U.erase a).erase b) :
    (kept (decide (a ∈ U)) a (kept (decide (b ∈ U)) b rest)).toFinset = U := by
  rw [kept_fin, kept_fin, er]
  ext j
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · simp only [ha, hb, decide_true, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : j = a
    · subst h1; simp [ha]
    · by_cases h2 : j = b
      · subst h2; simp [hb]
      · simp [h1, h2]
  · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
    by_cases h1 : j = a
    · subst h1; simp [ha]
    · by_cases h2 : j = b
      · subst h2; simp [hb, h1]
      · simp [h1, h2]
  · simp only [ha, hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert, Finset.mem_erase]
    by_cases h2 : j = b
    · subst h2; simp [hb]
    · by_cases h1 : j = a
      · subst h1; simp [ha, h2]
      · simp [h1, h2]
  · simp only [ha, hb, decide_false, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase]
    by_cases h1 : j = a
    · subst h1; simp [ha]
    · by_cases h2 : j = b
      · subst h2; simp [hb]
      · simp [h1, h2]

theorem list_run {n : Nat} {T : Sig n} {k S} (h : Live T k S) (v : List (Sig n))
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) hv (by simp [eqv])
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := kept_erase_fin a b U rest er
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_prime {n : Nat} (d : Bool) (f g : Wire (Row n)) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl

theorem available_rep {n : Nat} {bank : List (Wire (Row n))} {a} (h : Available bank a) :
    represented (bank.map table) (table a) := by
  rcases h with hm | ⟨b, rfl⟩
  · exact Or.inl (List.mem_map_of_mem hm)
  · right
    cases b
    · intro hp; exact hp.1 (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · intro hp; exact hp.2 (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)

theorem reach_live_sub {n : Nat} {roots : List (Wire (Row n))} {p bank}
    (h : Reach roots p bank) {T : Sig n} {k S} (run : Live T k S)
    (sub : ∀ a ∈ S, a ∈ bank.map table) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map table := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate run rep (fun x hm => by simpa [or_comm] using sub x hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

theorem reach_live {n : Nat} {roots : List (Sig n)} {p bank} {T : Sig n} (hp : proper T)
    (h : Reach (roots.map observe) p bank) (hit : Available bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rwa [e] at hs

theorem mono_row_difference {n : Nat} {T : Sig n} {k S} (h : Live T k S) {r s : Row n}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop _ => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd _ _ _ _ _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      rcases hd with rfl | rfl
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

theorem live_row_difference {n : Nat} {T : Sig n} {k S} (h : Live T k S) {r s : Row n}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  cases hr : bit r T <;> cases hs : bit s T
  · exact absurd (hr.trans hs.symm) diff
  · obtain ⟨a, ha, h1, h2⟩ := mono_row_difference h hs hr
    exact ⟨a, ha, by simp [h1, h2]⟩
  · obtain ⟨a, ha, h1, h2⟩ := mono_row_difference h hr hs
    exact ⟨a, ha, by simp [h1, h2]⟩
  · exact absurd (hr.trans hs.symm) diff

theorem raw_required {n : Nat} {T : Sig n} {k S} (h : Live T k S) (roots : List (Sig n)) (a : Sig n)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row n) (htr : bit r T = true) (hts : bit s T = false)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = true → bit s v = true) : a ∈ S := by
  obtain ⟨v, hv, hr, hs⟩ := mono_row_difference h htr hts
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact absurd (isolated v (sub v hv) veq hr) (by simp [hs])

def rename {m n : Nat} (f : Row m → Row n) (a : Sig n) : Sig m := table fun r => bit (f r) a

theorem bit_rename {m n : Nat} (f : Row m → Row n) (a : Sig n) (r : Row m) :
    bit r (rename f a) = bit (f r) a := bit_table _ _

theorem observe_rename {m n : Nat} (f : Row m → Row n) (a : Sig n) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r

theorem rename_bin {m n : Nat} (f : Row m → Row n) (d : Nat) (a b : Sig n) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]

theorem rename_inj {n : Nat} (f : Row n → Row n) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply bit_ext; intro r
  obtain ⟨q, hq⟩ := onto r
  have he := congrArg (bit q) h
  rw [bit_rename, bit_rename, hq] at he
  exact he

theorem rename_constants {m n : Nat} (f : Row m → Row n) :
    rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply bit_ext <;> intro r
  · exact (bit_rename f zero r).trans ((bit_zero _).trans (bit_zero r).symm)
  · exact (bit_rename f one r).trans ((bit_one _).trans (bit_one r).symm)

theorem live_rename {n : Nat} {T : Sig n} {k S} (h : Live T k S) (f : Row n → Row n)
    (onto : Function.Surjective f) : Live (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

def Lower {n : Nat} (roots : List (Sig n)) (T : Sig n) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map observe) p bank → Available bank (observe T) → L ≤ p

def Impossible {n : Nat} (T : Sig n) (cap : Nat) (S : Finset (Sig n)) : Prop :=
  ∀ k, k ≤ cap → ¬Live T k S

def Essential {n : Nat} (T : Sig n) (roots : List (Sig n)) (a : Sig n) : Prop :=
  ∃ r s : Row n, bit r T = true ∧ bit s T = false ∧ ∀ v ∈ roots, v ≠ a → bit r v = true → bit s v = true

theorem lower_impossible {n : Nat} {roots : List (Sig n)} {T : Sig n} {L : Nat}
    (hp : proper T) (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp h ha
  have he : roots.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, htr, hts, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s htr hts iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {n : Nat} {v : Sig n} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  cases b
  · exact hv.1 (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
  · exact hv.2 (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)

theorem mass_append {R : Type} (a b : List (Wire R)) : mass (a ++ b) = mass a + mass b := by simp [mass]
theorem mass_constants {R : Type} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons, List.length_cons, cost, ha, ↓reduceIte, ih (fun x hx => hc x (by simp [hx]))]
    omega

theorem lower_slice {m n : Nat} {roots : List (Sig n)} {other : List (Sig m)} {T : Sig n} {G : Sig m}
    (pT : proper T) (pG : proper G) (r : Row m → Row n) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available (other.map observe) (observe (rename r a)))
    (singles : Finset (Sig n)) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k, S, hk, run, sub⟩ := reach_live pT hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i, j, hti, htj, hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hti htj hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro a ha b hb he; subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
    rw [← observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp (L := L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front, List.map_append, mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp hm
      rw [← observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs, List.length_map, Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]; omega
  omega

def W (n a : Nat) : Sig n := BitVec.ofNat n a
def fullN (n : Nat) : Nat := 2 ^ n - 1
def nb (o a b : Nat) : Nat := bif Nat.beq o 0 then Nat.land a b else Nat.lor a b

def frc {α : Type} (z : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) z
theorem frc_eq {α : Type} (z : Nat) (k : Nat → α) : frc z k = k z := by cases z <;> rfl

theorem bit_W {n : Nat} (r : Row n) (a : Nat) : bit r (W n a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]

theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem tb_shl (a b i : Nat) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) := by
  change (a <<< b).testBit i = _; exact Nat.testBit_shiftLeft ..
theorem tb_shr (a b i : Nat) : (Nat.shiftRight a b).testBit i = a.testBit (i + b) := by
  change (a >>> b).testBit i = _; rw [Nat.add_comm]; exact Nat.testBit_shiftRight ..

theorem W_nb (n o a b : Nat) : W n (nb o a b) = bin o (W n a) (W n b) := by
  apply bit_ext; intro r
  rw [bit_bin, bit_W, bit_W, bit_W]
  cases h0 : Nat.beq o 0
  · have hne : o ≠ 0 := fun h => by subst h; simp at h0
    simp [nb, h0, hne]
  · have heq : o = 0 := Nat.eq_of_beq_eq_true h0
    subst heq; simp [nb]

theorem W_zero (n : Nat) : W n 0 = zero := rfl
theorem W_full (n : Nat) : W n (fullN n) = one := by
  apply bit_ext; intro r
  rw [bit_W, bit_one]
  unfold fullN
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true r.isLt

theorem W_inj {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : W n a = W n b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

theorem nb_lt {n o a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : nb o a b < 2 ^ n := by
  unfold nb
  cases Nat.beq o 0
  · exact Nat.or_lt_two_pow ha hb
  · exact Nat.and_lt_two_pow _ hb

def LowN (n : Nat) (roots : List Nat) (T L : Nat) : Prop :=
  Lower (roots.map (W n)) (W n T) L

def essChk (n T : Nat) (roots : List Nat) : Bool :=
  decide (T < 2 ^ n) && decide (T ≠ 0) && decide (T ≠ fullN n) &&
  roots.all (fun a => decide (a < 2 ^ n) &&
    (List.range n).any (fun r => T.testBit r && (List.range n).any (fun s =>
      !(T.testBit s) &&
      roots.all (fun v => Nat.beq v a || !(v.testBit r) || v.testBit s))))

theorem essChk_ok {n T : Nat} {roots : List Nat} (h : essChk n T roots = true) :
    T < 2 ^ n ∧ proper (W n T) ∧ ∀ a ∈ roots.map (W n), Essential (W n T) (roots.map (W n)) a := by
  simp only [essChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hT, hne0⟩, hneF⟩, hall⟩ := h
  have hprop : proper (W n T) := by
    constructor
    · intro hz; exact hne0 (W_inj hT (Nat.two_pow_pos n) (hz.trans (W_zero n).symm))
    · intro ho; exact hneF (W_inj hT (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos) (ho.trans (W_full n).symm))
  refine ⟨hT, hprop, ?_⟩
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, r, hr, hTr, s, hs, hTs, hiso⟩ := hall a ha
  refine ⟨⟨r, hr⟩, ⟨s, hs⟩, ?_, ?_, ?_⟩
  · rw [bit_W]; exact hTr
  · rw [bit_W]; exact hTs
  · intro v hv hne hvr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [bit_W] at hvr ⊢
    rcases hiso u hu with (heq | hur) | hus
    · exact absurd (congrArg (W n) (Nat.eq_of_beq_eq_true heq)) hne
    · rw [hur] at hvr; exact Bool.noConfusion hvr
    · exact hus

def Slice (n : Nat) (raw : List (Sig n)) (T d : Sig n) (L : Nat) : Prop :=
  ∃ (m : Nat) (f : Row m → Row n) (roots : List (Sig m)),
    (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach (roots.map observe) p bank → Available bank (restrictRows f (observe T)) → L ≤ p

abbrev SliceD := Nat × Nat × List Nat
def SliceN (n : Nat) (roots : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice n (roots.map (W n)) (W n T) (W n s.1) s.2.1 ∧
  ∀ u ∈ s.2.2, ∃ v ∈ roots, u = Nat.land v s.1

def sliceChk (n m T G mask : Nat) (rootsN rootsM initPool embed : List Nat) : Bool :=
  Nat.beq embed.length m &&
  embed.all (fun q => Nat.blt q n && mask.testBit q) &&
  (List.range m).all (fun r => T.testBit (embed.getD r 0) == G.testBit r) &&
  rootsN.all (fun v =>
    (List.range m).all (fun r => !(v.testBit (embed.getD r 0))) ||
    (List.range m).all (fun r => v.testBit (embed.getD r 0)) ||
    rootsM.any (fun w => (List.range m).all (fun r => v.testBit (embed.getD r 0) == w.testBit r))) &&
  initPool.all (fun u => rootsN.any (fun v => Nat.beq u (Nat.land v mask)))

theorem mkSlice {n m T G mask L : Nat} {rootsN rootsM initPool embed : List Nat}
    (hG : proper (W m G)) (hL : LowN m rootsM G L)
    (h : sliceChk n m T G mask rootsN rootsM initPool embed = true) :
    SliceN n rootsN T (mask, L, initPool) := by
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hlen, hemb⟩, hTG⟩, hcov⟩, hip⟩ := h
  have hlen' : embed.length = m := Nat.eq_of_beq_eq_true hlen
  have hq : ∀ r : Row m, embed.getD r.val 0 < n ∧ mask.testBit (embed.getD r.val 0) = true := by
    intro r
    have hmem : embed.getD r.val 0 ∈ embed := by
      rw [List.getD_eq_getElem?_getD]
      have hlt : r.val < embed.length := hlen'.symm ▸ r.isLt
      rw [List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    exact hemb _ hmem
  let f : Row m → Row n := fun r => ⟨embed.getD r.val 0, (hq r).1⟩
  have obs : restrictRows f (observe (W n T)) = observe (W m G) := by
    funext r
    change bit (f r) (W n T) = bit r (W m G)
    rw [bit_W, bit_W]; exact hTG r.val r.isLt
  refine ⟨⟨m, f, rootsM.map (W m), ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r; rw [bit_W]; exact (hq r).2
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    rcases hcov v hv with (h0 | h1) | ⟨w, hw, heq⟩
    · exact Or.inr ⟨false, funext fun r => (bit_W (f r) v).trans (h0 r.val r.isLt)⟩
    · exact Or.inr ⟨true, funext fun r => (bit_W (f r) v).trans (h1 r.val r.isLt)⟩
    · have e : restrictRows f (observe (W n v)) = observe (W m w) := by
        funext r; exact (bit_W (f r) v).trans ((heq r.val r.isLt).trans (bit_W r w).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hw))
  · rw [obs]; exact observe_proper hG
  · rw [obs]; exact hL
  · intro u hu
    obtain ⟨v, hv, heq⟩ := hip u hu
    exact ⟨v, hv, Nat.eq_of_beq_eq_true heq⟩

def liftSliceChk (n m T G : Nat) (rootsN rootsM killed embed : List Nat) : Bool :=
  Nat.beq embed.length m &&
  embed.all (fun q => Nat.blt q n) &&
  (List.range m).all (fun r => T.testBit (embed.getD r 0) == G.testBit r) &&
  rootsN.all (fun v =>
    (List.range m).all (fun r => !(v.testBit (embed.getD r 0))) ||
    (List.range m).all (fun r => v.testBit (embed.getD r 0)) ||
    rootsM.any (fun w => (List.range m).all (fun r => v.testBit (embed.getD r 0) == w.testBit r))) &&
  killed.all (fun k => rootsN.any (fun v => Nat.beq v k) &&
    ((List.range m).all (fun r => !(k.testBit (embed.getD r 0))) ||
     (List.range m).all (fun r => k.testBit (embed.getD r 0)))) &&
  decide (killed.map (W n)).Nodup

theorem mkLiftSlice {n m T G L : Nat} {rootsN rootsM killed embed : List Nat}
    (hEss : essChk n T rootsN = true) (hG : proper (W m G)) (hL : LowN m rootsM G L)
    (h : liftSliceChk n m T G rootsN rootsM killed embed = true) :
    LowN n rootsN T (L + killed.length) := by
  obtain ⟨_, pT, ess⟩ := essChk_ok hEss
  simp only [liftSliceChk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlen, hemb⟩, hTG⟩, hcov⟩, hkill⟩, hnd⟩ := h
  have hlen' : embed.length = m := Nat.eq_of_beq_eq_true hlen
  have hq : ∀ r : Row m, embed.getD r.val 0 < n := by
    intro r
    have hmem : embed.getD r.val 0 ∈ embed := by
      rw [List.getD_eq_getElem?_getD]
      have hlt : r.val < embed.length := hlen'.symm ▸ r.isLt
      rw [List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
    exact hemb _ hmem
  let f : Row m → Row n := fun r => ⟨embed.getD r.val 0, hq r⟩
  have req : rename f (W n T) = W m G := by
    apply bit_ext; intro r; rw [bit_rename, bit_W, bit_W]; exact hTG r.val r.isLt
  have hcov' : ∀ a ∈ rootsN.map (W n), Available ((rootsM.map (W m)).map observe) (observe (rename f a)) := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ha
    rw [observe_rename]
    rcases hcov v hv with (h0 | h1) | ⟨w, hw, heq⟩
    · exact Or.inr ⟨false, funext fun r => (bit_W (f r) v).trans (h0 r.val r.isLt)⟩
    · exact Or.inr ⟨true, funext fun r => (bit_W (f r) v).trans (h1 r.val r.isLt)⟩
    · have e : restrictRows f (observe (W n v)) = observe (W m w) := by
        funext r; exact (bit_W (f r) v).trans ((heq r.val r.isLt).trans (bit_W r w).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hw))
  let S : Finset (Sig n) := (killed.map (W n)).toFinset
  have hcard : S.card = killed.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hnec : ∀ a ∈ S, Essential (W n T) (rootsN.map (W n)) a := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨⟨v, hv, heq⟩, _⟩ := hkill k hk
    rw [← Nat.eq_of_beq_eq_true heq]
    exact ess _ (List.mem_map_of_mem hv)
  have hcon : ∀ a ∈ S, Constant (observe (rename f a)) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [observe_rename]
    obtain ⟨_, h0 | h1⟩ := hkill k hk
    · exact ⟨false, funext fun r => (bit_W (f r) k).trans (h0 r.val r.isLt)⟩
    · exact ⟨true, funext fun r => (bit_W (f r) k).trans (h1 r.val r.isLt)⟩
  have hres := lower_slice pT hG f req hcov' S hnec hcon L hL
  rwa [hcard] at hres

def av (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  frc (Nat.land v d) fun m => Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m)

def cn (d v : Nat) : Nat :=
  frc (Nat.land v d) fun m => bif Nat.beq m 0 || Nat.beq m d then 1 else 0

def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)

def mkPool (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) cs

abbrev RF {m n : Nat} (f : Row m → Row n) (v : Nat) : Wire (Row m) := restrictRows f (observe (W n v))
def PS {m n : Nat} (f : Row m → Row n) (bank : List (Wire (Row m))) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available bank (RF f v)

theorem rf_apply {m n : Nat} (f : Row m → Row n) (v : Nat) (r : Row m) :
    RF f v r = v.testBit (f r).val := bit_W _ _

theorem rf_land {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r; rw [bit_W] at h
  rw [rf_apply, rf_apply, tb_land, h, Bool.and_true]

theorem rf_zero {m n : Nat} {f : Row m → Row n} : RF f 0 = fun _ => false := by
  funext r; rw [rf_apply]; exact Nat.zero_testBit _

theorem rf_dom {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true) :
    RF f d = fun _ => true := by funext r; exact dom r

theorem cn_ok {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true) (v : Nat) :
    cn d v ≤ cost (RF f v) := by
  unfold cn; rw [frc_eq]
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp [cost, c]

theorem av_ok {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true)
    {bank P v} (hP : PS f bank P) (h : av d P v = true) : Available bank (RF f v) := by
  unfold av at h; rw [frc_eq] at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr ⟨false, rfl⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr ⟨true, rfl⟩
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx

theorem pay_nb {m n : Nat} {f : Row m → Row n} {roots bank p P} (o a b : Nat)
    (hr : Reach roots p bank) (hP : PS f bank P)
    (ha : Available bank (RF f a)) (hb : Available bank (RF f b)) :
    ∃ next, Reach roots (p + 1) next ∧ PS f next P ∧ Available next (RF f (nb o a b)) ∧
      ∀ v, Available bank v → Available next v := by
  have hn : RF f (nb o a b) = combine (!(Nat.beq o 0)) (RF f a) (RF f b) := by
    funext r; unfold nb combine
    cases Nat.beq o 0 <;> simp [rf_apply]
  refine ⟨_, Reach.two (!(Nat.beq o 0)) hr ha hb, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn]; exact Or.inl (by simp)

theorem getD_ps {m n : Nat} {f : Row m → Row n} {bank P} (hP : PS f bank P) (i : Nat) :
    Available bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr ⟨false, rf_zero⟩
  | some a => exact hP a (List.mem_of_getElem? h)

theorem mkPool_ok {m n : Nat} {f : Row m → Row n} {roots} (cs : List (Nat × Nat × Nat))
    {bank p P} (hr : Reach roots p bank) (hP : PS f bank P) :
    ∃ next, Reach roots (p + cs.length) next ∧ PS f next (mkPool P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
    have hP' : PS f next (P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)]) := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact h2 v hv
      · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨out, o1, o2⟩ := ih h1 hP'
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0

def CutP (n T : Nat) (c : CutV) : Prop :=
  ∃ (m : Nat) (f : Row m → Row n) (roots : List (Sig m)) (bank : List (Wire (Row m))),
    (∀ r, bit (f r) (W n c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W n T))) ∧
    Reach (roots.map observe) c.2.2.1 bank ∧ PS f bank c.2.2.2 ∧
    ∀ p bank, Reach (roots.map observe) p bank → Available bank (restrictRows f (observe (W n T))) → c.2.1 ≤ p

def mkCut (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [])
  (s.1, s.2.1, c.2.length, mkPool s.2.2 c.2)

theorem mkCut_ok {n T : Nat} {roots : List Nat} {Z : List SliceD}
    (hZ : ∀ s ∈ Z, SliceN n roots T s) (c : Nat × List (Nat × Nat × Nat)) (hc : c.1 < Z.length) :
    CutP n T (mkCut Z c) := by
  have hmem : Z.getD c.1 (0, 0, []) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; exact List.getElem_mem hc
  obtain ⟨⟨m, f, rts, dom, cov, nc, lo⟩, hinit⟩ := hZ _ hmem
  have hPS0 : PS f (rts.map observe) (Z.getD c.1 (0, 0, [])).2.2 := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := hinit u hu
    rw [rf_land dom v]
    exact cov (W n v) (List.mem_map_of_mem hv)
  obtain ⟨bank, hR, hPS⟩ := mkPool_ok c.2 (p := 0) Reach.start hPS0
  simp only [Nat.zero_add] at hR
  exact ⟨m, f, rts, bank, dom, nc, hR, hPS, lo⟩

def kidW (n : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List (Sig n) :=
  W n z :: kept ka (W n a) (kept kb (W n b) (rest.map (W n)))

theorem sumc_ok {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih

theorem mass_keep {m n : Nat} {f : Row m → Row n} {d : Nat} (dom : ∀ r, bit (f r) (W n d) = true)
    (ka : Bool) (a : Nat) (l : List (Wire (Row m))) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [keepC, kept, ↓reduceIte, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _

theorem kid_map {m n : Nat} (f : Row m → Row n) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW n rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def cut2 (k a b z : Nat) (ka kb : Bool) (q : CutV × Nat) : Bool :=
  keepB q.1.1 q.1.2.2.2 ka a && keepB q.1.1 q.1.2.2.2 kb b &&
  (bif av q.1.1 q.1.2.2.2 z then
    Nat.blt (Nat.add k q.1.2.2.1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b))))
  else av q.1.1 q.1.2.2.2 a && av q.1.1 q.1.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k q.1.2.2.1) 1) (Nat.add q.1.2.1 (Nat.add (Nat.add q.2 (cn q.1.1 z)) (Nat.add (keepC q.1.1 ka a) (keepC q.1.1 kb b)))))

theorem cut2_sound {n T k rest a b o ka kb} {c : CutV} (hc : CutP n T c)
    (hrest : rest.all (av c.1 c.2.2.2) = true)
    (nd : (kidW n rest a b (nb o a b) ka kb).Nodup)
    (h : cut2 k a b (nb o a b) ka kb (c, sumc c.1 rest) = true) :
    Impossible (W n T) k (kidW n rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨m, f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  rw [List.all_eq_true] at hrest
  simp only [cut2, Bool.and_eq_true] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  have key : ∃ q bank', Reach (roots.map observe) q bank' ∧ PS f bank' c.2.2.2 ∧
      Available bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av c.1 c.2.2.2 (nb o a b)
    · rw [hz, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq] at h4
      obtain ⟨next, n1, n2, n3, _⟩ := pay_nb o a b hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      exact ⟨_, next, n1, n2, n3, h4.2⟩
    · rw [hz, Bool.cond_true, Nat.blt_eq] at h4
      exact ⟨_, bank, hr, hP, av_ok dom hP hz, h4⟩
  obtain ⟨q, bank', r1, r2, r3, r4⟩ := key
  intro k' hk run
  have supp : supply bank' (((kidW n rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact av_ok dom r2 (hrest x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact av_ok dom r2 (hrest x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map, mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega

def sepPackLoop (n w qv : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (_, pb) :: pbs, acc =>
    sepPackLoop n w qv pbs (Nat.lor (Nat.shiftLeft acc n) (bif Nat.beq (Nat.land w pb) 0 then 0 else qv))

def sepPack (n qmask : Nat) (PB : List (Nat × Nat)) (w : Nat) : Nat :=
  frc (Nat.xor qmask (Nat.land qmask w)) fun qv => sepPackLoop n w qv PB 0

def allPQ (n qmask : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | _ :: pbs, acc => allPQ n qmask pbs (Nat.lor (Nat.shiftLeft acc n) qmask)

def pbOK (n T : Nat) (PB : List (Nat × Nat)) : Bool :=
  PB.all fun (p, pb) => Nat.blt p n && T.testBit p && Nat.beq pb (Nat.shiftLeft 1 p)

theorem shift_lor_bit (n acc v j : Nat) (hv : v < 2 ^ n) :
    (Nat.lor (Nat.shiftLeft acc n) v).testBit j = if j < n then v.testBit j else acc.testBit (j - n) := by
  rw [tb_lor, tb_shl]
  by_cases hj : j < n
  · have hge : ¬(n ≤ j) := by omega
    simp [hj, hge]
  · have hge : n ≤ j := by omega
    have hvj : v.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hge))
    simp [hj, hge, hvj]

theorem qv_lt {n qmask w : Nat} (hq : qmask < 2 ^ n) : Nat.xor qmask (Nat.land qmask w) < 2 ^ n := by
  have ha : Nat.land qmask w < 2 ^ n := by
    change qmask &&& w < 2 ^ n; rw [Nat.and_comm]; exact Nat.and_lt_two_pow w hq
  exact Nat.xor_lt_two_pow hq ha

theorem land_shift1_beq0 (w p : Nat) :
    Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  cases h : w.testBit p
  · have hz : Nat.land w (Nat.shiftLeft 1 p) = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_shl, Nat.zero_testBit]
      by_cases hi : i = p
      · subst hi; simp [h]
      · by_cases hp : p ≤ i
        · have hne : i - p ≠ 0 := by omega
          have h1 : (1 : Nat).testBit (i - p) = false := by
            cases hsub : i - p
            · exact absurd hsub hne
            · simp [Nat.testBit_succ]
          simp [hp, h1]
        · simp [hp]
    rw [hz]; rfl
  · cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
    · rfl
    · have hz := Nat.eq_of_beq_eq_true he
      have hb := congrArg (fun x => x.testBit p) hz
      rw [tb_land, tb_shl, Nat.zero_testBit] at hb
      simp [h] at hb

theorem sepPackLoop_sub {n qmask w : Nat} (hq : qmask < 2 ^ n) (PB : List (Nat × Nat)) (acc1 acc2 : Nat)
    (hacc : ∀ j, acc1.testBit j = true → acc2.testBit j = true) :
    ∀ j, (sepPackLoop n w (Nat.xor qmask (Nat.land qmask w)) PB acc1).testBit j = true →
         (allPQ n qmask PB acc2).testBit j = true := by
  induction PB generalizing acc1 acc2 with
  | nil => exact hacc
  | cons p pbs ih =>
    apply ih
    intro j hj
    have hvlt : (bif Nat.beq (Nat.land w p.2) 0 then 0 else Nat.xor qmask (Nat.land qmask w)) < 2 ^ n := by
      cases Nat.beq (Nat.land w p.2) 0
      · exact qv_lt hq
      · exact Nat.two_pow_pos n
    rw [shift_lor_bit n acc1 _ j hvlt] at hj
    rw [shift_lor_bit n acc2 qmask j hq]
    split at hj
    · rename_i hlt; simp only [hlt, ↓reduceIte]
      cases hland : Nat.beq (Nat.land w p.2) 0
      · rw [hland] at hj
        simp only [Bool.cond_false, tb_xor, tb_land] at hj
        cases h1 : qmask.testBit j <;> cases h2 : w.testBit j <;> simp_all
      · rw [hland] at hj; simp at hj
    · rename_i hlt; simp only [hlt, ↓reduceIte]; exact hacc _ hj

theorem sepPack_sub {n qmask w : Nat} (hq : qmask < 2 ^ n) (PB : List (Nat × Nat)) (j : Nat)
    (hj : (sepPack n qmask PB w).testBit j = true) : (allPQ n qmask PB 0).testBit j = true := by
  unfold sepPack at hj; rw [frc_eq] at hj
  exact sepPackLoop_sub hq PB 0 0 (fun _ h => h) j hj

theorem allPQ_decode_aux {n qmask : Nat} (hq : qmask < 2 ^ n) (S : List (Nat × Nat))
    (hS : ∀ y ∈ S, y.2 = Nat.shiftLeft 1 y.1) :
    ∀ (PB : List (Nat × Nat)), (∀ y ∈ PB, y ∈ S) →
    ∀ accA (accW : Nat → Nat) (j : Nat),
      (∀ i, accA.testBit i = true → ∃ p q, (∃ y ∈ S, y.1 = p) ∧ q < n ∧ qmask.testBit q = true ∧
        ∀ w, (accW w).testBit i = (w.testBit p && !(w.testBit q))) →
      (allPQ n qmask PB accA).testBit j = true →
      ∃ p q, (∃ y ∈ S, y.1 = p) ∧ q < n ∧ qmask.testBit q = true ∧
        ∀ w, (sepPackLoop n w (Nat.xor qmask (Nat.land qmask w)) PB (accW w)).testBit j =
          (w.testBit p && !(w.testBit q)) := by
  intro PB
  induction PB with
  | nil => intro _ accA accW j hacc hj; exact hacc j hj
  | cons x pbs ih =>
    intro hsub accA accW j hacc hj
    have hxS : x ∈ S := hsub x List.mem_cons_self
    have hx2 : x.2 = Nat.shiftLeft 1 x.1 := hS x hxS
    apply ih (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) _ _ j _ hj
    intro i hi
    rw [shift_lor_bit n accA qmask i hq] at hi
    by_cases hilt : i < n
    · simp only [hilt, ↓reduceIte] at hi
      refine ⟨x.1, i, ⟨x, hxS, rfl⟩, hilt, hi, fun w => ?_⟩
      have hvlt : (bif Nat.beq (Nat.land w x.2) 0 then 0 else Nat.xor qmask (Nat.land qmask w)) < 2 ^ n := by
        cases Nat.beq (Nat.land w x.2) 0; exact qv_lt hq; exact Nat.two_pow_pos n
      rw [shift_lor_bit n (accW w) _ i hvlt]
      simp only [hilt, ↓reduceIte, hx2, land_shift1_beq0]
      cases hw : w.testBit x.1
      · simp
      · simp only [Bool.not_true, Bool.cond_false, tb_xor, tb_land, hi, Bool.true_and, Bool.true_xor]
    · simp only [hilt, ↓reduceIte] at hi
      obtain ⟨p, q, hp, hqlt, hqm, hfn⟩ := hacc (i - n) hi
      refine ⟨p, q, hp, hqlt, hqm, fun w => ?_⟩
      have hvlt : (bif Nat.beq (Nat.land w x.2) 0 then 0 else Nat.xor qmask (Nat.land qmask w)) < 2 ^ n := by
        cases Nat.beq (Nat.land w x.2) 0; exact qv_lt hq; exact Nat.two_pow_pos n
      rw [shift_lor_bit n (accW w) _ i hvlt]
      simp only [hilt, ↓reduceIte]
      exact hfn w

theorem allPQ_decode {n qmask : Nat} (hq : qmask < 2 ^ n) (PB : List (Nat × Nat))
    (hPB : ∀ x ∈ PB, x.2 = Nat.shiftLeft 1 x.1) (j : Nat) (hj : (allPQ n qmask PB 0).testBit j = true) :
    ∃ p q, (∃ x ∈ PB, x.1 = p) ∧ q < n ∧ qmask.testBit q = true ∧
      ∀ w, (sepPackLoop n w (Nat.xor qmask (Nat.land qmask w)) PB 0).testBit j =
        (w.testBit p && !(w.testBit q)) :=
  allPQ_decode_aux hq PB hPB PB (fun _ h => h) 0 (fun _ => 0) j (by simp) hj

theorem kid_mem {n : Nat} {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig n}
    (hv : v ∈ kidW n rest a b z ka kb) :
    ∃ x, v = W n x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z, rfl, Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W n b) (rest.map (W n)), ∃ x, v = W n x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp hv; exact ⟨x, e.symm, Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b, e, Or.inl ⟨rfl, rfl⟩⟩
      · obtain ⟨x, hx, e⟩ := List.mem_map.mp hv; exact ⟨x, e.symm, Or.inr hx⟩
  cases ka
  · obtain ⟨x, h1, h2⟩ := low v hv; exact ⟨x, h1, Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a, e, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · obtain ⟨x, h1, h2⟩ := low v hv; exact ⟨x, h1, Or.inr (Or.inr h2)⟩

def orPack (n qmask : Nat) (PB : List (Nat × Nat)) : List Nat → Nat
  | [] => 0
  | w :: ws => Nat.lor (sepPack n qmask PB w) (orPack n qmask PB ws)

theorem orPack_sub {n qmask : Nat} (hq : qmask < 2 ^ n) (PB : List (Nat × Nat)) (l : List Nat) (j : Nat)
    (hj : (orPack n qmask PB l).testBit j = true) : (allPQ n qmask PB 0).testBit j = true := by
  induction l with
  | nil => simp [orPack] at hj
  | cons w ws ih =>
    change (Nat.lor (sepPack n qmask PB w) (orPack n qmask PB ws)).testBit j = true at hj
    rw [tb_lor, Bool.or_eq_true] at hj
    rcases hj with h | h
    · exact sepPack_sub hq PB j h
    · exact ih h

theorem orPack_false {n qmask : Nat} (PB : List (Nat × Nat)) (l : List Nat) (j : Nat)
    (hj : (orPack n qmask PB l).testBit j = false) :
    ∀ w ∈ l, (sepPack n qmask PB w).testBit j = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (Nat.lor (sepPack n qmask PB a) (orPack n qmask PB l)).testBit j = false at hj
    rw [tb_lor, Bool.or_eq_false_iff] at hj
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hj.1
    · exact ih hj.2 w hw

theorem sepPack_sound {n T qmask k a b z : Nat} {ka kb : Bool} {PB : List (Nat × Nat)} {rest : List Nat}
    (hqm : qmask = Nat.xor (fullN n) T) (hTlt : T < 2 ^ n)
    (hPB : ∀ x ∈ PB, x.1 < n ∧ T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1)
    (cov : Nat)
    (hsub : ∀ j, cov.testBit j = true → (allPQ n qmask PB 0).testBit j = true)
    (hcov : ∀ j, cov.testBit j = false →
      (sepPack n qmask PB z).testBit j = false ∧
      (ka = true → (sepPack n qmask PB a).testBit j = false) ∧
      (kb = true → (sepPack n qmask PB b).testBit j = false) ∧
      ∀ w ∈ rest, (sepPack n qmask PB w).testBit j = false)
    (hne : !(Nat.beq cov (allPQ n qmask PB 0)) = true) :
    Impossible (W n T) k (kidW n rest a b z ka kb).toFinset := by
  have hqlt : qmask < 2 ^ n := by
    rw [hqm]
    exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos) hTlt
  have hex : ∃ j, (allPQ n qmask PB 0).testBit j = true ∧ cov.testBit j = false := by
    by_contra hall
    push Not at hall
    have heq : cov = allPQ n qmask PB 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      cases ha : (allPQ n qmask PB 0).testBit j
      · cases hc : cov.testBit j
        · rfl
        · exact absurd (hsub j hc) (by simp [ha])
      · exact Bool.ne_false_iff.mp (hall j ha)
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  obtain ⟨j, hjA, hjC⟩ := hex
  obtain ⟨p, q, ⟨x, hxPB, rfl⟩, hqlt', hqbit, hfn⟩ :=
    allPQ_decode hqlt PB (fun y hy => (hPB y hy).2.2) j hjA
  obtain ⟨hpLt, hTp, _⟩ := hPB x hxPB
  have hTq : T.testBit q = false := by
    rw [hqm, tb_xor] at hqbit
    have hf : (fullN n).testBit q = true := by
      unfold fullN; rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hqlt'
    rw [hf] at hqbit
    cases h : T.testBit q <;> simp_all
  obtain ⟨hzF, haF, hbF, hrF⟩ := hcov j hjC
  intro k' _ run
  obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run (r := ⟨x.1, hpLt⟩) (s := ⟨q, hqlt'⟩)
    (by rw [bit_W]; exact hTp) (by rw [bit_W]; exact hTq)
  obtain ⟨w, rfl, hw⟩ := kid_mem (List.mem_toFinset.mp hv)
  rw [bit_W] at hvp hvq
  have hwf : (sepPack n qmask PB w).testBit j = false := by
    rcases hw with rfl | ⟨hka, rfl⟩ | ⟨hkb, rfl⟩ | hwr
    · exact hzF
    · exact haF hka
    · exact hbF hkb
    · exact hrF w hwr
  unfold sepPack at hwf; rw [frc_eq, hfn w, hvp, hvq] at hwf
  simp at hwf

structure KWRooms {n : Nat} (S : Finset (Sig n)) (T : Sig n) where
  owns : Sig n → Row n → Row n → Prop
  total : ∀ p q, bit p T = true → bit q T = false → ∃ v, owns v p q
  valid : ∀ {v p q}, owns v p q → v ∈ S ∧ bit p v = true ∧ bit q v = false
  unique : ∀ {v w p q}, owns v p q → owns w p q → v = w
  rect : ∀ {v p q p' q'}, owns v p q → owns v p' q' → owns v p q'

theorem kwLeaf {n : Nat} (T : Sig n) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p q => v = T ∧ bit p T = true ∧ bit q T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p q hp hq; exact ⟨T, rfl, hp, hq⟩
  · rintro v p q ⟨rfl, hp, hq⟩; exact ⟨by simp, hp, hq⟩
  · rintro v w p q ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p q p' q' ⟨rfl, hp, _⟩ ⟨_, _, hq⟩; exact ⟨rfl, hp, hq⟩

theorem kwFork {n : Nat} {T : Sig n} {U : Finset (Sig n)} {a b : Sig n} {d : Nat}
    (d01 : d = 0 ∨ d = 1) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig n → Row n → Row n → Prop := fun v p q => (v ∈ U ∧ H.owns v p q) ∨
    (H.owns z p q ∧ v = (if d = 0 then (if bit q a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p q : Row n), (if d = 0 then (if bit q a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p q; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p q hp hq
    obtain ⟨v, hv⟩ := H.total p q hp hq
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · exact ⟨_, Or.inr ⟨Eq.subst (motive := fun x => H.owns x p q) e hv, rfl⟩⟩
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p q h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hq⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit q (bin d a b) = false at hq
      rw [bit_bin] at hp hq
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases qa : bit q a <;> cases pb : bit p b <;> cases qb : bit q b <;> simp_all
      · cases pa : bit p a <;> cases qa : bit q a <;> cases pb : bit p b <;> cases qb : bit q b <;> simp_all
  · intro v w p q h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p q p' q' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' q')
    · exact absurd (e1 ▸ wU) (pickU p q)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ↓reduceIte] at e2 ⊢; exact e2
      · simp only [h, ↓reduceIte] at e1 ⊢; exact e1

theorem kwTight {n : Nat} {T : Sig n} {k : Nat} {S : Finset (Sig n)} (run : Live T k S)
    (tight : S.card = k + 1) : Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, _, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := fun h => by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := fun h => by
      rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by
      rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    exact kwFork hd ha hb fresh H

def only (n : Nat) (l : List Nat) (p q a : Nat) : Bool :=
  Nat.blt p n && Nat.blt q n && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x q || Nat.beq x a)

abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat

def findW (l : List Nat) (p q : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x q))).getD 0

def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 &&
  !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)

def kwList (n : Nat) (l : List Nat) (q : KwD) : Bool :=
  frc (findW l q.1 q.2.2.1) fun a =>
    only n l q.1 q.2.2.1 a && only n l q.2.2.2.1 q.2.1 a &&
    (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
     else frc (findW l q.1 q.2.2.2.2.1) fun b =>
       only n l q.1 q.2.2.2.2.1 b && only n l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))

theorem only_own {n T p q a : Nat} {l : List Nat} (H : KWRooms ((l.map (W n)).toFinset) (W n T))
    (h : only n l p q a = true) (tp : T.testBit p = true) (tq : T.testBit q = false) :
    ∃ (hp : p < n) (hq : q < n), H.owns (W n a) ⟨p, hp⟩ ⟨q, hq⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hq⟩, hl⟩ := h
  refine ⟨hp, hq, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨q, hq⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tq)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem kw_sound {n T k : Nat} {l : List Nat} (nd : (l.map (W n)).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2 ^ n) (q : KwD) (hT : kwOK T q = true) (h : kwList n l q = true) :
    Impossible (W n T) k (l.map (W n)).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  unfold kwList at h; rw [frc_eq] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨hp, _, o1⟩ := only_own H h1 t1 t5
  obtain ⟨_, hq, o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, frc_eq] at h3
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    obtain ⟨⟨h4, h5⟩, h6⟩ := h3
    obtain ⟨_, _, o3⟩ := only_own H h4 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H h5 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have fw : ∀ p q, findW l p q < 2 ^ n := by
      intro p q; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x q)) with
      | none => exact Nat.two_pow_pos n
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    rw [W_inj (fw _ _) (fw _ _) ee, Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc, Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at h3
    exact Bool.noConfusion h3

abbrev KwB := Nat × Nat × Nat × Nat × Nat × Nat

def kwToB (q : KwD) : KwB :=
  (Nat.shiftLeft 1 q.1, Nat.shiftLeft 1 q.2.1, Nat.shiftLeft 1 q.2.2.1,
   Nat.shiftLeft 1 q.2.2.2.1, Nat.shiftLeft 1 q.2.2.2.2.1, Nat.shiftLeft 1 q.2.2.2.2.2)

def kwOKn (n T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 n && Nat.blt q.2.1 n && Nat.blt q.2.2.1 n &&
  Nat.blt q.2.2.2.1 n && Nat.blt q.2.2.2.2.1 n && Nat.blt q.2.2.2.2.2 n &&
  kwOK T q

def findWB (pm pb : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => bif Nat.beq (Nat.land x pm) pb then x else findWB pm pb xs

def onlyB (pm pb a : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => bif Nat.beq (Nat.land x pm) pb then (bif Nat.beq x a then onlyB pm pb a xs else false) else onlyB pm pb a xs

def kwListB (l : List Nat) (q : KwB) : Bool :=
  frc (Nat.lor q.1 q.2.2.1) fun m1 =>
  frc (findWB m1 q.1 l) fun a =>
    onlyB m1 q.1 a l &&
    frc (Nat.lor q.2.2.2.1 q.2.1) fun m2 =>
    onlyB m2 q.2.2.2.1 a l &&
    (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then
      !(Nat.beq (Nat.land a (Nat.lor q.1 q.2.1)) q.1)
     else
      frc (Nat.lor q.1 q.2.2.2.2.1) fun m3 =>
      frc (findWB m3 q.1 l) fun b =>
        onlyB m3 q.1 b l &&
        frc (Nat.lor q.2.2.2.2.2 q.2.1) fun m4 =>
        onlyB m4 q.2.2.2.2.2 b l && !(Nat.beq a b))

theorem testBit_shift1 (p i : Nat) : (Nat.shiftLeft 1 p).testBit i = decide (i = p) := by
  rw [tb_shl]
  by_cases hi : i = p
  · subst hi; simp
  · by_cases hp : p ≤ i
    · have hne : i - p ≠ 0 := by omega
      have h1 : (1 : Nat).testBit (i - p) = false := by
        cases hsub : i - p
        · exact absurd hsub hne
        · simp [Nat.testBit_succ]
      simp [hi, hp, h1]
    · simp [hi, hp]

theorem shift1_inj {a b : Nat} (h : Nat.shiftLeft 1 a = Nat.shiftLeft 1 b) : a = b := by
  have hb := congrArg (fun x => x.testBit a) h
  rw [testBit_shift1, testBit_shift1] at hb
  simp only [decide_true] at hb
  exact of_decide_eq_true hb.symm

theorem land_two_pow_eq (x p q : Nat) (hne : p ≠ q) :
    Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) (Nat.shiftLeft 1 p) =
      (x.testBit p && !(x.testBit q)) := by
  cases hp : x.testBit p <;> cases hq : x.testBit q
  · cases he : Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) (Nat.shiftLeft 1 p)
    · rfl
    · have h := congrArg (fun y => y.testBit p) (Nat.eq_of_beq_eq_true he)
      rw [tb_land, tb_lor, testBit_shift1, hp] at h; simp at h
  · cases he : Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) (Nat.shiftLeft 1 p)
    · rfl
    · have h := congrArg (fun y => y.testBit p) (Nat.eq_of_beq_eq_true he)
      rw [tb_land, tb_lor, testBit_shift1, hp] at h; simp at h
  · have he : Nat.land x (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)) = Nat.shiftLeft 1 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor, testBit_shift1, testBit_shift1]
      by_cases hip : i = p
      · subst hip; simp [hp]
      · by_cases hiq : i = q
        · subst hiq; simp [hq, hne.symm]
        · simp [hip, hiq]
    rw [he, Nat.beq_refl]; rfl
  · cases he : Nat.beq (Nat.land x (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q))) (Nat.shiftLeft 1 p)
    · rfl
    · have h := congrArg (fun y => y.testBit q) (Nat.eq_of_beq_eq_true he)
      rw [tb_land, tb_lor, testBit_shift1, testBit_shift1, hq] at h
      simp [hne.symm] at h

theorem findWB_eq (l : List Nat) (p q : Nat) (hne : p ≠ q) :
    findWB (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)) (Nat.shiftLeft 1 p) l = findW l p q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold findWB findW
    rw [land_two_pow_eq x p q hne, List.find?_cons]
    cases x.testBit p && !(x.testBit q)
    · exact ih
    · rfl

theorem onlyB_eq (n : Nat) (l : List Nat) (p q a : Nat) (hp : p < n) (hq : q < n) (hne : p ≠ q) :
    onlyB (Nat.lor (Nat.shiftLeft 1 p) (Nat.shiftLeft 1 q)) (Nat.shiftLeft 1 p) a l = only n l p q a := by
  have hlt : (Nat.blt p n && Nat.blt q n) = true := by
    rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]; exact ⟨hp, hq⟩
  unfold only; rw [hlt, Bool.true_and]
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold onlyB; rw [List.all_cons, land_two_pow_eq x p q hne]
    cases hx1 : x.testBit p <;> cases hx2 : x.testBit q <;> cases Nat.beq x a <;>
      simp only [Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false,
        Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, ih]

theorem kwListB_to_kwList {n T : Nat} {l : List Nat} {q : KwD}
    (hT : kwOKn n T q = true) (h : kwListB l (kwToB q) = true) :
    kwOK T q = true ∧ kwList n l q = true := by
  simp only [kwOKn, Bool.and_eq_true, Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hkw⟩ := hT
  refine ⟨hkw, ?_⟩
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hkw
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hkw
  have ne1 : q.1 ≠ q.2.2.1 := fun e => by rw [e] at t1; rw [t1] at t5; exact Bool.noConfusion t5
  have ne2 : q.2.2.2.1 ≠ q.2.1 := fun e => by rw [e] at t2; rw [t2] at t4; exact Bool.noConfusion t4
  have ne3 : q.1 ≠ q.2.1 := fun e => by rw [e] at t1; rw [t1] at t4; exact Bool.noConfusion t4
  have ne4 : q.1 ≠ q.2.2.2.2.1 := fun e => by rw [e] at t1; rw [t1] at t6; exact Bool.noConfusion t6
  have ne5 : q.2.2.2.2.2 ≠ q.2.1 := fun e => by rw [e] at t3; rw [t3] at t4; exact Bool.noConfusion t4
  unfold kwListB kwToB at h
  simp only [frc_eq, findWB_eq l _ _ ne1, onlyB_eq n l _ _ _ h1 h3 ne1,
    onlyB_eq n l _ _ _ h4 h2 ne2, land_two_pow_eq _ _ _ ne3,
    findWB_eq l _ _ ne4, onlyB_eq n l _ _ _ h1 h5 ne4, onlyB_eq n l _ _ _ h6 h2 ne5] at h
  have hbeq1 : Nat.beq (Nat.shiftLeft 1 q.1) (Nat.shiftLeft 1 q.2.2.2.2.2) = Nat.beq q.1 q.2.2.2.2.2 := by
    cases hb : Nat.beq q.1 q.2.2.2.2.2
    · cases hb2 : Nat.beq (Nat.shiftLeft 1 q.1) (Nat.shiftLeft 1 q.2.2.2.2.2)
      · rfl
      · rw [shift1_inj (Nat.eq_of_beq_eq_true hb2), Nat.beq_refl] at hb; exact Bool.noConfusion hb
    · rw [Nat.eq_of_beq_eq_true hb, Nat.beq_refl]
  have hbeq2 : Nat.beq (Nat.shiftLeft 1 q.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1) = Nat.beq q.2.1 q.2.2.2.2.1 := by
    cases hb : Nat.beq q.2.1 q.2.2.2.2.1
    · cases hb2 : Nat.beq (Nat.shiftLeft 1 q.2.1) (Nat.shiftLeft 1 q.2.2.2.2.1)
      · rfl
      · rw [shift1_inj (Nat.eq_of_beq_eq_true hb2), Nat.beq_refl] at hb; exact Bool.noConfusion hb
    · rw [Nat.eq_of_beq_eq_true hb, Nat.beq_refl]
  rw [hbeq1, hbeq2] at h
  unfold kwList; simp only [frc_eq, Bool.and_assoc] at h ⊢; exact h

def applyAuto (perm : List Nat) (x : Nat) : Nat :=
  perm.foldr (fun p acc => acc * 2 + bif x.testBit p then 1 else 0) 0

theorem applyAuto_bit (perm : List Nat) (x i : Nat) (hi : i < perm.length) :
    (applyAuto perm x).testBit i = x.testBit (perm.getD i 0) := by
  induction perm generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    unfold applyAuto
    simp only [List.foldr_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      cases h : x.testBit p <;> simp [Nat.testBit_zero]
    | succ i =>
      simp only [List.getD_cons_succ, List.length_cons] at hi ⊢
      have hb : ((ps.foldr (fun p acc => acc * 2 + bif x.testBit p then 1 else 0) 0) * 2 +
          bif x.testBit p then 1 else 0).testBit (i + 1) =
          (ps.foldr (fun p acc => acc * 2 + bif x.testBit p then 1 else 0) 0).testBit i := by
        rw [Nat.testBit_succ]
        congr 1
        cases x.testBit p
        · simp
        · simp; omega
      rw [hb]
      exact ih i (by omega)

def autoChk (n T : Nat) (perm : List Nat) : Bool :=
  Nat.beq perm.length n &&
  perm.all (fun p => Nat.blt p n) &&
  (List.range n).all (fun i => perm.any (fun p => Nat.beq p i)) &&
  Nat.beq (applyAuto perm T) T

theorem auto_impossible_fwd {n T k : Nat} {perm : List Nat} {l : List Nat}
    (ha : autoChk n T perm = true)
    (himp : Impossible (W n T) k (l.map (W n)).toFinset) :
    Impossible (W n T) k ((l.map (applyAuto perm)).map (W n)).toFinset := by
  simp only [autoChk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range, Nat.blt_eq] at ha
  obtain ⟨⟨⟨hlen, hlt⟩, honto⟩, hfix⟩ := ha
  have hlen' : perm.length = n := Nat.eq_of_beq_eq_true hlen
  have hget : ∀ r : Row n, perm.getD r.val 0 < n := by
    intro r
    rw [List.getD_eq_getElem?_getD]
    have hrl : r.val < perm.length := hlen'.symm ▸ r.isLt
    rw [List.getElem?_eq_getElem hrl]
    exact hlt _ (List.getElem_mem hrl)
  let f : Row n → Row n := fun r => ⟨perm.getD r.val 0, hget r⟩
  have hsurj : Function.Surjective f := by
    intro r
    obtain ⟨p, hp, hpeq⟩ := honto r.val r.isLt
    obtain ⟨idx, hidx, hgetp⟩ := List.getElem_of_mem hp
    refine ⟨⟨idx, hlen' ▸ hidx⟩, Fin.ext ?_⟩
    change perm.getD idx 0 = r.val
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    simpa [Nat.eq_of_beq_eq_true hpeq] using hgetp
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : Row n ≃ Row n := Equiv.ofBijective f hbij
  let g : Row n → Row n := e.symm
  have hfg : ∀ r : Row n, f (g r) = r := fun r => e.apply_symm_apply r
  have hcancel : ∀ v : Sig n, rename g (rename f v) = v := fun v => by
    apply bit_ext; intro r; rw [bit_rename, bit_rename, hfg]
  have hren (x : Nat) : rename f (W n x) = W n (applyAuto perm x) := by
    apply bit_ext; intro r
    rw [bit_rename, bit_W, bit_W]
    exact (applyAuto_bit perm x r.val (hlen'.symm ▸ r.isLt)).symm
  have hT : rename f (W n T) = W n T := by rw [hren, Nat.eq_of_beq_eq_true hfix]
  have hTg : rename g (W n T) = W n T := (congrArg (rename g) hT.symm).trans (hcancel (W n T))
  intro k' hk run
  have himg : ((l.map (applyAuto perm)).map (W n)).toFinset = ((l.map (W n)).toFinset).image (rename f) := by
    ext v
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨W n x, ⟨x, hx, rfl⟩, hren x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, (hren x).symm⟩
  rw [himg] at run
  have run' := live_rename run g e.symm.surjective
  rw [hTg] at run'
  have hback : (((l.map (W n)).toFinset).image (rename f)).image (rename g) = (l.map (W n)).toFinset := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hcancel]
    · intro hv; exact ⟨rename f v, ⟨v, hv, rfl⟩, hcancel v⟩
  rw [hback] at run'
  exact himp k' hk run'

def applyS : List (Bool × Nat × Nat) → Nat → Nat → Nat
  | [], _, acc => acc
  | (true, d, m) :: gs, x, acc => applyS gs x (Nat.lor acc (Nat.shiftRight (Nat.land x m) d))
  | (false, d, m) :: gs, x, acc => applyS gs x (Nat.lor acc (Nat.shiftLeft (Nat.land x m) d))

def sAutoMatch (n : Nat) (perm : List Nat) (g : List (Bool × Nat × Nat)) : Bool :=
  (List.range n).all fun i =>
    let p := perm.getD i 0
    g.all (fun (isR, d, m) =>
      bif isR then !(m.testBit (i + d)) || Nat.beq (i + d) p
      else !(decide (d ≤ i) && m.testBit (i - d)) || Nat.beq (i - d) p) &&
    g.any (fun (isR, d, m) =>
      bif isR then m.testBit (i + d) && Nat.beq (i + d) p
      else decide (d ≤ i) && m.testBit (i - d) && Nat.beq (i - d) p)

theorem applyS_bit (g : List (Bool × Nat × Nat)) (x acc i : Nat) :
    (applyS g x acc).testBit i =
      (acc.testBit i || g.any fun (isR, d, m) =>
        bif isR then x.testBit (i + d) && m.testBit (i + d)
        else decide (d ≤ i) && x.testBit (i - d) && m.testBit (i - d)) := by
  induction g generalizing acc with
  | nil => simp [applyS]
  | cons grp gs ih =>
    rcases grp with ⟨isR, d, m⟩
    cases isR
    · simp only [applyS, ih, tb_lor, tb_shl, tb_land, List.any_cons, Bool.cond_false]
      cases acc.testBit i <;> cases decide (d ≤ i) <;> cases x.testBit (i - d) <;> cases m.testBit (i - d) <;> rfl
    · simp only [applyS, ih, tb_lor, tb_shr, tb_land, List.any_cons, Bool.cond_true]
      cases acc.testBit i <;> cases x.testBit (i + d) <;> cases m.testBit (i + d) <;> rfl

theorem sAuto_W_eq {n T : Nat} {perm : List Nat} {g : List (Bool × Nat × Nat)}
    (ha : autoChk n T perm = true) (hm : sAutoMatch n perm g = true) (x : Nat) :
    W n (applyS g x 0) = W n (applyAuto perm x) := by
  have hlen : perm.length = n := by
    simp only [autoChk, Bool.and_eq_true] at ha
    exact Nat.eq_of_beq_eq_true ha.1.1.1
  simp only [sAutoMatch, List.all_eq_true, List.mem_range, Bool.and_eq_true, List.any_eq_true] at hm
  apply bit_ext; intro r
  rw [bit_W, bit_W, applyAuto_bit perm x r.val (hlen.symm ▸ r.isLt), applyS_bit]
  simp only [Nat.zero_testBit, Bool.false_or]
  obtain ⟨hall, ⟨⟨isR, d, m⟩, hmem, hwit⟩⟩ := hm r.val r.isLt
  cases hx : x.testBit (perm.getD r.val 0)
  · cases hres : g.any (fun (isR, d, m) => bif isR then x.testBit (r.val + d) && m.testBit (r.val + d)
        else decide (d ≤ r.val) && x.testBit (r.val - d) && m.testBit (r.val - d))
    · rfl
    · obtain ⟨⟨isR', d', m'⟩, hm', hb'⟩ := List.any_eq_true.mp hres
      have hc := hall (isR', d', m') hm'
      cases isR'
      · simp only [Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb' hc
        rcases hc with hbad | heq
        · rw [hb'.1.1, hb'.2] at hbad; simp at hbad
        · rw [Nat.eq_of_beq_eq_true heq] at hb'; rw [hx] at hb'; exact Bool.noConfusion hb'.1.2
      · simp only [Bool.cond_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb' hc
        rcases hc with hbad | heq
        · rw [hb'.2] at hbad; exact Bool.noConfusion hbad
        · rw [Nat.eq_of_beq_eq_true heq] at hb'; rw [hx] at hb'; exact Bool.noConfusion hb'.1
  · apply List.any_eq_true.mpr
    refine ⟨(isR, d, m), hmem, ?_⟩
    cases isR
    · simp only [Bool.cond_false, Bool.and_eq_true] at hwit ⊢
      rw [← Nat.eq_of_beq_eq_true hwit.2] at hx; exact ⟨⟨hwit.1.1, hx⟩, hwit.1.2⟩
    · simp only [Bool.cond_true, Bool.and_eq_true] at hwit ⊢
      rw [← Nat.eq_of_beq_eq_true hwit.2] at hx; exact ⟨hx, hwit.1⟩

def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map fun p => (p.1, x :: p.2)

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | x :: xs => ((picks xs).map fun p => (x, p.1, p.2)) ++ (pairs xs).map fun p => (p.1, p.2.1, x :: p.2.2)

theorem picks_ok {α : Type} {l : List α} {a : α} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a :: p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a, xs), by simp [picks], rfl, List.Perm.refl _⟩
    · obtain ⟨p, hp, rfl, q⟩ := ih h
      exact ⟨(p.1, x :: p.2), by simp only [picks, List.mem_cons, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩,
        rfl, (List.Perm.swap x p.1 p.2).trans (q.cons x)⟩

theorem pairs_ok {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1 :: p.2.1 :: p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : α) (hc : c ∈ xs) : ∃ p ∈ pairs (x :: xs), (p.1 :: p.2.1 :: p.2.2).Perm (x :: xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p, hp, rfl, q⟩ := picks_ok hc
      exact ⟨(x, p.1, p.2), by simp only [pairs, List.mem_append, List.mem_map]; exact Or.inl ⟨p, hp, rfl⟩,
        q.cons x, rfl, rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p, h1, h2, h3, h4⟩ := first b hb; exact ⟨p, h1, h2, Or.inl ⟨h3, h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e; obtain ⟨p, h1, h2, h3, h4⟩ := first a ha2; exact ⟨p, h1, h2, Or.inr ⟨h3, h4⟩⟩
      · obtain ⟨p, hp, q, e⟩ := ih ha2 hb
        exact ⟨(p.1, p.2.1, x :: p.2.2), by simp only [pairs, List.mem_append, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩,
          ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x)), e⟩

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(mem1 x xs) && nodupNat xs

theorem nodupNat_ok {n : Nat} {l : List Nat} (hlt : ∀ x ∈ l, x < 2 ^ n) (h : nodupNat l = true) :
    (l.map (W n)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun y hy => hlt y (List.mem_cons_of_mem _ hy)) h.2⟩
    intro hm
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
    have hxy := W_inj (hlt y (List.mem_cons_of_mem _ hy)) (hlt x List.mem_cons_self) heq
    have hm1 : mem1 x xs = true := List.any_eq_true.mpr ⟨y, hy, hxy ▸ Nat.beq_refl y⟩
    rw [hm1] at h; exact Bool.noConfusion h.1

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && beqL xs ys
  | _, _ => false

theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys => simp only [beqL, Bool.and_eq_true] at h; rw [Nat.eq_of_beq_eq_true h.1, ih h.2]

def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x :: xs => bif Nat.ble z x then z :: x :: xs else x :: ins z xs

theorem ins_perm (z : Nat) (l : List Nat) : (ins z l).Perm (z :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold ins; cases Nat.ble z x
    · exact (ih.cons x).trans (List.Perm.swap z x xs)
    · exact List.Perm.refl _

theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  rw [(ins_perm z l).mem_iff, List.mem_cons]

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sortNat xs)

theorem mem_sortNat {v : Nat} {l : List Nat} : v ∈ sortNat l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_ins, ih]

theorem sortNat_fin {n : Nat} (l : List Nat) :
    ((sortNat l).map (W n)).toFinset = (l.map (W n)).toFinset := by
  ext x; simp [mem_sortNat]

def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)

theorem kidN_perm (n : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map (W n)).Perm (kidW n rest a b z ka kb) := by
  have h : (kidN rest a b z ka kb).Perm (z :: kept ka a (kept kb b rest)) := by
    cases ka <;> cases kb <;> simp only [kidN, kept, Bool.cond_true, Bool.cond_false]
    · exact ins_perm z rest
    · exact (ins_perm z _).trans ((ins_perm b rest).cons z)
    · exact (ins_perm z _).trans ((ins_perm a rest).cons z)
    · exact (ins_perm z _).trans (((ins_perm a _).trans ((ins_perm b rest).cons a)).cons z)
  have hm := h.map (W n)
  simpa only [kidW, List.map_cons, map_kept] using hm

theorem kid_fin (n : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map (W n)).toFinset = (kidW n rest a b z ka kb).toFinset := by
  ext v; simp [(kidN_perm n rest a b z ka kb).mem_iff]

theorem kidN_lt {n : Nat} {rest : List Nat} {a b z : Nat} {ka kb : Bool}
    (hr : ∀ x ∈ rest, x < 2 ^ n) (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hz : z < 2 ^ n) :
    ∀ x ∈ kidN rest a b z ka kb, x < 2 ^ n := by
  intro x hx
  cases ka <;> cases kb <;> simp only [kidN, Bool.cond_true, Bool.cond_false, mem_ins] at hx
  · rcases hx with rfl | h; exact hz; exact hr x h
  · rcases hx with rfl | rfl | h; exact hz; exact hb; exact hr x h
  · rcases hx with rfl | rfl | h; exact hz; exact ha; exact hr x h
  · rcases hx with rfl | rfl | rfl | h; exact hz; exact ha; exact hb; exact hr x h

theorem kidN_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidN rest a b z ka kb).length = (kidW 0 rest a b z ka kb).length := by
  have h := (kidN_perm 0 rest a b z ka kb).length_eq
  rwa [List.length_map] at h

theorem kidN_nodup {n : Nat} {rest : List Nat} {a b z : Nat} {ka kb : Bool}
    (hnd : (kidW n rest a b z ka kb).Nodup) : ((kidN rest a b z ka kb).map (W n)).Nodup :=
  (kidN_perm n rest a b z ka kb).nodup_iff.mpr hnd

def fL {α : Type} : List Nat → (List Nat → α) → α
  | [], k => k []
  | x :: l, k => frc x fun x => fL l fun l => k (x :: l)

theorem fL_eq {α : Type} (l : List Nat) (k : List Nat → α) : fL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fL, frc_eq, ih]

def fLL {α : Type} : List (List Nat) → (List (List Nat) → α) → α
  | [], k => k []
  | x :: l, k => fL x fun x => fLL l fun l => k (x :: l)

theorem fLL_eq {α : Type} (l : List (List Nat)) (k : List (List Nat) → α) : fLL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [fLL, fL_eq, ih]

def fPairs {α : Type} : List (Nat × Nat) → (List (Nat × Nat) → α) → α
  | [], k => k []
  | (a, b) :: l, k => frc a fun a => frc b fun b => fPairs l fun l => k ((a, b) :: l)

theorem fPairs_eq {α : Type} (l : List (Nat × Nat)) (k : List (Nat × Nat) → α) : fPairs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rcases x with ⟨a, b⟩; simp only [fPairs, frc_eq, ih]

def fCutV {α : Type} (c : CutV) (k : CutV → α) : α :=
  frc c.1 fun a => frc c.2.1 fun b => frc c.2.2.1 fun d => fL c.2.2.2 fun p => k (a, b, d, p)

theorem fCutV_eq {α : Type} (c : CutV) (k : CutV → α) : fCutV c k = k c := by
  rcases c with ⟨a, b, d, p⟩; simp only [fCutV, frc_eq, fL_eq]

def fCutVs {α : Type} : List CutV → (List CutV → α) → α
  | [], k => k []
  | c :: l, k => fCutV c fun c => fCutVs l fun l => k (c :: l)

theorem fCutVs_eq {α : Type} (l : List CutV) (k : List CutV → α) : fCutVs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih => simp only [fCutVs, fCutV_eq, ih]

def fRCutVs {α : Type} : List (CutV × Nat) → (List (CutV × Nat) → α) → α
  | [], k => k []
  | (c, s) :: l, k => frc s fun s => fRCutVs l fun l => k ((c, s) :: l)

theorem fRCutVs_eq {α : Type} (l : List (CutV × Nat)) (k : List (CutV × Nat) → α) : fRCutVs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => rcases x with ⟨c, s⟩; simp only [fRCutVs, frc_eq, ih]

def fKwBs {α : Type} : List KwB → (List KwB → α) → α
  | [], k => k []
  | (a, b, c, d, e, f) :: l, k =>
    frc a fun a => frc b fun b => frc c fun c => frc d fun d => frc e fun e => frc f fun f =>
    fKwBs l fun l => k ((a, b, c, d, e, f) :: l)

theorem fKwBs_eq {α : Type} (l : List KwB) (k : List KwB → α) : fKwBs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons q l ih => rcases q with ⟨a, b, c, d, e, f⟩; simp only [fKwBs, frc_eq, ih]

def nthL {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nthL xs n

theorem nthL_eq {α : Type} (l : List α) (i : Nat) : nthL l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

def mapS (g : List (Bool × Nat × Nat)) : List Nat → List Nat
  | [] => []
  | x :: xs => ins (applyS g x 0) (mapS g xs)

theorem mapS_perm (g : List (Bool × Nat × Nat)) (l : List Nat) :
    (mapS g l).Perm (l.map fun x => applyS g x 0) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ins_perm _ _).trans (ih.cons _)

def mapSep (n qmask : Nat) (PB : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => frc (sepPack n qmask PB w) fun sw => (w, sw) :: mapSep n qmask PB ws

theorem mapSep_eq (n qmask : Nat) (PB : List (Nat × Nat)) (l : List Nat) :
    mapSep n qmask PB l = l.map fun w => (w, sepPack n qmask PB w) := by
  induction l with
  | nil => rfl
  | cons w ws ih => simp only [mapSep, frc_eq, List.map_cons, ih]

def orSnd : List (Nat × Nat) → Nat
  | [] => 0
  | (_, s) :: xs => Nat.lor s (orSnd xs)

theorem orSnd_eq (n qmask : Nat) (PB : List (Nat × Nat)) (l : List (Nat × Nat))
    (h : ∀ p ∈ l, p.2 = sepPack n qmask PB p.1) :
    orSnd l = orPack n qmask PB (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨w, s⟩
    have h1 : s = sepPack n qmask PB w := h (w, s) List.mem_cons_self
    have h2 := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [orSnd, List.map_cons, orPack, h1, h2]

def anyC2 (k a b z : Nat) (ka kb : Bool) : List (CutV × Nat) → Bool
  | [] => false
  | q :: qs => cut2 k a b z ka kb q || anyC2 k a b z ka kb qs

theorem anyC2_eq (k a b z : Nat) (ka kb : Bool) (l : List (CutV × Nat)) :
    anyC2 k a b z ka kb l = l.any (cut2 k a b z ka kb) := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp only [anyC2, List.any_cons, ih]

def anyBeq (kid : List Nat) : List (List Nat) → Bool
  | [] => false
  | t :: ts => beqL kid t || anyBeq kid ts

theorem anyBeq_eq (kid : List Nat) (l : List (List Nat)) :
    anyBeq kid l = l.any (beqL kid) := by
  induction l with
  | nil => rfl
  | cons t ts ih => simp only [anyBeq, List.any_cons, ih]

def anyKwB (kid : List Nat) : List KwB → Bool
  | [] => false
  | q :: qs => kwListB kid q || anyKwB kid qs

theorem anyKwB_eq (kid : List Nat) (l : List KwB) :
    anyKwB kid l = l.any (kwListB kid) := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp only [anyKwB, List.any_cons, ih]

def allP {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => f x && allP f xs

theorem allP_eq {α : Type} (f : α → Bool) (l : List α) : allP f l = l.all f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [allP, List.all_cons, ih]

def keeps : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

abbrev StRec := List Nat × List Nat × List Nat × List (Nat × Nat)

def chkMove (allpq k : Nat) (s0 : Nat) (rcuts : List (CutV × Nat))
    (skws : List KwB) (targets : List (List Nat))
    (rest : List Nat) (a sa b sb z : Nat) (ka kb : Bool) : Bool :=
  frc (Nat.add (Nat.add rest.length 1) (Nat.add (bif ka then 1 else 0) (bif kb then 1 else 0))) fun klen =>
  Nat.blt (k + 1) klen ||
  !(Nat.beq (Nat.lor s0 (Nat.lor (bif ka then sa else 0) (bif kb then sb else 0))) allpq) ||
  anyC2 k a b z ka kb rcuts ||
  fL (kidN rest a b z ka kb) fun kid =>
    anyBeq kid targets ||
    (Nat.beq klen (k + 1) && anyKwB kid skws)

def stateOK (n T qmask allpq fullVal bound k : Nat) (PB : List (Nat × Nat))
    (sautos : List (List (Bool × Nat × Nat)))
    (cuts : List CutV) (kwsB : List KwB) (prev : List StRec) (st : StRec) : Bool :=
  let ws := st.1
  !(mem1 T ws) && ws.all (fun x => Nat.blt x bound) && nodupNat ws &&
  fCutVs (st.2.1.filterMap (fun ci => nthL cuts ci)) fun scuts =>
  fKwBs (st.2.2.1.filterMap (fun ki => nthL kwsB ki)) fun skws =>
  fLL (st.2.2.2.filterMap (fun (ai, ni) =>
    match nthL sautos ai, nthL prev ni with
    | some g, some tgt => some (mapS g tgt.1)
    | _, _ => none)) fun targets =>
  fPairs (mapSep n qmask PB ws) fun wsp =>
  allP (fun ((a, sa), (b, sb), restp) =>
    fL (restp.map Prod.fst) fun rest =>
    frc (orSnd restp) fun sr =>
    fRCutVs (scuts.filterMap fun c =>
      bif rest.all (av c.1 c.2.2.2) then frc (sumc c.1 rest) fun sc => some (c, sc) else none) fun rcuts =>
    [0, 1].all fun o =>
      frc (nb o a b) fun z =>
        Nat.beq z 0 || Nat.beq z fullVal || mem1 z ws ||
        frc (sepPack n qmask PB z) fun sz =>
        frc (Nat.lor sr sz) fun s0 =>
          !(Nat.beq (Nat.lor s0 (Nat.lor sa sb)) allpq) ||
          keeps.all fun (ka, kb) =>
            chkMove allpq k s0 rcuts skws targets rest a sa b sb z ka kb) (pairs wsp)

def levelOK (n T qmask allpq fullVal bound k : Nat) (PB : List (Nat × Nat))
    (sautos : List (List (Bool × Nat × Nat)))
    (cuts : List CutV) (kwsB : List KwB) (prev : List StRec) (curr : List StRec) : Bool :=
  curr.all (stateOK n T qmask allpq fullVal bound k PB sautos cuts kwsB prev)

def LevelN (n T k : Nat) (L : List (List Nat)) : Prop :=
  ∀ ws ∈ L, Impossible (W n T) k (ws.map (W n)).toFinset

theorem enum_step {n : Nat} {T : Sig n} {cap : Nat} {ws : List (Sig n)} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, (d = 0 ∨ d = 1) → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))).length ≤ cap →
      Impossible T (cap - 1) (bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop _ =>
    exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd _ _ hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      have erase_fin : ∀ {l : List (Sig n)}, l.Nodup → ∀ x, (l.erase x).toFinset = l.toFinset.erase x := by
        intro l hl x; ext y; simp [hl.mem_erase_iff]
      rw [show rest = (ws.erase a).erase b from rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U :=
      kept_erase_fin a b U rest (by rw [er, he, erase_insert_two])
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => hn.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (bin d a b :: kept ka a (kept kb b rest)).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (bin d a b :: kept ka a (kept kb b rest)).toFinset = insert (bin d a b) U := by simp [ke]
    have sc := live_size tail
    have len : (bin d a b :: kept ka a (kept kb b rest)).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

theorem stateOK_sound {n T qmask allpq fullVal bound k : Nat} {PB : List (Nat × Nat)}
    {sautos : List (List (Bool × Nat × Nat))}
    {cuts : List CutV} {kwsB : List KwB} {prev : List StRec} {st : StRec}
    (hqm : qmask = Nat.xor (fullN n) T) (hallpq : allpq = allPQ n qmask PB 0)
    (hfv : fullVal = fullN n) (hbd : bound = 2 ^ n)
    (hTlt : T < 2 ^ n)
    (hPB : ∀ x ∈ PB, x.1 < n ∧ T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1)
    (hA : ∀ g ∈ sautos, ∃ perm, autoChk n T perm = true ∧ sAutoMatch n perm g = true)
    (hC : ∀ c ∈ cuts, CutP n T c)
    (hK : ∀ qb ∈ kwsB, ∃ q, kwOKn n T q = true ∧ qb = kwToB q)
    (hPrev : LevelN n T k (prev.map Prod.fst))
    (hok : stateOK n T qmask allpq fullVal bound k PB sautos cuts kwsB prev st = true) :
    Impossible (W n T) (k + 1) (st.1.map (W n)).toFinset := by
  subst hallpq hfv hbd
  simp only [stateOK, fCutVs_eq, fKwBs_eq, fLL_eq, fPairs_eq, mapSep_eq, allP_eq,
    Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hok
  obtain ⟨⟨⟨hnoT, hlt⟩, hndNat⟩, hpairs⟩ := hok
  have hqlt : qmask < 2 ^ n := by
    rw [hqm]; exact Nat.xor_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos) hTlt
  have hlt' : ∀ x ∈ st.1, x < 2 ^ n := fun x hx => Nat.blt_eq.mp (hlt x hx)
  have hnd : (st.1.map (W n)).Nodup := nodupNat_ok hlt' hndNat
  have hout : W n T ∉ st.1.map (W n) := by
    intro hm
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp hm
    have := W_inj (hlt' x hx) hTlt heq
    subst this
    have hmem : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
    rw [hmem] at hnoT; exact Bool.noConfusion hnoT
  apply enum_step hnd hout
  intro wa hwa wb hwb d hd ka kb hne hfresh hprop hlen
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hwa
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hwb
  have hab : a ≠ b := fun e => hne (congrArg (W n) e)
  let wsp := st.1.map fun w => (w, sepPack n qmask PB w)
  have ha_p : (a, sepPack n qmask PB a) ∈ wsp := List.mem_map_of_mem ha
  have hb_p : (b, sepPack n qmask PB b) ∈ wsp := List.mem_map_of_mem hb
  have hab_p : (a, sepPack n qmask PB a) ≠ (b, sepPack n qmask PB b) := fun e => hab (congrArg Prod.fst e)
  obtain ⟨p, hp, hpermP, horP⟩ := pairs_ok ha_p hb_p hab_p
  have hpair_ok := hpairs p hp
  rcases p with ⟨⟨x, sx⟩, ⟨y, sy⟩, restp⟩
  simp only at hpermP horP hpair_ok
  have hwsp_snd : ∀ u ∈ wsp, u.2 = sepPack n qmask PB u.1 := by
    intro u hu; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu; rfl
  have hsx : sx = sepPack n qmask PB x := hwsp_snd (x, sx) (hpermP.subset (by simp))
  have hsy : sy = sepPack n qmask PB y := hwsp_snd (y, sy) (hpermP.subset (by simp))
  have hrestp_snd : ∀ u ∈ restp, u.2 = sepPack n qmask PB u.1 := fun u hu => hwsp_snd u (hpermP.subset (by simp [hu]))
  let rest := restp.map Prod.fst
  have hperm : (x :: y :: rest).Perm st.1 := by
    have hm := hpermP.map Prod.fst
    have hw : wsp.map Prod.fst = st.1 := by simp [wsp, List.map_map, Function.comp_def]
    simpa only [List.map_cons, hw] using hm
  have hor : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    rcases horP with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨congrArg Prod.fst e1, congrArg Prod.fst e2⟩
    · exact Or.inr ⟨congrArg Prod.fst e1, congrArg Prod.fst e2⟩
  let ka' := if x = a then ka else kb
  let kb' := if x = a then kb else ka
  have hbin_eq : bin d (W n a) (W n b) = W n (nb d x y) := by
    rw [W_nb]
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact bin_comm d (W n y) (W n x)
  have hrest_eq : ((st.1.map (W n)).erase (W n a)).erase (W n b) |>.Perm (rest.map (W n)) := by
    have hpm : (W n x :: W n y :: rest.map (W n)).Perm (st.1.map (W n)) := by
      simpa using hperm.map (W n)
    rcases hor with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · subst hxa hyb
      have p1 := hpm.symm.erase (W n x)
      simp only [List.erase_cons_head] at p1
      have p2 := p1.erase (W n y)
      simp only [List.erase_cons_head] at p2
      exact p2
    · subst hxb hya
      have p0 : (W n y :: W n x :: rest.map (W n)).Perm (st.1.map (W n)) :=
        (List.Perm.swap (W n x) (W n y) _).trans hpm
      have p1 := p0.symm.erase (W n y)
      simp only [List.erase_cons_head] at p1
      have p2 := p1.erase (W n x)
      simp only [List.erase_cons_head] at p2
      exact p2
  have hkid_perm : (bin d (W n a) (W n b) :: kept ka (W n a) (kept kb (W n b) (((st.1.map (W n)).erase (W n a)).erase (W n b)))).Perm
      (kidW n rest x y (nb d x y) ka' kb') := by
    rw [hbin_eq]
    apply List.Perm.cons
    rcases hor with ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · subst hxa hyb
      simp only [ka', kb', ↓reduceIte]
      cases ka <;> cases kb <;> simp only [kept]
      · exact hrest_eq
      · exact hrest_eq.cons _
      · exact hrest_eq.cons _
      · exact (hrest_eq.cons _).cons _
    · subst hxb hya
      have hxy : x ≠ y := Ne.symm hab
      simp only [ka', kb', hxy, ↓reduceIte]
      cases ka <;> cases kb <;> simp only [kept]
      · exact hrest_eq
      · exact hrest_eq.cons _
      · exact hrest_eq.cons _
      · exact (List.Perm.swap _ _ _).trans ((hrest_eq.cons _).cons _)
  have hkid_fin : (bin d (W n a) (W n b) :: kept ka (W n a) (kept kb (W n b) (((st.1.map (W n)).erase (W n a)).erase (W n b)))).toFinset =
      (kidW n rest x y (nb d x y) ka' kb').toFinset := by
    ext v; simp only [List.mem_toFinset, hkid_perm.mem_iff]
  rw [hkid_fin, Nat.add_sub_cancel]
  have hd_mem : d ∈ ([0, 1] : List Nat) := by rcases hd with rfl | rfl <;> simp
  rw [fL_eq, frc_eq, fRCutVs_eq] at hpair_ok
  have hstep := List.all_eq_true.mp hpair_ok d hd_mem
  rw [frc_eq] at hstep
  have hx_mem : x ∈ st.1 := hperm.subset (by simp)
  have hy_mem : y ∈ st.1 := hperm.subset (by simp)
  have hrest_sub : ∀ u ∈ rest, u ∈ st.1 := fun u hu => hperm.subset (by simp [hu])
  have hz_lt : nb d x y < 2 ^ n := nb_lt (hlt' x hx_mem) (hlt' y hy_mem)
  have hnz0 : Nat.beq (nb d x y) 0 = false := by
    cases h : Nat.beq (nb d x y) 0
    · rfl
    · exact absurd (hbin_eq.trans (congrArg (W n) (Nat.eq_of_beq_eq_true h))) hprop.1
  have hnzF : Nat.beq (nb d x y) (fullN n) = false := by
    cases h : Nat.beq (nb d x y) (fullN n)
    · rfl
    · exact absurd (hbin_eq.trans ((congrArg (W n) (Nat.eq_of_beq_eq_true h)).trans (W_full n))) hprop.2
  have hnzM : mem1 (nb d x y) st.1 = false := by
    cases h : mem1 (nb d x y) st.1
    · rfl
    · obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true heq] at hu
      exact absurd (hbin_eq ▸ List.mem_map_of_mem hu) hfresh
  simp only [hnz0, hnzF, hnzM, Bool.false_or, frc_eq] at hstep
  have hsr : orSnd restp = orPack n qmask PB rest := orSnd_eq n qmask PB restp hrestp_snd
  rw [hsr, hsx, hsy] at hstep
  rw [Bool.or_eq_true] at hstep
  rcases hstep with hkillAll | hkeeps
  · apply sepPack_sound hqm hTlt hPB
      (Nat.lor (Nat.lor (orPack n qmask PB rest) (sepPack n qmask PB (nb d x y)))
        (Nat.lor (sepPack n qmask PB x) (sepPack n qmask PB y)))
    · intro j hj
      simp only [tb_lor, Bool.or_eq_true] at hj
      rcases hj with (h1 | h2) | (h3 | h4)
      · exact orPack_sub hqlt PB rest j h1
      · exact sepPack_sub hqlt PB j h2
      · exact sepPack_sub hqlt PB j h3
      · exact sepPack_sub hqlt PB j h4
    · intro j hj
      simp only [tb_lor, Bool.or_eq_false_iff] at hj
      exact ⟨hj.1.2, fun _ => hj.2.1, fun _ => hj.2.2, orPack_false PB rest j hj.1.1⟩
    · exact hkillAll
  have hkp_mem : (ka', kb') ∈ keeps := by cases ka' <;> cases kb' <;> simp [keeps]
  have hchk := List.all_eq_true.mp hkeeps (ka', kb') hkp_mem
  unfold chkMove at hchk
  rw [frc_eq] at hchk
  have hklen_eq : Nat.add (Nat.add rest.length 1) (Nat.add (bif ka' then 1 else 0) (bif kb' then 1 else 0)) =
      (kidN rest x y (nb d x y) ka' kb').length := by
    rw [kidN_len]; cases ka' <;> cases kb' <;> simp [kidW, kept]
  have hlen_kid : (kidN rest x y (nb d x y) ka' kb').length ≤ k + 1 := by
    have h1 := hkid_perm.length_eq
    have h2 : (kidW n rest x y (nb d x y) ka' kb').length = (kidN rest x y (nb d x y) ka' kb').length := by
      rw [kidN_len]; cases ka' <;> cases kb' <;> simp [kidW, kept]
    omega
  rw [hklen_eq] at hchk
  have hnot_big : Nat.blt (k + 1) (kidN rest x y (nb d x y) ka' kb').length = false := by
    cases h : Nat.blt (k + 1) (kidN rest x y (nb d x y) ka' kb').length
    · rfl
    · have := Nat.blt_eq.mp h; omega
  simp only [hnot_big, Bool.false_or, fL_eq, anyC2_eq, anyBeq_eq, anyKwB_eq] at hchk
  have hkidW_nd : (kidW n rest x y (nb d x y) ka' kb').Nodup := by
    apply hkid_perm.nodup_iff.mp
    have hrest_nd : (((st.1.map (W n)).erase (W n a)).erase (W n b)).Nodup := (hnd.erase _).erase _
    have ha_nr : W n a ∉ ((st.1.map (W n)).erase (W n a)).erase (W n b) := fun h => hnd.not_mem_erase (List.mem_of_mem_erase h)
    have hb_nr : W n b ∉ ((st.1.map (W n)).erase (W n a)).erase (W n b) := (hnd.erase _).not_mem_erase
    have h1 := kept_nd kb (W n b) _ hrest_nd hb_nr
    have ha_nk : W n a ∉ kept kb (W n b) (((st.1.map (W n)).erase (W n a)).erase (W n b)) := by
      cases kb <;> simp [kept, ha_nr, hne]
    have h2 := kept_nd ka (W n a) _ h1 ha_nk
    refine List.nodup_cons.mpr ⟨?_, h2⟩
    intro hm
    apply hfresh
    rcases mem_kept hm with e | hm
    · rw [e]; exact hwa
    rcases mem_kept hm with e | hm
    · rw [e]; exact hwb
    exact List.mem_of_mem_erase (List.mem_of_mem_erase hm)
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hchk
  rcases hchk with ((hsep | ⟨q, hq, hcut⟩) | (⟨tgt', hpt, hnext⟩ | ⟨hsz, qb, hqb_mem, hkwB⟩))
  · apply sepPack_sound hqm hTlt hPB
      (Nat.lor (Nat.lor (orPack n qmask PB rest) (sepPack n qmask PB (nb d x y)))
        (Nat.lor (bif ka' then sepPack n qmask PB x else 0) (bif kb' then sepPack n qmask PB y else 0)))
    · intro j hj
      simp only [tb_lor, Bool.or_eq_true] at hj
      rcases hj with (h1 | h2) | (h3 | h4)
      · exact orPack_sub hqlt PB rest j h1
      · exact sepPack_sub hqlt PB j h2
      · cases hka' : ka'
        · rw [hka'] at h3; simp at h3
        · rw [hka'] at h3; exact sepPack_sub hqlt PB j h3
      · cases hkb' : kb'
        · rw [hkb'] at h4; simp at h4
        · rw [hkb'] at h4; exact sepPack_sub hqlt PB j h4
    · intro j hj
      simp only [tb_lor, Bool.or_eq_false_iff] at hj
      refine ⟨hj.1.2, ?_, ?_, orPack_false PB rest j hj.1.1⟩
      · intro hka; rw [hka] at hj; exact hj.2.1
      · intro hkb; rw [hkb] at hj; exact hj.2.2
    · exact hsep
  · simp only [List.mem_filterMap] at hq
    obtain ⟨c, ⟨ci, _, hci⟩, hcsome⟩ := hq
    cases hrav : rest.all (av c.1 c.2.2.2)
    · rw [hrav] at hcsome; simp at hcsome
    · rw [hrav] at hcsome
      simp only [Bool.cond_true, Option.some.injEq] at hcsome
      subst hcsome
      rw [nthL_eq] at hci
      exact cut2_sound (hC c (List.mem_of_getElem? hci)) hrav hkidW_nd hcut
  · simp only [List.mem_filterMap] at hpt
    obtain ⟨⟨ai, ni⟩, _, hsome⟩ := hpt
    cases hai : nthL sautos ai with
    | none => simp [hai] at hsome
    | some g =>
      cases hni : nthL prev ni with
      | none => simp [hai, hni] at hsome
      | some tgt =>
        simp only [hai, hni, Option.some.injEq] at hsome
        subst hsome
        have heq := beqL_ok hnext
        rw [nthL_eq] at hai hni
        obtain ⟨perm, hauto, hmatch⟩ := hA g (List.mem_of_getElem? hai)
        have hfin : ((mapS g tgt.1).map (W n)).toFinset = ((tgt.1.map (applyAuto perm)).map (W n)).toFinset := by
          have hp1 := (mapS_perm g tgt.1).map (W n)
          ext v
          simp only [List.mem_toFinset, hp1.mem_iff, List.mem_map]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, (sAuto_W_eq hauto hmatch u).symm⟩
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨_, ⟨u, hu, rfl⟩, sAuto_W_eq hauto hmatch u⟩
        rw [← kid_fin, heq, hfin]
        exact auto_impossible_fwd hauto (hPrev tgt.1 (List.mem_map_of_mem (List.mem_of_getElem? hni)))
  · rw [← kid_fin]
    simp only [List.mem_filterMap] at hqb_mem
    obtain ⟨ki, _, hki⟩ := hqb_mem
    rw [nthL_eq] at hki
    obtain ⟨q, hqn, rfl⟩ := hK qb (List.mem_of_getElem? hki)
    obtain ⟨hqok, hkw⟩ := kwListB_to_kwList hqn hkwB
    exact kw_sound (kidN_nodup hkidW_nd) (Nat.eq_of_beq_eq_true hsz)
      (kidN_lt (fun u hu => hlt' u (hrest_sub u hu)) (hlt' x hx_mem) (hlt' y hy_mem) hz_lt)
      q hqok hkw

theorem levelStep {n T qmask allpq fullVal bound k : Nat} {PB : List (Nat × Nat)}
    {sautos : List (List (Bool × Nat × Nat))}
    {cuts : List CutV} {kwsB : List KwB} {prev : List StRec} {curr : List StRec}
    (hqm : qmask = Nat.xor (fullN n) T) (hallpq : allpq = allPQ n qmask PB 0)
    (hfv : fullVal = fullN n) (hbd : bound = 2 ^ n)
    (hTlt : T < 2 ^ n)
    (hPB : ∀ x ∈ PB, x.1 < n ∧ T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1)
    (hA : ∀ g ∈ sautos, ∃ perm, autoChk n T perm = true ∧ sAutoMatch n perm g = true)
    (hC : ∀ c ∈ cuts, CutP n T c)
    (hK : ∀ qb ∈ kwsB, ∃ q, kwOKn n T q = true ∧ qb = kwToB q)
    (hPrev : LevelN n T k (prev.map Prod.fst))
    (hok : levelOK n T qmask allpq fullVal bound k PB sautos cuts kwsB prev curr = true) :
    LevelN n T (k + 1) (curr.map Prod.fst) := by
  intro ws hws
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hws
  exact stateOK_sound hqm hallpq hfv hbd hTlt hPB hA hC hK hPrev (List.all_eq_true.mp hok st hst)

theorem chunks_all {α : Type} (p : α → Bool) (sz : Nat) (l : List α) (m : Nat)
    (hsz : 0 < sz) (hbound : l.length ≤ m * sz)
    (h : ∀ i < m, ((l.drop (i * sz)).take sz).all p = true) : l.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
  have hq : idx / sz < m := by
    have : idx < m * sz := lt_of_lt_of_le hidx hbound
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : idx % sz < sz := Nat.mod_lt idx hsz
  have hmem : l[idx] ∈ (l.drop ((idx / sz) * sz)).take sz := by
    have h1 : idx = (idx / sz) * sz + idx % sz := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod idx sz).symm
    have hlen : idx % sz < ((l.drop ((idx / sz) * sz)).take sz).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hget : ((l.drop ((idx / sz) * sz)).take sz)[idx % sz]'hlen = l[idx] := by
      simp [List.getElem_take, List.getElem_drop, ← h1]
    rw [← hget]; exact List.getElem_mem hlen
  exact List.all_eq_true.mp (h (idx / sz) hq) _ hmem

theorem lowFromLevel {n T s : Nat} {roots : List Nat} {L : List (List Nat)}
    (hEss : essChk n T roots = true) (hLv : LevelN n T s L)
    (hMatch : ∃ ws ∈ L, (ws.map (W n)).toFinset = (roots.map (W n)).toFinset) :
    LowN n roots T (s + 1) := by
  obtain ⟨_, hprop, hess⟩ := essChk_ok hEss
  obtain ⟨ws, hws, heq⟩ := hMatch
  exact lower_impossible hprop hess (heq ▸ hLv ws hws)

theorem level_empty (n T k : Nat) : LevelN n T k (([] : List StRec).map Prod.fst) := by intro ws h; cases h

theorem level0Step {n T bound : Nat} {curr : List StRec} (hbd : bound = 2 ^ n) (hTlt : T < 2 ^ n)
    (hok : curr.all (fun st => !(mem1 T st.1) && st.1.all (fun x => Nat.blt x bound)) = true) :
    LevelN n T 0 (curr.map Prod.fst) := by
  subst hbd
  intro ws hws
  obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hws
  have h := List.all_eq_true.mp hok st hst
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  intro k hk run
  have hk0 : k = 0 := by omega
  subst hk0
  obtain ⟨heq, _⟩ := run
  have hmem : W n T ∈ (st.1.map (W n)).toFinset := heq ▸ Finset.mem_singleton_self _
  obtain ⟨x, hx, heqx⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have hxeq := W_inj (Nat.blt_eq.mp (h.2 x hx)) hTlt heqx
  subst hxeq
  have hm : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
  rw [hm] at h; exact Bool.noConfusion h.1

theorem all_PB_ok {n T : Nat} {PB : List (Nat × Nat)}
    (h : pbOK n T PB = true) :
    ∀ x ∈ PB, x.1 < n ∧ T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1 := by
  intro x hx
  have := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, Nat.blt_eq] at this
  exact ⟨this.1.1, this.1.2, Nat.eq_of_beq_eq_true this.2⟩

theorem all_sautos_ok {n T : Nat} {autos : List (List Nat)} {sautos : List (List (Bool × Nat × Nat))}
    (hlen : autos.length = sautos.length)
    (h : (List.zip autos sautos).all (fun (p, g) => autoChk n T p && sAutoMatch n p g) = true) :
    ∀ g ∈ sautos, ∃ perm, autoChk n T perm = true ∧ sAutoMatch n perm g = true := by
  intro g hg
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
  have hlt : idx < (List.zip autos sautos).length := by simp [List.length_zip, hlen, hidx]
  have hpair := List.all_eq_true.mp h _ (List.getElem_mem hlt)
  simp only [List.getElem_zip, Bool.and_eq_true] at hpair
  exact ⟨autos[idx]'(hlen.symm ▸ hidx), hpair.1, hpair.2⟩

theorem all_kwsB_ok {n T : Nat} {kws : List KwD}
    (h : kws.all (kwOKn n T) = true) :
    ∀ qb ∈ kws.map kwToB, ∃ q, kwOKn n T q = true ∧ qb = kwToB q := by
  intro qb hqb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hqb
  exact ⟨q, List.all_eq_true.mp h q hq, rfl⟩

theorem all_cuts_ok {n T : Nat} {roots : List Nat} {Z : List SliceD}
    {specs : List (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN n roots T s)
    (hB : specs.all (fun c => Nat.blt c.1 Z.length) = true) :
    ∀ c ∈ specs.map (mkCut Z), CutP n T c := by
  intro c hc
  obtain ⟨sp, hsp, rfl⟩ := List.mem_map.mp hc
  exact mkCut_ok hZ sp (Nat.blt_eq.mp (List.all_eq_true.mp hB sp hsp))

def p6_T : Nat := 0x133
def p6_PB : List (Nat × Nat) := [(0,0x1),(1,0x2),(4,0x10),(5,0x20),(8,0x100)]
def p6_roots : List Nat := [0x7,0x38,0x1c0,0x49,0x92,0x124]
def p6_autos : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8],
  [8,5,2,7,4,1,6,3,0]
]
def p6_sautos : List (List (Bool × Nat × Nat)) := [
  [(true,0,0x1ff)],
  [(true,0,0x54),(true,4,0xa0),(true,8,0x100),(false,4,0xa),(false,8,0x1)]
]
def p6_cutSpecs : List (Nat × List (Nat × Nat × Nat)) := [
]
def p6_kws : List KwD := [
  (4,2,7,5,3,1),
  (1,3,6,0,2,4),
  (5,6,2,4,3,1),
  (1,3,2,4,7,0),
  (5,7,2,4,3,0),
  (5,7,2,4,3,1),
  (5,6,2,4,3,8),
  (4,2,6,5,3,1),
  (1,3,7,0,2,4),
  (5,7,2,4,3,8)
]
def p6_L0 : List StRec := [
]
def p6_L1 : List StRec := [
]
def p6_L2 : List StRec := [
]
def p6_L3 : List StRec := [
]
def p6_L4 : List StRec := [
  ([0x38,0x49,0x127,0x1d2],[],[1,2],[]),
  ([0x38,0x92,0x127,0x1c9],[],[0,3,4],[])
]
def p6_L5 : List StRec := [
  ([0x38,0x49,0x92,0x127,0x1c0],[],[0,3,4,5],[(0,0),(0,1),(1,0)]),
  ([0x7,0x38,0x49,0x124,0x1d2],[],[1,6,7],[(0,0)]),
  ([0x7,0x38,0x92,0x124,0x1c9],[],[0,8,9],[(0,1)])
]
def p6_L6 : List StRec := [
  ([0x7,0x38,0x49,0x92,0x124,0x1c0],[],[0,8,9],[(0,0),(0,1),(0,2),(1,1)])
]

def c6_T : Nat := 0xee
def c6_PB : List (Nat × Nat) := [(1,0x2),(2,0x4),(3,0x8),(5,0x20),(6,0x40),(7,0x80)]
def c6_roots : List Nat := [0x7,0x38,0x1c0,0x49,0x92,0x124]
def c6_autos : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8],
  [0,3,6,1,4,7,2,5,8],
  [0,2,1,6,8,7,3,5,4],
  [0,6,3,2,8,5,1,7,4],
  [4,3,5,1,0,2,7,6,8],
  [4,1,7,3,0,6,5,2,8],
  [4,5,3,7,8,6,1,2,0],
  [4,7,1,5,8,2,3,6,0],
  [8,6,7,2,0,1,5,3,4],
  [8,2,5,6,0,3,7,1,4],
  [8,7,6,5,4,3,2,1,0],
  [8,5,2,7,4,1,6,3,0]
]
def c6_sautos : List (List (Bool × Nat × Nat)) := [
  [(true,0,0x1ff)],
  [(true,0,0x111),(true,2,0x88),(true,4,0x40),(false,2,0x22),(false,4,0x4)],
  [(true,0,0x1),(true,1,0x4),(true,2,0x80),(true,3,0x40),(true,4,0x100),(false,1,0x2),(false,2,0x20),(false,3,0x8),(false,4,0x10)],
  [(true,0,0xa1),(true,1,0x8),(true,4,0x100),(true,5,0x40),(false,1,0x4),(false,4,0x10),(false,5,0x2)],
  [(true,0,0x100),(true,1,0x80),(true,2,0x8),(true,3,0x20),(true,4,0x10),(false,1,0x40),(false,2,0x2),(false,3,0x4),(false,4,0x1)],
  [(true,0,0x10a),(true,1,0x40),(true,4,0x10),(true,5,0x80),(false,1,0x20),(false,4,0x1),(false,5,0x4)],
  [(true,1,0x48),(true,4,0x1b0),(false,5,0x6),(false,8,0x1)],
  [(true,2,0x20),(true,4,0x110),(true,6,0x80),(false,1,0x42),(false,3,0xc),(false,8,0x1)],
  [(true,5,0xc0),(true,8,0x100),(false,1,0x24),(false,4,0x1b)],
  [(true,1,0x84),(true,3,0x60),(true,8,0x100),(false,2,0x8),(false,4,0x11),(false,6,0x2)],
  [(true,0,0x10),(true,2,0x20),(true,4,0x40),(true,6,0x80),(true,8,0x100),(false,2,0x8),(false,4,0x4),(false,6,0x2),(false,8,0x1)],
  [(true,0,0x54),(true,4,0xa0),(true,8,0x100),(false,4,0xa),(false,8,0x1)]
]
def c6_cutSpecs : List (Nat × List (Nat × Nat × Nat)) := [
]
def c6_kws : List KwD := [
  (3,8,4,6,0,5),
  (1,8,4,2,0,5),
  (3,8,0,5,4,6),
  (5,0,8,3,4,2),
  (1,8,4,2,0,7)
]
def c6_L0 : List StRec := [
]
def c6_L1 : List StRec := [
]
def c6_L2 : List StRec := [
]
def c6_L3 : List StRec := [
  ([0x4f,0xba,0x1e4],[],[],[])
]
def c6_L4 : List StRec := [
  ([0x7,0x49,0xba,0x1e4],[],[0,1],[(0,0)])
]
def c6_L5 : List StRec := [
  ([0x7,0x38,0x49,0x92,0x1e4],[],[2,3,4],[(0,0),(4,0)])
]
def c6_L6 : List StRec := [
  ([0x7,0x38,0x49,0x92,0x124,0x1c0],[],[2,3,4],[(0,0),(2,0),(8,0)])
]

def c8_T : Nat := 0x9c63
def c8_PB : List (Nat × Nat) := [(0,0x1),(1,0x2),(5,0x20),(6,0x40),(10,0x400),(11,0x800),(12,0x1000),(15,0x8000)]
def c8_roots : List Nat := [0xf,0xf0,0xf00,0xf000,0x1111,0x2222,0x4444,0x8888]
def c8_autos : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [12,0,4,8,13,1,5,9,14,2,6,10,15,3,7,11],
  [0,12,8,4,3,15,11,7,2,14,10,6,1,13,9,5],
  [1,0,3,2,13,12,15,14,9,8,11,10,5,4,7,6],
  [5,1,13,9,4,0,12,8,7,3,15,11,6,2,14,10],
  [6,5,4,7,2,1,0,3,14,13,12,15,10,9,8,11],
  [1,5,9,13,2,6,10,14,3,7,11,15,0,4,8,12],
  [5,6,7,4,9,10,11,8,13,14,15,12,1,2,3,0],
  [10,6,2,14,9,5,1,13,8,4,0,12,11,7,3,15],
  [11,10,9,8,7,6,5,4,3,2,1,0,15,14,13,12],
  [6,10,14,2,7,11,15,3,4,8,12,0,5,9,13,1],
  [10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5],
  [11,15,3,7,8,12,0,4,9,13,1,5,10,14,2,6],
  [15,12,13,14,3,0,1,2,7,4,5,6,11,8,9,10],
  [12,15,14,13,8,11,10,9,4,7,6,5,0,3,2,1],
  [15,11,7,3,14,10,6,2,13,9,5,1,12,8,4,0]
]
def c8_sautos : List (List (Bool × Nat × Nat)) := [
  [(true,0,0xffff)],
  [(true,2,0x210),(true,3,0x8000),(true,5,0x100),(true,6,0x4000),(true,9,0x2000),(true,12,0x1000),(false,1,0x421),(false,4,0x842),(false,7,0x84),(false,10,0x8)],
  [(true,0,0x2481),(true,1,0x10),(true,5,0x4800),(true,6,0x100),(true,10,0x8000),(true,11,0x1000),(false,1,0x8),(false,5,0x240),(false,6,0x4),(false,10,0x20),(false,11,0x2)],
  [(true,1,0xa0a),(true,7,0x5000),(true,9,0xa000),(false,1,0x505),(false,7,0xa0),(false,9,0x50)],
  [(true,0,0x4812),(true,1,0x100),(true,5,0x8020),(true,6,0x1200),(true,11,0x2000),(false,1,0x80),(false,5,0x401),(false,6,0x48),(false,11,0x4)],
  [(true,2,0x1010),(true,4,0xa0a0),(true,6,0x4040),(false,2,0x404),(false,4,0xa0a),(false,6,0x101)],
  [(true,1,0x842),(true,4,0x8420),(true,7,0x4200),(true,10,0x2000),(false,2,0x84),(false,3,0x1000),(false,5,0x8),(false,6,0x100),(false,9,0x10),(false,12,0x1)],
  [(true,1,0x1110),(true,5,0xeee0),(false,11,0xe),(false,15,0x1)],
  [(true,0,0x8124),(true,1,0x1000),(true,5,0x240),(true,6,0x2000),(true,10,0x400),(true,11,0x4000),(false,1,0x800),(false,5,0x12),(false,6,0x80),(false,10,0x1),(false,11,0x8)],
  [(true,1,0x4040),(true,3,0x8080),(true,5,0x100),(true,7,0x200),(true,9,0x400),(true,11,0x800),(false,1,0x2020),(false,3,0x1010),(false,5,0x8),(false,7,0x4),(false,9,0x2),(false,11,0x1)],
  [(true,2,0x1000),(true,3,0x80),(true,6,0x840),(true,9,0x8400),(true,12,0x4000),(false,1,0x2104),(false,4,0x218),(false,7,0x20),(false,11,0x1),(false,14,0x2)],
  [(true,6,0x3300),(true,10,0xcc00),(false,6,0xcc),(false,10,0x33)],
  [(true,1,0x4208),(true,4,0x2180),(true,7,0x1000),(true,11,0x800),(true,14,0x8000),(false,2,0x400),(false,3,0x10),(false,6,0x21),(false,9,0x42),(false,12,0x4)],
  [(true,11,0x7000),(true,15,0x8000),(false,1,0x888),(false,5,0x777)],
  [(true,2,0x200),(true,4,0x500),(true,6,0x800),(true,10,0x2000),(true,12,0x5000),(true,14,0x8000),(false,2,0x80),(false,4,0x50),(false,6,0x20),(false,10,0x8),(false,12,0x5),(false,14,0x2)],
  [(true,0,0x1248),(true,5,0x2480),(true,10,0x4800),(true,15,0x8000),(false,5,0x124),(false,10,0x12),(false,15,0x1)]
]
def c8_embeds : List (Nat × Nat × Nat × List Nat × List Nat) := [
  (0,0xdd0d,7,[0xd,0xd00,0xd000,0x1101,0x4404,0x8808],[10,11,8,14,15,12,2,3,0]),
  (0,0x7077,7,[0x7,0x70,0x7000,0x1011,0x2022,0x4044],[6,5,4,2,1,0,14,13,12]),
  (0,0xb0bb,7,[0xb,0xb0,0xb000,0x1011,0x2022,0x8088],[15,12,13,3,0,1,7,4,5]),
  (0,0xbb0b,7,[0xb,0xb00,0xb000,0x1101,0x2202,0x8808],[1,0,3,13,12,15,9,8,11]),
  (0,0xeee0,7,[0xe0,0xe00,0xe000,0x2220,0x4440,0x8880],[5,6,7,9,10,11,13,14,15]),
  (0,0xddd0,7,[0xd0,0xd00,0xd000,0x1110,0x4440,0x8880],[12,15,14,8,11,10,4,7,6]),
  (0,0xeee,7,[0xe,0xe0,0xe00,0x222,0x444,0x888],[11,10,9,7,6,5,3,2,1]),
  (0,0x777,7,[0x7,0x70,0x700,0x111,0x222,0x444],[0,1,2,4,5,6,8,9,10])
]
def c8_cutSpecs : List (Nat × List (Nat × Nat × Nat)) := [
  (0,[(1,4,2)]),
  (1,[(1,5,2)]),
  (2,[]),
  (3,[]),
  (4,[(1,2,4)]),
  (5,[]),
  (0,[(1,2,4)]),
  (0,[(1,2,4),(1,1,3)]),
  (4,[]),
  (6,[]),
  (4,[(1,4,2)]),
  (5,[(1,4,2)]),
  (1,[(1,2,5)]),
  (5,[(1,1,3),(1,4,2)]),
  (5,[(1,5,0)]),
  (4,[(1,5,0),(1,2,3)]),
  (2,[(1,5,1),(1,2,4)]),
  (7,[]),
  (0,[]),
  (2,[(1,4,2),(1,1,5)]),
  (1,[(1,2,4)]),
  (3,[(1,2,4)]),
  (3,[(1,4,2)]),
  (0,[(1,1,3),(1,4,2)]),
  (7,[(1,2,3)]),
  (6,[(1,5,0)]),
  (4,[(1,2,3)]),
  (1,[])
]
def c8_kws : List KwD := [
  (12,3,13,0,4,15),
  (10,7,2,11,8,6),
  (5,2,9,6,4,1),
  (11,13,3,10,8,15),
  (6,8,2,5,4,10),
  (0,13,4,1,2,10),
  (12,3,13,0,8,6),
  (1,4,8,0,2,5),
  (11,13,3,10,4,15),
  (11,2,3,10,8,15),
  (10,3,2,11,8,15),
  (6,3,2,0,4,15),
  (0,13,4,1,2,12),
  (0,13,4,1,3,10),
  (12,3,2,0,4,15),
  (10,3,2,11,9,15),
  (0,9,8,1,2,12),
  (10,3,2,11,8,6),
  (11,2,3,10,8,6),
  (11,2,7,0,4,15),
  (0,13,2,12,4,1),
  (1,4,9,0,2,5),
  (6,9,2,5,4,10),
  (11,2,3,10,4,15),
  (0,9,2,12,4,1),
  (0,9,2,12,8,1),
  (10,4,2,11,8,6),
  (11,14,2,10,8,1),
  (12,2,9,0,4,1),
  (10,3,2,0,4,15),
  (15,4,2,11,3,6),
  (11,14,3,10,8,15),
  (11,2,3,10,9,6),
  (0,9,4,1,2,12),
  (11,2,3,0,8,15),
  (0,13,4,10,2,12),
  (5,2,3,1,8,6),
  (12,3,2,0,4,6),
  (11,2,3,0,4,15),
  (5,2,8,6,4,1),
  (10,4,2,11,8,0),
  (10,3,13,0,8,6),
  (6,8,2,5,3,10),
  (10,3,13,0,8,15),
  (1,8,9,0,2,12),
  (0,13,9,1,2,10),
  (6,8,3,10,2,11),
  (15,4,2,11,3,10),
  (1,4,2,5,9,0),
  (0,9,4,1,3,12),
  (0,9,4,1,2,5),
  (0,13,7,10,4,1),
  (11,13,2,10,8,5),
  (11,13,3,10,8,5),
  (5,2,9,0,4,1),
  (11,14,2,10,8,15),
  (5,2,13,6,4,1),
  (11,13,2,10,8,15),
  (0,13,2,12,4,15),
  (12,2,13,0,4,15)
]
def c8_L0 : List StRec := [
]
def c8_L1 : List StRec := [
]
def c8_L2 : List StRec := [
]
def c8_L3 : List StRec := [
]
def c8_L4 : List StRec := [
]
def c8_L5 : List StRec := [
  ([0xf,0x1f11,0x88f8,0xf444,0xff22],[],[],[])
]
def c8_L6 : List StRec := [
  ([0xf,0xf0,0x1f11,0x8888,0xf444,0xff22],[],[4,5],[(0,0),(5,0)]),
  ([0xf,0xf00,0x1111,0x88f8,0xf444,0xff22],[],[6,7],[(0,0)]),
  ([0xf,0xf0,0x1f11,0x8888,0xf222,0xf44f],[],[2,8],[(13,0)]),
  ([0xf,0xff0,0x1111,0x2f22,0x88f8,0xf444],[],[7,12],[(3,0)]),
  ([0xf,0xf0f,0x1111,0x2f22,0x88f8,0xf444],[],[35,36,37],[]),
  ([0xf,0xf00,0x11f1,0x2f22,0x88f8,0xf444],[],[7,14],[(3,0)]),
  ([0xf,0x1f11,0x2f22,0x88f8,0xf444],[],[5,7,36,41,42],[]),
  ([0xf,0x1111,0x1f11,0x2f22,0x88f8,0xf444],[],[7,13,36,42],[]),
  ([0xf,0x1111,0x2f22,0x88f8,0x8ff8,0xf444],[],[7,37],[]),
  ([0xf,0xf0,0x1f11,0x2f22,0x88f8,0xf444],[],[5,7,41],[(3,0)]),
  ([0xf,0xf0,0x1f11,0x3f33,0x8888,0xf444,0xf666],[],[23,38,47],[]),
  ([0xf,0xf00,0x1111,0x88f8,0xc464,0xf222],[],[],[]),
  ([0xf,0xf00,0x1111,0x88f8,0xa262,0xf444],[],[12,52,53],[]),
  ([0xf,0xf0,0x1f11,0x3622,0x8888,0xf444],[],[2],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x9c88,0xf444],[],[2,38],[]),
  ([0x3,0xf00,0x11f1,0x4444,0x8888,0xf222],[],[1,9],[]),
  ([0xf,0xf00,0x11f1,0x88f8,0xf222,0xf444],[],[3,12,57],[])
]
def c8_L7 : List StRec := [
  ([0xf,0xf0,0xf00,0x1111,0x8888,0xf222,0xf44f],[],[2,3],[(0,2),(9,1),(13,0)]),
  ([0xf,0xff,0xf00,0x11f1,0x2222,0x8888,0xf444],[0],[9,10,11],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0xf444,0xff00],[1],[2,5],[(0,0),(3,3),(13,3)]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0x9999,0xf444],[],[2,13],[(1,1),(4,3)]),
  ([0xf,0xf0,0xff0,0x1111,0x2f22,0x8888,0xf444],[],[7,12,14],[(0,3),(5,2)]),
  ([0xf,0xff,0xf00,0x1111,0x4444,0x88f8,0xf222],[],[16,17,18],[]),
  ([0xf,0xf0,0xff0,0x1f11,0x2222,0x8888,0xf444],[],[19,20,21],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x3333,0x8888,0xf444],[4],[22,23],[]),
  ([0xf,0xf0,0xf00,0x1111,0x4444,0x88ff,0xf222],[],[25,26,27,28],[(11,1),(13,2)]),
  ([0xf,0xf0,0xff,0x1f11,0x2222,0x8888,0xf444],[7],[23,29,30],[]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0xaaaa,0xf222],[],[32,33],[]),
  ([0xf,0xf0,0xf0f,0x1f11,0x2222,0x8888,0xf444],[],[2,34],[(3,4)]),
  ([0xf,0xf0,0x1f11,0x2222,0x5555,0x8888,0xf444],[],[2,5,21,38],[]),
  ([0xf,0xf0,0xf0f,0x1111,0x2f22,0x8888,0xf444],[],[14,35,39],[(0,4)]),
  ([0xf,0xf00,0xf0f,0x1111,0x4444,0x88f8,0xf222],[],[17,18],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0xaaaa,0xf444],[],[5,22],[(1,4),(4,4)]),
  ([0xf,0xf0,0xf00,0x1111,0x444f,0x88f8,0xf222],[],[25,26,28,40],[(9,5),(13,2)]),
  ([0xf,0xf00,0x1111,0x2f22,0x88f8,0xf444],[12],[7,12,36,37,42],[(0,4),(0,6),(0,7),(0,8)]),
  ([0xf,0xf0,0xf00,0x1111,0x2f22,0x88f8,0xf444],[],[7,14,37],[(0,3),(0,5),(0,9)]),
  ([0xf,0xf0,0x1f11,0x2f22,0x8888,0xf444],[12],[4,5,7,39,43],[(0,6),(0,9),(5,2)]),
  ([0xf,0xf0,0x1111,0x1f11,0x2f22,0x8888,0xf444],[],[4,7,39],[(0,7)]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0x888f,0xf444],[],[2,29],[(1,7)]),
  ([0xf,0xf0,0x1f11,0x2222,0x2f22,0x8888,0xf444],[],[4,22,45],[(3,7)]),
  ([0xf,0xf00,0x1111,0x1f11,0x4444,0x88f8,0xf222],[],[44,46],[]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0x88ff,0xf222],[],[17,28],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x3f33,0x8888,0xf444],[13],[22,30],[(0,10)]),
  ([0xf,0xf0,0x1f11,0x1ff1,0x2222,0x8888,0xf444],[],[30,48],[]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0x8ff8,0xf222],[19],[28,33,49],[]),
  ([0xf,0xf00,0x1040,0x11f1,0x2222,0x8888,0xf444],[],[9,50],[(1,11),(3,11),(9,11),(10,11)]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0xf222,0xfafa],[],[17,33],[]),
  ([0xf,0xf00,0x1111,0x88f8,0xf222,0xf444],[],[12,17,18,21],[(0,1),(3,5)]),
  ([0xf,0xf00,0x1111,0x11f1,0x4444,0x88f8,0xf222],[],[21,26],[]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0xaafa,0xf222],[],[17,24],[]),
  ([0xf,0xf0,0x11f1,0x1f11,0x2222,0x8888,0xf444],[],[21,23,51],[]),
  ([0xf,0xf0,0x1f11,0x1f1f,0x2222,0x8888,0xf444],[],[2,21,22],[]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0x9f99,0xf444],[],[2,21,22],[(4,8)]),
  ([0xf,0xf0,0x1400,0x1f11,0x2222,0x8888,0xf444],[],[2,5,21,38],[(0,13),(0,14),(1,12),(4,12)]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0xf444,0xff55],[],[2,5],[(10,15)]),
  ([0xf,0xf0,0x1f11,0x2222,0x5f55,0x8888,0xf444],[],[2,21,22],[]),
  ([0xf,0xf0,0xf00,0x11f1,0x4444,0x888f,0xf222],[],[1,25,27,54,55],[(9,9),(11,1)]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0xf444,0xff11],[24],[2,21,22],[(13,8)]),
  ([0xf,0xf0,0xf00,0x1111,0x888f,0xf222,0xf444],[],[2,57],[(5,9),(11,5),(13,0)]),
  ([0xf,0xf0,0xf00,0x1111,0x88f8,0xf222,0xf444],[],[3,12,18,57],[(0,16)])
]
def c8_L8 : List StRec := [
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x8888,0xcccc,0xf444],[2],[2,12],[(2,4),(5,3),(6,2),(10,0),(15,1)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x6666,0x8888,0xf444],[3],[9,12,15],[(1,5),(5,7),(6,6)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x4444,0x8888,0xf666],[],[9,24],[(1,8),(4,0),(8,8),(12,0)]),
  ([0xf,0xf0,0xff,0xf00,0x1111,0x2222,0x8888,0xf444],[6],[9,10,14],[(0,1),(0,9),(4,7)]),
  ([0xf,0xf0,0xff,0xf00,0x1111,0x4444,0x8888,0xf222],[],[1,16,28,31],[(0,5),(0,8),(9,4),(9,6),(12,3)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x5555,0x8888,0xf444],[],[2,9,21],[(0,12),(2,13),(3,10),(6,11)]),
  ([0xf,0xf0,0xf00,0xf0f,0x1111,0x2222,0x8888,0xf444],[],[2,9],[(0,11),(0,13),(3,14),(6,15)]),
  ([0xf,0xf0,0xf00,0x1111,0x2f22,0x8888,0xf444],[12],[4,7,12,14,39],[(0,4),(0,13),(0,17),(0,18),(0,19),(0,20),(9,16)]),
  ([0xf,0xf0,0xf00,0x1111,0x1f11,0x4444,0x8888,0xf222],[],[22,44],[(0,23),(9,21),(12,22)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x8888,0xf444,0xf44f],[10],[2,9],[(3,24),(5,26),(6,25)]),
  ([0xf,0xf00,0x1111,0x4444,0x88f8,0xf222],[14,15,16,17,18,20,21],[],[(0,14),(0,23),(0,24),(0,27),(0,29),(2,14),(2,23),(2,24),(2,27),(6,28),(8,24),(8,27),(11,24),(11,27)]),
  ([0xf,0xf0,0xf00,0x1111,0x4444,0x88f8,0xf222],[18,22],[16,21,26,31],[(0,5),(0,8),(0,16),(0,31),(8,32),(9,1),(11,30)]),
  ([0xf,0xf0,0xf00,0x1111,0x11f1,0x2222,0x8888,0xf444],[3],[9,10,21],[(0,33),(4,33)]),
  ([0xf,0xf0,0x1f11,0x2222,0x8888,0xf444],[1,2,9,10,13,23,24],[],[(0,9),(0,15),(0,21),(0,25),(0,26),(0,34),(0,35),(0,36),(0,37),(1,17),(4,17),(5,21),(5,25),(5,26),(5,34),(5,35)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x88f8,0xf444],[0,3],[9,10,12,21],[(0,18),(3,30),(4,3),(4,7),(4,33),(6,38),(9,39)]),
  ([0xf,0xf0,0xf00,0x1111,0x4444,0x888f,0xf222],[25,26],[1,2,22,28,55],[(0,8),(0,39),(9,6),(9,11),(9,19),(9,22),(11,17),(13,40)]),
  ([0xf,0xf0,0xf00,0x1111,0x11f1,0x4444,0x8888,0xf222],[18],[1,21],[(0,31),(12,20),(13,21)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x8888,0xf444,0xf4f4],[],[12,56],[(1,32),(5,34),(6,38)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x8888,0xf444,0xfccc],[12],[2,12],[(1,27),(5,35),(6,40)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x444f,0x88f8,0xf000],[],[0,26,40],[(0,16),(3,41),(5,39),(13,0)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x88f8,0xf000,0xf444],[],[3,9,12,18,57],[(0,42),(3,42),(6,12)]),
  ([0xf,0xf0,0xf00,0x1111,0x2f22,0x4444,0x88f8,0xf000],[],[0,7],[(0,18),(3,2),(5,41),(11,41),(14,18)]),
  ([0xf,0xf0,0xf00,0x1111,0x2f22,0x4444,0x888f,0xf000],[],[4,39,58,59],[(5,42),(6,10),(14,42)]),
  ([0xf,0xf0,0xf00,0x1111,0x8888,0xf222,0xf444],[9,17],[2,3,12],[(0,0),(0,30),(0,41),(0,42),(5,19),(9,0),(9,30),(9,41),(9,42),(13,19)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x444f,0x8888,0xf444],[],[2,9],[(1,31),(2,20),(5,33),(6,22)])
]
def c8_L9 : List StRec := [
  ([0xf,0xf0,0xff,0xf00,0x1111,0x2222,0x4444,0x8888,0xf000],[5],[0,1],[(0,3),(0,4),(5,3),(5,4),(6,1),(6,2),(8,1),(10,0),(15,0)]),
  ([0xf,0xf0,0xf00,0xf0f,0x1111,0x2222,0x4444,0x8888,0xf000],[],[0,2],[(0,6),(1,5),(2,5),(3,6),(8,5),(9,6),(10,5),(11,6)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x8888,0xf444],[0,1,2,3,9,10,11,17],[],[(0,3),(0,6),(0,7),(0,9),(0,12),(0,13),(0,14),(0,17),(0,18),(3,10),(4,3),(4,6),(4,7),(4,9),(4,14),(4,17),(4,18),(6,13),(9,4),(9,8),(9,11),(9,15),(9,16),(10,4),(10,8),(10,11),(10,15),(10,16)]),
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x4444,0x8888,0xf222],[5,18],[1,16,22,31],[(0,2),(1,15),(1,22),(2,23),(4,19),(8,11),(8,14),(8,19),(8,20),(8,21),(9,0),(9,1),(9,5),(9,24),(10,7)]),
  ([0xf,0xf0,0xf00,0x1111,0x11f1,0x2222,0x4444,0x8888,0xf000],[3],[1,21,31],[(0,12),(0,16),(4,16),(5,24),(6,24),(12,8),(14,8)])
]
def c8_L10 : List StRec := [
  ([0xf,0xf0,0xf00,0x1111,0x2222,0x4444,0x8888,0xf000],[2,3,5,8,9,17,18,27],[],[(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,3),(2,0),(2,2),(2,3),(2,4),(3,0),(3,3),(4,1),(4,3),(5,1),(5,2),(5,3),(5,4),(6,0),(6,1),(6,2),(6,3),(6,4),(7,3),(8,3),(9,2),(9,3),(9,4),(10,2),(10,3),(10,4),(11,0),(11,2),(11,3),(11,4),(12,0),(12,3),(13,0),(13,2),(13,3),(13,4),(14,3),(15,3)])
]

def t4_T : Nat := 0xb07c5a
def t4_PB : List (Nat × Nat) := [(1,0x2),(3,0x8),(4,0x10),(6,0x40),(10,0x400),(11,0x800),(12,0x1000),(13,0x2000),(14,0x4000),(20,0x100000),(21,0x200000),(23,0x800000)]
def t4_roots : List Nat := [0x3f,0xfc0,0x3f000,0xfc0000,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820]
def t4_autos : List (List Nat) := [
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],
  [5,3,2,1,4,0,11,9,8,7,10,6,23,21,20,19,22,18,17,15,14,13,16,12],
  [0,4,5,3,1,2,12,16,17,15,13,14,6,10,11,9,7,8,18,22,23,21,19,20],
  [2,3,5,4,1,0,14,15,17,16,13,12,20,21,23,22,19,18,8,9,11,10,7,6],
  [5,4,0,1,3,2,23,22,18,19,21,20,11,10,6,7,9,8,17,16,12,13,15,14],
  [2,1,0,4,3,5,20,19,18,22,21,23,14,13,12,16,15,17,8,7,6,10,9,11],
  [7,6,8,11,10,9,1,0,2,5,4,3,13,12,14,17,16,15,19,18,20,23,22,21],
  [9,11,8,6,10,7,3,5,2,0,4,1,21,23,20,18,22,19,15,17,14,12,16,13],
  [7,10,9,11,6,8,13,16,15,17,12,14,1,4,3,5,0,2,19,22,21,23,18,20],
  [8,11,9,10,6,7,14,17,15,16,12,13,20,23,21,22,18,19,2,5,3,4,0,1],
  [9,10,7,6,11,8,21,22,19,18,23,20,3,4,1,0,5,2,15,16,13,12,17,14],
  [8,6,7,10,11,9,20,18,19,22,23,21,14,12,13,16,17,15,2,0,1,4,5,3],
  [16,12,17,14,13,15,4,0,5,2,1,3,10,6,11,8,7,9,22,18,23,20,19,21],
  [15,14,17,12,13,16,3,2,5,0,1,4,21,20,23,18,19,22,9,8,11,6,7,10],
  [16,13,15,14,12,17,10,7,9,8,6,11,4,1,3,2,0,5,22,19,21,20,18,23],
  [17,14,15,13,12,16,11,8,9,7,6,10,23,20,21,19,18,22,5,2,3,1,0,4],
  [15,13,16,12,14,17,21,19,22,18,20,23,3,1,4,0,2,5,9,7,10,6,8,11],
  [17,12,16,13,14,15,23,18,22,19,20,21,11,6,10,7,8,9,5,0,4,1,2,3],
  [22,23,18,20,21,19,4,5,0,2,3,1,10,11,6,8,9,7,16,17,12,14,15,13],
  [19,20,18,23,21,22,1,2,0,5,3,4,13,14,12,17,15,16,7,8,6,11,9,10],
  [22,21,19,20,23,18,10,9,7,8,11,6,4,3,1,2,5,0,16,15,13,14,17,12],
  [18,20,19,21,23,22,6,8,7,9,11,10,12,14,13,15,17,16,0,2,1,3,5,4],
  [19,21,22,23,20,18,13,15,16,17,14,12,1,3,4,5,2,0,7,9,10,11,8,6],
  [18,23,22,21,20,19,12,17,16,15,14,13,6,11,10,9,8,7,0,5,4,3,2,1]
]
def t4_sautos : List (List (Bool × Nat × Nat)) := [
  [(true,0,0xffffff)],
  [(true,0,0x514),(true,1,0x40000),(true,2,0x208),(true,4,0x80000),(true,5,0x820),(true,6,0x500000),(true,8,0x200000),(true,11,0x800000),(false,1,0x20000),(false,2,0x82),(false,4,0x8000),(false,5,0x41),(false,6,0x14000),(false,8,0x2000),(false,11,0x1000)],
  [(true,0,0x240009),(true,3,0xc06030),(true,6,0x9000),(true,9,0x30000),(false,3,0x180c06),(false,6,0x240),(false,9,0x180)],
  [(true,1,0x41010),(true,2,0xc),(true,3,0x82020),(true,7,0x410000),(true,8,0x30c000),(true,9,0x820000),(false,3,0x2),(false,5,0x1),(false,9,0x800),(false,10,0x300),(false,11,0x400),(false,15,0x80),(false,17,0x40)],
  [(true,3,0x10),(true,5,0x20),(true,9,0x100000),(true,10,0xc0000),(true,11,0x200000),(true,15,0x400000),(true,17,0x800000),(false,1,0x20808),(false,2,0x3),(false,3,0x10404),(false,7,0x8200),(false,8,0x30c0),(false,9,0x4100)],
  [(true,0,0x22022),(true,1,0x10010),(true,2,0x4004),(true,10,0x40000),(true,11,0x200000),(true,12,0x880000),(true,13,0x400000),(true,14,0x100000),(false,1,0x8008),(false,2,0x1001),(false,10,0x100),(false,11,0x400),(false,12,0x880),(false,13,0x200),(false,14,0x40)],
  [(true,0,0x514000),(true,1,0x82000),(true,2,0x820000),(true,4,0x200),(true,5,0x40),(true,6,0x500),(true,7,0x80),(true,8,0x800),(false,1,0x41000),(false,2,0x208000),(false,4,0x20),(false,5,0x2),(false,6,0x14),(false,7,0x1),(false,8,0x8)],
  [(true,2,0x80080),(true,3,0x40040),(true,6,0x500500),(true,9,0x200200),(true,10,0x800800),(false,2,0x20020),(false,3,0x8008),(false,6,0x14014),(false,9,0x1001),(false,10,0x2002)],
  [(true,1,0x280000),(true,2,0x801040),(true,3,0x404100),(true,7,0xa280),(true,8,0x20800),(true,9,0x10400),(false,3,0x100000),(false,4,0x40000),(false,9,0x10),(false,10,0x20),(false,11,0xa),(false,15,0x4),(false,16,0x1)],
  [(true,2,0xc30c0),(true,7,0x618600),(true,8,0x104100),(true,10,0x820800),(false,14,0x20),(false,16,0x4),(false,17,0x18),(false,22,0x3)],
  [(true,3,0x140),(true,5,0x80),(true,7,0x800),(true,9,0x140600),(true,11,0x80000),(true,13,0x800000),(true,15,0x600000),(false,3,0x18000),(false,5,0x20000),(false,7,0x2000),(false,9,0x5018),(false,11,0x20),(false,13,0x2),(false,15,0x5)],
  [(true,1,0x30000),(true,2,0x4000),(true,4,0x200),(true,5,0xc0),(true,7,0xc00),(true,8,0x100),(true,10,0x200000),(true,11,0xc0000),(true,13,0xc00000),(true,14,0x100000),(false,1,0x3000),(false,2,0x8000),(false,16,0x4),(false,17,0x30),(false,19,0x3),(false,20,0x8)],
  [(true,3,0x800000),(true,4,0x400000),(true,9,0x2000),(true,10,0x8000),(true,11,0x5000),(true,15,0x20000),(true,16,0x10000),(false,1,0x140000),(false,2,0x200410),(false,3,0x80820),(false,7,0x145),(false,8,0x208),(false,9,0x82)],
  [(true,3,0xc0000),(true,5,0x400000),(true,7,0x100000),(true,9,0xa03000),(true,11,0x10000),(true,13,0x4000),(true,15,0x28000),(false,3,0x28),(false,5,0x4),(false,7,0x10),(false,9,0xa03),(false,11,0x100),(false,13,0x400),(false,15,0xc0)],
  [(true,0,0x880880),(true,1,0x200200),(true,4,0x400400),(true,8,0x1000),(true,11,0x4000),(true,12,0x22000),(true,13,0x8000),(true,16,0x10000),(false,1,0x100100),(false,4,0x40040),(false,8,0x10),(false,11,0x8),(false,12,0x22),(false,13,0x4),(false,16,0x1)],
  [(true,1,0x300),(true,2,0x40000),(true,4,0x80000),(true,5,0x400800),(true,7,0x300000),(true,8,0x1000),(true,10,0x2000),(true,11,0x810000),(true,13,0xc000),(true,17,0x20000),(false,1,0x400),(false,2,0x80),(false,4,0x40),(false,13,0x20),(false,17,0xc),(false,19,0x10),(false,20,0x2),(false,22,0x1)],
  [(true,9,0x41000),(true,10,0x104000),(true,12,0x8a2000),(true,14,0x410000),(true,15,0x208000),(false,9,0x208),(false,10,0x410),(false,12,0x8a2),(false,14,0x104),(false,15,0x41)],
  [(true,10,0x38e000),(true,11,0x41000),(true,14,0x410000),(true,17,0x820000),(false,1,0x800),(false,4,0x400),(false,7,0x40),(false,8,0x380),(false,13,0x20),(false,16,0x10),(false,19,0x1),(false,20,0xe)],
  [(true,14,0x80000),(true,16,0x40000),(true,17,0x300000),(true,22,0xc00000),(false,2,0x30c30),(false,7,0xc30c),(false,8,0x1041),(false,10,0x2082)],
  [(true,1,0x6000),(true,2,0x20000),(true,16,0x40000),(true,17,0x600000),(true,19,0x180000),(true,20,0x800000),(false,1,0x18000),(false,2,0x1000),(false,4,0x20),(false,5,0x6),(false,7,0x18),(false,8,0x1),(false,10,0x800),(false,11,0x180),(false,13,0x600),(false,14,0x40)],
  [(true,1,0x800),(true,2,0x200),(true,4,0x400),(true,13,0x40000),(true,17,0x180000),(true,19,0x800000),(true,20,0x200000),(true,22,0x400000),(false,1,0x180),(false,2,0x10000),(false,4,0x8000),(false,5,0x20040),(false,7,0x6000),(false,8,0x10),(false,10,0x8),(false,11,0x1020),(false,13,0x6),(false,17,0x1)],
  [(true,0,0x9240),(true,1,0x24900),(true,17,0x480000),(true,18,0x240000),(true,19,0x900000),(false,1,0x12480),(false,17,0x24),(false,18,0x9),(false,19,0x12)],
  [(true,1,0x1000),(true,4,0x4000),(true,7,0x2000),(true,8,0x38000),(true,13,0x40000),(true,16,0x100000),(true,19,0x80000),(true,20,0xe00000),(false,10,0xe38),(false,11,0x82),(false,14,0x104),(false,17,0x41)],
  [(true,2,0x2000),(true,4,0x4000),(true,6,0x9000),(true,8,0x10000),(true,10,0x20000),(true,14,0x80000),(true,16,0x100000),(true,18,0x240000),(true,20,0x400000),(true,22,0x800000),(false,2,0x800),(false,4,0x400),(false,6,0x240),(false,8,0x100),(false,10,0x80),(false,14,0x20),(false,16,0x10),(false,18,0x9),(false,20,0x4),(false,22,0x2)]
]
def t4_embeds : List (Nat × Nat × Nat × List Nat × List Nat) := [
  (1,0x75d75d,11,[0x1d,0x740,0x1d000,0x740000,0x41041,0x104104,0x208208,0x410410],[3,4,0,2,9,10,6,8,15,16,12,14,21,22,18,20]),
  (1,0xdb6db6,11,[0x36,0xd80,0x36000,0xd80000,0x82082,0x104104,0x410410,0x820820],[1,4,5,2,7,10,11,8,19,22,23,20,13,16,17,14]),
  (1,0xaebaeb,11,[0x2b,0xac0,0x2b000,0xac0000,0x41041,0x82082,0x208208,0x820820],[3,1,0,5,15,13,12,17,9,7,6,11,21,19,18,23]),
  (7,0x134d3,7,[0x13,0x4c0,0x13000,0x1041,0x2082,0x10410],[0,1,4,6,7,10,12,13,16]),
  (6,0x3df7d,9,[0x3d,0xf40,0x3d000,0x1041,0x4104,0x8208,0x10410,0x20820],[4,0,3,2,5,16,12,15,14,17,10,6,9,8,11]),
  (6,0x2fbef,9,[0x2f,0xbc0,0x2f000,0x1041,0x2082,0x4104,0x8208,0x20820],[1,0,3,5,2,7,6,9,11,8,13,12,15,17,14]),
  (3,0xffffc0,10,[0xfc0,0x3f000,0xfc0000,0x41040,0x82080,0x104100,0x208200,0x410400,0x820800],[6,11,8,10,7,9,12,17,14,16,13,15,18,23,20,22,19,21]),
  (6,0x7c07df,9,[0x1f,0x7c0,0x7c0000,0x40041,0x80082,0x100104,0x200208,0x400410],[10,9,6,8,7,22,21,18,20,19,4,3,0,2,1]),
  (7,0xe00e38,7,[0x38,0xe00,0xe00000,0x200208,0x400410,0x800820],[5,3,4,11,9,10,23,21,22]),
  (6,0xbc0bef,9,[0x2f,0xbc0,0xbc0000,0x40041,0x80082,0x100104,0x200208,0x800820],[3,5,1,0,2,9,11,7,6,8,21,23,19,18,20]),
  (6,0x7df7c0,9,[0x7c0,0x1f000,0x7c0000,0x41040,0x82080,0x104100,0x208200,0x410400],[6,8,10,9,7,18,20,22,21,19,12,14,16,15,13]),
  (7,0x965940,7,[0x940,0x25000,0x940000,0x41040,0x104100,0x820800],[8,11,6,14,17,12,20,23,18]),
  (7,0x38e00e,7,[0xe,0xe000,0x380000,0x82002,0x104004,0x208008],[2,3,1,14,15,13,20,21,19]),
  (3,0xfff03f,10,[0x3f,0x3f000,0xfc0000,0x41001,0x82002,0x104004,0x208008,0x410010,0x820020],[1,3,2,4,0,5,13,15,14,16,12,17,19,21,20,22,18,23]),
  (6,0xdc0df7,9,[0x37,0xdc0,0xdc0000,0x40041,0x80082,0x100104,0x400410,0x800820],[4,5,1,2,0,22,23,19,20,18,10,11,7,8,6]),
  (6,0xf7d03d,9,[0x3d,0x3d000,0xf40000,0x41001,0x104004,0x208008,0x410010,0x820020],[3,2,4,0,5,15,14,16,12,17,21,20,22,18,23]),
  (4,0x6db6db,9,[0x1b,0x6c0,0x1b000,0x6c0000,0x41041,0x82082,0x208208,0x410410],[21,18,22,19,9,6,10,7,15,12,16,13,3,0,4,1]),
  (6,0xefbec0,9,[0xec0,0x3b000,0xec0000,0x41040,0x82080,0x208200,0x410400,0x820800],[12,17,13,15,16,18,23,19,21,22,6,11,7,9,10]),
  (4,0xd75d75,9,[0x35,0xd40,0x35000,0xd40000,0x41041,0x104104,0x410410,0x820820],[4,2,0,5,16,14,12,17,22,20,18,23,10,8,6,11]),
  (3,0xfc0fff,10,[0x3f,0xfc0,0xfc0000,0x40041,0x80082,0x100104,0x200208,0x400410,0x800820],[4,3,5,1,0,2,10,9,11,7,6,8,22,21,23,19,18,20])
]
def t4_cutSpecs : List (Nat × List (Nat × Nat × Nat)) := [
  (0,[(1,2,3),(1,2,1),(1,3,7),(1,1,5)]),
  (1,[(1,0,2),(1,0,1),(1,2,7),(1,1,5)]),
  (0,[(1,2,3),(1,2,1),(1,3,7),(1,1,6)]),
  (0,[(1,1,2),(1,1,0),(1,2,6),(1,3,4)]),
  (0,[(1,1,2),(1,1,0),(1,2,6)]),
  (1,[(1,2,3),(1,2,0),(1,3,6)]),
  (0,[(1,1,2),(1,1,0),(1,3,4)]),
  (0,[(1,1,2),(1,1,0)]),
  (1,[(1,2,3),(1,2,0)]),
  (2,[(1,1,3),(1,1,2),(1,3,4),(1,2,7)]),
  (1,[(1,2,3),(1,2,0),(1,3,4)]),
  (2,[(1,2,0),(1,2,1),(1,3,5)]),
  (2,[(1,2,0),(1,2,1)]),
  (2,[(1,3,0),(1,3,1)]),
  (1,[(1,1,2),(1,1,5),(1,2,6)]),
  (1,[(1,2,1),(1,2,7),(1,1,5)]),
  (0,[(1,2,0),(1,2,6)]),
  (1,[(1,2,1),(1,2,6),(1,1,5)]),
  (2,[(1,3,2),(1,3,5),(1,2,7)]),
  (1,[(1,2,1),(1,2,6),(1,1,4)]),
  (2,[(1,3,2),(1,3,5),(1,2,6)]),
  (0,[(1,2,0),(1,2,7)]),
  (0,[(1,3,1),(1,3,7)]),
  (2,[(1,1,2),(1,3,4),(1,0,8)]),
  (0,[(1,1,2),(1,1,5),(1,2,7),(1,3,4)]),
  (2,[(1,1,2),(1,3,4)]),
  (2,[(1,3,2),(1,3,5),(1,2,7),(1,0,8)]),
  (1,[(1,3,2),(1,3,4),(1,2,7),(1,0,8)]),
  (0,[(1,3,2),(1,0,8)]),
  (1,[(1,3,2),(1,3,4),(1,2,7)]),
  (0,[(1,3,2)]),
  (2,[(1,3,2),(1,3,5),(1,2,7),(1,2,6)]),
  (1,[(1,3,0),(1,3,6),(1,0,5)]),
  (2,[(1,3,0)]),
  (1,[(1,3,0),(1,3,6)]),
  (1,[(1,1,2),(1,1,5),(1,2,7),(1,3,4),(1,3,6)]),
  (2,[(1,2,3),(1,2,6),(1,3,5),(1,0,7)]),
  (0,[(1,2,1),(1,1,5),(1,3,4),(1,0,8)]),
  (2,[(1,2,1),(1,2,7),(1,3,4),(1,0,8)]),
  (0,[(1,2,1),(1,1,5),(1,3,4)]),
  (2,[(1,2,1),(1,2,7),(1,3,4)]),
  (2,[(1,2,1),(1,2,7),(1,3,4),(1,8,10)]),
  (0,[(1,2,1),(1,1,5),(1,3,4),(1,8,10)]),
  (2,[(1,3,2),(1,3,4),(1,2,7),(1,1,8)]),
  (0,[(1,3,2),(1,3,4),(1,1,5),(1,1,8)]),
  (1,[(1,3,2),(1,2,7),(1,1,5),(1,1,8)]),
  (2,[(1,3,2),(1,3,5),(1,2,6),(1,0,8)]),
  (1,[(1,3,2),(1,3,4),(1,0,8)]),
  (0,[(1,3,2),(1,2,6),(1,0,8)]),
  (2,[(1,2,1),(1,1,5),(1,3,4)]),
  (0,[(1,2,1),(1,2,7),(1,3,4)]),
  (1,[(1,3,2),(1,3,4),(1,1,8)]),
  (2,[(1,3,2),(1,3,5),(1,2,6),(1,1,8)]),
  (0,[(1,3,2),(1,2,6),(1,1,8)]),
  (1,[(1,3,2),(1,3,4)]),
  (0,[(1,3,2),(1,2,6)]),
  (1,[(1,3,0),(1,3,6),(1,0,7)]),
  (0,[(1,3,0),(1,3,7)]),
  (0,[(1,2,0),(1,2,6),(1,3,7),(1,3,4)]),
  (1,[(1,3,0),(1,3,6),(1,1,4)]),
  (0,[(1,2,0),(1,2,6),(1,3,4)]),
  (2,[(1,2,0),(1,2,6),(1,3,4)]),
  (2,[(1,1,2),(1,2,3)]),
  (1,[(1,2,1),(1,2,7),(1,3,4),(1,0,8)]),
  (2,[(1,2,1),(1,2,7),(1,3,5),(1,0,8)]),
  (2,[(1,1,0),(1,1,6),(1,3,4),(1,2,7)]),
  (1,[(1,0,1),(1,0,7),(1,3,4),(1,1,2)]),
  (0,[(1,1,0),(1,1,6),(1,3,4)]),
  (1,[(1,1,0),(1,2,7)]),
  (2,[(1,3,0),(1,2,7),(1,8,1)]),
  (1,[(1,2,0)]),
  (2,[(1,3,0),(1,3,5),(1,2,7),(1,8,10)]),
  (1,[(1,3,0),(1,3,4),(1,2,7),(1,8,10)]),
  (0,[(1,3,0),(1,8,2)]),
  (0,[(1,3,1),(1,3,7),(1,0,5)]),
  (1,[(1,2,0),(1,3,4)]),
  (2,[(1,2,0),(1,2,6),(1,3,5)]),
  (1,[(1,2,1),(1,2,7),(1,1,3)]),
  (1,[(1,2,0),(1,3,4),(1,1,8)]),
  (2,[(1,2,0),(1,2,6),(1,3,5),(1,1,8)]),
  (1,[(1,2,0),(1,3,4),(1,8,7)]),
  (2,[(1,2,0),(1,2,6),(1,3,5),(1,8,7)]),
  (2,[(1,2,0),(1,2,6),(1,3,5),(1,8,10)]),
  (1,[(1,2,0),(1,3,4),(1,8,9)]),
  (2,[(1,2,0),(1,1,8),(1,3,5)]),
  (1,[(1,3,0),(1,3,6),(1,1,8)]),
  (0,[(1,3,0),(1,3,7),(1,1,8)]),
  (2,[(1,3,0),(1,1,8)]),
  (1,[(1,2,0),(1,2,6),(1,3,4)]),
  (2,[(1,2,0),(1,3,5)]),
  (1,[(1,2,1),(1,2,6),(1,1,3)]),
  (1,[(1,2,0),(1,2,6),(1,3,4),(1,8,7)]),
  (2,[(1,2,0),(1,3,5),(1,8,7)]),
  (0,[(1,2,0),(1,2,7),(1,3,4)]),
  (2,[(1,2,0),(1,3,4)]),
  (2,[(1,1,2),(1,1,5),(1,2,3)]),
  (1,[(1,2,0),(1,2,6)]),
  (0,[(1,3,0),(1,3,7),(1,2,8)]),
  (2,[(1,3,0),(1,2,8)]),
  (1,[(1,3,0),(1,3,6),(1,2,8)]),
  (2,[(1,3,2),(1,3,5)]),
  (1,[(1,3,2),(1,3,4),(1,6,8)]),
  (0,[(1,3,2),(1,7,8)]),
  (2,[(1,1,0),(1,1,5),(1,1,6),(1,3,4),(1,2,7)]),
  (0,[(1,2,0),(1,2,7),(1,2,6),(1,3,4)]),
  (1,[(1,3,0),(1,3,4),(1,3,6)]),
  (2,[(1,0,1),(1,0,7)]),
  (2,[(1,0,1),(1,0,4),(1,3,5)]),
  (2,[(1,0,1),(1,0,7),(1,2,6),(1,3,5)]),
  (2,[(1,0,1),(1,0,7),(1,5,3)]),
  (1,[(1,0,1)]),
  (2,[(1,1,0),(1,2,6),(1,3,4),(1,2,7)]),
  (0,[(1,2,0),(1,1,6),(1,3,4)]),
  (0,[(1,2,0),(1,3,7),(1,3,4)]),
  (2,[(1,3,2),(1,1,5)]),
  (1,[(1,2,0),(1,2,7),(1,3,4)]),
  (2,[(1,2,0),(1,2,7),(1,3,5)]),
  (1,[(1,1,2),(1,2,3)]),
  (0,[(1,2,0)]),
  (2,[(1,2,0),(1,2,7),(1,3,5),(1,8,10)]),
  (1,[(1,2,0),(1,2,7),(1,3,4),(1,8,10)]),
  (2,[(1,1,0),(1,2,7),(1,3,4)]),
  (0,[(1,2,0),(1,3,4)]),
  (2,[(1,3,2)]),
  (2,[(1,2,0),(1,2,7),(1,3,4)]),
  (1,[(1,0,1),(1,0,5),(1,1,2),(1,3,4)]),
  (2,[(1,1,2),(1,1,6),(1,2,3)]),
  (2,[(1,1,0),(1,3,4),(1,2,7)]),
  (0,[(1,1,0),(1,1,5),(1,3,4)]),
  (1,[(1,1,0),(1,1,5),(1,2,7)]),
  (0,[(1,2,0),(1,3,4),(1,1,5),(1,8,10)]),
  (2,[(1,2,0),(1,2,7),(1,3,4),(1,8,1)]),
  (0,[(1,2,0),(1,3,4),(1,1,5)]),
  (1,[(1,2,0),(1,2,7)]),
  (1,[(1,2,1),(1,3,4),(1,8,9)]),
  (2,[(1,2,1),(1,2,6),(1,3,5),(1,8,10)]),
  (0,[(1,2,1),(1,2,6),(1,8,3)]),
  (2,[(1,3,2),(1,0,7)]),
  (0,[(1,3,2),(1,3,7)]),
  (1,[(1,3,2),(1,3,6)]),
  (2,[(1,0,1)]),
  (2,[(1,0,1),(1,3,5)]),
  (2,[(1,0,1),(1,3,5),(1,2,6)]),
  (0,[(1,0,1)]),
  (1,[(1,0,1),(1,8,2)]),
  (0,[(1,0,1),(1,8,2)]),
  (2,[(1,0,1),(1,8,2)]),
  (1,[(1,2,0),(1,8,1),(1,6,3)]),
  (0,[(1,2,0),(1,8,1),(1,7,3)]),
  (1,[(1,0,2),(1,8,7)]),
  (0,[(1,0,2)]),
  (2,[(1,0,2),(1,8,7)]),
  (1,[(1,0,1),(1,8,5),(1,3,6)]),
  (0,[(1,0,1),(1,8,5),(1,3,7)]),
  (1,[(1,0,1),(1,3,4)]),
  (0,[(1,0,1),(1,1,3)]),
  (1,[(1,0,1),(1,1,2),(1,3,4)]),
  (2,[(1,0,2),(1,2,3)]),
  (1,[(1,1,0),(1,2,7),(1,8,9),(1,3,4)]),
  (2,[(1,1,0),(1,2,7),(1,8,9),(1,3,5)]),
  (1,[(1,0,1),(1,8,2),(1,3,4)]),
  (2,[(1,0,1),(1,2,6),(1,8,9),(1,3,5)]),
  (0,[(1,0,2),(1,3,7),(1,8,9)]),
  (2,[(1,0,2),(1,8,3)]),
  (1,[(1,0,2),(1,3,6),(1,8,9)]),
  (0,[(1,0,1),(1,2,6)]),
  (2,[(1,0,1),(1,3,5),(1,2,6),(1,2,7)]),
  (2,[(1,0,1),(1,3,5),(1,2,7)]),
  (1,[(1,0,1),(1,3,4),(1,2,7)]),
  (2,[(1,1,0),(1,2,7)]),
  (2,[(1,1,0),(1,3,4),(1,3,5)]),
  (1,[(1,0,1),(1,3,6)]),
  (0,[(1,0,1),(1,3,7)]),
  (0,[(1,2,0),(1,2,3)]),
  (1,[(1,0,1),(1,3,6),(1,8,9)]),
  (0,[(1,0,1),(1,3,7),(1,8,9)]),
  (1,[]),
  (1,[(1,3,6)]),
  (1,[(1,3,6),(1,1,4)]),
  (1,[(1,2,7),(1,3,6),(1,3,4)]),
  (2,[(1,2,7),(1,1,6),(1,3,5)]),
  (0,[(1,1,6),(1,3,7)]),
  (2,[(1,1,5),(1,0,4)]),
  (1,[(1,0,7),(1,3,6),(1,3,4)]),
  (2,[(1,2,6),(1,0,7),(1,3,5)]),
  (0,[(1,3,7),(1,0,4)]),
  (0,[(1,3,7)]),
  (2,[(1,1,5)]),
  (1,[(1,3,6),(1,1,4),(1,0,5)]),
  (0,[(1,3,7),(1,0,5)]),
  (2,[(1,3,5),(1,0,4),(1,2,7),(1,2,6)]),
  (0,[(1,0,4),(1,2,6)]),
  (1,[(1,3,4),(1,2,6),(1,0,7)]),
  (2,[(1,3,5),(1,0,7),(1,2,6)]),
  (1,[(1,0,7),(1,3,4)]),
  (1,[(1,1,5),(1,3,4),(1,2,7),(1,3,6)]),
  (2,[(1,3,5),(1,2,7)]),
  (2,[(1,3,5),(1,2,7),(1,0,1)]),
  (0,[(1,1,5),(1,3,7)]),
  (1,[(1,1,5),(1,3,4),(1,2,7),(1,3,6),(1,0,9)]),
  (3,[]),
  (1,[(1,1,5),(1,3,4),(1,2,7),(1,3,6),(1,8,10)]),
  (4,[(1,1,4),(1,2,7)]),
  (5,[(1,1,5),(1,2,7)]),
  (2,[(1,2,6),(1,0,7),(1,3,5),(1,0,4)]),
  (6,[(1,1,6),(1,2,4)]),
  (0,[(1,2,6),(1,0,4)]),
  (0,[(1,3,4),(1,2,7),(1,1,5)]),
  (2,[(1,3,4),(1,2,7)]),
  (2,[(1,3,4),(1,2,7),(1,0,1)]),
  (1,[(1,2,6),(1,1,5),(1,2,7)]),
  (0,[(1,3,4),(1,2,7),(1,1,5),(1,0,9)]),
  (2,[(1,2,7),(1,1,6),(1,3,4),(1,0,1)]),
  (2,[(1,2,6),(1,3,4),(1,2,7),(1,0,1)]),
  (7,[(1,2,3),(1,1,5)]),
  (8,[]),
  (9,[(1,2,3),(1,1,5)]),
  (1,[(1,0,7),(1,3,4),(1,0,5)]),
  (0,[(1,2,6),(1,0,5)]),
  (0,[(1,2,6)]),
  (1,[(1,2,7),(1,3,6),(1,1,5),(1,3,10)]),
  (0,[(1,3,7),(1,1,5),(1,3,9)]),
  (0,[(1,3,7),(1,1,5),(1,3,9),(1,9,2)]),
  (2,[(1,2,7),(1,3,1)]),
  (1,[(1,0,7),(1,3,4),(1,1,2)]),
  (2,[(1,2,6),(1,0,7),(1,3,5),(1,1,9)]),
  (0,[(1,2,6),(1,1,3)]),
  (10,[(1,1,6),(1,2,4)]),
  (11,[]),
  (1,[(1,0,7),(1,3,4),(1,2,9),(0,0,10)]),
  (2,[(1,2,6),(1,0,7),(1,3,5),(1,8,10)]),
  (1,[(1,3,6),(1,1,4),(1,0,7)]),
  (2,[(1,1,5),(1,0,7)]),
  (1,[(1,1,5),(1,3,4),(1,2,7),(1,2,8),(1,3,6)]),
  (12,[]),
  (1,[(1,0,7),(1,3,4),(1,3,2)]),
  (2,[(1,2,6),(1,0,7),(1,3,5),(1,3,8)]),
  (1,[(1,3,4),(1,2,6),(1,0,5),(1,2,7)]),
  (0,[(1,2,7),(1,0,5)]),
  (1,[(1,3,4),(1,2,6),(1,0,5)]),
  (2,[(1,3,5),(1,2,6)]),
  (0,[(1,2,7),(1,0,5),(1,2,6)]),
  (1,[(1,3,4),(1,2,6),(1,0,8),(1,2,7)]),
  (2,[(1,1,5),(1,0,3)]),
  (1,[(1,3,6),(1,1,4),(1,0,8)]),
  (1,[(1,3,4),(1,2,6),(1,2,7)]),
  (0,[(1,2,7)]),
  (1,[(1,3,4),(1,2,6),(1,2,7),(1,1,9)]),
  (1,[(1,3,4),(1,2,6),(1,2,7),(1,1,10)]),
  (0,[(1,2,7),(1,1,3)]),
  (9,[(1,2,4)]),
  (2,[(1,3,5),(1,2,7),(1,2,8)]),
  (2,[(1,3,5),(1,2,7),(1,9,8)]),
  (0,[(1,3,7),(1,1,5)]),
  (1,[(1,3,6),(1,1,4),(1,1,5)]),
  (2,[(1,3,5),(1,2,7),(1,2,6)]),
  (13,[(1,2,7)]),
  (1,[(1,3,4),(1,2,6)]),
  (0,[(1,2,7),(1,2,6)]),
  (1,[(1,3,4),(1,2,6),(1,1,2)]),
  (1,[(1,3,4),(1,2,6),(1,1,9)]),
  (1,[(1,3,6),(1,3,4),(1,1,2)]),
  (14,[(1,2,4)]),
  (2,[(1,3,5),(1,2,6),(1,9,8)]),
  (2,[(1,3,5),(1,2,6),(1,2,8)]),
  (0,[(1,3,7),(1,1,6)]),
  (2,[(1,1,5),(1,1,6)]),
  (0,[(1,3,7),(1,1,8)]),
  (1,[(1,3,6),(1,1,4),(1,2,9)]),
  (2,[(1,1,5),(1,2,3)]),
  (15,[(1,2,6)]),
  (2,[]),
  (1,[(1,3,4),(1,2,7)]),
  (0,[]),
  (1,[(1,3,4),(1,2,7),(1,0,9)]),
  (2,[(1,3,5),(1,2,7),(1,0,9)]),
  (2,[(1,2,3),(1,2,1)]),
  (0,[(1,1,3),(1,0,3)]),
  (0,[(1,1,3),(1,3,2)]),
  (2,[(1,3,5),(1,2,7),(1,0,9),(1,10,8)]),
  (1,[(1,3,4),(1,2,7),(1,0,9),(1,10,8)]),
  (2,[(1,2,7),(1,3,5),(1,1,8)]),
  (0,[(1,1,2)]),
  (1,[(1,2,7),(1,3,4),(1,1,8)]),
  (0,[(1,2,3)]),
  (1,[(1,3,4),(1,2,7),(1,9,8)]),
  (1,[(1,3,6),(1,0,5)]),
  (1,[(1,3,4),(1,2,7),(1,0,5)]),
  (11,[(1,1,5)]),
  (1,[(1,3,4),(1,2,7),(1,1,2)]),
  (1,[(1,3,4),(1,2,7),(1,1,9)]),
  (2,[(1,3,5),(1,2,7),(1,2,6),(1,10,8)]),
  (2,[(1,3,5),(1,2,7),(1,2,6),(1,9,8)]),
  (1,[(1,3,6),(1,0,5),(1,0,7)]),
  (6,[(1,2,7)]),
  (2,[(1,0,7)]),
  (2,[(1,3,5),(1,2,7),(1,2,6),(1,2,8)]),
  (0,[(1,2,3),(1,0,3)]),
  (0,[(1,2,3),(1,1,3)]),
  (1,[(1,3,4),(1,2,7),(1,2,8)]),
  (1,[(1,3,6),(1,0,5),(1,0,8)]),
  (0,[(1,3,7),(1,0,5),(1,1,6)]),
  (2,[(1,1,6)]),
  (2,[(1,3,5),(1,0,7),(1,2,6),(1,2,8)]),
  (2,[(1,1,3)]),
  (0,[(1,3,7),(1,0,5),(1,1,8)]),
  (0,[(1,3,7),(1,0,5),(1,2,9)]),
  (2,[(1,2,3)]),
  (1,[(1,3,6),(1,0,5),(1,9,8)]),
  (1,[(1,3,4)]),
  (0,[(1,3,4),(1,1,5)]),
  (0,[(1,3,4),(1,1,5),(1,0,9)]),
  (1,[(1,2,7),(1,1,5),(1,0,9)]),
  (0,[(1,3,4),(1,1,5),(1,0,9),(1,10,2)]),
  (2,[(1,3,4),(1,2,7),(1,0,1),(1,10,9)]),
  (1,[(1,2,7),(1,1,5)]),
  (1,[(1,2,7),(1,1,5),(0,9,8),(1,0,10)]),
  (16,[(1,3,4)]),
  (1,[(1,1,5),(1,2,7),(0,9,8),(1,10,6)]),
  (0,[(1,3,4),(1,1,5),(0,9,2)]),
  (1,[(1,2,7),(1,1,5),(0,9,8)]),
  (2,[(1,3,4),(1,2,7),(0,1,9)]),
  (1,[(1,2,7),(1,1,5),(0,9,8),(1,10,3)]),
  (0,[(1,3,4),(1,1,5),(1,9,2)]),
  (1,[(1,2,7),(1,1,5),(1,9,8)]),
  (2,[(1,3,4),(1,2,7),(1,1,9)]),
  (1,[(1,3,4),(1,0,5)]),
  (0,[(1,3,4),(1,1,5),(1,1,8),(1,0,8)]),
  (2,[(1,3,4),(1,2,7),(1,2,1)]),
  (0,[(1,3,4),(1,1,5),(1,2,9)]),
  (0,[(1,3,4),(1,1,5),(1,1,8),(1,8,2)]),
  (1,[(1,1,5),(1,2,7),(1,2,8)]),
  (0,[(1,3,4),(1,1,5),(1,2,9),(1,10,8)]),
  (2,[(1,3,5),(1,2,6),(1,1,0)]),
  (1,[(1,3,4),(1,0,5),(1,1,2)]),
  (17,[(1,2,4),(1,1,5)]),
  (0,[(1,2,6),(1,0,5),(1,8,3),(0,0,10)]),
  (1,[(1,3,4),(1,0,5),(1,2,8),(0,0,10)]),
  (2,[(1,3,5),(1,2,6),(1,9,8),(0,0,10)]),
  (1,[(1,3,4),(1,0,2)]),
  (2,[(1,3,5),(1,2,6),(1,0,9)]),
  (1,[(1,3,4),(1,0,8),(1,1,8)]),
  (1,[(1,3,4),(1,0,8),(1,8,2)]),
  (0,[(1,2,6),(1,0,8)]),
  (2,[(1,3,5),(1,2,6),(1,0,9),(1,10,8)]),
  (2,[(1,3,5),(1,2,6),(1,1,9)]),
  (1,[(1,3,4),(1,1,2)]),
  (0,[(1,2,6),(1,1,8)]),
  (1,[(1,3,4),(1,1,2),(1,9,8)]),
  (2,[(1,3,5),(1,2,6),(1,1,9),(1,10,8)]),
  (0,[(1,2,6),(1,1,8),(1,9,3)]),
  (2,[(1,3,5),(1,2,6),(0,9,8)]),
  (1,[(1,2,7),(1,1,5),(0,9,8),(1,3,10)]),
  (18,[]),
  (0,[(1,3,7),(1,1,6),(0,9,8),(1,2,10)]),
  (2,[(1,2,6),(1,3,5),(0,9,8),(1,7,10)]),
  (1,[(1,3,4),(0,2,8)]),
  (0,[(1,2,6),(0,8,3)]),
  (0,[(1,2,6),(1,8,3),(0,0,9)]),
  (1,[(1,3,4),(1,2,8),(0,0,9)]),
  (1,[(1,3,4),(1,2,8)]),
  (0,[(1,2,6),(1,8,3)]),
  (1,[(1,3,6),(1,0,7)]),
  (1,[(1,2,7),(1,2,3),(1,1,5),(1,1,3)]),
  (0,[(1,2,6),(1,2,3),(1,0,5)]),
  (0,[(1,2,6),(1,2,3),(1,0,3)]),
  (0,[(1,2,6),(1,2,3)]),
  (0,[(1,2,6),(1,2,3),(1,1,3)]),
  (1,[(1,3,6),(1,0,7),(1,0,8)]),
  (2,[(1,0,7),(1,1,6)]),
  (2,[(1,0,7),(1,1,3)]),
  (0,[(1,3,7),(1,2,0)]),
  (2,[(1,0,7),(1,2,3)]),
  (10,[(1,2,7)]),
  (1,[(1,3,6),(1,0,7),(1,9,8)]),
  (2,[(1,0,3)]),
  (1,[(1,3,6),(1,0,8)]),
  (0,[(1,3,7),(1,0,8)]),
  (2,[(1,0,3),(1,1,3)]),
  (2,[(1,0,3),(1,2,3)]),
  (0,[(1,3,7),(1,2,8)]),
  (1,[(1,3,6),(1,2,8)]),
  (1,[(1,0,7)]),
  (1,[(1,3,4),(1,3,6)]),
  (2,[(1,2,6),(1,2,7),(1,3,5)]),
  (2,[(1,3,5),(1,0,4)]),
  (2,[(1,3,5)]),
  (1,[(1,3,6),(1,3,4),(1,0,7)]),
  (2,[(1,3,5),(1,0,7)]),
  (2,[(1,3,5),(1,3,4),(1,2,6),(1,2,7)]),
  (2,[(1,2,6),(1,2,7),(1,3,5),(1,3,9)]),
  (2,[(1,2,6),(1,2,7),(1,3,5),(1,3,8)]),
  (1,[(1,3,4),(1,3,6),(1,0,8)]),
  (1,[(1,3,6),(1,3,4),(1,2,7)]),
  (2,[(1,2,7),(1,3,5),(1,3,8)]),
  (2,[(1,2,7),(1,3,5),(1,3,2)]),
  (2,[(1,3,5),(1,1,6)]),
  (2,[(1,2,6),(1,3,5),(1,3,2)]),
  (2,[(1,2,6),(1,3,5),(1,3,8)]),
  (0,[(1,3,7),(1,1,3)]),
  (1,[(1,2,7),(1,2,6)]),
  (2,[(1,2,7)]),
  (2,[(1,3,4),(1,3,5)]),
  (0,[(1,3,4),(1,3,7)]),
  (1,[(1,3,6),(1,3,4)]),
  (19,[]),
  (1,[(1,0,5),(1,2,6)]),
  (0,[(1,0,5),(1,2,7)]),
  (1,[(1,3,6),(1,0,5),(1,3,9)]),
  (1,[(1,2,6),(1,0,7)]),
  (0,[(1,3,7),(1,3,1)]),
  (1,[(1,0,7),(1,3,6)]),
  (1,[(1,3,6),(1,0,7),(1,3,9)]),
  (2,[(1,0,7),(1,1,8)])
]
def t4_kws : List KwD := [
  (1,15,7,3,0,13),
  (14,18,8,4,2,6),
  (14,19,8,1,2,10),
  (14,19,8,1,15,20),
  (11,0,5,3,7,23),
  (14,0,15,20,2,3),
  (20,15,16,14,0,21),
  (3,16,15,4,0,21),
  (11,16,17,4,7,23),
  (6,15,7,12,0,21),
  (3,18,15,20,0,21),
  (14,18,15,20,8,23),
  (14,18,15,20,2,21),
  (13,0,19,6,15,1),
  (13,0,19,12,15,1),
  (13,0,15,1,19,3),
  (21,0,18,3,15,1),
  (13,0,15,1,7,4),
  (3,19,9,1,0,21),
  (1,15,19,3,0,13),
  (1,15,7,3,0,10),
  (10,0,18,3,15,1),
  (3,18,9,4,0,21),
  (12,7,0,13,15,6),
  (20,15,18,14,8,3),
  (1,9,7,3,0,13),
  (13,0,9,1,7,3),
  (13,0,5,1,7,12),
  (3,19,7,1,0,6),
  (14,0,5,20,2,12),
  (3,7,9,1,0,13),
  (6,16,0,10,7,12),
  (13,2,19,6,15,1),
  (10,0,15,6,2,4),
  (3,22,9,12,0,21),
  (13,2,19,11,15,1),
  (11,16,17,10,7,23),
  (10,0,16,6,2,4),
  (11,0,5,6,2,12),
  (11,0,5,6,7,23),
  (6,5,0,11,7,23),
  (14,7,9,20,8,13),
  (10,18,22,6,7,4),
  (3,18,9,12,0,21),
  (10,0,16,6,7,4),
  (10,5,18,12,7,4),
  (3,22,7,12,0,21),
  (14,18,5,6,15,20),
  (14,18,2,6,15,20),
  (10,0,15,1,7,4),
  (12,7,15,6,18,11),
  (1,15,7,3,0,11),
  (10,5,18,12,16,1),
  (3,18,9,1,0,21),
  (23,7,18,11,17,6),
  (3,22,16,4,0,21),
  (20,15,0,14,2,12),
  (1,15,19,11,0,13),
  (13,0,15,1,7,23),
  (14,7,15,20,8,11),
  (3,7,9,1,0,21),
  (6,15,7,12,0,13),
  (13,0,18,3,15,1),
  (4,7,16,1,0,10),
  (11,18,5,6,7,23),
  (6,15,0,10,7,12),
  (12,7,18,1,15,6),
  (10,5,22,12,7,4),
  (6,15,7,12,18,14),
  (14,18,5,20,2,12),
  (6,15,18,3,7,12),
  (12,7,5,6,0,11),
  (12,7,15,6,0,20),
  (13,0,22,6,7,4),
  (11,22,17,1,5,13),
  (12,7,15,6,0,21),
  (12,8,15,6,0,20),
  (6,16,18,10,7,12),
  (12,7,15,6,0,10),
  (20,16,18,14,2,10),
  (14,7,8,13,15,20),
  (13,8,7,14,15,20),
  (12,2,0,3,15,20),
  (20,15,7,14,2,13),
  (4,7,18,13,16,6),
  (11,16,17,10,7,4),
  (11,18,17,20,7,23),
  (3,16,15,4,0,10),
  (10,17,16,11,7,4),
  (14,18,8,1,15,20),
  (10,0,22,6,7,4),
  (12,19,18,13,15,6),
  (10,0,22,3,7,4),
  (6,22,18,10,7,12),
  (21,0,18,3,9,4),
  (6,22,18,10,7,4),
  (1,15,0,13,19,14),
  (20,17,18,14,8,4),
  (1,22,19,4,0,10),
  (20,15,18,14,2,10),
  (20,15,18,14,8,12),
  (20,15,18,14,2,13),
  (1,15,0,13,7,21),
  (23,7,18,11,5,10),
  (13,0,7,12,15,1),
  (20,15,18,14,2,21),
  (3,19,7,1,0,21),
  (10,0,15,6,7,4),
  (3,18,7,1,0,6),
  (10,5,19,14,16,1),
  (10,0,19,12,16,1),
  (10,5,19,12,16,1),
  (3,18,7,1,0,21),
  (3,22,9,4,0,21),
  (10,0,15,20,7,4),
  (3,22,15,4,0,21),
  (11,18,5,6,2,12),
  (12,2,15,6,18,11),
  (6,15,2,12,0,10),
  (11,18,5,6,7,12),
  (6,5,0,11,7,12),
  (3,18,15,1,0,21),
  (6,15,0,11,7,12),
  (6,16,0,10,7,3),
  (6,15,0,11,7,3),
  (3,18,0,12,9,23),
  (11,18,15,20,7,23),
  (11,18,15,20,5,21),
  (11,18,15,20,2,21),
  (11,18,15,20,7,12),
  (11,18,0,6,7,1),
  (10,0,16,20,7,4),
  (4,7,19,1,0,10),
  (13,2,15,1,19,11),
  (6,15,0,10,2,12),
  (13,0,15,1,7,12),
  (12,8,15,6,18,3),
  (11,18,15,6,7,12),
  (4,9,16,3,0,10),
  (4,7,22,1,0,10),
  (3,18,15,1,0,12),
  (6,5,7,12,18,3),
  (4,7,15,1,0,10),
  (6,15,2,12,0,14),
  (3,18,9,1,0,12),
  (1,15,7,4,0,13),
  (4,9,15,3,0,10),
  (4,7,18,1,0,10),
  (11,18,0,6,7,4),
  (6,15,0,10,7,3),
  (3,18,7,1,0,10),
  (11,18,0,6,7,23),
  (6,16,19,3,0,13),
  (11,0,5,1,7,23),
  (11,18,15,1,5,21),
  (6,5,7,12,0,3),
  (1,16,7,4,0,13),
  (14,0,15,20,2,4),
  (3,22,8,12,0,21),
  (21,2,0,3,7,20),
  (1,15,7,12,0,13),
  (6,17,7,12,18,3),
  (12,7,9,6,0,13),
  (3,18,17,6,0,12),
  (1,16,19,4,0,13),
  (3,16,9,4,0,21),
  (1,15,19,10,0,13),
  (10,0,16,1,7,4),
  (6,5,2,12,0,11),
  (11,0,5,3,7,12),
  (20,5,0,14,2,12),
  (11,2,5,3,8,14),
  (13,0,5,1,19,12),
  (14,0,15,6,2,3),
  (6,5,0,3,7,12),
  (14,0,15,6,2,4),
  (12,7,22,1,0,10),
  (11,0,17,20,7,23),
  (3,18,0,21,9,23),
  (10,5,16,11,7,4),
  (14,7,15,20,2,21),
  (10,0,16,11,7,4),
  (3,7,15,1,0,13),
  (12,8,22,1,0,10),
  (21,2,0,3,9,20),
  (14,18,2,12,15,20),
  (10,0,18,6,7,4),
  (12,2,15,6,18,3),
  (10,5,15,11,7,4),
  (14,7,15,20,2,10),
  (6,17,0,11,7,12),
  (11,22,17,10,7,23),
  (10,0,15,11,7,4),
  (11,22,15,10,7,13),
  (6,16,7,12,0,23),
  (20,15,18,14,7,12),
  (12,7,0,10,15,6),
  (21,0,18,3,16,1),
  (1,16,0,13,7,23),
  (11,18,5,21,7,23),
  (14,7,9,20,2,13),
  (20,9,7,14,2,13),
  (20,15,16,14,2,21),
  (21,0,16,3,15,4),
  (11,0,5,6,2,23),
  (11,0,5,6,7,12),
  (14,18,5,20,2,23),
  (3,16,7,4,0,10),
  (14,7,5,20,2,11),
  (3,7,15,1,0,21),
  (1,15,0,13,7,14),
  (11,16,5,10,7,23),
  (11,0,5,1,7,12),
  (3,7,9,1,8,13),
  (21,2,0,3,9,6),
  (6,5,0,11,2,12),
  (11,16,0,10,7,23),
  (20,15,18,14,0,21),
  (20,15,7,14,0,13),
  (14,7,9,20,0,13),
  (20,9,7,3,0,13),
  (6,5,7,12,0,1),
  (12,8,5,6,0,20),
  (6,16,7,12,0,21),
  (4,7,16,6,18,11),
  (21,0,18,3,7,4),
  (12,8,18,3,15,6),
  (3,18,0,21,8,23),
  (10,0,15,1,19,3),
  (10,0,18,3,7,4),
  (3,18,17,20,0,21),
  (10,0,16,1,19,3),
  (11,18,17,20,5,21),
  (14,18,15,20,5,21),
  (3,18,0,21,7,23),
  (4,7,17,6,18,11),
  (4,7,18,11,0,10),
  (11,18,2,21,7,23),
  (21,0,18,3,9,23),
  (21,2,18,3,9,20),
  (12,8,9,6,0,14),
  (12,7,9,6,18,13),
  (12,7,15,6,5,21),
  (14,7,15,20,5,21),
  (1,9,7,3,0,21),
  (12,7,15,6,5,10),
  (14,7,15,20,5,10),
  (14,18,0,12,15,20),
  (3,18,9,20,0,21),
  (11,18,5,20,2,23),
  (12,7,22,11,15,6),
  (13,0,22,3,15,1),
  (23,7,18,11,16,6),
  (12,7,18,13,15,6),
  (12,7,15,6,18,10),
  (20,5,18,14,7,4),
  (3,18,7,4,0,6),
  (3,19,7,1,0,10),
  (3,18,7,4,0,21),
  (11,18,0,10,7,23),
  (1,9,18,11,0,13),
  (1,15,8,12,0,13),
  (6,15,7,12,2,13),
  (1,16,18,4,0,13),
  (3,22,15,1,0,21),
  (3,22,15,1,0,13),
  (3,22,7,4,0,21),
  (12,7,5,6,0,21),
  (6,16,2,12,0,21),
  (6,17,18,3,7,12),
  (3,7,17,6,0,21),
  (3,7,17,20,0,21),
  (20,17,7,14,8,3),
  (12,8,18,1,15,6),
  (1,16,0,13,8,23),
  (12,2,5,6,0,11),
  (6,16,2,12,18,10),
  (11,22,15,6,2,12),
  (1,15,0,13,7,3),
  (13,8,7,14,9,20),
  (13,2,7,11,15,1),
  (23,9,18,11,17,13),
  (21,0,7,3,9,1),
  (1,9,18,14,0,13),
  (11,18,5,10,7,23),
  (3,16,0,21,15,4),
  (1,16,0,13,19,4),
  (11,16,2,13,7,23),
  (1,16,19,4,0,10),
  (6,15,5,10,7,12),
  (14,19,8,13,15,20),
  (13,0,15,1,19,6),
  (20,5,7,14,2,1),
  (20,15,7,14,8,3),
  (14,7,5,20,8,11),
  (12,7,5,6,18,11),
  (1,16,22,4,0,13),
  (1,16,22,4,5,13),
  (13,2,15,1,7,11),
  (6,15,5,11,7,12),
  (21,0,16,3,9,4),
  (12,7,15,6,18,13),
  (3,16,8,12,0,21),
  (3,16,0,21,8,23),
  (6,16,7,12,18,10),
  (12,8,0,14,15,6),
  (14,18,15,20,2,6),
  (20,15,16,14,2,10),
  (3,16,17,10,15,4),
  (13,2,5,1,7,11),
  (10,5,16,11,2,4),
  (12,7,15,6,0,13),
  (4,7,16,20,0,10),
  (12,8,9,6,0,3),
  (20,9,7,14,8,1),
  (6,16,7,12,0,10),
  (6,16,2,12,0,10),
  (4,8,16,3,0,20),
  (1,17,7,3,0,13),
  (1,17,7,3,0,23),
  (1,16,7,3,0,13),
  (1,16,18,10,7,4),
  (1,16,7,4,0,10),
  (3,22,17,4,5,13),
  (3,22,16,1,0,13),
  (11,16,2,21,7,23),
  (6,15,0,13,19,14),
  (6,15,2,13,19,14),
  (14,18,15,20,9,23),
  (1,15,7,12,18,14),
  (4,7,16,6,0,10),
  (11,18,17,21,7,23),
  (3,22,16,1,0,21),
  (3,18,0,21,15,23),
  (14,18,9,20,8,21),
  (11,16,0,10,7,4),
  (10,0,19,3,7,4),
  (21,0,18,3,9,20),
  (4,7,0,10,22,11),
  (21,0,18,3,7,23)
]
def t4_L0 : List StRec := [
]
def t4_L1 : List StRec := [
]
def t4_L2 : List StRec := [
]
def t4_L3 : List StRec := [
]
def t4_L4 : List StRec := [
]
def t4_L5 : List StRec := [
]
def t4_L6 : List StRec := [
]
def t4_L7 : List StRec := [
  ([0x3f,0x41041,0x104104,0x23ffc8,0x820820,0xfc2fc2,0xfff410],[],[21],[]),
  ([0x3f,0x41041,0x104104,0x208fc8,0x83f820,0xfc2fc2,0xfff410],[],[50],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2fc2,0xfff410],[],[68],[]),
  ([0x3f,0x41041,0x104fc4,0x208fc8,0x83f820,0xfc2082,0xfff410],[],[50],[]),
  ([0x3f,0x82082,0x104fc4,0x23f208,0x83f820,0xfc1041,0xfff410],[],[],[]),
  ([0x3f,0x41041,0x104fc4,0x208fc8,0x83f820,0xfc2fc2,0xfd0410],[],[],[]),
  ([0x3f,0x41041,0x104fc4,0x23ffc8,0x83f820,0xfc2082,0xfd0410],[],[126],[]),
  ([0x3f,0x82082,0x104fc4,0x208fc8,0x83f820,0xfc1041,0xfff410],[],[127,128,129],[]),
  ([0x3f,0x82fc2,0x104fc4,0x208fc8,0x43f410,0x83f820,0xfc1041],[],[],[]),
  ([0x3f,0x82082,0x104fc4,0x208fc8,0x83f820,0x83f83f,0xfc1041,0xfd0410],[],[258],[]),
  ([0x3f,0x82082,0x104840,0x208fc8,0x410410,0x83f820,0xfc1041],[],[278],[]),
  ([0x87f,0x82082,0x104104,0x208fc8,0x410410,0x83f820,0xfc1041],[],[],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0x982082,0xfd0410],[],[],[]),
  ([0x3f,0x82082,0x104944,0x208fc8,0x410410,0x83f820,0xfc1041],[],[],[]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x83f820,0xb08208,0xfd0410],[],[],[]),
  ([0x483f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[0],[]),
  ([0x3f,0x82082,0x208208,0x410410,0x93ffe4,0xfc5fc5,0xfff861],[],[0,18],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc5841],[],[0],[]),
  ([0x41041,0x82082,0x104104,0x208fc8,0x23fc08,0x82083f,0xfd0410],[],[311],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x83f820,0xc15c10,0xfc1041],[],[37],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x514c50,0x83f820,0xfc1041],[],[18,27],[]),
  ([0x87f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x415410,0x83f820,0xfc1041],[],[],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410c50,0x83f820,0xfc1041],[],[],[]),
  ([0x41041,0x82082,0x104104,0x208fc8,0x43fc18,0x82083f,0xfd0c18],[],[315,316],[]),
  ([0x3f,0x82fc2,0x104fc4,0x23f208,0x83f820,0xfc1041,0xfd0410],[],[12,326,327],[])
]
def t4_L8 : List StRec := [
  ([0xfff,0x3f03f,0x82082,0x104104,0x23ffc8,0x410410,0x820820,0xfc1041],[],[3,4,5],[]),
  ([0xfff,0x3f03f,0x3ffc0,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfd0410],[],[10,11,12],[]),
  ([0x3f,0x3ffc0,0x41041,0x104104,0x208208,0x820820,0xfc2fc2,0xfff410],[],[16,20],[(0,0)]),
  ([0xfff,0x3f03f,0x82082,0x104104,0x208fc8,0x410410,0x83f820,0xfc1041],[],[27,28,29],[]),
  ([0xfff,0x3f03f,0x82082,0x104fc4,0x208208,0x43f410,0x820820,0xfc1041],[],[18,33,34],[]),
  ([0xfff,0x3f03f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[1],[18,27,37,38],[]),
  ([0xfff,0x3f03f,0x82082,0x104104,0x208fc8,0x43f410,0x820820,0xfc1041],[],[28,46],[]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x208208,0x820820,0xfc1041,0xfff410],[],[20,49],[(1,1)]),
  ([0x3f,0x3ffc0,0x41041,0x104104,0x208208,0x83f820,0xfc2fc2,0xfd0410],[],[47,48,51,52,53],[(5,1)]),
  ([0x3f,0xfff,0x82082,0x104104,0x23ffc8,0x410410,0x83f820,0xfc1041],[],[55,56,57,58],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x820820,0xfc2fc2,0xfff410],[],[20,61,62],[(0,0),(2,1)]),
  ([0xfff,0x3f03f,0x82fc2,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[],[34],[]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208208,0x820820,0xfc1041,0xfff410],[],[0,13,32,35],[(1,2)]),
  ([0x3f,0xfff,0x41041,0x104104,0x208208,0x83f820,0xfc2fc2,0xfd0410],[],[69,70,71],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x83f820,0xfc2fc2,0xfff410],[],[50,53],[(0,1),(0,2)]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x23f208,0x43f410,0x820820,0xfc1041],[14],[0,18],[]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208fc8,0x410410,0x83f820,0xfc1041],[15],[0,106],[]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208fc8,0x43f410,0x820820,0xfc1041],[17],[0,106],[]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x208fc8,0x43f410,0x820820,0xfc1041],[19],[20,28],[]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x208208,0x83f820,0xfc1041,0xfd0410],[],[22,51,109,110,111],[(5,3)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208fc8,0x83f820,0xfc2082,0xfff410],[],[50,108],[(0,1),(0,3)]),
  ([0x3f,0x3ffff,0x82082,0x104fc4,0x208208,0x43f410,0x820820,0xfc1041],[23],[0,17],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfff410],[],[53,116,117,118],[]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x23ffc8,0x43f410,0x820820,0xfc1041],[],[0,106],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x208208,0x83f820,0xfc2082,0xfff410],[],[50,65,119],[(7,2),(7,3)]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041],[],[0,18],[(5,4)]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x208208,0x43f410,0x83f820,0xfc1041],[],[18,20],[(4,5)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x83f820,0xfc2082,0xfff410],[],[53,65],[(2,5),(6,4)]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x410410,0x83f83f,0xfc2082],[],[75,124],[(13,4)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x208208,0x43f410,0x83f83f,0xfc2082],[],[65,78,107],[(7,5)]),
  ([0x3f,0x3ffc0,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410],[35],[0,126],[(0,6)]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208208,0x83f820,0xfc1041,0xfd0410],[],[0,126],[(5,7)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x82083f,0xfc2082,0xfff410],[],[62,65,125,130],[(6,7),(18,6)]),
  ([0x3f,0x3ffff,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[37,38],[27,113],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x83f820,0xfc1041,0xfff410],[],[22,132,133,134],[]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x23ffc8,0x410410,0x83f820,0xfc1041],[],[0,106],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041,0xffffc1],[41,42],[18,135],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041,0xffffc0],[43,44,45],[0,137],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x820820,0xfc2082,0xfff410],[],[62,64,65,136],[(6,7),(7,7)]),
  ([0x3f,0x3ffff,0x82fc2,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[],[49],[]),
  ([0x3f,0x41041,0x104104,0x208fc8,0x83f820,0xfc2fc2,0xfd0410],[],[51,69,108,141],[]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x23ffc8,0x43f410,0x820820,0xfc1041],[],[20,106],[]),
  ([0x3f,0xfc0,0x41041,0x104fc4,0x23f208,0x820820,0xfc2082,0xfff410],[],[0,62,143,144],[(2,1),(3,1)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x83f83f,0xfc2082],[],[44,75],[(13,4)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208fc8,0x83f820,0xfc2fc2,0xfd0410],[],[71,112,150],[(0,5)]),
  ([0x3f,0xfff,0x82fc2,0x104104,0x23f208,0x410410,0x83f820,0xfc1041],[],[113,152,153],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23ffc8,0x83f820,0xfc2082,0xfd0410],[],[11,112],[(0,6),(5,1)]),
  ([0x3f,0xfff,0x41041,0x104104,0x208fc8,0x83f820,0xfc2082,0xfd0410],[],[154,155,156],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x83f83f,0xfc2082,0xfd0410],[],[12,122],[(19,3),(19,7)]),
  ([0xfff,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfc2fc2],[],[161,162,163],[]),
  ([0x3f,0xfff,0x82082,0x104104,0x208fc8,0x43f410,0x83f820,0xfc1041],[],[4,56,115,166],[]),
  ([0xfff,0x41041,0x104104,0x23f208,0x23ffc8,0x410410,0x82083f,0xfc2082],[66],[41],[]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208208,0x83f820,0xfc4fff,0xfd0410],[69],[168],[]),
  ([0x3f,0xfff,0x82082,0x104104,0x208fc8,0x83f820,0xfc1041,0xfd0410],[],[57,156,174],[]),
  ([0x3f,0xfc0,0x104104,0x23f208,0x410410,0x83f820,0xfc1041,0xfc2fc2],[],[53,100],[(2,7),(4,2)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208208,0x83f820,0xfc4fc4,0xfff410],[],[0,117],[]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x23f208,0x820820,0xfc4fc4,0xfff410],[],[0,187],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x83f820,0xfc2fc2,0xfd0410],[],[51,61,197],[(2,3),(5,1)]),
  ([0x3f,0xfff,0x82fc2,0x104104,0x208fc8,0x410410,0x83f820,0xfc1041],[103],[27,29],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x83f83f,0xfc2082],[],[65,83],[(18,5),(19,4)]),
  ([0x3f,0xfff,0x82082,0x104fc4,0x208fc8,0x410410,0x83f820,0xfc1041],[65],[27,29],[]),
  ([0x3f,0xfff,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410],[],[53,168],[]),
  ([0x3f,0xfff,0x82082,0x104fc4,0x23f208,0x410410,0x83f820,0xfc1041],[111],[55,204],[]),
  ([0x3f,0xfff,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041],[121],[115,204],[]),
  ([0xfff,0x41041,0x10413f,0x23f208,0x23ffc8,0x410410,0x820820,0xfc2082],[125],[213],[]),
  ([0x3f,0x82082,0x104fc4,0x13ffff,0x208208,0x410410,0x83f820,0xfc1041],[130,131],[27,63],[]),
  ([0x3f,0x41041,0x82082,0x13ffc4,0x208208,0x820820,0xfc4fc4,0xfff410],[],[0,22],[]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104fc4,0x208208,0x83f83f,0xfc2082,0xfd0410],[],[10,12,50,68,126,224],[]),
  ([0x3f,0xfc0,0xfff,0x104104,0x23f208,0x410410,0x83f820,0xfc1041,0xfc2082],[],[11,12,53,100,101,233,248,249],[]),
  ([0x3f,0x41041,0x82fc2,0x104104,0x208fc8,0x83f820,0xfc8fc8,0xfd0410],[],[51,63],[]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208fc8,0x83f820,0xfc8fc8,0xfd0410],[],[0,63],[]),
  ([0x3f,0x41041,0x104fc4,0x208fc8,0x83f820,0xfc2082,0xfd0410],[],[71,112,129,255],[]),
  ([0x3f,0xfc0,0x41041,0x104fc4,0x208fc8,0x83f820,0xfc2082,0xfd0410],[],[71,112],[(0,5)]),
  ([0x3f,0x41041,0x82fc2,0x104104,0x208fc8,0x83f820,0xfc2fc2,0xfd0410],[],[63,112,256,257],[]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x43f410,0x83f820,0xfc2082],[],[60,65],[(12,8),(18,5)]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x43f410,0x82083f,0xfc2082],[],[65,83],[(6,8)]),
  ([0x3f,0x82082,0x104fc4,0x208fc8,0x83f820,0xfc1041,0xfd0410],[],[27,63,106,258],[(0,9)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x82083f,0xfc2082,0xfd0410],[],[151,162],[(7,8)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208fc8,0x83f820,0xfc4fc4,0xfd0410],[],[0,71],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x82083f,0xfc2082,0xfd0410],[],[25,259,260],[(6,9)]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410,0xfd0fd0],[],[53,263],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x43ffd0,0x83f820,0xfc1041],[],[0,115],[]),
  ([0x3f,0x82082,0x104fc4,0x208fc8,0x43f410,0x83f820,0xfc1041],[],[106,114,145,159,266],[]),
  ([0x3f,0xfc0,0x4107f,0x10413f,0x23f208,0x410410,0x83f820,0xfc2082],[],[122,242],[(13,4)]),
  ([0x3f,0x41041,0x82fc2,0x104fc4,0x208208,0x83f820,0xfc4fc4,0xfd0410],[],[0,71],[]),
  ([0x3f,0x41041,0x82fc2,0x104fc4,0x208208,0x83f820,0xfc2fc2,0xfd0410],[],[18,22,63],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x43f410,0x82083f,0xfc2082],[],[65,218],[(6,8)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x23f208,0x83f820,0xfc4fc4,0xfd0410],[],[0,22,268],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x82083f,0xfc2082,0xfc2fc2],[],[90,269,270,271,272],[]),
  ([0x3f,0x41041,0x104fc4,0x104fff,0x208208,0x83f820,0xfc2082,0xfd0410],[197],[53,168],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfc20bf,0xfd0410],[199],[168],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0x93ffe4,0xfc2082,0xfd0410],[201],[0,53],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfc6fc6,0xfd0410],[],[53,275],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410,0xfd4fd4],[],[53,276],[]),
  ([0x3f,0x82082,0x104fc4,0x23f208,0x43f410,0x83f820,0xfc1041],[],[0,33,113,204],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfc4fc4,0xfd0410],[],[53,275],[]),
  ([0x3f,0x82082,0x104fc4,0x104fff,0x208208,0x43f410,0x83f820,0xfc1041],[209],[0,204],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x43f43f,0x83f820,0xfc1041],[211],[33,115],[]),
  ([0x3f,0x82082,0x104fc4,0x104fff,0x208fc8,0x410410,0x83f820,0xfc1041],[212],[27,29],[]),
  ([0x3f,0x82082,0x104fc4,0x104fff,0x23f208,0x410410,0x83f820,0xfc1041],[213],[0,204],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x53ffd4,0x83f820,0xfc1041],[],[0,277],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0x93ffe4,0xfc1041],[],[0,18],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041,0xfc5fc5],[],[0,18],[(4,10)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041,0xfff451],[],[0,204],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041,0xfff861],[],[0,18,19],[]),
  ([0x3f,0x82082,0x104fc4,0x13ffc4,0x23f208,0x410410,0x83f820,0xfc1041],[],[0,18,204],[]),
  ([0x3f,0x82082,0x104fc4,0x13ffc4,0x208208,0x43f410,0x83f820,0xfc1041],[],[0,18,204],[]),
  ([0x3f,0x41041,0x82082,0x104fff,0x208208,0x83f820,0xfc4fc4,0xfd0410],[],[275],[]),
  ([0x3f,0x41041,0x82082,0x208208,0x83f820,0x93ffe4,0xfc4fc4,0xfd0410],[222],[0,22],[]),
  ([0xa,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082],[229],[31,44,162],[(6,11),(6,13),(19,12),(19,14)]),
  ([0x3f,0x41041,0x104fc4,0x13ffc4,0x208208,0x83f820,0xfc2082,0xfd0410],[233],[53,280],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041,0xfc1fc1],[234],[0,90],[]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfc2fc2,0xfd0410],[],[22,147],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x43f410,0x83f820,0xfc2082],[],[60,65,107],[(12,8),(19,4)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0x83ffe0,0xfc1041],[],[0,114],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x23ffc8,0x820820,0xfc2082,0xfd0410],[],[138,213,283,284],[(6,9)]),
  ([0x3f,0x82082,0x104fc4,0x13ffc4,0x208fc8,0x410410,0x83f820,0xfc1041],[],[58,106],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041,0xfff410],[],[0,115],[]),
  ([0x3f,0x82082,0x104fc4,0x13ffc4,0x208208,0x83f820,0xfc1041,0xfd0410],[],[22,298],[]),
  ([0x3f,0x41041,0x82082,0x13ffc4,0x208208,0x83f820,0xfc4fc4,0xfd0410],[],[0,22],[]),
  ([0x41041,0x82082,0x104104,0x208fc8,0x23ffc8,0x82083f,0x83f83f,0xfd0410],[],[306,307,308],[(8,15)]),
  ([0x3f,0x4804,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[0,18,27],[(0,15)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0x93ffff,0xfc1041],[313,314],[27,63],[]),
  ([0x483f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[316],[27,37,113],[]),
  ([0x3f,0x483f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[27,37,113],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x414c10,0x83f820,0xfc1041],[318],[27,37,113],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x83f820,0xc11410,0xfc1041],[],[37,113,309],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc5841],[322],[27,37,113],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0x905fc4,0xfc1041],[],[0,18,309],[]),
  ([0x5,0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[0,18],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc5fc5,0xfff861],[],[0,18],[(0,16),(0,17)]),
  ([0x3f,0x82082,0x104840,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[],[18,27],[(0,17),(0,20),(1,17),(2,19),(3,19),(14,18)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041,0xffffe5],[],[0,18],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc107f,0xfc1fc1],[327],[27,90],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1fc1,0xfff861],[330],[18,19],[]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041,0xffffc5],[332],[0,18],[]),
  ([0xa,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082],[336,337],[31,44,162],[(6,21),(6,23),(12,22),(13,22)]),
  ([0x3f,0xfc0,0x41041,0x10400a,0x23f208,0x410410,0x820820,0xfc2082],[338],[44,162],[(6,10),(7,10)]),
  ([0x3f,0x41041,0x82082,0x208208,0x410410,0x93ffe4,0xfc4fc4,0xfff820],[],[0,18],[]),
  ([0x3f,0x41041,0x82082,0x104104,0x208fc8,0x23f400,0x820820,0xfd0410],[],[315],[(20,15)]),
  ([0x3f,0x45841,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc5841],[],[0,18,27],[(12,24)]),
  ([0x3f,0x41041,0x82082,0x104104,0x208fc8,0xa20c20,0xa3fc20,0xfd0410],[],[0,155],[(19,24)]),
  ([0x3f,0xfca,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[],[31,321,322],[(6,11),(6,21),(7,11)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82082a,0xfc2082],[],[31,323],[(13,22),(18,12)]),
  ([0x3f,0xfc0,0x41041,0x10410e,0x23f208,0x410410,0x820820,0xfc2082],[338],[44,162],[(6,13),(7,13)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x41041a,0x820820,0xfc2082],[],[44,162],[(6,23),(18,14),(19,14)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1fc1,0xfff041],[363],[18,19],[]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x83f820,0xfc2082,0xfd0410],[],[11,122,160,197,328],[(6,25),(19,3)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x83f820,0xfc2082,0xfd0410],[],[64,122,233,248],[(6,25),(19,7)]),
  ([0x3f,0xfc0,0x41041,0x104fc4,0x23f208,0x83f820,0xfc2082,0xfd0410],[],[53,143,328],[(0,6),(2,3)]),
  ([0x3f,0xfc0,0x104104,0x23f208,0x43f410,0x83f820,0xfc1041,0xfc2082],[],[53,107],[(4,8),(18,8)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410],[],[50,68,126,224,328,329],[]),
  ([0x3f,0xfc0,0x10413f,0x23f208,0x410410,0x83f820,0xfc1041,0xfc2082],[],[44,64,233,248],[(12,7),(13,7)])
]
def t4_L9 : List StRec := [
  ([0xfff,0x3f03f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410],[],[1,2,6,7,8],[(8,0)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0xfc0fc0,0xfff000],[],[9,13,14,15,16,17],[(18,1),(21,1)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x820820,0xfc0fc0,0xfff410],[],[0,17,22],[(0,2),(1,2),(18,0)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x23f208,0x820820,0xfc0fc0,0xfd0410],[],[25,26,30],[(19,3)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104fc4,0x208208,0x820820,0xfd0410,0xfff000],[0],[0,13,19,32,35],[(22,4)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208fc8,0x820820,0xfd0410,0xfff000],[2],[0,36],[(20,5)]),
  ([0x3f,0xfff,0x3ffc0,0x82082,0x104104,0x23f208,0x410410,0x820820,0xfc1041],[3],[25,39,40],[]),
  ([0x3f,0xfff,0x3ffc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[4],[30,41],[(6,3),(6,5),(12,4)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x83f820,0xfc0fc0,0xfd0410],[],[0,22,45,47,48],[(0,8),(3,7),(19,6)]),
  ([0x3f,0xfff,0x3ffc0,0x82082,0x104104,0x208208,0x410410,0x83f820,0xfc1041],[6],[0,39,40,58],[(0,9)]),
  ([0x3f,0xfff,0x3ffc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[7],[59,60],[(6,0),(12,3),(12,6)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2fc2,0xfff000],[],[61,62,63],[(0,10),(4,2),(4,7)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x820820,0xfc1041,0xfff410],[],[0,43,54,64,65],[(4,9),(6,2),(7,10),(12,8)]),
  ([0x3f,0x3ffc0,0x82082,0x104104,0x208208,0x410410,0x83f820,0xfc0fc0,0xfc1041],[9],[0,18,47,48,67],[(2,12),(3,12),(18,11)]),
  ([0x3f,0xfff,0x3ffc0,0x82082,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[],[0,17,39,40],[(1,13)]),
  ([0x3f,0xfff,0x3ffc0,0x41041,0x104104,0x208208,0x43f410,0x820820,0xfc2082],[],[60,73,74],[(6,4),(6,6),(6,11)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2fc2,0xfff000],[],[50,53],[(0,14),(4,12),(5,8)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfff410],[],[64,65,66,78],[(2,13),(6,7),(6,12),(7,14)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x23ffc8,0x410410,0x820820,0xfc1041],[],[0,5,82],[(0,0),(2,9),(4,13)]),
  ([0x3f,0xfc0,0x3f03f,0x3ffc0,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfd0410],[],[10,11,12,48,53,84,85,86,87],[(0,1)]),
  ([0x3f,0xfc0,0x3f03f,0x3ffc0,0x104104,0x208208,0x410410,0x820820,0xfc1041,0xfc2082],[],[10,11,12,48,53,86,87,88,89],[(8,1)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2fc2,0xfff410],[],[0,16,20,61,78],[(0,2),(0,10),(0,14),(2,10),(2,14)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082],[16],[44,75],[(6,16),(12,15)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff000],[18],[53,65],[(4,17),(19,15)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff000],[20],[53,65],[(4,18),(18,16)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x43f410,0x82083f,0xfc2082],[21],[65,78,107],[(6,17),(6,18)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208fc8,0x410410,0x83f820,0xfc2082,0xfff000],[],[50,108,112],[(0,20),(5,8),(5,19)]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208208,0x43f410,0x820820,0xfc1041],[14,24,25],[0,17,113,114,115],[(0,21),(0,23),(3,22)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x208208,0x410410,0x83f820,0xfc2082,0xfff000],[18],[44,50],[(0,24),(18,19),(19,12)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff03f],[26,27,28],[120,121],[(4,21)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfff410],[18],[50,53,65,119],[(0,14),(0,20),(0,22),(0,24),(7,14),(7,20),(7,22),(7,24)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfff000,0xfff410],[18],[53,65],[(4,23),(19,23)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff000],[31],[53,122],[(0,27),(5,26),(19,25)]),
  ([0x3f,0xfc0,0x3f03f,0x4107f,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[],[44,75,123],[(0,28),(12,15),(12,25)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x10413f,0x208208,0x43f410,0x820820,0xfc2082],[],[65,78,107],[(0,29),(6,17),(12,26)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfff410],[],[53,65],[(0,27),(10,29),(20,28)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfff000],[36],[31,44,62,125],[(0,32),(18,30),(19,31)]),
  ([0x3f,0x3ffc0,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[15,39,40],[0,58,113,131],[(0,33),(0,35),(0,36),(3,34)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082,0xfff000],[20],[31,44,62,136],[(0,38),(6,37),(18,31),(19,31)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff03f],[46,47,48],[31,140],[(4,39),(6,37)]),
  ([0x3f,0x3ffc0,0x82fc2,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[19,49,50],[18,20,49,113,115,142],[(0,39),(0,41),(1,40)]),
  ([0x3f,0xfc0,0x41041,0x104fc4,0x23f208,0x410410,0x820820,0xfc2082,0xfff000],[20],[62,63,143],[(0,42),(4,7),(5,7)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xffffc0],[51,52,53],[30,77],[(18,33)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x820820,0xfc2082,0xfff410],[20],[62,144,145,146,147],[(0,10),(0,32),(0,38),(0,42),(1,10),(1,32),(2,40),(6,34)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x820820,0xfc2082,0xfff000,0xfff410],[20],[65,144],[(4,41),(18,35)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082],[],[44,75],[(0,43),(6,16),(12,25)]),
  ([0x3f,0xfc0,0x3f03f,0x4107f,0x104104,0x208208,0x43f410,0x820820,0xfc2082],[],[65,78,107,149],[(6,18),(7,44),(12,26)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208fc8,0x820820,0xfc2fc2,0xfd0410],[],[23,112],[(0,44),(2,27),(18,43)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x23f208,0x820820,0xfc1041,0xfd0410],[58],[12,64],[(4,45),(6,8),(6,30),(6,46)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x820820,0xfc2082,0xfd0410],[],[12,31],[(0,48),(2,47),(6,19),(6,31)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208fc8,0x43f410,0x820820,0xfc1041],[],[157,158,159],[(0,6),(2,45),(4,47)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104104,0x208208,0x820820,0xfc2082,0xfff410],[],[16,65,160],[(1,32),(6,7),(7,20),(18,46),(20,48)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104fc4,0x208208,0x820820,0xfd0410,0xfff410],[62],[0,13,32,35,164,165],[(12,49)]),
  ([0x3f,0xfc0,0x3ffff,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[63,64],[44,60],[]),
  ([0x3f,0xfc0,0x3f03f,0x82fc2,0x104104,0x23f208,0x410410,0x820820,0xfc1041],[60],[0,5,82,153,167],[(2,6),(2,50),(4,13)]),
  ([0x3f,0xfff,0x82082,0x104104,0x208fc8,0x410410,0x83f820,0xfc1041],[65,67,68],[27,29,169,170,171,172],[(5,52),(6,49),(6,51)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104fc4,0x23f208,0x410410,0x820820,0xfc1041],[],[0,5,82,131,173],[(2,3),(2,9),(2,50)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff83f],[71,72,73],[120,121],[(2,52)]),
  ([0x3f,0xfc0,0x3f03f,0x104104,0x23f208,0x410410,0x820820,0xfc1041,0xfc2082],[60],[12,44],[(2,53),(7,54),(12,12),(12,31)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104fc4,0x208208,0x43f410,0x820820,0xfc1041],[],[0,34,157,175,176,177],[(0,4),(0,21),(2,45),(4,53)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x82083f,0xfc2082,0xfff410],[],[16,65,130,178],[(0,32),(7,14),(12,54),(18,46)]),
  ([0x3f,0x3ffc0,0x82082,0x104104,0x208208,0x410410,0x83f820,0xfc1041,0xfc1fc1],[77],[0,90],[(5,55)]),
  ([0x3f,0xfc0,0x3ffff,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[78,79],[31,44],[(6,33),(12,21)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f83f,0xfc2082],[80,81],[44,75,83,151,181],[(0,28),(0,43),(6,9),(13,34),(19,22),(19,55)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x410410,0x83f83f,0xfc2082],[],[44,75],[(6,35),(12,23)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff0bf],[82,83],[31,182],[(6,36)]),
  ([0x3f,0xfc0,0x3f03f,0x82fc2,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[],[34,153,157,183,184],[(0,11),(0,39),(4,47),(4,53)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x82083f,0xfc2fc2,0xfd0410],[],[23,94,97,185],[(2,24),(2,38),(8,12),(14,54),(18,48)]),
  ([0x3f,0xfc0,0x3ffff,0x41041,0x104104,0x208208,0x43f410,0x820820,0xfc2082],[84],[65,107],[(6,21),(6,39)]),
  ([0x3f,0x3ffc0,0x82082,0x104104,0x208208,0x43f410,0x820820,0xfc1041,0xfc1fc1],[90],[0,90],[(5,56)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f83f,0xfc2082],[91,92],[65,78,107,151,192,193],[(0,29),(7,13),(7,40),(7,44),(13,22),(19,56)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x43f410,0x83f83f,0xfc2082],[],[65,78,107],[(6,23),(6,41)]),
  ([0x3f,0xfc0,0x3f03f,0x104104,0x208208,0x43f410,0x820820,0xfc1041,0xfc2082],[],[34,53,107,195,196],[(4,50),(7,57),(12,7),(12,19)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x83f820,0xfc2fc2,0xfd0410],[],[0,51,61,71,94],[(0,8),(0,14),(0,57),(2,42),(10,24)]),
  ([0x3f,0x3ffc0,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[95],[0,36,165],[(18,51)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208fc8,0x820820,0xfc2082,0xfff410],[],[0,16,78,108,199],[(0,20),(1,10),(2,10),(2,57)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x23f208,0x43f410,0x820820,0xfc1041],[104],[39,56],[(2,58)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082],[],[60,65,107],[(0,59),(6,25),(6,26)]),
  ([0x3f,0xfc0,0x3f000,0x104104,0x208208,0x820820,0xfc1041,0xfc2082,0xfff410],[],[53,64],[(1,27),(7,27),(10,59),(20,59)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x23f208,0x410410,0x83f820,0xfc1041],[60],[39,56],[(2,60)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082],[16],[44,60,122],[(12,16),(12,17)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x43f410,0x83f820,0xfc1041],[93],[39,56],[(4,60)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082],[21],[60,65,107],[(6,15),(12,18)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x82083f,0xfd0410],[],[6,23],[(2,29),(2,43),(12,59)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104fff,0x208208,0x820820,0xfd0410],[],[6,7,23,104],[(2,59),(12,28),(20,44)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082],[108],[162,200,201],[(6,58),(6,60)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208fc8,0x410410,0x83f820,0xfc1041],[112],[29,159],[(0,3),(2,62),(4,61)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfd0410],[],[71,120,205],[(2,61)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x83f820,0xfc1041,0xfd0410],[113],[0,120,205,206],[(4,62)]),
  ([0x3f,0x3ffc0,0x82082,0x104104,0x208fc8,0x410410,0x820820,0xfc1041,0xfff041],[117],[0,14,207],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff0bf],[119,120],[120,209],[]),
  ([0x3f,0xfc0,0x3f03f,0x104104,0x208208,0x410410,0x83f820,0xfc1041,0xfc2082],[122],[44,53,205,206],[(4,63)]),
  ([0x3f,0xfc0,0x3f03f,0x82fc2,0x104104,0x208208,0x410410,0x83f820,0xfc1041],[122],[29,184,212],[(2,4),(2,21),(2,63),(4,61)]),
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208fc8,0x820820,0xfd0410,0xfff410],[126],[0,36],[(18,64)]),
  ([0x3f,0xfff,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[127,128,129],[27,38,172,214,215],[(2,65),(3,65),(6,64),(7,64)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[132],[0,29,38,131],[(0,5),(0,33),(2,62),(2,63)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xffffc2],[134,135,136],[30,77],[(19,65)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082],[142],[41,162,219,220],[(6,60),(7,60)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2fc2,0xfff820],[],[63,121,221,222],[(2,55),(2,56),(2,66)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x820820,0xfd0410,0xfff410],[],[0,13,61,66,68,96,160,198,223],[]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x83f83f,0xfc2082,0xfd0410],[],[11,94,122,130,178,225],[(0,48),(0,67),(7,14),(18,54),(18,57)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x820820,0xfc0000,0xfff410],[],[15,16,50,54,96,199,226,227,228,229],[(20,67)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x820820,0xfc0000,0xfff410],[],[0,13,15,16,50,54,61,66,68,96,160,178,199],[]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x23ffc8,0x820820,0xfc2082,0xfd0410],[],[12,108,197,199],[(0,46),(1,10),(2,46),(4,10)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x23ffc8,0x820820,0xfc0000,0xfd0410],[],[10,15,96,197,229,230,231,232,233],[(6,67),(22,67)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x82083f,0xfc0000,0xfff410],[],[15,16,50,54,227,228,229,234,235,236,237],[]),
  ([0x3f,0xfff,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfc2fc2],[155],[60,71],[]),
  ([0x3f,0xfff,0x41041,0x104104,0x23f208,0x23ffc8,0x410410,0x820820,0xfc2082],[156],[41,213],[(0,51),(0,64),(1,49)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0x83ffff,0xfc2082],[158,159],[44,60],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffff,0x410410,0x820820,0xfc2082],[160,161],[31,44],[(12,65),(18,52)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082],[142],[60,83],[(6,50),(6,63),(7,53)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082],[166],[60,75,242,243,244],[(6,9),(6,45),(6,62)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082],[167],[60,78,244,245,246],[(7,13),(7,47),(7,61)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x104104,0x208208,0x410410,0x83f820,0xfc1041,0xfc2082],[],[11,53,100,101,178,195,199,205,248,249,250],[(0,68)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x104104,0x208208,0x43f410,0x820820,0xfc1041,0xfc2082],[],[34,53,73,100,101,142,178,195,199,248,249,250,251],[]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfd0410],[],[11,50,60,61,120,143,160,178,197,199,248],[(2,67)]),
  ([0x3f,0x3ffc0,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc1fc1,0xfff041],[],[0,13,18],[(3,66)]),
  ([0x3f,0xfc0,0x41041,0x82082,0x104104,0x208fc8,0x83f820,0xfc8fc8,0xfd0410],[],[0,71],[(0,69),(0,70)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208fc8,0x83f820,0xfc2082,0xfd0410],[179,180,181],[0,69,71,225],[(0,40),(0,44),(0,47),(0,71),(0,72),(5,69),(5,73)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x82fc2,0x10413f,0x208208,0x820820,0xfd0410],[],[6,23],[(2,75),(8,18),(10,44),(12,74)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x82083f,0xfc2082,0xfd0410],[183,184],[44,151,162,259],[(0,77),(0,79),(1,75),(6,53),(6,76),(19,70),(19,71),(19,78)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x82fc2,0x104104,0x208208,0x82083f,0xfd0410],[],[23,202],[(4,77),(10,72),(12,74),(14,26)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[],[7,23,36,160,261,262],[(4,79),(18,79)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfe083f],[],[44,162],[(13,81),(19,80)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x43f43f,0x83f820,0xfc2082],[],[65,264],[(7,80),(18,69)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x43f43f,0x820820,0xfc2082],[],[65,265],[(6,81),(18,70)]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x410410,0x83f820,0xfc2082],[190,191],[64,83,122,179,242],[(0,28),(0,83),(6,45),(12,82),(18,84),(18,85),(19,22)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x10413f,0x208208,0x82083f,0xfd0410],[],[6,23],[(2,29),(2,86),(8,17),(12,74)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208fc8,0x410410,0x83f820,0xfc2082,0xfff820],[],[63,121,155,267],[(2,56),(2,87)]),
  ([0x3f,0xfc0,0x41041,0x82fc2,0x104104,0x208208,0x83f820,0xfc2fc2,0xfd0410],[],[22,71],[(0,73),(0,85)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x82083f,0xfc2082],[192,193],[65,83,107,251],[(0,75),(0,86),(0,88),(6,50),(6,82),(18,71),(19,87)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x10413f,0x208fc8,0x820820,0xfd0410],[],[6,7,23,104],[(2,59),(12,83),(20,72)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x10413f,0x208208,0x820820,0xfd0410,0xfff410],[],[0,36,61,96,261,273,274],[(2,88)]),
  ([0x3f,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410],[195,196,198,200,202,203],[],[(0,89),(0,90),(0,91),(0,92),(0,93),(2,89),(2,90),(2,92),(2,93)]),
  ([0x3f,0xfc0,0x4107f,0x104104,0x23f208,0x410410,0x82083f,0xfc2082],[194,204,205,206],[31,41,162,181],[(6,58),(12,94),(18,95),(19,95)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x43f410,0x83f820,0xfc1041],[207,208,210,214,215,216],[],[(0,96),(0,97),(0,100),(0,101),(0,102),(0,103),(0,104),(4,98),(5,99)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x82083f,0xfc2082],[184,205,217,218],[31,41,44,162,181],[(6,60),(12,94),(12,105),(13,106)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23f23f,0x410410,0x82083f,0xfc2082],[],[31,201],[(12,105),(18,95)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208208,0x83f820,0xfc4fc4,0xfd0410],[200,220,221,223],[0,22,275],[(0,52),(0,107),(0,108)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfc20bf],[],[44,162],[(13,106),(19,95)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x410410,0x82083f,0xfc2082],[224],[41,279],[(0,51),(12,99),(18,89)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0x820fff,0xfc2082],[225],[162,200],[(13,97),(18,90)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfc2fc2],[226],[31,41,162,200],[(0,49),(13,96),(19,52),(19,89),(19,107)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xa3fa3f,0xfc2082],[],[31,201],[(13,103),(18,92)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfff28a],[230],[44,241],[(0,109),(13,102),(18,91),(19,108)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfe28bf],[],[44,162],[(13,100),(19,93)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfff208],[235,236],[25,31,44,281],[(13,111),(18,110)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x208208,0x43f410,0x83f820,0xfc2082],[196,237,238],[65,246,282],[(0,29),(7,61),(7,71),(7,72),(7,80),(7,112),(13,22),(13,110)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104fc4,0x208208,0x82083f,0xfd0410],[],[23,202],[(2,113),(8,15),(12,28),(12,75)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x43f410,0x820820,0xfc2082],[239,240,241],[65,107,218,251],[(0,86),(1,77),(1,115),(6,63),(6,81),(6,82),(6,111),(6,114),(7,76)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208fc8,0x82083f,0xfd0410],[],[23,202],[(2,113),(8,25),(12,83),(18,77)]),
  ([0x3f,0xfc0,0x41041,0x82082,0x10413f,0x23f208,0x820820,0xfc413f,0xfd0410],[],[64,162],[(6,78),(6,84)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x82083f,0xfd0410,0xfff410],[],[23,36,61,274,285,286,287],[(4,115),(18,79)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfc20bf],[242],[65,139],[(13,110),(19,56)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23f23f,0x820820,0xfc2082,0xfd0410],[228],[31,64,138],[(7,111),(18,87)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0x83f83f,0xfc2082],[],[65,83],[(7,112),(18,73)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x43ffd0,0x83f820,0xfc2082],[247],[60,193],[(13,90)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0x83ffe0,0xfc2082],[248],[60,188,289],[(7,90)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfc2fc2],[249],[60,78,113,139,245,246],[(13,89)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff492],[251],[60,65],[(13,92)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff8a2],[252],[60,65],[(13,93)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x83f820,0xfc2082],[255],[60,107,142,244,264],[(0,59),(0,74),(0,113),(6,94)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff082],[251],[60,65],[(13,95)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23f23f,0x43f410,0x820820,0xfc2082],[],[65,107,146],[(6,114),(18,78)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x43f410,0x820820,0xfc2082],[259],[83,142,244],[(18,98)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x43ffd0,0x820820,0xfc2082],[260],[60,191],[(6,97)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x820820,0xfc2082,0xfd0410],[261],[25,138,156],[(0,79),(0,115),(1,88),(18,99)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff28a],[263],[65,142],[(6,104)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff492],[264],[30,60,65],[(6,103)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff082],[264],[60,65],[(19,105)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x13ffc4,0x208208,0x820820,0xfd0410,0xfff410],[276],[0,164,165,291],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc20bf,0xfc2fc2],[277],[71,139,293],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0x83f83f,0xfc2082,0xfc2fc2],[],[70,113,120,293,294,295],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2fc2,0xfff8a2],[278],[60,295],[]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff8bf],[279,280],[120,209],[]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x83f820,0xfc2082],[218,255,287],[122,218,243,282],[(0,43),(0,83),(6,62),(12,82),(12,116),(13,34),(13,118),(19,117)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23f23f,0x410410,0x83f820,0xfc2082],[],[44,122,138],[(12,116),(18,84)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0x83f83f,0xfc2082],[],[83,122],[(18,85),(19,117)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfc20bf],[288],[122,139],[(13,118),(19,55)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x410410,0x83f820,0xfc2082],[289],[63,83,244],[(12,98)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0x83ffe0,0xfc2082],[290],[60,179,299],[(19,97)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfc2fc2],[226],[60,75,113,139,242,243],[(19,96)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff28a],[291],[63,122],[(19,101)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff8a2],[292],[60,122],[(19,100)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff082],[296],[60,122],[(19,106)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x82083f,0xfd0410],[],[6,23],[(2,43),(2,86),(8,16),(12,113)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x208208,0x410410,0x83f820,0xfc2082,0xfff082],[215],[44,50],[(13,55),(13,87),(13,119)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc20bf,0xfff082],[297],[60,122,139],[(13,66),(13,119)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2fc2,0xfff082],[298],[50,60],[(13,107)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0x83f83f,0xfc2082],[],[44,75],[(13,117),(18,112)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082,0xfff082],[303],[44,301],[(19,110),(19,118),(19,119)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x820820,0xfd0410,0xfff410],[],[0,36,96,223,226,302,303,304],[(2,88)]),
  ([0x3f,0x82082,0x104fc4,0x104fff,0x208208,0x410410,0x83f820,0xfc1041],[209,311,312],[27,38,172,214,215],[(0,122),(1,122),(2,121),(3,121),(12,120),(13,120)]),
  ([0x3f,0x4800,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[317,319,320,321],[27,37,113],[(0,123),(0,124),(0,125),(0,127),(2,125),(3,126),(3,128)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0x93ffe4,0xfc1041],[323,324,325],[113,309,310],[(0,122),(0,132),(1,129),(1,130),(3,131),(4,130)]),
  ([0x3f,0x82082,0x104fc4,0x13ffc4,0x208208,0x410410,0x83f820,0xfc1041],[215,328,329,331],[58,63,113,156,214],[(0,65),(0,135),(4,133),(4,134)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x23f23f,0x410410,0x820820,0xfc2082],[],[31,41,44,220],[(12,105),(12,106)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x104fff,0x23f208,0x410410,0x820820,0xfc2082],[333],[41,162,219,220],[(6,98),(7,98)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x23ffc8,0x410410,0x820820,0xfc2082],[334],[31,41,312],[(0,64),(7,133),(12,65),(12,96),(12,99)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x33f33f,0x410410,0x820820,0xfc2082],[],[31,44,313],[(12,101),(13,104)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082,0xfff28a],[],[44,241],[(0,136),(0,137),(6,134),(7,134),(12,102),(12,135),(13,102)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc4fc4,0xfff820],[200],[0,18,168,275],[(0,138)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc20bf,0xfc2fc2],[341],[139,162,314],[(6,133),(19,107)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc20bf,0xfff28a],[342],[31,139],[(6,134),(18,138),(19,108)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff2bf],[344],[30,31],[(12,135)]),
  ([0x3f,0x41041,0x82082,0x104104,0x208fc8,0x23ffc8,0x820820,0xfd0410,0xfff410],[],[36,278],[(0,139),(19,120)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x202080,0x23f208,0x410410,0x820820,0xfc2082],[],[30,31],[(2,139),(19,121)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xffffca],[348,349,350],[63,77],[(18,122)]),
  ([0x3f,0x41041,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc4800],[200,352],[0,27,113,316],[(0,127)]),
  ([0x3f,0x41041,0x82082,0x104104,0x208fc8,0x23f400,0x820820,0xfd0410],[228,354],[0,135,207,315,317],[(20,123)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x202fc0,0x23f208,0x410410,0x820820,0xfc2082],[],[30,63,162],[(18,124)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0xa22820,0xfc2082],[228,355],[44,63,144,240,318],[(19,125)]),
  ([0x3f,0xfc0,0x41041,0x23f208,0x306104,0x410410,0x820820,0xfc2082],[228,351],[44,63,144,240,319],[(2,141),(18,127),(18,140)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x612410,0x820820,0xfc2082],[228,351],[44,63,144,240,320],[(6,126)]),
  ([0xa,0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[358,359],[31,44,63,162,263],[(0,109),(0,136),(0,142),(0,143),(0,144),(0,145),(1,109),(1,143)]),
  ([0x5,0x3f,0x3f000,0x82082,0x104fc4,0x208208,0x410410,0x820820,0xfc1041],[],[0,18],[(0,129)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082,0xfff082],[215,364],[44,301],[(6,36),(6,146),(12,111),(19,118)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc20bf,0xfff082],[365],[30,31,139],[(6,146),(19,119)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2fc2,0xfff082],[367],[30,63,301],[(12,133)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x13f13f,0x23f208,0x410410,0x820820,0xfc2082],[],[44,75],[(6,116),(12,114)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x82083f,0xfd0410,0xfff410],[],[23,36,223,285,286,303,304,325],[(4,115),(18,115)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x83f820,0xfc2082,0xfd0410],[384],[53,138,147,156,197],[(0,46),(0,48),(0,57),(0,147),(0,148),(0,149),(2,71),(19,82)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104104,0x208208,0x82083f,0xfc2082,0xfd0410],[],[23,31],[(1,75),(4,86),(12,150)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104104,0x208208,0x83f820,0xfc2082,0xfd0410],[],[11,94,122,124,160,225],[(0,147),(0,151),(7,20),(18,57),(20,147)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104104,0x208fc8,0x820820,0xfc2082,0xfd0410],[],[23,185,197,225,330,331],[(2,147),(4,32),(8,19),(18,148),(20,149)]),
  ([0x3f,0xfc0,0x104104,0x23f208,0x410410,0x83f820,0xfc1041,0xfc2082],[389],[0,44,53,63,332],[(0,54),(0,68),(0,152),(1,54),(2,76),(6,54),(6,152),(7,54),(12,76)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x10413f,0x208208,0x82083f,0xfc2082,0xfd0410],[],[23,31,151],[(0,77),(2,77),(12,150)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff820],[390],[53,122],[(2,78),(19,81)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082,0xfff208],[391],[63,122],[(2,70),(19,114)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x10413f,0x208208,0x83f820,0xfc2082,0xfd0410],[],[11,64,94,122,225,248],[(0,24),(0,148),(2,67),(18,54),(20,147)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208fc8,0x82083f,0xfc2082,0xfd0410],[],[23,185,197,225,331,333],[(2,38),(2,148),(8,31),(12,152),(18,148)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x23f208,0x82083f,0xfc2082,0xfd0410],[],[31,130,178,197,334],[(0,32),(0,48),(14,152),(18,149)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104fc4,0x208208,0x83f820,0xfc2082,0xfd0410],[],[0,53,71,143],[(0,30),(0,67),(0,149),(0,151),(2,67),(2,149),(7,24),(10,24)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208fc8,0x83f820,0xfc2082,0xfd0410],[],[0,71,199,207,225],[(0,20),(0,46),(2,42),(2,149)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x23f208,0x83f820,0xfc2082,0xfd0410],[],[53,122],[(0,27),(2,72),(20,83)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff820],[394],[53,65],[(2,84),(13,80)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082,0xfff410],[395],[53,65],[(2,85),(13,112)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff410],[397],[53,65],[(2,73),(6,117)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082,0xfff208],[398],[65,142],[(2,69),(18,116)]),
  ([0x3f,0xfc0,0x3f000,0x104104,0x208208,0x82083f,0xfc1041,0xfc2082,0xfd0410],[],[151,185,335],[(1,74),(4,113),(18,27),(18,150)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x83f820,0xfc0000,0xfd0410],[],[10,50,96,127,225,233,252,336],[(20,151)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x10413f,0x208208,0x83f820,0xfc0000,0xfd0410],[],[10,50,61,94,96,109,233,252,261,336],[])
]
def t4_L10 : List StRec := [
  ([0x3f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc0fc0,0xfff000],[],[0,18,19],[(0,1),(0,2),(1,1),(2,1),(2,2),(3,2),(18,0),(19,0),(22,0)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff000],[5],[7,31],[(4,6),(4,7),(6,4),(6,5),(18,3)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc1041,0xfff000],[8],[43,44,54],[(0,12),(4,9),(4,10),(7,11),(12,2),(12,3),(12,8)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x410410,0x820820,0xfc2082,0xfff000],[10],[31,44,66,72,75,76,77],[(0,17),(4,14),(4,15),(7,16),(12,13),(18,8),(19,4)]),
  ([0x3f,0xfc0,0x3f03f,0x3ffc0,0x41041,0x104104,0x208208,0x410410,0x820820,0xfc2082],[11],[31,80,81,83],[(2,0),(6,18),(12,6),(12,9),(12,14)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0xfc0fc0,0xfff000],[],[9,14,15,16,68,76,90,91,92,93,94],[(0,1),(18,19),(18,20)]),
  ([0x3f,0xfc0,0x3f03f,0x3ffc0,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410],[12],[7,36],[(0,0),(2,7),(2,10),(2,15),(12,7),(12,10),(12,15)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x43f410,0x820820,0xfc003f,0xfc0fc0],[],[0,17,68,78,95,96,97,98,99,100,101],[(1,19),(7,19),(10,1)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfc003f,0xfff410],[],[17,65,102,103],[(1,12),(1,17),(4,18),(6,2),(6,21),(12,11),(12,16)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfc0fc0,0xfd0410],[22],[0,23],[(2,23),(2,24),(7,25),(18,22)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff000],[18,29,30],[44,50,53],[(0,16),(0,26),(0,28),(0,29),(0,30),(0,31),(4,27),(7,16),(7,26),(7,28),(7,29),(19,27)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfc003f,0xfd0410],[32],[23,31,64],[(1,34),(4,33),(12,23),(12,32),(12,35)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff000],[20,54,55],[0,62,63,138,139,144],[(0,11),(0,36),(0,38),(0,39),(0,41),(0,42),(0,43),(0,44),(1,11),(1,36),(4,40),(18,37)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfc003f,0xfd0410],[56],[23,31,148,151],[(1,46),(4,45),(6,47),(12,24),(12,32)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfc003f,0xfd0410],[59],[23,103],[(1,50),(4,48),(4,49),(10,8),(12,51),(18,36),(20,26)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x23f208,0x410410,0x820820,0xfc1041],[60,61,70],[5,39,44,56,82],[(0,18),(0,54),(0,56),(1,57),(2,55),(6,10),(6,53),(12,52)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfc0fc0,0xfd0410],[74],[10,23,94,104],[(2,36),(2,60),(7,59),(10,16),(12,29),(18,48),(18,58),(22,4)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[16,75,76],[44,75,83,179,180],[(0,22),(0,33),(0,45),(0,62),(0,63),(0,64),(0,65),(6,9),(6,37),(6,61),(12,27)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfc0fc0,0xfd0410],[22],[23,94,97,104],[(0,67),(2,28),(2,38),(7,66),(12,39),(14,13),(18,49),(18,58)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfc0fff,0xfd0410],[85,86,87],[22,64,186],[(1,68),(2,29),(2,39),(7,68),(12,29),(12,39)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x43f410,0x820820,0xfc2082],[21,88,89],[65,78,107,188,189,190,191],[(0,25),(0,34),(0,46),(0,68),(0,70),(0,71),(6,14),(6,27),(6,40),(6,69)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x83f820,0xfc0fc0,0xfd0410],[22],[0,71,94,194],[(0,8),(0,73),(2,41),(7,17),(7,72),(10,28),(18,54)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x43f410,0x820820,0xfc1041],[93,94,96],[39,107,157,184],[(0,50),(0,59),(0,66),(4,55),(6,15),(6,68),(12,74)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x83f820,0xfc003f,0xfd0410],[],[11,103,120,122,198],[(1,12),(1,72),(4,56),(6,3),(12,26),(12,75),(18,11)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff03f],[97,98,99],[19,31],[(4,62),(10,53),(12,42),(20,29)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfff410],[100,101,102],[16,53,145,146,147],[(0,17),(0,21),(0,30),(0,35),(0,43),(0,51),(0,60),(0,75),(2,47),(2,67),(2,73),(6,12),(10,70),(20,63)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc0fc0,0xfc2fc2,0xfd0410],[22],[23,53],[(2,31),(2,44),(7,71),(18,64)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc003f,0xfc2082,0xfd0410],[105],[23,31,64],[(1,76),(1,77),(4,76),(4,77),(12,78),(18,32),(20,32)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc0fc0,0xfc2082,0xfd0410],[22],[23,53],[(4,24),(7,81),(7,82),(10,23),(18,79),(18,80)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x43f410,0x83f83f,0xfc0000],[],[65,105],[(2,84),(10,83),(13,78),(18,47),(21,35)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x4107f,0x104104,0x208208,0x410410,0x820820,0xfc2082],[107],[23,83],[(1,85),(12,76),(12,81)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410],[],[7,23,104,202],[(0,84),(2,77),(2,82),(12,33),(12,46)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x410410,0x82083f,0xfc2082],[109],[23,83],[(0,85),(12,76),(12,79)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410],[],[23,202],[(0,83),(2,34),(2,45),(12,77),(12,80)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfff000],[114],[0,7,61,203],[(4,3),(10,87),(10,88),(20,86)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[115,116,118],[44,71,120,179,208],[(0,53),(0,90),(6,6),(12,89)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410,0xfff000],[123],[31,36,203,210,211],[(6,4),(10,92),(20,29),(20,87),(20,91)]),
  ([0x3f,0xfc0,0x3f03f,0x82082,0x104104,0x208208,0x410410,0x83f820,0xfc1041],[122,124,133],[29,44,184,205],[(0,86),(0,92),(0,95),(2,94),(6,7),(6,62),(6,96),(12,93)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xfff000],[137],[31,36,198,203,216],[(6,5),(10,95),(12,42),(20,88),(20,91)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x10413f,0x208208,0x410410,0x820820,0xfc2082],[141],[23,218],[(0,97),(12,79),(12,81)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410],[140],[6,23],[(2,22),(2,25),(12,80),(12,82)]),
  ([0x3f,0xfc0,0x3f000,0x3ffff,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410],[147,148],[0,31,211],[(2,53),(2,62),(2,68),(12,53),(12,62),(12,68)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x820820,0xfd0410],[152,153],[6,23,104],[(0,83),(0,84),(0,99),(2,63),(2,70),(6,83),(6,84),(8,18),(10,98),(12,63),(12,70),(14,18),(20,98)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfc0000,0xfff410],[],[17,64,65,94,210],[(0,101),(0,102),(1,101),(2,67),(3,67),(12,16),(12,73),(13,16),(13,73),(20,100),(21,100)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfc0000,0xfff410],[],[17,65,94,148,151,178],[(0,60),(0,105),(1,51),(4,104),(6,75),(6,101),(7,21),(12,11),(18,103),(21,100)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfc0000,0xfff410],[],[0,9,13,15,16,22,50,54,61,66,102,143,160,178,199,210],[(0,102)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x820820,0xfd0410],[],[6,23],[(2,64),(2,71),(12,64),(12,71)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[157],[7,31],[(2,106),(4,107),(6,52),(6,74),(6,93)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff43f],[162,163,164],[19,31],[(4,109),(10,108),(12,96),(20,57)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[142,154,165],[25,30,162,200,201,240,241],[(0,85),(0,97),(0,107),(0,109),(1,85),(1,107),(1,109),(6,55),(6,94),(7,55)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[142],[60,75,83],[(0,7),(0,62),(0,110),(0,111),(6,9),(12,56),(12,59),(12,95)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x43f410,0x820820,0xfc2082],[141],[60,78,83],[(0,15),(0,68),(0,110),(0,112),(6,14),(12,54),(12,66),(12,92)]),
  ([0x3f,0xfc0,0xfff,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[143,167,168],[60,120,205,244],[(0,106),(0,108),(7,106),(7,108)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[167],[60,83,120],[(0,10),(0,53),(0,111),(0,112),(6,6),(12,18),(12,50),(12,86)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x104104,0x208208,0x410410,0x820820,0xfc1041,0xfc2082],[170],[23,185,247],[(0,113),(0,114),(1,111),(2,12),(2,48),(2,88),(6,113),(7,111),(8,19),(8,103),(12,12),(12,48),(12,88),(14,19)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfd0410],[141],[16,23,185,197],[(0,115),(1,110),(2,17),(2,19),(2,49),(2,87),(2,100),(7,112),(12,20),(12,58),(12,72),(12,91)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc0000,0xfc2082],[],[12,30,53,60,61,101,143,160,178,197,199,248,251],[(6,113),(7,113),(22,105)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc0000,0xfc2082],[],[11,50,53,60,61,101,120,143,160,178,199,248],[(0,113),(0,115),(7,113),(7,115),(8,104)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x83f820,0xfc0000,0xfd0410],[],[0,11,22,50,61,120,143,160,178,194,198,199,210,252],[(0,115),(1,114),(17,101)]),
  ([0x3f,0xfc0,0x3f03f,0x41041,0x104104,0x208208,0x410410,0x820820,0xfc2082,0xfff082],[173],[31,44,66,253],[(6,89),(6,116),(7,98),(12,61),(12,69)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfd0fff],[174,175],[31,156],[(2,65),(2,90),(12,65),(12,90)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[],[0,7,23,36,61,77,143,160,164,198,210,223],[(0,99)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x82fc2,0x104104,0x208208,0x820820,0xfd0410],[178,182,185],[23,104,202],[(0,119),(0,121),(0,122),(2,46),(4,120),(6,119),(6,121),(8,40),(8,66),(10,117),(10,118),(12,46),(14,66),(18,120),(20,117),(20,118)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x82fff,0x104104,0x208208,0x820820,0xfd0410],[],[18,23],[(2,124),(2,125),(18,123),(20,117)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x10413f,0x208208,0x820820,0xfd0410],[187,188,189],[6,23,104],[(0,84),(0,119),(0,127),(0,131),(0,132),(2,25),(2,70),(2,130),(8,50),(10,129),(12,126),(14,54),(20,118),(20,128)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x82083f,0xfc2082],[184,194,219,227,228],[],[(0,85),(0,134),(0,136),(0,137),(0,139),(0,140),(0,141),(0,142),(0,143),(0,144),(0,145),(6,55),(13,135),(18,133),(19,138)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x82083f,0xfd0410],[186,231,232],[23,104,202],[(0,121),(0,127),(0,148),(0,150),(0,152),(2,34),(2,147),(2,149),(4,151),(8,27),(8,59),(12,33),(12,126),(14,92),(18,120),(18,123),(18,146)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfd043f],[243,244],[23,164,288],[(2,153),(4,154),(8,69),(18,146),(20,128)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x43f410,0x83f820,0xfc2082],[196,245,246,250],[],[(0,70),(0,112),(0,124),(0,147),(0,153),(0,155),(0,156),(0,157),(0,158),(0,159),(0,160),(7,118),(7,133)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104fc4,0x208208,0x820820,0xfd0410],[187,253,254,256],[0,7,23,104],[(0,84),(0,148),(2,82),(2,161),(2,162),(6,119),(8,76),(12,134)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x43f410,0x820820,0xfc2082],[240,250,257,258,262],[],[(0,110),(0,125),(0,130),(0,149),(0,163),(0,164),(0,165),(0,167),(0,168),(1,120),(1,154),(1,166),(6,135)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208fc8,0x820820,0xfd0410],[178,256,265,266],[0,7,23,104],[(0,131),(0,150),(2,77),(2,161),(2,169),(6,121),(8,81),(18,136)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfd0fd0],[267],[0,23],[(2,162),(2,169),(18,137)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0xbffc2,0x104104,0x208208,0x820820,0xfd0410],[268],[165,290],[(2,156),(2,165),(18,141)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[269],[0,7,61,164],[(0,74),(0,122),(0,132),(0,152),(2,158),(4,166),(18,140)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410,0xfd2fd2],[267],[23,165],[(2,159),(2,168),(18,143)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0x83f83f,0xfc2082],[150,274,275],[44,120,179,282,292],[(0,108),(0,172),(0,174),(7,106),(7,171),(7,173),(13,170)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0x83ffe0,0xfc2082],[281,282,283],[60,179,296],[(0,108),(2,170),(7,171),(7,174)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff8a2],[252,284,285],[44,60,297],[(0,173),(0,174),(7,173),(7,174)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x83f820,0xfc2082],[219,255,262,272],[],[(0,63),(0,111),(0,126),(0,175),(0,176),(0,177),(0,178),(0,179),(0,180),(0,181),(0,182),(0,183),(19,135)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x82083f,0xfd0410],[189,293,294,295],[23,31,36,44,151,216],[(0,83),(0,127),(0,185),(2,136),(12,80),(12,161),(12,184),(14,79)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082,0xfff082],[251,284,299],[44,60,63,122],[(0,90),(0,186),(0,187),(0,188),(7,57),(7,98),(7,128),(13,138)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410,0xfd043f],[300],[23,31,211],[(2,139),(12,162),(12,184)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x104fff,0x208208,0x820820,0xfd0410],[],[23,300],[(2,189),(10,129),(12,155),(12,177)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x820820,0xfd0410],[286,301,302],[6,23,104],[(0,131),(0,185),(0,191),(2,22),(2,63),(2,130),(2,189),(2,190),(6,83),(6,148),(8,86),(12,147),(12,175),(12,186),(14,56)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410,0xfd0fd0],[304,305],[23,77,104],[(2,190),(8,89),(10,98),(12,90),(12,153),(12,178),(12,187)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x13f13f,0x208208,0x820820,0xfd0410],[306],[31,211,305],[(2,141),(12,157),(12,180)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410,0xfff410],[307],[31,36,77,190,210,211],[(0,99),(0,132),(0,191),(2,142),(6,52),(12,158),(12,181),(12,188),(20,57)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410,0xfd453f],[308],[23,31,211],[(2,145),(12,160),(12,183)]),
  ([0x3f,0x82082,0x104fc4,0x208208,0x410410,0x83f820,0xfc1041],[208,310,315],[],[(0,192),(0,193),(0,194),(1,193),(1,194),(2,192),(3,192),(4,193),(4,194)]),
  ([0x3f,0xfc0,0x41041,0x10413f,0x23f208,0x410410,0x820820,0xfc2082],[218,228,240,326,335],[],[(0,97),(0,136),(0,196),(0,197),(0,198),(0,199),(0,200),(1,136),(1,196),(1,198),(1,199),(6,94),(12,135),(12,195),(13,135),(13,195)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23f23f,0x410410,0x820820,0xfc2082],[228,339,340,343],[31,138,201],[(0,109),(0,137),(0,196),(0,204),(1,139),(1,202),(1,203),(12,195),(18,138),(18,201)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x23ffc8,0x410410,0x820820,0xfc2082],[345,346,347],[25,41,138,279],[(0,107),(0,109),(0,140),(0,198),(0,206),(0,207),(1,142),(1,202),(2,205),(12,192)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x202000,0x23f208,0x410410,0x820820,0xfc2082],[228,351,353,356,357],[44,63,144,240,319],[(0,210),(0,211),(0,212),(0,213),(1,211),(2,209),(18,193),(18,208)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff28a],[263,360,361],[44,63,64,241],[(0,144),(0,200),(0,203),(0,204),(0,207),(0,214),(1,144),(1,203),(12,215),(18,194)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082,0xfff082],[264,360,366],[30,31,44,63,324],[(0,65),(0,96),(0,190),(0,216),(0,217),(0,218),(1,146),(19,195)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xfd043f],[368],[23,31,216],[(4,196),(12,169),(12,184)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x82083f,0xfd0410],[265,362,369],[23,104,202],[(0,150),(0,185),(0,220),(2,45),(2,149),(2,175),(2,216),(2,219),(6,150),(6,185),(8,37),(8,95),(12,45),(12,149),(12,175),(12,216),(12,219),(14,95)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0x820fff,0xfd0410],[],[23,104,190],[(2,219),(4,151),(12,163),(12,176)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xfd0fd0],[234,370],[23,77,104],[(2,186),(2,216),(12,65),(12,178),(12,217),(14,61),(18,154)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0x83f83f,0xfd0410],[371],[31,202],[(2,197),(12,164),(12,179)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xfff410],[372],[31,36,77,190,198,216],[(0,152),(0,220),(4,198),(6,93),(6,191),(12,96),(12,181),(12,218),(18,166)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xff0c3f],[374],[23,31,104],[(4,199),(12,167),(12,182)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd043f,0xfd0fd0],[378],[77,164],[(2,187),(2,217),(8,116),(12,187),(12,217)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd043f,0xfff410],[379],[31,164],[(2,171),(2,202),(12,188),(12,218)]),
  ([0x3f,0xfc0,0x3f000,0x4107f,0x104104,0x208208,0x820820,0xfc2082,0xfd0410],[185,383,385],[23,31,44,284],[(0,51),(0,222),(0,223),(0,224),(1,130),(2,51),(2,222),(2,223),(2,224),(4,130),(12,72),(12,114),(14,72),(18,221),(20,221)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x82083f,0xfc2082,0xfd0410],[186,387,388],[23,31,44,151,259],[(0,60),(0,67),(0,100),(0,120),(0,222),(0,226),(0,230),(0,231),(2,229),(4,149),(12,58),(12,225),(14,91),(14,113),(18,221),(18,227),(18,228)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfc20bf,0xfd0410],[392],[31,147],[(1,163),(4,125),(7,157),(10,156),(18,227),(20,228)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x83f820,0xfc2082,0xfd0410],[186,196,393],[0,53,64,122],[(0,30),(0,35),(0,73),(0,87),(0,100),(0,115),(0,221),(0,223),(0,229),(0,232),(0,233),(0,234),(6,48),(7,235),(7,236),(10,147),(20,126)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208fc8,0x820820,0xfc2082,0xfd0410],[265,383,396],[0,23,225],[(0,47),(0,75),(0,103),(0,118),(0,224),(0,230),(0,233),(2,43),(2,49),(2,221),(2,231),(2,234),(4,237),(4,238),(8,88),(18,175)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfc2fc2,0xfd0410],[399],[23,53],[(1,164),(4,237),(7,155),(10,236),(18,177),(20,179)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfd0410,0xfd0fd0],[267],[53,77],[(1,165),(4,238),(7,124),(10,235),(18,176),(20,180)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x410410,0x82083f,0xfc0000],[],[23,217],[(0,185),(1,119),(5,222),(11,47),(17,24),(19,239)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x43f410,0x82083f,0xfc0000],[],[65,217],[(2,127),(3,222),(10,148),(13,23),(13,35),(20,239)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x82083f,0xfc0000,0xfd0410],[],[23,31,151],[(0,226),(3,121),(11,150),(12,32),(12,234),(21,239)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x43f410,0x83f820,0xfc0000],[],[0,105],[(3,78),(5,234),(11,234),(12,131),(18,131)]),
  ([0x3f,0xfc0,0x3f000,0x104104,0x208208,0x820820,0xfc1041,0xfc2082,0xfd0410],[402,403,404],[53,64,185],[(0,78),(0,239),(1,161),(2,78),(2,239),(4,161),(6,239),(7,161),(8,239),(10,161),(12,78),(12,239),(14,239),(18,161),(20,161)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfc413f,0xfd0410],[408],[23,31,64],[(0,151),(2,123),(12,227),(12,235)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x820820,0xfc0000,0xfd0410],[],[10,23,104,203,331],[(0,101),(0,104),(0,240),(2,36),(2,231),(5,224),(11,67),(12,28),(12,229),(20,232),(21,230)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x83f820,0xfc0000,0xfd0410],[],[11,64,94,122,210],[(0,229),(0,240),(0,241),(9,224),(12,26),(12,233),(13,73),(17,101),(20,223),(21,60)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x43f410,0x82083f,0xfc0000],[],[78,92,105,227,237,254,338,339],[(0,105),(3,51),(5,231),(11,233),(11,240),(13,51),(17,41),(19,231),(21,233),(21,240)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfc2fc2,0xfd0410],[410],[22,23],[(0,129),(2,236),(2,237),(18,189)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208fc8,0x410410,0x83f820,0xfc0000],[],[50,71,92,96,199,217],[(0,240),(5,223),(8,240),(9,75),(12,240),(13,223),(17,75),(21,75),(22,223)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410,0xfe083f],[412],[23,31,44],[(4,219),(6,117),(12,228),(12,238)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208fc8,0x82083f,0xfc0000,0xfd0410],[],[23,104,203,331,333],[(0,105),(0,230),(2,38),(5,105),(5,230),(6,230),(11,230),(12,38),(17,38),(19,105),(19,230),(21,230)])
]
def t4_L11 : List StRec := [
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc003f,0xfc0fc0],[13],[19,23,24,42,77,79,104],[(0,7),(1,4),(1,6),(2,8),(4,1),(4,2),(4,3),(7,4),(8,0),(8,5),(12,8),(14,5),(18,1),(18,2),(18,3)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfc003f,0xfd0410],[33,34,57],[23,31,44,64,103],[(0,8),(0,11),(0,13),(0,14),(0,19),(0,23),(0,24),(1,20),(1,22),(4,15),(4,17),(6,9),(6,16),(6,18),(6,21),(6,26),(12,3),(12,10),(12,12),(12,25),(14,2)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0xfc0000],[106],[23,105],[(0,32),(0,33),(1,30),(4,11),(5,13),(7,31),(13,29),(18,27),(21,28)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff000],[123,138,139],[31,156,203],[(0,1),(0,24),(0,34),(0,36),(0,38),(6,1),(6,24),(6,34),(6,36),(6,38),(10,35),(10,37),(20,35),(20,37)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x410410,0x820820,0xfc0000],[140],[23,217],[(0,39),(0,40),(1,39),(1,40),(10,9),(11,9),(20,28),(21,28)]),
  ([0x3f,0xfc0,0x3f000,0x3ffff,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc0000],[144,145,146],[0,31,44],[(0,41),(1,19),(2,41),(3,24),(4,19),(5,24),(12,41),(13,24),(16,24),(18,19),(19,24),(22,24)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x83f83f,0xfc0000],[149,150,151],[44,105,122,238],[(0,29),(2,42),(4,42),(5,29),(13,8),(13,25),(13,43),(13,44),(13,45),(14,29),(15,8),(15,25),(15,43),(15,44),(16,29),(19,8),(19,25),(19,44),(21,8),(21,25),(21,44)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104fff,0x208208,0x410410,0x820820,0xfc0000],[140],[23,217],[(0,46),(1,46),(10,26),(11,26),(20,26),(21,26)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x104104,0x208208,0x410410,0x820820,0xfc2082],[141,143,154],[23,60,83],[(0,30),(0,32),(0,39),(0,49),(0,50),(0,51),(0,52),(0,53),(2,6),(2,41),(2,47),(2,48),(12,15),(12,22),(12,37),(14,4)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x83f820,0xfc0000],[169],[50,105,120,239],[(0,53),(0,57),(0,58),(1,54),(3,2),(5,23),(6,50),(6,56),(7,55),(10,16),(13,1),(13,24),(16,5),(16,38),(16,44),(18,14),(19,7),(19,8),(23,34)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410],[140,171,172],[23,104,202],[(0,31),(0,33),(0,40),(0,41),(0,42),(0,46),(0,60),(0,61),(2,4),(2,17),(2,20),(2,35),(2,59),(6,31),(6,33),(6,40),(12,4),(12,17),(12,20),(12,35),(12,59)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x43f410,0x820820,0xfc0000],[140],[78,105,239,254],[(0,45),(0,51),(1,19),(1,55),(1,58),(3,3),(6,51),(7,55),(7,58),(10,5),(10,18),(11,21),(13,3),(16,36),(16,43),(20,5),(20,18),(21,21),(22,36)]),
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc0000,0xfff000],[],[0,9,13,15,16,18,19,23,50,54,61,66,77,102,143,160,178,199,203,210,254],[(0,45),(16,45)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82fc2,0x104104,0x208208,0x820820,0xfd0410],[178,186,187,270],[],[(0,31),(0,62),(0,63),(0,64),(0,66),(0,67),(0,69),(0,71),(0,72),(0,73),(0,74),(0,75),(2,20),(2,51),(2,68),(2,70),(8,22),(12,30),(18,65)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x208208,0x410410,0x83f820,0xfc2082],[196,272,273],[],[(0,52),(0,76),(0,77),(0,78),(7,76),(7,77)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x820820,0xfd0410],[189,271,286],[],[(0,40),(0,42),(0,64),(0,80),(0,82),(0,83),(0,84),(0,85),(0,86),(0,87),(0,88),(2,32),(2,65),(6,69),(12,35),(12,53),(12,68),(12,79),(12,81),(14,15)]),
  ([0x3f,0xfc0,0x41041,0x104104,0x23f208,0x410410,0x820820,0xfc2082],[219,240,309],[],[(0,49),(0,65),(0,90),(0,91),(0,92),(0,93),(0,94),(1,65),(1,91),(1,92),(6,89)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfd0410],[186,295,362,373],[],[(0,33),(0,66),(0,80),(0,96),(0,97),(0,98),(0,99),(0,100),(0,101),(0,102),(2,39),(2,90),(6,71),(6,84),(12,17),(12,50),(12,70),(12,79),(12,95),(14,37)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfd043f],[375,376,377],[23,31,164,211],[(0,48),(0,60),(0,67),(0,82),(0,96),(0,103),(0,104),(4,91),(6,72),(6,85),(6,99),(10,77),(12,59),(12,81),(12,95)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410,0xfff410],[307,380,381],[0,7,31,211],[(0,47),(0,48),(0,61),(0,74),(0,87),(0,101),(0,104),(4,92),(6,47),(6,48),(6,74),(6,87),(6,101),(6,104),(10,76),(18,92),(20,76)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x104104,0x208208,0x820820,0xfc2082,0xfd0410],[186,383,386],[],[(0,25),(0,55),(0,105),(0,106),(0,107),(0,108),(0,109),(0,110),(0,111),(1,70),(2,25),(2,55),(2,106),(2,107),(2,108),(2,109),(2,110),(2,111),(4,70),(7,68),(10,68),(12,54),(18,79),(20,79)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x43f410,0x83f820,0xfc0000],[246,400,401,405],[0,65,105],[(0,29),(0,115),(1,116),(2,69),(7,27),(7,28),(10,80),(10,112),(10,113),(10,114),(12,71),(13,28),(16,80),(16,112),(16,113),(16,114),(18,71),(21,29),(23,69)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x10413f,0x208208,0x43f410,0x820820,0xfc0000],[271,406,407],[65,107,217,337],[(0,43),(0,113),(1,11),(1,16),(1,36),(1,114),(1,117),(1,118),(1,119),(2,66),(3,106),(10,66),(13,10),(13,57),(13,108),(16,43),(16,113),(20,106),(21,108),(22,11),(22,16),(22,36),(22,114),(22,117),(22,118),(22,119)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x43f410,0x82083f,0xfc0000],[246,295,409],[65,105,107,238],[(0,29),(0,44),(0,113),(0,120),(1,105),(2,64),(4,84),(4,112),(4,118),(4,122),(6,115),(7,9),(7,14),(7,34),(7,121),(13,25),(16,119),(18,109),(21,21),(21,23),(21,58),(21,108),(21,119)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x82083f,0xfc0000,0xfd0410],[186,295,411],[23,31,44,151,259],[(0,13),(0,18),(0,38),(0,44),(0,106),(0,114),(0,123),(0,124),(3,62),(5,97),(5,112),(5,120),(6,109),(6,118),(11,112),(12,12),(12,56),(19,109),(19,118),(21,13),(21,18),(21,38),(21,44),(21,106),(21,114),(21,123)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0x820fff,0xfc0000],[413],[23,104,190],[(0,98),(2,86),(4,117),(5,123),(7,63),(9,73),(18,107),(21,111)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0x83f83f,0xfc0000],[118],[31,105],[(0,100),(2,83),(4,83),(5,100),(7,121),(9,121),(18,110),(23,110)])
]
def t4_L12 : List StRec := [
  ([0x3f,0xfc0,0xfff,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc0000],[110,140,143],[23,104,105,239],[(0,2),(0,4),(0,5),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,2),(1,5),(1,8),(1,9),(1,10),(1,11),(2,6),(4,0),(4,1),(5,0),(5,1),(6,2),(6,4),(6,8),(6,9),(7,2),(7,8),(7,9),(16,3),(18,0),(18,1),(19,0),(19,1),(22,3)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x820820,0xfd0410],[177,186,271],[],[(0,10),(0,13),(0,15),(0,17),(0,18),(0,19),(2,8),(2,14),(2,16),(6,13),(6,15),(6,17),(6,18),(12,8),(12,14),(12,16)]),
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x82083f,0xfc0000],[273,295,382],[],[(0,2),(0,6),(0,17),(0,23),(0,24),(0,25),(0,26),(2,4),(2,15),(2,22),(4,15),(4,22),(5,2),(5,17),(5,23),(5,24),(5,25),(7,13),(9,13),(13,11),(13,21),(13,23),(14,9),(14,21),(15,23),(16,9),(18,20),(19,1),(19,3),(21,1),(21,20)])
]
def t4_L13 : List StRec := [
  ([0x3f,0xfc0,0x3f000,0x41041,0x82082,0x104104,0x208208,0x410410,0x820820,0xfc0000],[176,271,273],[],[(0,0),(0,1),(0,2),(1,1),(1,2),(2,0),(2,1),(2,2),(3,0),(3,1),(4,1),(5,1),(6,2),(7,2),(8,2),(9,2),(10,2),(11,2),(12,0),(12,1),(12,2),(13,0),(13,1),(14,2),(15,2),(16,0),(16,1),(18,1),(19,1),(22,1)])
]

theorem p6_ess : essChk 9 p6_T p6_roots = true := by decide +kernel
theorem p6_Pok : ∀ x ∈ p6_PB, x.1 < 9 ∧ p6_T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1 := all_PB_ok (by decide +kernel)
theorem p6_Aok : ∀ g ∈ p6_sautos, ∃ perm, autoChk 9 p6_T perm = true ∧ sAutoMatch 9 perm g = true := all_sautos_ok (autos := p6_autos) (by decide) (by decide +kernel)
theorem p6_Cok : ∀ c ∈ ([] : List CutV), CutP 9 p6_T c := by intro c h; cases h
theorem p6_Kok : ∀ qb ∈ p6_kws.map kwToB, ∃ q, kwOKn 9 p6_T q = true ∧ qb = kwToB q := all_kwsB_ok (by decide +kernel)
def p6_ALLPQ : Nat := allPQ 9 0xcc p6_PB 0
def p6_kwsB : List KwB := p6_kws.map kwToB
theorem p6_I3 : LevelN 9 p6_T 3 (([] : List StRec).map Prod.fst) := level_empty 9 p6_T 3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem p6_I4 : LevelN 9 p6_T 4 (p6_L4.map Prod.fst) :=
  levelStep (qmask := 0xcc) (allpq := p6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) p6_Pok p6_Aok p6_Cok p6_Kok p6_I3 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem p6_I5 : LevelN 9 p6_T 5 (p6_L5.map Prod.fst) :=
  levelStep (qmask := 0xcc) (allpq := p6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) p6_Pok p6_Aok p6_Cok p6_Kok p6_I4 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem p6_I6 : LevelN 9 p6_T 6 (p6_L6.map Prod.fst) :=
  levelStep (qmask := 0xcc) (allpq := p6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) p6_Pok p6_Aok p6_Cok p6_Kok p6_I5 (by decide +kernel)
theorem p6_low : LowN 9 p6_roots p6_T 7 :=
  lowFromLevel p6_ess p6_I6 ⟨sortNat p6_roots, by decide +kernel, sortNat_fin p6_roots⟩

theorem c6_ess : essChk 9 c6_T c6_roots = true := by decide +kernel
theorem c6_Pok : ∀ x ∈ c6_PB, x.1 < 9 ∧ c6_T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1 := all_PB_ok (by decide +kernel)
theorem c6_Aok : ∀ g ∈ c6_sautos, ∃ perm, autoChk 9 c6_T perm = true ∧ sAutoMatch 9 perm g = true := all_sautos_ok (autos := c6_autos) (by decide) (by decide +kernel)
theorem c6_Cok : ∀ c ∈ ([] : List CutV), CutP 9 c6_T c := by intro c h; cases h
theorem c6_Kok : ∀ qb ∈ c6_kws.map kwToB, ∃ q, kwOKn 9 c6_T q = true ∧ qb = kwToB q := all_kwsB_ok (by decide +kernel)
def c6_ALLPQ : Nat := allPQ 9 0x111 c6_PB 0
def c6_kwsB : List KwB := c6_kws.map kwToB
theorem c6_I2 : LevelN 9 c6_T 2 (([] : List StRec).map Prod.fst) := level_empty 9 c6_T 2
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c6_I3 : LevelN 9 c6_T 3 (c6_L3.map Prod.fst) :=
  levelStep (qmask := 0x111) (allpq := c6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) c6_Pok c6_Aok c6_Cok c6_Kok c6_I2 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c6_I4 : LevelN 9 c6_T 4 (c6_L4.map Prod.fst) :=
  levelStep (qmask := 0x111) (allpq := c6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) c6_Pok c6_Aok c6_Cok c6_Kok c6_I3 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c6_I5 : LevelN 9 c6_T 5 (c6_L5.map Prod.fst) :=
  levelStep (qmask := 0x111) (allpq := c6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) c6_Pok c6_Aok c6_Cok c6_Kok c6_I4 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c6_I6 : LevelN 9 c6_T 6 (c6_L6.map Prod.fst) :=
  levelStep (qmask := 0x111) (allpq := c6_ALLPQ) (fullVal := 0x1ff) (bound := 0x200) (by decide) rfl (by decide) (by decide) (by decide) c6_Pok c6_Aok c6_Cok c6_Kok c6_I5 (by decide +kernel)
theorem c6_low : LowN 9 c6_roots c6_T 7 :=
  lowFromLevel c6_ess c6_I6 ⟨sortNat c6_roots, by decide +kernel, sortNat_fin c6_roots⟩

def m36_T : Nat := 0x2654b
def m36_roots : List Nat := [0x3f, 0xfc0, 0x3f000, 0x1041, 0x2082, 0x4104, 0x8208, 0x10410, 0x20820]
def m36_emb : List Nat := [2, 1, 0, 8, 7, 6, 14, 13, 12]
theorem m36_ess : essChk 18 m36_T m36_roots = true := by decide +kernel
theorem m36_low : LowN 18 m36_roots m36_T 10 :=
  mkLiftSlice m36_ess (essChk_ok c6_ess).2.1 c6_low (killed := [0x8208, 0x10410, 0x20820]) (embed := m36_emb) (by decide +kernel)

def m44_T : Nat := 0xda61
def m44_roots : List Nat := [0xf, 0xf0, 0xf00, 0xf000, 0x1111, 0x2222, 0x4444, 0x8888]
def m44_emb : List Nat := [7, 6, 5, 11, 10, 9, 15, 14, 13]
theorem m44_ess : essChk 16 m44_T m44_roots = true := by decide +kernel
theorem m44_low : LowN 16 m44_roots m44_T 9 :=
  mkLiftSlice m44_ess (essChk_ok c6_ess).2.1 c6_low (killed := [0xf, 0x1111]) (embed := m44_emb) (by decide +kernel)

def m35n_T : Nat := 0x4d45
def m35n_roots : List Nat := [0x1f, 0x3e0, 0x7c00, 0x421, 0x842, 0x1084, 0x2108, 0x4210]
def m35n_emb : List Nat := [2, 0, 1, 12, 10, 11, 7, 5, 6]
theorem m35n_ess : essChk 15 m35n_T m35n_roots = true := by decide +kernel
theorem m35n_low : LowN 15 m35n_roots m35n_T 9 :=
  mkLiftSlice m35n_ess (essChk_ok p6_ess).2.1 p6_low (killed := [0x2108, 0x4210]) (embed := m35n_emb) (by decide +kernel)

def c8_Z : List SliceD := c8_embeds.map fun e => (e.2.1, e.2.2.1, e.2.2.2.1)
def c8_cuts : List CutV := c8_cutSpecs.map (mkCut c8_Z)

theorem c8_ess : essChk 16 c8_T c8_roots = true := by decide +kernel
theorem c8_Pok : ∀ x ∈ c8_PB, x.1 < 16 ∧ c8_T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1 := all_PB_ok (by decide +kernel)
theorem c8_Aok : ∀ g ∈ c8_sautos, ∃ perm, autoChk 16 c8_T perm = true ∧ sAutoMatch 16 perm g = true := all_sautos_ok (autos := c8_autos) (by decide) (by decide +kernel)
theorem c8_Kok : ∀ qb ∈ c8_kws.map kwToB, ∃ q, kwOKn 16 c8_T q = true ∧ qb = kwToB q := all_kwsB_ok (by decide +kernel)

theorem c8_Zok : ∀ s ∈ c8_Z, SliceN 16 c8_roots c8_T s := by
  have hall : c8_embeds.all (fun e => Nat.beq e.2.2.1 7 && sliceChk 16 9 c8_T p6_T e.2.1 c8_roots p6_roots e.2.2.2.1 e.2.2.2.2) = true := by
    decide +kernel
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  have h := List.all_eq_true.mp hall e he
  simp only [Bool.and_eq_true] at h
  have h7 : e.2.2.1 = 7 := Nat.eq_of_beq_eq_true h.1
  rw [h7]
  exact mkSlice (essChk_ok p6_ess).2.1 p6_low h.2

theorem c8_Cok : ∀ c ∈ c8_cuts, CutP 16 c8_T c := all_cuts_ok c8_Zok (by decide +kernel)
def c8_ALLPQ : Nat := allPQ 16 0x639c c8_PB 0
def c8_kwsB : List KwB := c8_kws.map kwToB
theorem c8_I4 : LevelN 16 c8_T 4 (([] : List StRec).map Prod.fst) := level_empty 16 c8_T 4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_I5 : LevelN 16 c8_T 5 (c8_L5.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I4 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_I6 : LevelN 16 c8_T 6 (c8_L6.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I5 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_C7x0 : levelOK 16 c8_T 0x639c c8_ALLPQ 0xffff 0x10000 6 c8_PB c8_sautos c8_cuts c8_kwsB c8_L6 ((c8_L7.drop (0*24)).take 24) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_C7x1 : levelOK 16 c8_T 0x639c c8_ALLPQ 0xffff 0x10000 6 c8_PB c8_sautos c8_cuts c8_kwsB c8_L6 ((c8_L7.drop (1*24)).take 24) = true := by decide +kernel
theorem c8_I7 : LevelN 16 c8_T 7 (c8_L7.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I6
    (chunks_all _ 24 c8_L7 2 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact c8_C7x0
      · exact c8_C7x1
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_C8x0 : levelOK 16 c8_T 0x639c c8_ALLPQ 0xffff 0x10000 7 c8_PB c8_sautos c8_cuts c8_kwsB c8_L7 ((c8_L8.drop (0*24)).take 24) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_C8x1 : levelOK 16 c8_T 0x639c c8_ALLPQ 0xffff 0x10000 7 c8_PB c8_sautos c8_cuts c8_kwsB c8_L7 ((c8_L8.drop (1*24)).take 24) = true := by decide +kernel
theorem c8_I8 : LevelN 16 c8_T 8 (c8_L8.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I7
    (chunks_all _ 24 c8_L8 2 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact c8_C8x0
      · exact c8_C8x1
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_I9 : LevelN 16 c8_T 9 (c8_L9.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I8 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem c8_I10 : LevelN 16 c8_T 10 (c8_L10.map Prod.fst) :=
  levelStep (qmask := 0x639c) (allpq := c8_ALLPQ) (fullVal := 0xffff) (bound := 0x10000) (by decide) rfl (by decide) (by decide) (by decide) c8_Pok c8_Aok c8_Cok c8_Kok c8_I9 (by decide +kernel)
theorem c8_low : LowN 16 c8_roots c8_T 11 :=
  lowFromLevel c8_ess c8_I10 ⟨sortNat c8_roots, by decide +kernel, sortNat_fin c8_roots⟩

def t4_Z : List SliceD := t4_embeds.map fun e => (e.2.1, e.2.2.1, e.2.2.2.1)
def t4_cuts : List CutV := t4_cutSpecs.map (mkCut t4_Z)

theorem t4_ess : essChk 24 t4_T t4_roots = true := by decide +kernel
theorem t4_Pok : ∀ x ∈ t4_PB, x.1 < 24 ∧ t4_T.testBit x.1 = true ∧ x.2 = Nat.shiftLeft 1 x.1 := all_PB_ok (by decide +kernel)
theorem t4_Aok : ∀ g ∈ t4_sautos, ∃ perm, autoChk 24 t4_T perm = true ∧ sAutoMatch 24 perm g = true := all_sautos_ok (autos := t4_autos) (by decide) (by decide +kernel)
theorem t4_Kok : ∀ qb ∈ t4_kws.map kwToB, ∃ q, kwOKn 24 t4_T q = true ∧ qb = kwToB q := all_kwsB_ok (by decide +kernel)

theorem t4_Zok : ∀ s ∈ t4_Z, SliceN 24 t4_roots t4_T s := by
  have hall : t4_embeds.all (fun e =>
      (Nat.beq e.1 1 && Nat.beq e.2.2.1 11 && sliceChk 24 16 t4_T c8_T e.2.1 t4_roots c8_roots e.2.2.2.1 e.2.2.2.2) ||
      (Nat.beq e.1 3 && Nat.beq e.2.2.1 10 && sliceChk 24 18 t4_T m36_T e.2.1 t4_roots m36_roots e.2.2.2.1 e.2.2.2.2) ||
      (Nat.beq e.1 4 && Nat.beq e.2.2.1 9 && sliceChk 24 16 t4_T m44_T e.2.1 t4_roots m44_roots e.2.2.2.1 e.2.2.2.2) ||
      (Nat.beq e.1 6 && Nat.beq e.2.2.1 9 && sliceChk 24 15 t4_T m35n_T e.2.1 t4_roots m35n_roots e.2.2.2.1 e.2.2.2.2) ||
      (Nat.beq e.1 7 && Nat.beq e.2.2.1 7 && sliceChk 24 9 t4_T c6_T e.2.1 t4_roots c6_roots e.2.2.2.1 e.2.2.2.2)) = true := by
    decide +kernel
  intro s hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
  have h := List.all_eq_true.mp hall e he
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((⟨⟨_, hL⟩, hsc⟩ | ⟨⟨_, hL⟩, hsc⟩) | ⟨⟨_, hL⟩, hsc⟩) | ⟨⟨_, hL⟩, hsc⟩) | ⟨⟨_, hL⟩, hsc⟩)
  · rw [Nat.eq_of_beq_eq_true hL]; exact mkSlice (essChk_ok c8_ess).2.1 c8_low hsc
  · rw [Nat.eq_of_beq_eq_true hL]; exact mkSlice (essChk_ok m36_ess).2.1 m36_low hsc
  · rw [Nat.eq_of_beq_eq_true hL]; exact mkSlice (essChk_ok m44_ess).2.1 m44_low hsc
  · rw [Nat.eq_of_beq_eq_true hL]; exact mkSlice (essChk_ok m35n_ess).2.1 m35n_low hsc
  · rw [Nat.eq_of_beq_eq_true hL]; exact mkSlice (essChk_ok c6_ess).2.1 c6_low hsc

theorem t4_Cok : ∀ c ∈ t4_cuts, CutP 24 t4_T c := all_cuts_ok t4_Zok (by decide +kernel)
def t4_ALLPQ : Nat := allPQ 24 0x4f83a5 t4_PB 0
def t4_kwsB : List KwB := t4_kws.map kwToB
theorem t4_I6 : LevelN 24 t4_T 6 (([] : List StRec).map Prod.fst) := level_empty 24 t4_T 6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C7x0 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 6 t4_PB t4_sautos t4_cuts t4_kwsB [] ((t4_L7.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C7x1 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 6 t4_PB t4_sautos t4_cuts t4_kwsB [] ((t4_L7.drop (1*16)).take 16) = true := by decide +kernel
theorem t4_I7 : LevelN 24 t4_T 7 (t4_L7.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I6
    (chunks_all _ 16 t4_L7 2 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact t4_C7x0
      · exact t4_C7x1
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x0 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x1 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x2 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x3 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x4 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x5 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x6 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x7 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x8 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C8x9 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 7 t4_PB t4_sautos t4_cuts t4_kwsB t4_L7 ((t4_L8.drop (9*16)).take 16) = true := by decide +kernel
theorem t4_I8 : LevelN 24 t4_T 8 (t4_L8.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I7
    (chunks_all _ 16 t4_L8 10 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact t4_C8x0
      · exact t4_C8x1
      · exact t4_C8x2
      · exact t4_C8x3
      · exact t4_C8x4
      · exact t4_C8x5
      · exact t4_C8x6
      · exact t4_C8x7
      · exact t4_C8x8
      · exact t4_C8x9
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x0 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x1 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x2 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x3 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x4 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x5 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x6 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x7 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (7*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x8 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (8*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x9 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (9*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x10 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (10*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x11 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (11*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x12 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (12*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x13 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (13*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x14 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (14*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C9x15 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 8 t4_PB t4_sautos t4_cuts t4_kwsB t4_L8 ((t4_L9.drop (15*16)).take 16) = true := by decide +kernel
theorem t4_I9 : LevelN 24 t4_T 9 (t4_L9.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I8
    (chunks_all _ 16 t4_L9 16 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact t4_C9x0
      · exact t4_C9x1
      · exact t4_C9x2
      · exact t4_C9x3
      · exact t4_C9x4
      · exact t4_C9x5
      · exact t4_C9x6
      · exact t4_C9x7
      · exact t4_C9x8
      · exact t4_C9x9
      · exact t4_C9x10
      · exact t4_C9x11
      · exact t4_C9x12
      · exact t4_C9x13
      · exact t4_C9x14
      · exact t4_C9x15
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x0 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x1 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (1*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x2 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (2*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x3 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (3*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x4 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (4*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x5 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (5*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x6 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (6*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C10x7 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 9 t4_PB t4_sautos t4_cuts t4_kwsB t4_L9 ((t4_L10.drop (7*16)).take 16) = true := by decide +kernel
theorem t4_I10 : LevelN 24 t4_T 10 (t4_L10.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I9
    (chunks_all _ 16 t4_L10 8 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact t4_C10x0
      · exact t4_C10x1
      · exact t4_C10x2
      · exact t4_C10x3
      · exact t4_C10x4
      · exact t4_C10x5
      · exact t4_C10x6
      · exact t4_C10x7
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C11x0 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 10 t4_PB t4_sautos t4_cuts t4_kwsB t4_L10 ((t4_L11.drop (0*16)).take 16) = true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_C11x1 : levelOK 24 t4_T 0x4f83a5 t4_ALLPQ 0xffffff 0x1000000 10 t4_PB t4_sautos t4_cuts t4_kwsB t4_L10 ((t4_L11.drop (1*16)).take 16) = true := by decide +kernel
theorem t4_I11 : LevelN 24 t4_T 11 (t4_L11.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I10
    (chunks_all _ 16 t4_L11 2 (by omega) (by decide +kernel) (by
      intro i hi; interval_cases i
      · exact t4_C11x0
      · exact t4_C11x1
    ))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_I12 : LevelN 24 t4_T 12 (t4_L12.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I11 (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem t4_I13 : LevelN 24 t4_T 13 (t4_L13.map Prod.fst) :=
  levelStep (qmask := 0x4f83a5) (allpq := t4_ALLPQ) (fullVal := 0xffffff) (bound := 0x1000000) (by decide) rfl (by decide) (by decide) (by decide) t4_Pok t4_Aok t4_Cok t4_Kok t4_I12 (by decide +kernel)
theorem t4_low : LowN 24 t4_roots t4_T 14 :=
  lowFromLevel t4_ess t4_I13 ⟨sortNat t4_roots, by decide +kernel, sortNat_fin t4_roots⟩

def t36_emb : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 26, 27, 28, 29]
set_option maxRecDepth 20000 in
theorem t36_ess : essChk 36 targetNat inputs36 = true := by decide +kernel
set_option maxRecDepth 20000 in
theorem t36_low : LowN 36 inputs36 targetNat 16 :=
  mkLiftSlice t36_ess (essChk_ok t4_ess).2.1 t4_low (killed := [0xfc0000, 0xfc0000000]) (embed := t36_emb) (by decide +kernel)

theorem roots36_nodup : (inputs36.map (W 36)).Nodup := by decide +kernel

theorem lower16 (C : Circuit) (hm : Monotone2 C)
    (hrep : Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit targetNat (6 * i.val + j.val)) C) :
    16 ≤ C.size := by
  let roots36 := inputs36.map (W 36)
  have hgoal : (execute C.gates roots36).getD C.output zero = W 36 targetNat := by
    apply bit_ext; intro r
    let u : Fin 6 := ⟨r.val / 6, by omega⟩
    let v : Fin 6 := ⟨r.val % 6, by omega⟩
    have huv : 6 * u.val + v.val = r.val := by simp [u, v]; omega
    have hmap : roots36.map (bit r) = oneEach u v := by
      have h1 : roots36.map (bit r) = inputs36.map (fun c => c.testBit (6 * u.val + v.val)) := by
        simp only [roots36, List.map_map, Function.comp_def, bit_W, huv]
      rw [h1, input_bits36 u v]
    rw [← b_read, execute_bits C.gates r roots36 (fun g hg => (hm g hg).1), hmap]
    have hev : C.eval (oneEach u v) = Nat.testBit targetNat (6 * u.val + v.val) := hrep u v
    rw [huv] at hev
    rw [bit_W]
    exact hev
  obtain ⟨_, hprop, hess⟩ := essChk_ok t36_ess
  have hout_mem : W 36 targetNat ∈ execute C.gates roots36 := by
    rw [← hgoal]
    have hne : (execute C.gates roots36).getD C.output zero ≠ zero := hgoal.symm ▸ hprop.1
    rw [List.getD_eq_getElem?_getD] at hne ⊢
    cases h : (execute C.gates roots36)[C.output]? with
    | none => simp [h] at hne
    | some a => exact List.mem_of_getElem? h
  obtain ⟨k, S, hk, run, sub⟩ := extract C.gates roots36 hm hprop hout_mem
  have heq : roots36.toFinset = S := by
    ext a; rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, sub a⟩
    obtain ⟨r, s, htr, hts, iso⟩ := hess a hm
    exact raw_required run roots36 a sub r s htr hts iso
  have steps := list_run (heq ▸ run) roots36 roots36_nodup rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper hprop)
    steps (roots36.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := t36_low q bank built hit
  change 16 ≤ C.gates.length
  omega

end PEqualNP.Outside.V_meta_124376__k16_aux

theorem PEqualNP.Outside.V_meta_124376__k16 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 11484298330 (6 * i.val + j.val)) C →
  16 ≤ C.size)) :=
  ⟨PEqualNP.Outside.V_meta_124376__k16_aux.upper16,
   fun C hm _ hrep => PEqualNP.Outside.V_meta_124376__k16_aux.lower16 C hm hrep⟩
