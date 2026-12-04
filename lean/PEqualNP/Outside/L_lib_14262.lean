import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_lib_14262_aux.Cover

open PEqualNP.CircuitLowerBounds

def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem run_append (a b : List Gate) (w : List Bool) : run (a ++ b) w = run b (run a w) := by
  unfold run; rw [List.foldl_append]

theorem run_singleton (g : Gate) (w : List Bool) :
    run [g] w = w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)] := rfl

theorem run_prefix (gs : List Gate) :
    ∀ w : List Bool, ∃ t, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [run]⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, ?_⟩
    · rw [show g :: gs = [g] ++ gs from rfl, run_append, run_singleton, ht]; simp
    · simp [hl]

theorem run_length (gs : List Gate) (w : List Bool) : (run gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := run_prefix gs w
  rw [ht, List.length_append, hl]

theorem eval_or2 (a b : Bool) : GateOp.eval GateOp.or [a, b] = (a || b) := by
  cases a <;> cases b <;> rfl

theorem eval_and2 (a b : Bool) : GateOp.eval GateOp.and [a, b] = (a && b) := by
  cases a <;> cases b <;> rfl

end PEqualNP.Outside.L_lib_14262_aux.Cover

namespace PEqualNP.Outside.L_lib_14262_aux.Bank

open CircuitLowerBounds MetaComplexity MetaComplexity.NestedCover
open PEqualNP.Outside.L_lib_14262_aux.Cover (run run_length run_append run_singleton)

open Classical

variable {X J : Type} {n : Nat}

structure Net (n : Nat) where
  gates : List Gate
  fan : FanInTwo ⟨gates,0⟩
  back : ∀ j (hj : j < gates.length), ∀ i ∈ gates[j].inputs, i < n+j

def empty (n : Nat) : Net n := ⟨[],by simp [FanInTwo],by simp⟩

def Net.cost (p : Net n) := NotBracket.notCount ⟨p.gates,0⟩

def Net.has (p : Net n) (raw : X → List Bool) (f : X → Bool) :=
  ∃ i, i < n+p.gates.length ∧ ∀ x, (run p.gates (raw x)).getD i false = f x

def Grow (raw : X → List Bool) (p q : Net n) (size neg : Nat) : Prop :=
  (∀ f, p.has raw f → q.has raw f) ∧ q.gates.length ≤ p.gates.length+size ∧ q.cost=p.cost+neg

theorem start (raw : X → List Bool) (p : Net n) : Grow raw p p 0 0 := by simp [Grow]

theorem chain {raw : X → List Bool} {p q r : Net n} {a b c d : Nat}
    (pq : Grow raw p q a b) (qr : Grow raw q r c d) : Grow raw p r (a+c) (b+d) :=
  ⟨fun f h => qr.1 f (pq.1 f h),by have := pq.2.1; have := qr.2.1; omega,
    by rw [qr.2.2,pq.2.2,Nat.add_assoc]⟩

theorem allowance {raw : X → List Bool} {p q : Net n} {a b c : Nat}
    (grow : Grow raw p q a b) (le : a≤c) : Grow raw p q c b :=
  ⟨grow.1,grow.2.1.trans (Nat.add_le_add_left le _),grow.2.2⟩

private def extend (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) : Net n where
  gates := p.gates++[g]
  fan := by
    intro v hv
    rcases List.mem_append.mp hv with old | last
    · exact p.fan v old
    · exact (List.mem_singleton.mp last) ▸ ops
  back := by
    intro j hj i hi
    by_cases h : j < p.gates.length
    · rw [List.getElem_append_left h] at hi
      exact p.back j h i hi
    · have len : j=p.gates.length := by simp at hj; omega
      subst j
      simp at hi
      exact ok i hi

private theorem emit {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (g : Gate)
    (ops : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (ok : ∀ i ∈ g.inputs, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 (if g.op=.not then 1 else 0) ∧
      q.has raw (fun x => g.op.eval (g.inputs.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let q := extend p g ops ok
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  refine ⟨q,⟨?_,by simp [q,extend],?_⟩,n+p.gates.length,by simp [q,extend],?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i,by simp [q,extend]; omega,?_⟩
    intro x
    change (run (p.gates++[g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · unfold Net.cost NotBracket.notCount
    simp only [q,extend,List.filter_append,List.length_append]
    split <;> simp_all
  · intro x
    change (run (p.gates++[g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]; simp

theorem binary {raw : X → List Bool} (width : ∀ x, (raw x).length=n)
    (p : Net n) (a b : X → Bool) (ha : p.has raw a) (hb : p.has raw b) (isAnd : Bool) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x => if isAnd then a x && b x else a x || b x) := by
  obtain ⟨i,hi,readI⟩ := ha
  obtain ⟨j,hj,readJ⟩ := hb
  let g : Gate := ⟨if isAnd then .and else .or,[i,j]⟩
  obtain ⟨q,grow,w⟩ := emit width p g (by cases isAnd <;> simp [g]) (by simp [g,hi,hj])
  refine ⟨q,by cases isAnd <;> simpa [g] using grow,?_⟩
  convert w using 2 with x
  cases isAnd <;> simp only [g,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.map_nil,
    PEqualNP.Outside.L_lib_14262_aux.Cover.eval_and2,PEqualNP.Outside.L_lib_14262_aux.Cover.eval_or2, readI,readJ] <;> rfl

theorem batch {raw : X → List Bool} (p : Net n) (l : List J) (f : J → X → Bool) (s z : Nat)
    (build : ∀ j ∈ l, ∀ q : Net n, (∀ a, p.has raw a → q.has raw a) →
      ∃ r, Grow raw q r s z ∧ r.has raw (f j)) :
    ∃ r, Grow raw p r (l.length*s) (l.length*z) ∧ ∀ j ∈ l, r.has raw (f j) := by
  induction l with
  | nil => exact ⟨p,by simpa using start raw p,by simp⟩
  | cons j l ih =>
    obtain ⟨q,gq,old⟩ := ih (fun i hi => build i (by simp [hi]))
    obtain ⟨r,gr,ans⟩ := build j (by simp) q gq.1
    refine ⟨r,by simpa [Nat.succ_mul] using chain gq gr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ans
    · exact gr.1 _ (old i h)

end PEqualNP.Outside.L_lib_14262_aux.Bank

namespace PEqualNP.Outside.L_lib_14262_aux.Band

def band {α : Type} (m r : Nat) (F : Finset α → Bool) (B : Finset α) : Bool :=
  if B.card < m then false else if r < B.card then true else F B

theorem lift {α : Type} [DecidableEq α] (U B : Finset α) (hBU : B ⊆ U) (m r : Nat)
    (hm : m ≤ r) (hr : r < U.card) (F : Finset α → Bool)
    (mono : ∀ A D, A ⊆ D → F A = true → F D = true) :
    band m (r+1) F B = (band (r+1) (r+1) F B ||
      decide (U.card-r ≤ (U.filter fun i => band m r F (B.erase i)).card)) := by
  let E := U.filter fun i => band m r F (B.erase i)
  change band m (r+1) F B = (band (r+1) (r+1) F B || decide (U.card-r ≤ E.card))
  have sub (i : α) : (B.erase i).card ≤ B.card := Finset.card_le_card (Finset.erase_subset _ _)
  by_cases low : B.card < m
  · have empty : E = ∅ := by
      ext i
      simp [E,band, show (B.erase i).card < m by have := sub i; omega]
    simp [band, low, show B.card < r+1 by omega, empty] <;> omega
  by_cases high : r+1 < B.card
  · simp [band, low, high, show ¬ B.card < r+1 by omega]
  have hB := Finset.card_le_card hBU
  have diff : (U \ B).card + B.card = U.card := Finset.card_sdiff_add_card_eq_card hBU
  by_cases f : F B = true
  · by_cases mid : B.card = r+1
    · simp [band,mid,f] <;> omega
    have enough : U \ B ⊆ E := by
      intro i hi
      obtain ⟨iu,ib⟩ := Finset.mem_sdiff.mp hi
      simp [E, iu, Finset.erase_eq_of_notMem ib, band, low, show ¬ r < B.card by omega, f] <;> omega
    have nc := Finset.card_le_card enough
    simp [band,low,high,f,show U.card-r ≤ E.card by omega]
  · have ff : F B = false := Bool.eq_false_iff.mpr f
    have smaller (i : α) (le : (B.erase i).card ≤ r) : band m r F (B.erase i) = false := by
      have zero : F (B.erase i) = false := Bool.eq_false_iff.mpr fun h => f (mono _ _ (Finset.erase_subset _ _) h)
      simp [band,zero,show ¬r < (B.erase i).card by omega]
    by_cases mid : B.card = r+1
    · have bounded : E ⊆ U \ B := by
        intro i hi
        obtain ⟨iu,bit⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_sdiff.mpr ⟨iu,?_⟩
        intro ib
        have less : (B.erase i).card ≤ r := by rw [Finset.card_erase_of_mem ib,mid]; omega
        rw [smaller i less] at bit
        contradiction
      have nc := Finset.card_le_card bounded
      simp [band,low,mid,ff,show ¬ U.card-r ≤ E.card by omega]
    · have empty : E = ∅ := by
        ext i
        simp [E,smaller i (by have := sub i; omega)]
      simp [band,low,high,ff,show B.card < r+1 by omega,empty] <;> omega

variable {N : Nat}

def masked (K : Finset (Fin N)) (x : Fin N → Bool) (i : Fin N) : Bool :=
  if i ∈ K then false else x i

def bits (K : Finset (Fin N)) (x : Fin N → Bool) : Finset (Fin N) :=
  (Finset.univ \ K).filter (fun i => x i = true)

def liftF (f : (Fin N → Bool) → Bool) (B : Finset (Fin N)) : Bool :=
  f (fun i => decide (i ∈ B))

def node (m W : Nat) (f : (Fin N → Bool) → Bool) (K : Finset (Fin N)) (x : Fin N → Bool) : Bool :=
  band m (m+W-K.card) (liftF f) (bits K x)

def slice (m W : Nat) (f : (Fin N → Bool) → Bool) (K : Finset (Fin N)) (x : Fin N → Bool) : Bool :=
  band (m+W-K.card) (m+W-K.card) (liftF f) (bits K x)

theorem bits_as_input (K : Finset (Fin N)) (x : Fin N → Bool) :
    bits K x = Finset.univ.filter (fun i => masked K x i = true) := by
  ext i
  by_cases h : i ∈ K <;> simp [bits,masked,h]

theorem input_of_bits (K : Finset (Fin N)) (x : Fin N → Bool) :
    (fun i => decide (i ∈ bits K x)) = masked K x := by
  funext i
  by_cases h : i ∈ K <;> simp [bits,masked,h]

theorem bits_insert (K : Finset (Fin N)) (x : Fin N → Bool) (i : Fin N) :
    bits (insert i K) x = (bits K x).erase i := by
  ext j
  simp [bits,not_or,and_assoc,and_left_comm,and_comm]

theorem node_leaf (m W : Nat) (f : (Fin N → Bool) → Bool) (K : Finset (Fin N))
    (leaf : K.card = W) (x : Fin N → Bool) : node m W f K x = slice m W f K x := by
  simp [node,slice,leaf]

theorem node_step (m W : Nat) (f : (Fin N → Bool) → Bool) (K : Finset (Fin N))
    (room : m+W ≤ N) (inner : K.card < W)
    (mon : ∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (x : Fin N → Bool) :
    node m W f K x = (slice m W f K x || decide (N-(m+W)+1 ≤
      ((Finset.univ \ K).filter (fun i => node m W f (insert i K) x)).card)) := by
  let r := m+W-K.card-1
  let U := Finset.univ \ K
  have cardU : U.card = N-K.card := by simp [U,Finset.card_sdiff_of_subset]
  have pred : r+1 = m+W-K.card := by dsimp [r]; omega
  have threshold : U.card-r = N-(m+W)+1 := by rw [cardU]; dsimp [r]; omega
  have mono : ∀ A D, A ⊆ D → liftF f A = true → liftF f D = true := by
    intro A D h; apply mon
    intro i hi; simpa using h (show i ∈ A by simpa using hi)
  have H := lift U (bits K x) (Finset.filter_subset _ _) m r (by dsimp [r]; omega)
    (by rw [cardU]; dsimp [r]; omega) (liftF f) mono
  unfold node slice
  rw [← pred]
  rw [threshold] at H
  convert H using 2
  congr 1
  apply congrArg (fun t : Nat => N-(m+W)+1 ≤ t)
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i hi
  have hk : i ∉ K := (Finset.mem_sdiff.mp hi).2
  simp [bits_insert,Finset.card_insert_of_notMem hk,r, Nat.sub_sub]

open PEqualNP.CircuitLowerBounds

theorem slice_value (m W : Nat) (f : (Fin N → Bool) → Bool) (K : Finset (Fin N))
    (C : Circuit) (ev : ∀ x : Fin N → Bool,
      ((Finset.univ.filter (fun i => x i = true)).card < m+W-K.card → C.eval (List.ofFn x) = false) ∧
      ((Finset.univ.filter (fun i => x i = true)).card = m+W-K.card → C.eval (List.ofFn x) = f x) ∧
      (m+W-K.card < (Finset.univ.filter (fun i => x i = true)).card → C.eval (List.ofFn x) = true))
    (x : Fin N → Bool) : C.eval (List.ofFn (masked K x)) = slice m W f K x := by
  obtain ⟨hl,he,hg⟩ := ev (masked K x)
  rw [← bits_as_input] at hl he hg
  unfold slice band liftF
  rw [input_of_bits]
  split_ifs with a b
  · exact hl a
  · exact hg b
  · exact he (by omega)

theorem root_spec (m W : Nat) (f : (Fin N → Bool) → Bool) (x : Fin N → Bool) :
    ((Finset.univ.filter (fun i => x i = true)).card < m → node m W f ∅ x = false) ∧
    (m ≤ (Finset.univ.filter (fun i => x i = true)).card →
      (Finset.univ.filter (fun i => x i = true)).card ≤ m+W → node m W f ∅ x = f x) ∧
    (m+W < (Finset.univ.filter (fun i => x i = true)).card → node m W f ∅ x = true) := by
  have idmask : masked ∅ x = x := by funext i; simp [masked]
  have fb : liftF f (bits ∅ x) = f x := by rw [liftF,input_of_bits,idmask]
  have b : bits ∅ x = Finset.univ.filter (fun i => x i = true) := by simp [bits]
  simp only [node,Finset.card_empty,Nat.sub_zero]
  unfold band
  rw [fb,b]
  constructor
  · intro h; rw [if_pos h]
  constructor
  · intro h1 h2; rw [if_neg (Nat.not_lt.mpr h1),if_neg (Nat.not_lt.mpr h2)]
  · intro h; rw [if_neg (Nat.not_lt.mpr (by omega)),if_pos h]

theorem count_children (U : Finset (Fin N)) (g : Fin N → Bool) :
    (U.toList.countP g) = (U.filter (fun i => g i = true)).card := by
  have H := List.Nodup.card_eq_countP (P := fun i => g i = true) U.nodup_toList
  simpa using H.symm

end PEqualNP.Outside.L_lib_14262_aux.Band

namespace PEqualNP.Outside.L_lib_14262_aux.Threshold

open PEqualNP.Outside.L_lib_14262_aux.Bank
variable {X : Type} {n : Nat} {raw : X → List Bool}

def countTrue (fs : List (X → Bool)) (x : X) : Nat := fs.countP (fun f => f x)

theorem countTrue_cons (f : X → Bool) (fs : List (X → Bool)) (x : X) :
    countTrue (f :: fs) x = countTrue fs x + (if f x then 1 else 0) := by
  cases h : f x <;> simp [countTrue,h]

theorem countTrue_le (fs : List (X → Bool)) (x : X) :
    countTrue fs x ≤ fs.length := List.countP_le_length

theorem build (width : ∀ x, (raw x).length=n) (p : Net n) (fs : List (X → Bool))
    (known : ∀ f ∈ fs, p.has raw f) :
    ∃ q, Grow raw p q (2*fs.length^2) 0 ∧
      ∀ k : Nat, 0 < k → k ≤ fs.length → q.has raw (fun x => decide (k ≤ countTrue fs x)) := by
  induction fs with
  | nil =>
    refine ⟨p,by simpa using start raw p,?_⟩
    intro k hk hk'
    simp at hk'
    omega
  | cons f fs ih =>
    obtain ⟨q,gq,old⟩ := ih (fun a ha => known a (List.mem_cons_of_mem _ ha))
    have head := gq.1 _ (known f (List.mem_cons_self ..))
    obtain ⟨u,gu,hall⟩ := batch (raw := raw) q (List.range (fs.length+1))
      (fun j x => decide (j+1 ≤ countTrue (f::fs) x)) 2 0 (by
        intro j hj r keep
        have hj' := List.mem_range.mp hj
        have hf := keep _ head
        by_cases z : j=0
        · subst j
          by_cases emp : fs.length=0
          · refine ⟨r,allowance (start raw r) (by decide : 0 ≤ 2),?_⟩
            convert hf using 2 with x
            have size := countTrue_le fs x
            rw [countTrue_cons]
            cases f x <;> simp <;> omega
          · have rest := keep _ (old 1 (by decide) (by omega))
            obtain ⟨v,gv,result⟩ := binary width r _ _ hf rest false
            refine ⟨v,allowance gv (by decide : 1 ≤ 2),?_⟩
            convert result using 2 with x
            apply Bool.eq_iff_iff.mpr
            rw [countTrue_cons]
            cases f x <;> simp <;> omega
        · have rest := keep _ (old j (by omega) (by omega))
          obtain ⟨v,gv,both⟩ := binary width r _ _ hf rest true
          by_cases last : j = fs.length
          · refine ⟨v,allowance gv (by decide : 1 ≤ 2),?_⟩
            convert both using 2 with x
            have size := countTrue_le fs x
            apply Bool.eq_iff_iff.mpr
            rw [countTrue_cons]
            cases f x <;> simp <;> omega
          · have upper := gv.1 _ (keep _ (old (j+1) (by omega) (by omega)))
            obtain ⟨w,gw,result⟩ := binary width v _ _ both upper false
            refine ⟨w,chain gv gw,?_⟩
            convert result using 2 with x
            apply Bool.eq_iff_iff.mpr
            rw [countTrue_cons]
            cases f x <;> simp <;> omega)
    have growth := chain gq gu
    simp only [List.length_range,Nat.mul_zero,Nat.add_zero] at growth
    refine ⟨u,allowance growth ?_,?_⟩
    · simp only [List.length_cons]
      nlinarith
    · intro k hk hk'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      exact hall j (List.mem_range.mpr (by simpa using hk'))

theorem threshold (width : ∀ x, (raw x).length=n) (p : Net n) (zero : p.has raw (fun _ => false))
    (fs : List (X → Bool)) (known : ∀ f ∈ fs, p.has raw f)
    (N k : Nat) (room : fs.length ≤ N) (positive : 0 < k) :
    ∃ q, Grow raw p q (2*N^2) 0 ∧ q.has raw (fun x => decide (k ≤ countTrue fs x)) := by
  by_cases ok : k ≤ fs.length
  · obtain ⟨q,hq,out⟩ := build width p fs known
    exact ⟨q,allowance hq (by gcongr),out k positive ok⟩
  · refine ⟨p,allowance (start raw p) (Nat.zero_le _),?_⟩
    convert zero using 2 with x
    simp [show ¬ k ≤ countTrue fs x by have := countTrue_le fs x; omega]

end PEqualNP.Outside.L_lib_14262_aux.Threshold

namespace PEqualNP.Outside.L_lib_14262_aux.Band
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_lib_14262_aux.Bank
open PEqualNP.Outside.L_lib_14262_aux.Cover (run run_append run_length run_singleton)

variable {X : Type} {n : Nat}

private theorem appendMono {raw : X → List Bool} (width : ∀ x, (raw x).length = n)
    (p : Net n) (op : GateOp) (ops : op ∈ ({.and, .or} : Set GateOp))
    (ports : List Nat) (num : ports.length ≤ 2) (safe : ∀ i ∈ ports, i < n+p.gates.length) :
    ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun x =>
      op.eval (ports.map (fun i => (run p.gates (raw x)).getD i false))) := by
  let g : Gate := ⟨op, ports⟩
  let q : Net n := {
    gates := p.gates ++ [g]
    fan := by
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · exact p.fan v h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨by simpa [g] using (show op = .and ∨ op = .or ∨ op = .not by
          simpa using ops.imp_right Or.inl), num⟩
    back := by
      intro j hj i hi
      by_cases h : j < p.gates.length
      · rw [List.getElem_append_left h] at hi
        exact p.back j h i hi
      · have : j=p.gates.length := by simp at hj; omega
        subst j
        exact safe i (by simpa [g] using hi) }
  have len (x : X) : (run p.gates (raw x)).length=n+p.gates.length := by rw [run_length,width]
  have noNot : op ≠ .not := by
    have h : op = .and ∨ op = .or := by simpa using ops
    rcases h with rfl | rfl <;> intro eq <;> cases eq
  refine ⟨q, ⟨?_, by simp [q], ?_⟩, n+p.gates.length, by simp [q], ?_⟩
  · rintro f ⟨i,hi,read⟩
    refine ⟨i, by simp [q]; omega, ?_⟩
    intro x
    change (run (p.gates ++ [g]) (raw x)).getD i false = _
    rw [run_append,run_singleton,List.getD_append _ _ _ _ ((len x).symm ▸ hi),read]
  · simp [Net.cost,NotBracket.notCount,q,g,noNot]
  · intro x
    change (run (p.gates ++ [g]) (raw x)).getD (n+p.gates.length) false = _
    rw [run_append,run_singleton,←len x]
    simp [g]

theorem falseWire {raw : X → List Bool} (width : ∀ x, (raw x).length = n)
    (p : Net n) : ∃ q, Grow raw p q 1 0 ∧ q.has raw (fun _ => false) := by
  obtain ⟨q, grow, signal⟩ := appendMono width p .or (by simp) [] (by simp) (by simp)
  exact ⟨q, grow, signal⟩

private theorem mapRead (z : List (X → Bool)) (x : X) (i : Nat) :
    (z.map (fun w => w x)).getD i false = (z.getD i (fun _ => false)) x := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases z[i]? <;> rfl

private theorem readKnown {raw : X → List Bool} {p : Net n}
    (z : List (X → Bool)) (known : ∀ f ∈ z, p.has raw f)
    (zero : p.has raw (fun _ => false)) (i : Nat) :
    p.has raw (z.getD i (fun _ => false)) := by
  by_cases h : i < z.length
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h] using known z[i] (List.getElem_mem h)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : z.length ≤ i)] using zero

private theorem copyList {raw : X → List Bool} (width : ∀ x, (raw x).length = n)
    (gs : List Gate) (mono : Monotone2 ⟨gs,0⟩)
    (p : Net n) (zero : p.has raw (fun _ => false))
    (z : List (X → Bool)) (known : ∀ f ∈ z, p.has raw f) :
    ∃ q, Grow raw p q gs.length 0 ∧ ∀ i,
      q.has raw (fun x => (run gs (z.map (fun w => w x))).getD i false) := by
  classical
  induction gs generalizing p z with
  | nil =>
    refine ⟨p,start _ _,fun i => ?_⟩
    change p.has raw (fun x => (z.map (fun v => v x)).getD i false)
    simpa only [mapRead] using readKnown z known zero i
  | cons g gs ih =>
    let read (i : Nat) := z.getD i (fun _ => false)
    let w (i : Nat) := Classical.choose (readKnown z known zero i)
    have spec (i : Nat) : w i < n + p.gates.length ∧
        ∀ x, (run p.gates (raw x)).getD (w i) false = read i x :=
      Classical.choose_spec (readKnown z known zero i)
    let val (x : X) := g.op.eval (g.inputs.map fun i => read i x)
    have legal := mono g (by simp)
    obtain ⟨q,grow,wire⟩ := appendMono width p g.op legal.1 (g.inputs.map w)
      (by simpa using legal.2) (by simpa using fun i (_ : i ∈ g.inputs) => (spec i).1)
    have got : q.has raw val := by
      convert wire using 2 with x
      simp only [val, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact ((spec i).2 x).symm
    have tailMono : Monotone2 (⟨gs,0⟩ : Circuit) := fun v hv => mono v (by simp [hv])
    obtain ⟨r,gr,ok⟩ := ih tailMono q (grow.1 _ zero) (z ++ [val]) (by
      intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact grow.1 _ (known f h)
      · exact (List.mem_singleton.mp h) ▸ got)
    refine ⟨r, by simpa [Nat.add_comm] using chain grow gr, fun i => ?_⟩
    convert ok i using 2 with x
    simp only [run, List.foldl_cons, List.map_append, List.map_cons, List.map_nil,
      mapRead, val, read]

theorem copyMono {raw : X → List Bool} (width : ∀ x, (raw x).length = n)
    (p : Net n) (zero : p.has raw (fun _ => false))
    {N : Nat} (C : Circuit) (mono : Monotone2 C)
    (input : Fin N → X → Bool) (available : ∀ i, p.has raw (input i)) :
    ∃ q, Grow raw p q C.size 0 ∧
      q.has raw (fun x => C.eval (List.ofFn (fun i => input i x))) := by
  obtain ⟨q,gr,known⟩ := copyList width C.gates mono p zero (List.ofFn input) (by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact available i)
  refine ⟨q,gr,?_⟩
  convert known C.output using 2 with x
  simp [Circuit.eval,Circuit.wires,run,List.map_ofFn,Function.comp_def]

end PEqualNP.Outside.L_lib_14262_aux.Band

namespace PEqualNP.Outside.L_lib_14262_aux.Band

open PEqualNP.Outside.L_lib_14262_aux.Bank

theorem schedule {N W s : Nat} {X : Type}
    (raw : X → List Bool) (p : Net N) (f : Finset (Fin N) → X → Bool)
    (build : ∀ (K : Finset (Fin N)), K.card ≤ W → ∀ q : Net N,
      (∀ i : Fin N, i ∉ K → K.card < W → q.has raw (f (insert i K))) →
      ∃ r, Grow raw q r s 0 ∧ r.has raw (f K)) :
    ∃ r, Grow raw p r ((∑ k ∈ Finset.range (W+1), Nat.choose N k)*s) 0 ∧
      r.has raw (f ∅) := by
  classical
  let cost := fun d : Nat => (∑ k ∈ Finset.range d, Nat.choose N k)*s
  let ready := fun (d : Nat) (q : Net N) =>
    (∀ g, p.has raw g → q.has raw g) ∧ q.cost = p.cost ∧
    q.gates.length + cost d ≤ p.gates.length + cost (W+1) ∧
    ∀ K : Finset (Fin N), d ≤ K.card → K.card ≤ W → q.has raw (f K)
  have descend : ∀ t, t ≤ W+1 → ∃ q, ready (W+1-t) q := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨p, fun _ h => h, rfl, ?_, ?_⟩
      · simp
      · intro K hl hh
        omega
    | succ t ih =>
      intro ht
      obtain ⟨q,hq⟩ := ih (by omega)
      let d := W-t
      have prev : W+1-t = d+1 := by dsimp [d]; omega
      have curr : W+1-(t+1) = d := by dsimp [d]; omega
      rw [curr]
      rw [prev] at hq
      obtain ⟨keep,neg,budget,known⟩ := hq
      let layer := ((Finset.univ : Finset (Fin N)).powersetCard d).toList
      have mem (K : Finset (Fin N)) : K ∈ layer ↔ K.card = d := by
        simp [layer,Finset.mem_powersetCard]
      have len : layer.length = Nat.choose N d := by
        simp [layer,Finset.card_powersetCard]
      obtain ⟨r,grow,outputs⟩ := batch (raw:=raw) q layer f s 0 (by
        intro K hK a preserve
        have card := (mem K).mp hK
        apply build K (by dsimp [d] at card; omega) a
        intro i hi hsmall
        apply preserve
        apply known
        · rw [Finset.card_insert_of_notMem hi,card]
        · rw [Finset.card_insert_of_notMem hi]
          omega)
      have advance : cost (d+1) = cost d + Nat.choose N d * s := by
        simp [cost,Finset.sum_range_succ,Nat.add_mul]
      rw [advance] at budget
      rw [len] at grow
      refine ⟨r, fun g h => grow.1 g (keep g h), ?_, ?_, ?_⟩
      · simpa [neg] using grow.2.2
      · have hb := grow.2.1
        omega
      · intro K hlo hhi
        by_cases he : K.card = d
        · exact outputs K ((mem K).mpr he)
        · exact grow.1 _ (known K (by omega) hhi)
  obtain ⟨r,hr⟩ := descend (W+1) (by omega)
  rw [Nat.sub_self] at hr
  obtain ⟨keep,neg,budget,known⟩ := hr
  refine ⟨r, ⟨keep, ?_, by simpa using neg⟩, known ∅ (by simp) (by simp)⟩
  simpa [cost] using budget

end PEqualNP.Outside.L_lib_14262_aux.Band

namespace PEqualNP.Outside.L_lib_14262_aux.Band

open PEqualNP PEqualNP.Outside.L_lib_14262_aux.Bank PEqualNP.CircuitLowerBounds

theorem net_monotone {N : Nat} (p : Net N) (zero : p.cost = 0) (out : Nat) :
    MetaComplexity.Monotone2 ⟨p.gates,out⟩ := by
  letI : DecidableEq GateOp := lineDegreeGateOpDecEq
  have filtered : (p.gates.filter fun g : Gate => decide (g.op = GateOp.not)) = [] :=
    List.length_eq_zero_iff.mp zero
  intro g hg
  obtain ⟨allowed,arity⟩ := p.fan g hg
  refine ⟨?_,arity⟩
  have hnot : g.op ≠ GateOp.not := by
    intro eq
    have hmem : g ∈ p.gates.filter (fun a : Gate => decide (a.op = GateOp.not)) :=
      List.mem_filter.mpr ⟨hg,by simp [eq]⟩
    simpa [filtered] using hmem
  simpa [Set.mem_insert_iff,Set.mem_singleton_iff,hnot] using allowed

theorem assemble (N m W S : Nat) (f : (Fin N → Bool) → Bool)
    (build : ∀ (K : Finset (Fin N)), K.card ≤ W → ∀ q : Net N,
      (∀ i : Fin N, i ∉ K → K.card < W → q.has (fun x : Fin N → Bool => List.ofFn x) (node m W f (insert i K))) →
      ∃ r, Grow (fun x : Fin N → Bool => List.ofFn x) q r (S + 2*N^2 + 2) 0 ∧ r.has List.ofFn (node m W f K)) :
    ∃ D : Circuit, MetaComplexity.Monotone2 D ∧
      D.size ≤ (∑ k ∈ Finset.range (W+1), Nat.choose N k) * (S + 2*N^2 + 2) ∧
      ∀ x : Fin N → Bool,
        ((Finset.univ.filter (fun i : Fin N => x i = true)).card < m → D.eval (List.ofFn x) = false) ∧
        (m ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card →
          (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ m+W →
          D.eval (List.ofFn x) = f x) ∧
        (m+W < (Finset.univ.filter (fun i : Fin N => x i = true)).card →
          D.eval (List.ofFn x) = true) := by
  obtain ⟨r,grow,wire,_,value⟩ := schedule List.ofFn (empty N) (node m W f) build
  refine ⟨⟨r.gates, wire⟩, net_monotone r grow.2.2 wire, ?_, ?_⟩
  · simpa [Circuit.size, empty] using grow.2.1
  intro x
  have out : (Circuit.mk r.gates wire).eval (List.ofFn x) = node m W f ∅ x := value x
  rw [out]
  exact root_spec m W f x

end PEqualNP.Outside.L_lib_14262_aux.Band

namespace PEqualNP.Outside.L_lib_14262_aux.Band
open PEqualNP PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_lib_14262_aux.Bank
open PEqualNP.Outside.L_lib_14262_aux.Cover (run run_prefix)
open PEqualNP.Outside.L_lib_14262_aux.Threshold (countTrue)

private theorem rawInput {N : Nat} (p : Net N) (i : Fin N) :
    p.has (fun x : Fin N → Bool => List.ofFn x) (fun x => x i) := by
  refine ⟨i.val,by omega,?_⟩
  intro x
  obtain ⟨t,wt,_⟩ := run_prefix p.gates (List.ofFn x)
  rw [wt, List.getD_append _ _ _ _ (by simpa using i.isLt)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem node_build {N m W S : Nat} {f : (Fin N → Bool) → Bool}
    (room : m+W ≤ N)
    (mon : ∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true)
    (slices : ∀ r : Nat, m ≤ r → r ≤ m+W → ∃ C : Circuit, Monotone2 C ∧ C.size ≤ S ∧
      ∀ x : Fin N → Bool,
        ((Finset.univ.filter (fun i => x i = true)).card < r → C.eval (List.ofFn x) = false) ∧
        ((Finset.univ.filter (fun i => x i = true)).card = r → C.eval (List.ofFn x) = f x) ∧
        (r < (Finset.univ.filter (fun i => x i = true)).card → C.eval (List.ofFn x) = true))
    (K : Finset (Fin N)) (hK : K.card ≤ W) (p : Net N)
    (kids : ∀ i : Fin N, i ∉ K → K.card < W → p.has (fun x => List.ofFn x) (node m W f (insert i K))) :
    ∃ q, Grow (fun x : Fin N → Bool => List.ofFn x) p q (S+2*N^2+2) 0 ∧
      q.has (fun x => List.ofFn x) (node m W f K) := by
  classical
  let raw := fun x : Fin N → Bool => List.ofFn x
  have width (x) : (raw x).length = N := List.length_ofFn
  let r := m+W-K.card
  obtain ⟨C,hC,hS,spec⟩ := slices r (by dsimp [r]; omega) (by dsimp [r]; omega)
  obtain ⟨p0,g0,zero⟩ := falseWire width p
  let input := fun (i : Fin N) (x : Fin N → Bool) => masked K x i
  have available (i : Fin N) : p0.has raw (input i) := by
    by_cases h : i ∈ K
    · simpa only [input,masked,if_pos h] using zero
    · simpa only [input,masked,if_neg h] using rawInput p0 i
  obtain ⟨p1,g1,actual⟩ := copyMono width p0 zero C hC input available
  have getSlice : p1.has raw (slice m W f K) := by
    have e : (fun x => C.eval (List.ofFn (fun i => input i x))) = slice m W f K :=
      funext (slice_value m W f K C spec)
    rwa [← e]
  have g01 := chain g0 g1
  by_cases leaf : K.card = W
  · have eq : node m W f K = slice m W f K := funext (node_leaf m W f K leaf)
    refine ⟨p1, ?_, eq.symm ▸ getSlice⟩
    exact allowance g01 (by omega)
  have inner : K.card < W := by omega
  let U := (Finset.univ : Finset (Fin N)) \ K
  let fs := U.toList.map (fun i => node m W f (insert i K))
  have known : ∀ h ∈ fs, p1.has raw h := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hh
    have mem : i ∈ U := Finset.mem_toList.mp hi
    exact g01.1 _ (kids i (Finset.mem_sdiff.mp mem).2 inner)
  have sizeBound : fs.length ≤ N := by
    simp only [fs,List.length_map,Finset.length_toList]
    simpa using U.card_le_univ
  have eqCount (x : Fin N → Bool) : countTrue fs x = (U.filter (fun i => node m W f (insert i K) x)).card := by
    unfold countTrue fs
    rw [List.countP_map]
    exact count_children U (fun i => node m W f (insert i K) x)
  obtain ⟨p2,g2,qt⟩ := PEqualNP.Outside.L_lib_14262_aux.Threshold.threshold width p1 (g1.1 _ zero) fs known N
    (N-(m+W)+1) sizeBound (by omega)
  obtain ⟨p3,g3,answer⟩ := binary width p2 _ _ (g2.1 _ getSlice) qt false
  have all := chain (chain g01 g2) g3
  refine ⟨p3,?_,?_⟩
  · apply allowance all
    omega
  · have eq : node m W f K = (fun x => slice m W f K x || decide (N-(m+W)+1 ≤ countTrue fs x)) := by
      funext x
      rw [eqCount]
      exact node_step m W f K room inner mon x
    rw [eq]
    simpa using answer

end PEqualNP.Outside.L_lib_14262_aux.Band

theorem PEqualNP.Outside.L_lib_14262 : ∀ (N m W S : ℕ) (f : (Fin N → Bool) → Bool),
  m + W ≤ N →
  (∀ x y : Fin N → Bool, (∀ i, x i = true → y i = true) → f x = true → f y = true) →
  (∀ r : ℕ, m ≤ r → r ≤ m + W →
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧
      C.size ≤ S ∧
      ∀ x : Fin N → Bool,
        ((Finset.univ.filter (fun i : Fin N => x i = true)).card < r → C.eval (List.ofFn x) = false) ∧
        ((Finset.univ.filter (fun i : Fin N => x i = true)).card = r → C.eval (List.ofFn x) = f x) ∧
        (r < (Finset.univ.filter (fun i : Fin N => x i = true)).card → C.eval (List.ofFn x) = true)) →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 D ∧
    D.size ≤ (∑ k ∈ Finset.range (W + 1), Nat.choose N k) * (S + 2 * N ^ 2 + 2) ∧
    ∀ x : Fin N → Bool,
      ((Finset.univ.filter (fun i : Fin N => x i = true)).card < m → D.eval (List.ofFn x) = false) ∧
      (m ≤ (Finset.univ.filter (fun i : Fin N => x i = true)).card → (Finset.univ.filter (fun i : Fin N => x i = true)).card ≤ m + W → D.eval (List.ofFn x) = f x) ∧
      (m + W < (Finset.univ.filter (fun i : Fin N => x i = true)).card → D.eval (List.ofFn x) = true) := by
  intro N m W S f room mon slices
  exact PEqualNP.Outside.L_lib_14262_aux.Band.assemble N m W S f (PEqualNP.Outside.L_lib_14262_aux.Band.node_build room mon slices)

