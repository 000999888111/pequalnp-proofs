import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_lib_7725_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

variable {α : Type} {k : ℕ}
abbrev Sig (α : Type) := α → Bool
def run (gs : List Gate) (x : List Bool) : List Bool := (Circuit.mk gs 0).wires x
def val (g : Gate) (w : List Bool) : Bool := g.op.eval (g.inputs.map fun i => w.getD i false)
lemma radd (gs : List Gate) (g : Gate) (x : List Bool) :
    run (gs ++ [g]) x = run gs x ++ [val g (run gs x)] := by
  simp [run, Circuit.wires, List.foldl_append, val]
lemma rlen (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [run, Circuit.wires]
  | append_singleton gs g ih => simp [radd, ih, Nat.add_assoc]
lemma miss {l : List Bool} {i : ℕ} (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
lemma keep {l : List Bool} {i : ℕ} (h : i < l.length) (b : Bool) :
    (l ++ [b]).getD i false = l.getD i false := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
lemma lastD (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
  simp [List.getD_eq_getElem?_getD]
def Good (gs : List Gate) := Monotone2 ⟨gs, 0⟩
def Has (I : α → List Bool) (gs : List Gate) (f : Sig α) :=
  ∃ i : ℕ, ∀ x, (run gs (I x)).getD i false = f x
structure More (I : α → List Bool) (gs hs : List Gate) : Prop where
  good : Good hs
  lift : ∀ {f}, Has I gs f → Has I hs f
variable {I : α → List Bool} {gs hs ts : List Gate} {N : ℕ} {a b : Sig α}
lemma More.trans (u : More I gs hs) (v : More I hs ts) : More I gs ts :=
  ⟨v.good, fun h => v.lift (u.lift h)⟩
lemma same (h : Good gs) : More I gs gs := ⟨h,fun h => h⟩
def bor (a b : Sig α) : Sig α := fun x => a x || b x
def band (a b : Sig α) : Sig α := fun x => a x && b x
lemma add (len : ∀ x, (I x).length = N) (hg : Good gs) (g : Gate)
    (hok : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    More I gs (gs ++ [g]) ∧ Has I (gs ++ [g]) (fun x => val g (run gs (I x))) := by
  have e : ∀ x, (run gs (I x)).length = N + gs.length := fun x => by rw [rlen,len]
  refine ⟨⟨?_,?_⟩, N + gs.length, ?_⟩
  · intro u hu
    change u ∈ gs ++ [g] at hu
    rcases List.mem_append.mp hu with h | h
    · exact hg u h
    · obtain rfl := List.mem_singleton.mp h
      exact hok
  · rintro f ⟨i,hi⟩
    by_cases h : i < N + gs.length
    · refine ⟨i,fun x => ?_⟩
      rw [radd, keep (by rw [e]; exact h), hi]
    · refine ⟨N + gs.length + 1,fun x => ?_⟩
      rw [← hi x, miss (by rw [rlen,len,List.length_append]; simp; omega), miss (by rw [e]; omega)]
  · intro x
    rw [radd, ← e x, lastD]
lemma orStep (len : ∀ x, (I x).length = N) (hg : Good gs) (ha : Has I gs a) (hb : Has I gs b) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Has I hs (bor a b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨hm,o,ho⟩ := add len hg ⟨.or,[i,j]⟩ (by simp)
  refine ⟨_,hm,by simp,o,fun x => ?_⟩
  rw [ho]; simp [val,GateOp.eval,← hi x,← hj x,bor]
lemma andStep (len : ∀ x, (I x).length = N) (hg : Good gs) (ha : Has I gs a) (hb : Has I gs b) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Has I hs (band a b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  obtain ⟨hm,o,ho⟩ := add len hg ⟨.and,[i,j]⟩ (by simp)
  refine ⟨_,hm,by simp,o,fun x => ?_⟩
  rw [ho]; simp [val,GateOp.eval,← hi x,← hj x,band]


-- A wire is specified by the proposition it recognizes on each input.
def Wire (I : α → List Bool) (gs : List Gate) (p : α → Prop) :=
  ∃ f, Has I gs f ∧ ∀ x, f x = true ↔ p x

lemma Wire.congr {p q : α → Prop} (h : Wire I gs p) (e : ∀ x, p x ↔ q x) : Wire I gs q := by
  obtain ⟨f,hf,hp⟩ := h
  exact ⟨f,hf,fun x => (hp x).trans (e x)⟩

lemma More.wire (m : More I gs hs) {p : α → Prop} (h : Wire I gs p) : Wire I hs p := by
  obtain ⟨f,hf,hp⟩ := h
  exact ⟨f,m.lift hf,hp⟩

variable {p q : α → Prop}

lemma disjGate (len : ∀ x, (I x).length = N) (hg : Good gs) (u : Wire I gs p) (v : Wire I gs q) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Wire I hs (fun x => p x ∨ q x) := by
  obtain ⟨a,ha,ea⟩ := u
  obtain ⟨b,hb,eb⟩ := v
  obtain ⟨hs,m,l,w⟩ := orStep len hg ha hb
  exact ⟨hs,m,l,bor a b,w,fun x => by simp [bor,ea,eb]⟩

lemma conjGate (len : ∀ x, (I x).length = N) (hg : Good gs) (u : Wire I gs p) (v : Wire I gs q) :
    ∃ hs, More I gs hs ∧ hs.length = gs.length + 1 ∧ Wire I hs (fun x => p x ∧ q x) := by
  obtain ⟨a,ha,ea⟩ := u
  obtain ⟨b,hb,eb⟩ := v
  obtain ⟨hs,m,l,w⟩ := andStep len hg ha hb
  exact ⟨hs,m,l,band a b,w,fun x => by simp [band,ea,eb]⟩

-- Compile a family of blocks in sequence, retaining every output of each block.
lemma batch {β : Type} (s : Finset β) (b : ℕ) (hg : Good gs)
    (P : β → List Gate → Prop)
    (liftP : ∀ {i h t}, More I h t → P i h → P i t)
    (build : ∀ i ∈ s, ∀ {h}, More I gs h →
      ∃ t, More I h t ∧ t.length ≤ h.length + b ∧ P i t) :
    ∃ t, More I gs t ∧ t.length ≤ gs.length + s.card * b ∧ ∀ i ∈ s, P i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨gs,same hg,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨h,m,l,w⟩ := ih (fun j hj => build j (Finset.mem_insert_of_mem hj))
    obtain ⟨t,n,k,z⟩ := build i (Finset.mem_insert_self ..) m
    refine ⟨t,m.trans n,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      omega
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact z
      · exact liftP n (w j hj)

-- Entry k of the table recognizes that at least k wires indexed by s are true.
def threshold {β : Type} (s : Finset β) (P : β → α → Prop) (k : ℕ) (x : α) : Prop := by
  classical
  exact k ≤ (s.filter (fun i => P i x)).card

lemma threshold_next {β : Type} [DecidableEq β] (s : Finset β) {i : β} (hi : i ∉ s)
    (P : β → α → Prop) (k : ℕ) (x : α) :
    threshold (insert i s) P (k+1) x ↔
    threshold s P (k+1) x ∨ (threshold s P k x ∧ P i x) := by
  classical
  by_cases h : P i x
  · simp [threshold,Finset.filter_insert,h,hi]
    omega
  · simp [threshold,Finset.filter_insert,h]

lemma table {β : Type} (s : Finset β) (P : β → α → Prop) (d : ℕ)
    (len : ∀ x, (I x).length = N) (hg : Good gs)
    (one : Wire I gs (fun _ => True)) (zero : Wire I gs (fun _ => False))
    (bit : ∀ i ∈ s, Wire I gs (P i)) :
    ∃ t, More I gs t ∧ t.length ≤ gs.length + s.card * ((d+1)*2) ∧
      ∀ k : Fin (d+1), Wire I t (threshold s P k.val) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨gs,same hg,by simp,?_⟩
    intro k
    by_cases h : k.val = 0
    · exact one.congr (by simp [threshold,h])
    · exact zero.congr (by simp [threshold,h])
  | @insert i s hi ih =>
    obtain ⟨h,m,l,w⟩ := ih (fun j hj => bit j (Finset.mem_insert_of_mem hj))
    have u := m.wire (bit i (Finset.mem_insert_self ..))
    obtain ⟨t,n,k,z⟩ := batch (I := I) (Finset.univ : Finset (Fin (d+1))) 2 m.good
      (fun j t => Wire I t (threshold (insert i s) P j.val))
      (fun n h => n.wire h) (by
        intro j _ r rmore
        cases j with
        | mk j hj =>
          cases j with
          | zero =>
            exact ⟨r,same rmore.good,by omega,
              (rmore.wire (m.wire one)).congr (by simp [threshold])⟩
          | succ j =>
            obtain ⟨r₁,m₁,l₁,w₁⟩ := conjGate len rmore.good
              (rmore.wire (w ⟨j,by omega⟩)) (rmore.wire u)
            obtain ⟨r₂,m₂,l₂,w₂⟩ := disjGate len m₁.good
              (m₁.wire (rmore.wire (w ⟨j+1,hj⟩))) w₁
            exact ⟨r₂,m₁.trans m₂,by omega,w₂.congr (fun x => (threshold_next s hi P j x).symm)⟩)
    refine ⟨t,m.trans n,?_,fun j => z j (Finset.mem_univ _)⟩
    simp only [Finset.card_univ,Fintype.card_fin] at k
    rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
    omega

abbrev matrix (v : ℕ) (α : Type) := Fin v → Fin v → α → Prop

def degreeTest {v : ℕ} (F : matrix v α) (a b : ℕ) :=
  threshold Finset.univ (fun i => threshold Finset.univ (F i) a) b

lemma grid {v : ℕ} (F : matrix v α) (len : ∀ x, (I x).length = N) (hg : Good gs)
    (one : Wire I gs (fun _ => True)) (zero : Wire I gs (fun _ => False))
    (bits : ∀ i j, Wire I gs (F i j)) :
    ∃ t, More I gs t ∧ t.length ≤ gs.length + v * (v * ((v+1)*2)) ∧
      ∀ i (k : Fin (v+1)), Wire I t (threshold Finset.univ (F i) k.val) := by
  classical
  obtain ⟨t,m,l,w⟩ := batch (I := I) (Finset.univ : Finset (Fin v)) (v*((v+1)*2)) hg
    (fun i t => ∀ k : Fin (v+1), Wire I t (threshold Finset.univ (F i) k.val))
    (fun m w k => m.wire (w k)) (by
      intro i _ h n
      obtain ⟨t,m,l,w⟩ := table Finset.univ (F i) v len n.good (n.wire one) (n.wire zero)
        (fun j _ => n.wire (bits i j))
      exact ⟨t,m,by simpa using l,w⟩)
  exact ⟨t,m,by simpa using l,fun i => w i (Finset.mem_univ _)⟩

lemma degrees {v : ℕ} (F : matrix v α) (len : ∀ x, (I x).length = N) (hg : Good gs)
    (one : Wire I gs (fun _ => True)) (zero : Wire I gs (fun _ => False))
    (bits : ∀ i j, Wire I gs (F i j)) :
    ∃ t, More I gs t ∧ t.length ≤ gs.length + 2*(v*(v*((v+1)*2))) ∧
      ∀ (j : Fin v) (k : Fin (v+1)), Wire I t (degreeTest F (j.val+1) k.val) := by
  obtain ⟨h,m,l,w⟩ := grid F len hg one zero bits
  obtain ⟨t,n,k,z⟩ := grid
    (fun (j i : Fin v) => threshold Finset.univ (F i) (j.val+1))
    len m.good (m.wire one) (m.wire zero) (fun j i => w i ⟨j.val+1,by omega⟩)
  exact ⟨t,m.trans n,by omega,z⟩

lemma conjoin {β : Type} (s : Finset β) (P : β → α → Prop)
    (len : ∀ x, (I x).length = N) (hg : Good gs)
    (one : Wire I gs (fun _ => True)) (bits : ∀ i ∈ s, Wire I gs (P i)) :
    ∃ t, More I gs t ∧ t.length ≤ gs.length + s.card ∧
      Wire I t (fun x => ∀ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨gs,same hg,by simp,one.congr (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨h,m,l,w⟩ := ih (fun j hj => bits j (Finset.mem_insert_of_mem hj))
    obtain ⟨t,n,k,z⟩ := conjGate len m.good (m.wire (bits i (Finset.mem_insert_self ..))) w
    refine ⟨t,m.trans n,?_,z.congr (by simp)⟩
    rw [Finset.card_insert_of_notMem hi]
    omega

abbrev Input (v : ℕ) := Fin (v*v) → Bool

def inputs {v : ℕ} (x : Input v) := List.ofFn x

def edges {v : ℕ} (i j : Fin v) (x : Input v) :=
  (inputs x).getD (i.val*v+j.val) false = true

lemma construct (v : ℕ) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 10*(v+1)^3 ∧
    ∀ x : Input v, C.eval (inputs x) = true ↔ ∀ a : ℕ, 1 ≤ a → a ≤ v →
      degreeTest edges a (v-a+1) x ∨ degreeTest (fun i j => edges j i) (v-a+1) a x := by
  classical
  let I := @inputs v
  have len (x : Input v) : (I x).length = v*v := List.length_ofFn
  have empty : Good [] := by intro g hg; cases hg
  obtain ⟨m,o,ho⟩ := add (gs := []) len empty ⟨.and,[]⟩ (by simp)
  let g₀ : List Gate := [⟨.and,[]⟩]
  have m₀ : More I [] g₀ := m
  have one : Wire I g₀ (fun _ => True) :=
    ⟨_,⟨o,ho⟩,fun _ => by simp [val,GateOp.eval]⟩
  have zero : Wire I g₀ (fun _ => False) := by
    refine ⟨fun _ => false,⟨v*v+g₀.length,fun x => miss ?_⟩,by simp⟩
    rw [rlen,len]
  have bits (i j : Fin v) : Wire I g₀ (edges i j) :=
    m₀.wire ⟨fun x => (I x).getD (i.val*v+j.val) false,⟨i.val*v+j.val,fun _ => rfl⟩,fun _ => Iff.rfl⟩
  obtain ⟨r,mr,lr,wr⟩ := degrees (@edges v) len m₀.good one zero bits
  obtain ⟨c,mc,lc,wc⟩ := degrees (fun i j : Fin v => @edges v j i) len mr.good
    (mr.wire one) (mr.wire zero) (fun i j => mr.wire (bits j i))
  let P (i : Fin v) (x : Input v) :=
    degreeTest edges (i.val+1) (v-(i.val+1)+1) x ∨
    degreeTest (fun i j => edges j i) (v-(i.val+1)+1) (i.val+1) x
  obtain ⟨d,md,ld,wd⟩ := batch (I := I) (Finset.univ : Finset (Fin v)) 1 mc.good
    (fun i h => Wire I h (P i)) (fun n w => n.wire w) (by
      intro i _ h n
      let j : Fin v := ⟨v-(i.val+1),by omega⟩
      have row := wr i ⟨j.val+1,by have := j.isLt; omega⟩
      have col := wc j ⟨i.val+1,by omega⟩
      obtain ⟨t,m,l,w⟩ := disjGate len n.good (n.wire (mc.wire row)) (n.wire col)
      exact ⟨t,m,l.le,w⟩)
  obtain ⟨t,mt,lt,f,⟨o,ho⟩,he⟩ := conjoin Finset.univ P len md.good
    (md.wire (mc.wire (mr.wire one))) wd
  refine ⟨⟨t,o⟩,mt.good,?_,?_⟩
  · change t.length ≤ _
    simp only [Finset.card_univ,Fintype.card_fin,Nat.mul_one] at ld lt
    change r.length ≤ 1 + _ at lr
    calc
      t.length ≤ 1 + 4*(v*(v*((v+1)*2))) + 2*v := by omega
      _ ≤ 10*(v+1)^3 := by nlinarith
  · intro x
    change (run t (I x)).getD o false = true ↔ _
    rw [ho,he]
    constructor
    · intro h a ha hv
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact h ⟨a,by omega⟩ (Finset.mem_univ _)
    · intro h i _
      exact h (i.val+1) (by omega) (by omega)

end PEqualNP.Outside.L_lib_7725_aux

open PEqualNP.Outside.L_lib_7725_aux in
theorem PEqualNP.Outside.L_lib_7725 : ∃ c : ℕ, ∀ v : ℕ, ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ c * (v + 1) ^ 3 ∧ ∀ x : Fin (v * v) → Bool, let edge := fun (i j : Fin v) => (List.ofFn x).getD (i.val * v + j.val) false; (C.eval (List.ofFn x) = true ↔ ∀ a : ℕ, 1 ≤ a → a ≤ v → v - a + 1 ≤ (Finset.univ.filter (fun i : Fin v => a ≤ (Finset.univ.filter (fun j : Fin v => edge i j = true)).card)).card ∨ a ≤ (Finset.univ.filter (fun j : Fin v => v - a + 1 ≤ (Finset.univ.filter (fun i : Fin v => edge i j = true)).card)).card) := by
  classical
  refine ⟨10,fun v => ?_⟩
  obtain ⟨C,m,l,h⟩ := construct v
  exact ⟨C,m,l,fun x => by simpa [degreeTest,threshold,edges,inputs] using h x⟩
