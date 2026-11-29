import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
variable {n : ℕ} {ρ : Type}
abbrev Col (ρ : Type) := ρ → Bool
def raw (x : ρ → Fin n → Bool) (i : ρ) := List.ofFn (x i)
def val (x : ρ → Fin n → Bool) (gs : List Gate) (p : ℕ) : Col ρ :=
  fun i => ((Circuit.mk gs 0).wires (raw x i)).getD p false
def conj (f g : Col ρ) : Col ρ := fun i => f i && g i
def disj (f g : Col ρ) : Col ρ := fun i => f i || g i
def inv (f : Col ρ) : Col ρ := fun i => !f i
theorem wirelen (gs : List Gate) (u : List Bool) : ((Circuit.mk gs 0).wires u).length=u.length+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih => simpa [Circuit.wires,List.foldl_append,Nat.add_assoc] using congrArg Nat.succ ih

theorem old (x : ρ → Fin n → Bool) (gs : List Gate) (g : Gate) {p} (hp : p<n+gs.length) :
    val x (gs++[g]) p=val x gs p := by
  funext i
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change (((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD p false = _
  exact List.getD_append _ _ _ _ (by omega)

theorem fresh (x : ρ → Fin n → Bool) (gs : List Gate) (g : Gate) (i : ρ) :
    val x (gs++[g]) (n+gs.length) i=g.op.eval (g.inputs.map fun p => val x gs p i) := by
  have len := wirelen gs (raw x i)
  rw [show (raw x i).length=n by simp [raw]] at len
  simp only [val,Circuit.wires,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change ( ((Circuit.mk gs 0).wires (raw x i)) ++ [_]).getD _ false = _
  rw [←len,List.getD_append_right _ _ _ _ (by omega)]
  simp

theorem extendBack (gs : List Gate) (g : Gate) (h : ReadsBack (n) ⟨gs,0⟩)
    (ok : ∀ p∈g.inputs,p<n+gs.length) : ReadsBack (n) ⟨gs++[g],0⟩ := by
  intro j hj p hp
  simp only [List.length_append,List.length_singleton] at hj
  by_cases hj' : j<gs.length
  · apply h j hj' p
    simpa only [gateAt,List.getD_append _ _ _ _ hj'] using hp
  · obtain rfl : j=gs.length := by omega
    apply ok
    simpa [gateAt,List.getD_append_right _ _ _ _ (le_refl _)] using hp


def Built (x : ρ → Fin n → Bool) (k : ℕ) (S : Set (Col ρ)) :=
  ∃ gs : List Gate, FanInTwo ⟨gs,0⟩ ∧ ReadsBack n ⟨gs,0⟩ ∧ gs.length≤k ∧
    ∀ f∈S, ∃ p<n+gs.length, val x gs p=f
variable {x : ρ → Fin n → Bool} {k : ℕ} {S : Set (Col ρ)}

theorem start : Built x 0 (Set.range (fun j : Fin n => fun i => x i j)) := by
  refine ⟨[],by simp [FanInTwo],by simp [ReadsBack],by simp,?_⟩
  rintro f ⟨j,rfl⟩
  exact ⟨j,by simp,by funext i; simp [val,Circuit.wires,raw]⟩
theorem Built.relax {K : ℕ} {T : Set (Col ρ)} (ih : Built x k S) (sz : k≤K) (sub : T⊆S) : Built x K T := by
  obtain ⟨gs,fan,back,le,signal⟩ := ih
  exact ⟨gs,fan,back,le.trans sz,fun f hf => signal f (sub hf)⟩

theorem Built.andGate {f z : Col ρ} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (conj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.and,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,conj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.orGate {f z : Col ρ} (ih : Built x k S) (hf : f∈S) (hg : z∈S) : Built x (k+1) (insert (disj f z) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  obtain ⟨b,hb,eb⟩ := sig _ hg
  let g : Gate := ⟨.or,[a,b]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with oj|nj
    · exact fan j oj
    · obtain rfl : j=g := List.mem_singleton.mp nj
      simp [g]
  · apply extendBack _ _ back
    simp_all [g]
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i; rw [fresh]; simp [g,GateOp.eval,ea,eb,disj]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

theorem Built.notGate {f : Col ρ} (ih : Built x k S) (hf : f∈S) :
    Built x (k+1) (insert (inv f) S) := by
  obtain ⟨gs,fan,back,sz,sig⟩ := ih
  obtain ⟨a,ha,ea⟩ := sig _ hf
  let g : Gate := ⟨.not,[a]⟩
  refine ⟨gs++[g],?_,?_,by simpa using sz,?_⟩
  · intro j hj
    rcases List.mem_append.mp hj with old|new
    · exact fan j old
    · obtain rfl : j=g := List.mem_singleton.mp new
      simp [g]
  · apply extendBack _ _ back
    simpa [g] using ha
  · intro f mem
    rcases mem with rfl|mem
    · refine ⟨n+gs.length,by simp,?_⟩
      funext i
      rw [fresh]
      simp [g,GateOp.eval,ea,inv]
    · obtain ⟨p,hp,eq⟩ := sig _ mem
      exact ⟨p,by simp; omega,(old _ _ _ hp).trans eq⟩

noncomputable def Grow (x : ρ → Fin n → Bool) (k : ℕ) (S : Set (Col ρ))
    (b : ℕ) (f : Col ρ) := ∃ T, Built x (k+b) T ∧ S⊆T ∧ f∈T

theorem batch {ι : Type} (s : Finset ι) (F : ι → Col ρ) (b : ℕ) (H : Built x k S)
    (make : ∀ {K T}, Built x K T → S⊆T → ∀ a∈s, Grow x K T b (F a)) :
    ∃ T, Built x (k+s.card*b) T ∧ S⊆T ∧ ∀ a∈s, F a∈T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simp⟩
  | @insert a s fresh ih =>
    obtain ⟨U,hU,sub,allU⟩ := ih (fun h st i hi => make h st i (Finset.mem_insert_of_mem hi))
    obtain ⟨T,hT,ut,hit⟩ := make hU sub a (Finset.mem_insert_self _ _)
    refine ⟨T,by simpa [Finset.card_insert_of_notMem fresh,Nat.add_mul,Nat.add_assoc] using hT,sub.trans ut,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hh
    · exact hit
    · exact ut (allU _ hh)

theorem allFold {ι : Type} (s : Finset ι) (F : ι → Col ρ) (H : Built x k S)
    (unit : (fun _ => true)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∀ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.andGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [conj, Bool.decide_and]

theorem anyFold {ι : Type} (s : Finset ι) (F : ι → Col ρ) (H : Built x k S)
    (unit : (fun _ => false)∈S) (get : ∀ a∈s, F a∈S) :
    Grow x k S s.card (fun j => decide (∃ a∈s, F a j=true)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,by simpa using H,Set.Subset.rfl,by simpa using unit⟩
  | @insert a s fr ih =>
    obtain ⟨T,h,st,ft⟩ := ih (fun a ha => get a (Finset.mem_insert_of_mem ha))
    have g := Built.orGate h (st (get a (Finset.mem_insert_self _ _))) ft
    refine ⟨_,by simpa [Finset.card_insert_of_notMem fr,Nat.add_assoc] using g,st.trans (Set.subset_insert _ _),?_⟩
    apply Set.mem_insert_iff.mpr; left
    funext j
    simp [disj, Bool.decide_or]


end PEqualNP.Outside.L_meta_61175.Bank

namespace PEqualNP.Outside.L_meta_61175.Input

open Bank

private theorem flatLength {α : Type} {n k : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = k) :
    (List.ofFn f).flatten.length = n*k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hlen, ih _ (fun i => hlen i.succ)]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem flatIndex {α : Type} {n k : ℕ} (f : Fin n → List α)
    (hlen : ∀ i, (f i).length = k) (i : Fin n) (j : ℕ) (hj : j < k) (d : α) :
    (List.ofFn f).flatten.getD (i.val*k+j) d = (f i).getD j d := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ ?_ i
    · have h : j < (f 0).length := by simpa [hlen] using hj
      simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left h]
    · intro i
      have h : (f 0).length ≤ i.succ.val*k+j := by
        rw [hlen, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      have eq : i.succ.val*k+j-(f 0).length = i.val*k+j := by
        rw [hlen, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right h, eq]
      simpa only [List.getD_eq_getElem?_getD] using
        ih (fun i => f i.succ) (fun i => hlen i.succ) i

private theorem blockIndexLT {n k i j : ℕ} (hi : i < n) (hj : j < k) :
    i*k+j < n*k := calc
  _ < i*k+k := Nat.add_lt_add_left hj _
  _ = (i+1)*k := by ring
  _ ≤ n*k := Nat.mul_le_mul_right k hi

private theorem appendWithin {α : Type} {a : List α} (b : List α) {i : ℕ} (hi : i < a.length) (d : α) :
    (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]

private theorem appendOffset {α : Type} (a b : List α) (i : ℕ) (d : α) :
    (a ++ b).getD (a.length+i) d = b.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem fnIndex {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

abbrev Row (n q : Nat) := (Fin n → Fin 3 → Bool) × (Fin q → Fin 3 → Fin 3 → Bool)

def inputCount (n q : Nat) := 3*n + 9*q + 2

def allowBits {n q : Nat} (row : Row n q) :=
  (List.ofFn (fun i => List.ofFn (row.1 i))).flatten

def relationBits {n q : Nat} (row : Row n q) :=
  (List.ofFn (fun e => (List.ofFn (fun a => List.ofFn (row.2 e a))).flatten)).flatten

def bits {n q : Nat} (row : Row n q) :=
  allowBits row ++ relationBits row ++ [false,true]

private theorem allowLength {n q : Nat} (row : Row n q) :
    (allowBits row).length = n*3 :=
  flatLength _ (fun _ => List.length_ofFn)

private theorem relationLength {n q : Nat} (row : Row n q) :
    (relationBits row).length = q*9 :=
  flatLength _ (fun _ => flatLength _ (fun _ => List.length_ofFn))

theorem bitsLength {n q : Nat} (row : Row n q) : (bits row).length = inputCount n q := by
  simp only [bits, inputCount, List.length_append, allowLength, relationLength,
    List.length_cons, List.length_nil]
  ring

def matrix (n q : Nat) (row : Row n q) (j : Fin (inputCount n q)) :=
  (bits row).getD j.val false

theorem matrixRaw {n q : Nat} (row : Row n q) :
    raw (matrix n q) row = bits row := by
  apply List.ext_getElem
  · simp [raw,bitsLength]
  · intro i hi hj
    simp only [raw,List.getElem_ofFn,matrix,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj,Option.getD_some]

def rawBank (n q : Nat) : Set (Col (Row n q)) :=
  Set.range (fun j : Fin (inputCount n q) => fun i => matrix n q i j)

theorem rawBuilt (n q : Nat) : Built (matrix n q) 0 (rawBank n q) := start

def allowIndex {n : Nat} (i : Fin n) (a : Fin 3) : Nat := i.val*3+a.val

def relationIndex (n : Nat) {q : Nat} (e : Fin q) (a b : Fin 3) : Nat :=
  n*3 + (e.val*9 + (a.val*3+b.val))

def constantIndex (n q : Nat) (b : Bool) := n*3+q*9+b.toNat

theorem allowIndexLT {n : Nat} (q : Nat) (i : Fin n) (a : Fin 3) :
    allowIndex i a < inputCount n q := by
  have h := blockIndexLT i.isLt a.isLt
  unfold allowIndex inputCount
  omega

theorem relationIndexLT (n : Nat) {q : Nat} (e : Fin q) (a b : Fin 3) :
    relationIndex n e a b < inputCount n q := by
  have h : e.val*9 + (a.val*3+b.val) < q*9 := blockIndexLT e.isLt (blockIndexLT a.isLt b.isLt)
  unfold relationIndex inputCount
  omega

theorem constantIndexLT (n q : Nat) (b : Bool) : constantIndex n q b < inputCount n q := by
  cases b <;> simp [constantIndex,inputCount] <;> omega

theorem getAllow {n q : Nat} (row : Row n q) (i : Fin n) (a : Fin 3) :
    (bits row).getD (allowIndex i a) false = row.1 i a := by
  have h : allowIndex i a < (allowBits row).length := by
    rw [allowLength]
    exact blockIndexLT i.isLt a.isLt
  unfold bits
  rw [List.append_assoc,appendWithin _ h]
  unfold allowBits allowIndex
  rw [flatIndex _ (fun _ => List.length_ofFn) i _ a.isLt,fnIndex]

theorem getRelation {n q : Nat} (row : Row n q) (e : Fin q) (a b : Fin 3) :
    (bits row).getD (relationIndex n e a b) false = row.2 e a b := by
  have t : a.val*3+b.val < 9 := blockIndexLT a.isLt b.isLt
  have h : e.val*9+(a.val*3+b.val) < (relationBits row).length := by
    rw [relationLength]
    exact blockIndexLT e.isLt t
  unfold bits relationIndex
  rw [List.append_assoc,← allowLength row,appendOffset,appendWithin _ h]
  unfold relationBits
  rw [flatIndex _ (fun _ => flatLength _ (fun _ => List.length_ofFn)) e _ t,
    flatIndex _ (fun _ => List.length_ofFn) a _ b.isLt,fnIndex]

theorem getConstant {n q : Nat} (row : Row n q) (b : Bool) :
    (bits row).getD (constantIndex n q b) false = b := by
  unfold bits constantIndex
  rw [← allowLength row,← relationLength row,← List.length_append,appendOffset]
  cases b <;> rfl

theorem allowWire {n q : Nat} (i : Fin n) (a : Fin 3) :
    (fun row : Row n q => row.1 i a) ∈ rawBank n q := by
  refine ⟨⟨allowIndex i a,allowIndexLT q i a⟩,?_⟩
  funext row
  exact getAllow row i a

theorem relationWire {n q : Nat} (e : Fin q) (a b : Fin 3) :
    (fun row : Row n q => row.2 e a b) ∈ rawBank n q := by
  refine ⟨⟨relationIndex n e a b,relationIndexLT n e a b⟩,?_⟩
  funext row
  exact getRelation row e a b

private theorem constantWire (n q : Nat) (b : Bool) :
    (fun _ => b) ∈ rawBank n q := by
  refine ⟨⟨constantIndex n q b,constantIndexLT n q b⟩,?_⟩
  funext row
  exact getConstant row b

theorem zero (n q : Nat) : (fun _ => false) ∈ rawBank n q := constantWire n q false
theorem one (n q : Nat) : (fun _ => true) ∈ rawBank n q := constantWire n q true

end PEqualNP.Outside.L_meta_61175.Input

namespace PEqualNP.Outside.L_meta_61175.PinCompat

open scoped Classical
open Bank

abbrev Color := Fin 3
abbrev Table := Color → Color → Bool

def med (m x y z : Color) : Color :=
  if x = y ∨ x = z then x else if y = z then y else m

def Compatible (R : Table) (i j : Color) : Prop :=
  ∀ x y z a b c,
    R x a = true → R y b = true → R z c = true → R (med i x y z) (med j a b c) = true

noncomputable def left (R : Table) := Finset.univ.filter (fun i => ∃ j, Compatible R i j)
noncomputable def right (R : Table) := Finset.univ.filter (fun j => ∃ i, Compatible R i j)

def Shape (R : Table) : Prop :=
  (∀ i j, Compatible R i j ↔ i ∈ left R ∧ j ∈ right R) ∨
  (∃ p : Equiv.Perm Color, ∀ i j, Compatible R i j ↔ j = p i) ∨
  ((left R).card ≤ 2 ∧ (right R).card ≤ 2)

end PEqualNP.Outside.L_meta_61175.PinCompat

namespace PEqualNP.Outside.L_meta_61175.PinCompat

open scoped Classical
open Bank

variable {n q : Nat}

def rawEntry (e : Fin q) (a b : Color) : Col (Input.Row n q) := fun row => row.2 e a b

private def matchBit (e : Fin q) (t : Table) (a b : Color) : Col (Input.Row n q) :=
  if t a b then rawEntry e a b else inv (rawEntry e a b)

noncomputable def matchTable (e : Fin q) (t : Table) : Col (Input.Row n q) :=
  fun row => decide (row.2 e = t)

private theorem buildMatch {x : Input.Row n q → Fin (Input.inputCount n q) → Bool}
    {k : Nat} {S : Set (Col (Input.Row n q))} (built : Built x k S)
    (one : (fun _ => true)∈S) (e : Fin q) (t : Table)
    (pos : ∀ a b, rawEntry e a b∈S) (neg : ∀ a b, inv (rawEntry e a b)∈S) :
    Grow x k S 9 (matchTable e t) := by
  let f := fun p : Color × Color => matchBit (n:=n) e t p.1 p.2
  have known (p : Color × Color) : f p ∈ S := by
    cases h : t p.1 p.2
    · simpa [f,matchBit,h] using neg p.1 p.2
    · simpa [f,matchBit,h] using pos p.1 p.2
  obtain ⟨T,bt,st,hit⟩ := allFold Finset.univ f built one (fun p _ => known p)
  have eq : (fun r : Input.Row n q => @decide (∀ p ∈ Finset.univ, f p r = true)
      Finset.decidableDforallFinset) =
      matchTable e t := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [Finset.mem_univ,true_implies,decide_eq_true_eq,matchTable]
    have point (a b : Color) : f (a,b) r = true ↔ r.2 e a b = t a b := by
      cases ha : t a b <;> cases hr : r.2 e a b <;> simp [f,matchBit,rawEntry,inv,ha,hr]
    constructor
    · intro h; funext a b; exact (point a b).mp (h (a,b))
    · intro h p
      exact (point p.1 p.2).mpr (congrFun (congrFun h p.1) p.2)
  refine ⟨T,?_,st,eq ▸ hit⟩
  simpa [Color,Fintype.card_prod] using bt

noncomputable def tabSignal (e : Fin q) (a b : Color) : Col (Input.Row n q) :=
  fun row => decide (Compatible (row.2 e) a b)

def tabCost := 9 + 512*9 + 9*512

theorem tabSignals {k : Nat} {S : Set (Col (Input.Row n q))}
    (built : Built (Input.matrix n q) k S) (raw : Input.rawBank n q ⊆ S) :
    ∃ T, Built (Input.matrix n q) (k+q*tabCost) T ∧ S⊆T ∧
      ∀ e a b, tabSignal e a b∈T := by
  let triple := Fin q × Color × Color
  let get := fun p : triple => rawEntry (n:=n) p.1 p.2.1 p.2.2
  obtain ⟨U,bu,su,neg⟩ := batch Finset.univ (fun p : triple => inv (get p)) 1 built (by
    intro k V bv sv p _
    have ask : get p ∈ V := sv (raw (Input.relationWire p.1 p.2.1 p.2.2))
    exact ⟨_,bv.notGate ask,Set.subset_insert _ _,Set.mem_insert _ _⟩)
  let combos := Fin q × Table
  let pattern := fun p : combos => matchTable (n:=n) p.1 p.2
  obtain ⟨V,bv,uv,matchHit⟩ := batch Finset.univ pattern 9 bu (by
    intro k W bw uw p _
    exact buildMatch bw (uw (su (raw (Input.one n q)))) p.1 p.2
      (fun a b => uw (su (raw (Input.relationWire p.1 a b))))
      (fun a b => uw (neg (p.1,a,b) (Finset.mem_univ _))))
  have tables : Fintype.card Table = 512 := by
    simp [Table,Color]
  let out := fun p : triple => tabSignal (n:=n) p.1 p.2.1 p.2.2
  obtain ⟨T,bt,vt,hit⟩ := batch Finset.univ out 512 bv (by
    intro k W bw vw p _
    let pool := Finset.univ.filter (fun t : Table => Compatible t p.2.1 p.2.2)
    obtain ⟨Z,bz,wz,w⟩ := anyFold pool (matchTable p.1) bw (vw (uv (su (raw (Input.zero n q)))))
      (fun t _ => vw (matchHit (p.1,t) (Finset.mem_univ _)))
    have cost : pool.card ≤ 512 := by rw [← tables]; exact Finset.card_le_univ _
    have eq : (fun row : Input.Row n q => decide (∃ t ∈ pool, matchTable p.1 t row=true)) =
        out p := by
      funext row
      apply Bool.eq_iff_iff.mpr
      simp only [out,pool,tabSignal,Finset.mem_filter,Finset.mem_univ,true_and,matchTable,decide_eq_true_eq]
      constructor
      · rintro ⟨t,compat,eq⟩; simpa only [eq] using compat
      · intro h; exact ⟨row.2 p.1,h,rfl⟩
    exact ⟨Z,bz.relax (Nat.add_le_add_left cost k) Set.Subset.rfl,wz,eq ▸ w⟩)
  refine ⟨T,?_,su.trans (uv.trans vt),fun e a b => hit (e,a,b) (Finset.mem_univ _)⟩
  have count : Fintype.card triple = q*9 := by simp [triple,Color,Fintype.card_prod]
  have cases : Fintype.card combos = q*512 := by simp [combos,Fintype.card_prod,tables]
  simp only [Finset.card_univ,count,cases] at bt
  have eq : k+q*9*1+q*512*9+q*9*512 = k+q*tabCost := by
    unfold tabCost
    ring
  rw [← eq]
  exact bt

end PEqualNP.Outside.L_meta_61175.PinCompat

namespace PEqualNP.Outside.L_meta_61175_aux

abbrev Color := Fin 3

def vote (x y z : Color) : Color := if x = y ∨ x = z then x else if y = z then y else x

def Closed (r : Color → Color → Prop) : Prop :=
  ∀ x y z a b c, r x a → r y b → r z c → r (vote x y z) (vote a b c)

theorem vote_mem (x y z : Color) : vote x y z = x ∨ vote x y z = y := by
  unfold vote; split_ifs <;> simp

theorem vote_pair (y z : Color) : vote z y y = y := by
  by_cases h : z = y <;> simp [vote,h]

theorem vote_distinct_right {x y z : Color} (h : y ≠ z) : vote x y z = x := by
  simp [vote,h]

theorem fiber_all {r : Color → Color → Prop} (h : Closed r) {x y z b d : Color}
    (hy : r y b) (hz : r z b) (hd : r x d) (ne : y ≠ z) : r x b := by
  have e := h x y z d b b hd hy hz
  simpa only [vote_pair,vote_distinct_right ne] using e

def viable {I : Type} (D : Color → Prop) (edge : I → Color → Color → Prop) (c : Color) :=
  D c ∧ ∀ i, ∃ a, edge i c a

def overlap {I : Type} (D : Color → Prop) (edge : I → Color → Color → Prop)
    (i j : I) (a b : Color) := ∃ c, viable D edge c ∧ edge i c a ∧ edge j c b

theorem star_iff {I : Type} (D : Color → Prop) (edge : I → Color → Color → Prop)
    (hclosed : ∀ i, Closed (edge i)) (s : I → Color) :
    (∃ c, D c ∧ ∀ i, edge i c (s i)) ↔
      (∃ c, viable D edge c) ∧ ∀ i j, overlap D edge i j (s i) (s j) := by
  classical
  constructor
  · rintro ⟨c,hc,hs⟩
    have hv : viable D edge c := ⟨hc,fun i => ⟨_,hs i⟩⟩
    exact ⟨⟨c,hv⟩,fun i j => ⟨c,hv,hs i,hs j⟩⟩
  · rintro ⟨⟨c,hc⟩,pairs⟩
    by_cases done : ∀ i, edge i c (s i)
    · exact ⟨c,hc.1,done⟩
    push Not at done
    obtain ⟨i,hi⟩ := done
    obtain ⟨a,ha,hsi,_⟩ := pairs i i
    refine ⟨a,ha.1,fun j => ?_⟩
    obtain ⟨b,_,hbi,hbj⟩ := pairs i j
    have eq : a = b := by
      by_contra ne
      obtain ⟨d,hd⟩ := hc.2 i
      exact hi (fiber_all (hclosed i) hsi hbi hd ne)
    simpa [eq] using hbj

theorem viable_vote {I : Type} {D : Color → Prop} {edge : I → Color → Color → Prop}
    (hclosed : ∀ i, Closed (edge i)) {x y z : Color}
    (hx : viable D edge x) (hy : viable D edge y) (hz : viable D edge z) :
    viable D edge (vote x y z) := by
  refine ⟨(vote_mem x y z).elim (fun e => e.symm ▸ hx.1) (fun e => e.symm ▸ hy.1),fun i => ?_⟩
  obtain ⟨a,ha⟩ := hx.2 i
  obtain ⟨b,hb⟩ := hy.2 i
  obtain ⟨c,hc⟩ := hz.2 i
  exact ⟨_,hclosed i _ _ _ _ _ _ ha hb hc⟩

theorem overlap_closed {I : Type} {D : Color → Prop} {edge : I → Color → Color → Prop}
    (hclosed : ∀ i, Closed (edge i)) (i j : I) : Closed (overlap D edge i j) := by
  rintro x y z a b c ⟨t,ht,hx,ha⟩ ⟨u,hu,hy,hb⟩ ⟨v,hv,hz,hc⟩
  exact ⟨_,viable_vote hclosed ht hu hv,hclosed i _ _ _ _ _ _ hx hy hz,
    hclosed j _ _ _ _ _ _ ha hb hc⟩

end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open scoped Classical

abbrev Net (n : Nat) := Fin n → Fin n → Color → Color → Prop

def Satisfies (e : Net n) (f : Fin n → Color) := ∀ i j, e i j (f i) (f j)

def center (e : Net (n+1)) (c : Color) := e 0 0 c c

def spoke (e : Net (n+1)) (i : Fin n) (c a : Color) := e 0 i.succ c a ∧ e i.succ 0 a c

def trim (e : Net (n+1)) (c : Color) := viable (center e) (spoke e) c

def reduceNet (e : Net (n+1)) : Net n := fun i j a b =>
  e i.succ j.succ a b ∧ overlap (center e) (spoke e) i j a b

theorem spoke_closed {e : Net (n+1)} (h : ∀ i j, Closed (e i j)) (i : Fin n) : Closed (spoke e i) := by
  rintro x y z a b c ⟨hx,ha⟩ ⟨hy,hb⟩ ⟨hz,hc⟩
  exact ⟨h _ _ _ _ _ _ _ _ hx hy hz,h _ _ _ _ _ _ _ _ ha hb hc⟩

theorem reduce_closed {e : Net (n+1)} (h : ∀ i j, Closed (e i j)) (i j : Fin n) :
    Closed (reduceNet e i j) := by
  rintro x y z a b c ⟨hx,ha⟩ ⟨hy,hb⟩ ⟨hz,hc⟩
  exact ⟨h _ _ _ _ _ _ _ _ hx hy hz,
    overlap_closed (D := center e) (spoke_closed h) i j _ _ _ _ _ _ ha hb hc⟩

theorem cons_iff (e : Net (n+1)) (c : Color) (f : Fin n → Color) :
    Satisfies e (Fin.cons c f) ↔
      (center e c ∧ ∀ i, spoke e i c (f i)) ∧ ∀ i j, e i.succ j.succ (f i) (f j) := by
  constructor
  · intro h
    exact ⟨⟨h 0 0,fun i => ⟨h 0 i.succ,h i.succ 0⟩⟩,fun i j => h i.succ j.succ⟩
  · rintro ⟨⟨h,d⟩,s⟩ i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · exact h
    · exact (d j).1
    · exact (d i).2
    · exact s i j

theorem extend_iff (e : Net (n+1)) (h : ∀ i j, Closed (e i j)) (f : Fin n → Color) :
    (∃ c, Satisfies e (Fin.cons c f)) ↔ (∃ c, trim e c) ∧ Satisfies (reduceNet e) f := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨hs,tail⟩ := (cons_iff _ _ _).mp hc
    obtain ⟨vi,pairs⟩ := (star_iff (center e) (spoke e) (spoke_closed h) f).mp ⟨c,hs⟩
    exact ⟨vi,fun i j => ⟨tail i j,pairs i j⟩⟩
  · rintro ⟨vi,pairs⟩
    obtain ⟨c,hc⟩ := (star_iff (center e) (spoke e) (spoke_closed h) f).mpr
      ⟨vi,fun i j => (pairs i j).2⟩
    exact ⟨c,(cons_iff _ _ _).mpr ⟨hc,fun i j => (pairs i j).1⟩⟩

theorem solution_iff (e : Net (n+1)) (h : ∀ i j, Closed (e i j)) :
    (∃ f, Satisfies e f) ↔ (∃ c, trim e c) ∧ ∃ f, Satisfies (reduceNet e) f := by
  constructor
  · rintro ⟨f,hf⟩
    have he : Satisfies e (Fin.cons (f 0) (Fin.tail f)) := by simpa only [Fin.cons_self_tail] using hf
    obtain ⟨a,b⟩ := (extend_iff e h (Fin.tail f)).mp ⟨_,he⟩
    exact ⟨a,_,b⟩
  · rintro ⟨a,f,b⟩
    obtain ⟨c,hc⟩ := (extend_iff e h f).mpr ⟨a,b⟩
    exact ⟨_,hc⟩

end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
noncomputable section

variable {ρ : Type} {N : Nat} {x : ρ → Fin N → Bool} {S : Set (Col ρ)}

def signal (p : ρ → Prop) : Col ρ := fun w => decide (p w)

def Expr (x : ρ → Fin N → Bool) (S : Set (Col ρ)) (k : Nat) (p : ρ → Prop) :=
  ∀ {K T}, Built x K T → S ⊆ T → (fun _ => false) ∈ T → (fun _ => true) ∈ T →
    Grow x K T k (signal p)

theorem atom {p : ρ → Prop} (hp : signal p ∈ S) : Expr x S 0 p := by
  intro K T h st _ _
  exact ⟨T,by simpa using h,Set.Subset.rfl,st hp⟩

theorem exprAnd {a b : Nat} {p q : ρ → Prop} (hp : Expr x S a p) (hq : Expr x S b q) :
    Expr x S (a+b+1) (fun w => p w ∧ q w) := by
  intro K T h st z o
  obtain ⟨U,hu,tu,up⟩ := hp h st z o
  obtain ⟨V,hv,uv,vq⟩ := hq hu (st.trans tu) (tu z) (tu o)
  refine ⟨_,by simpa [Nat.add_assoc] using hv.andGate (uv up) vq,(tu.trans uv).trans (Set.subset_insert _ _),?_⟩
  apply Set.mem_insert_iff.mpr; left; funext w; simp [signal,conj,Bool.decide_and]

theorem exprNot {a : Nat} {p : ρ → Prop} (hp : Expr x S a p) :
    Expr x S (a+1) (fun w => ¬ p w) := by
  intro K T h st z o
  obtain ⟨U,hu,tu,up⟩ := hp h st z o
  refine ⟨_,by simpa [Nat.add_assoc] using hu.notGate up,tu.trans (Set.subset_insert _ _),?_⟩
  apply Set.mem_insert_iff.mpr; left; funext w; simp [signal,inv]

theorem collect {ι : Type} [Fintype ι] {b K : Nat} {p : ι → ρ → Prop} (h : Built x K S)
    (z : (fun _ => false) ∈ S) (o : (fun _ => true) ∈ S) (g : ∀ i, Expr x S b (p i)) :
    ∃ T, Built x (K+Fintype.card ι*b) T ∧ S⊆T ∧ ∀ i, signal (p i) ∈ T := by
  obtain ⟨T,ht,st,hp⟩ := batch Finset.univ (fun i => signal (p i)) b h
    (fun h' st i _ => g i h' st (st z) (st o))
  exact ⟨T,by simpa using ht,st,fun i => hp i (Finset.mem_univ i)⟩

theorem exprAll {ι : Type} [Fintype ι] {b : Nat} {p : ι → ρ → Prop} (g : ∀ i, Expr x S b (p i)) :
    Expr x S (Fintype.card ι*(b+1)) (fun w => ∀ i, p i w) := by
  intro K T h st z o
  obtain ⟨U,hu,tu,up⟩ := collect h z o (p := p)
    (fun i {_ _} h' sub => g i h' (st.trans sub))
  obtain ⟨V,hv,uv,vp⟩ := allFold Finset.univ (fun i => signal (p i)) hu (tu o) (fun i _ => up i)
  refine ⟨V,by simpa [Nat.mul_add,Nat.add_assoc] using hv,tu.trans uv,?_⟩
  convert vp using 1
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [signal]

theorem exprAny {ι : Type} [Fintype ι] {b : Nat} {p : ι → ρ → Prop} (g : ∀ i, Expr x S b (p i)) :
    Expr x S (Fintype.card ι*(b+1)) (fun w => ∃ i, p i w) := by
  intro K T h st z o
  obtain ⟨U,hu,tu,up⟩ := collect h z o (p := p)
    (fun i {_ _} h' sub => g i h' (st.trans sub))
  obtain ⟨V,hv,uv,vp⟩ := anyFold Finset.univ (fun i => signal (p i)) hu (tu z) (fun i _ => up i)
  refine ⟨V,by simpa [Nat.mul_add,Nat.add_assoc] using hv,tu.trans uv,?_⟩
  convert vp using 1
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [signal]

theorem reprice {a b : Nat} {p : ρ → Prop} (h : Expr x S a p) (le : a ≤ b) : Expr x S b p := by
  intro K T ht st z o
  obtain ⟨U,hu,tu,up⟩ := h ht st z o
  exact ⟨U,hu.relax (by omega) Set.Subset.rfl,tu,up⟩

end
end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
noncomputable section
variable {ρ : Type} {N K n : Nat} {x : ρ → Fin N → Bool} {S : Set (Col ρ)}

def Taps (S : Set (Col ρ)) (e : ρ → Net n) :=
  ∀ i j a b, signal (fun w => e w i j a b) ∈ S

theorem spokeExpr (e : ρ → Net (n+1)) (taps : Taps S e) (i : Fin n) (c a : Color) :
    Expr x S 1 (fun w => spoke (e w) i c a) :=
  exprAnd (atom (taps _ _ _ _)) (atom (taps _ _ _ _))

theorem forward (e : ρ → Net (n+1)) (taps : Taps S e) (h : Built x K S)
    (z : (fun _ => false) ∈ S) (o : (fun _ => true) ∈ S) :
    ∃ T, Built x (K+500*(n+1)^2) T ∧ S ⊆ T ∧ Taps T (fun w => reduceNet (e w)) ∧
      signal (fun w => ∃ c, trim (e w) c) ∈ T := by
  have calcTrim (c : Color) : Expr x S (7*n+1) (fun w => trim (e w) c) := by
    have h' : Expr x S _ _ := exprAnd (atom (x := x) (taps 0 0 c c))
      (exprAll (fun i => exprAny (fun a => spokeExpr (x := x) e taps i c a)))
    intro km tm hm sm zm om
    simpa [Color,trim,viable,center,Nat.mul_comm] using h' hm sm zm om
  obtain ⟨U,hu,su,isTrim⟩ := collect h z o calcTrim
  have old : Taps U e := fun i j a b => su (taps i j a b)
  let I := (Fin n × Fin n) × (Color × Color)
  let pred := fun t : I => fun w => reduceNet (e w) t.1.1 t.1.2 t.2.1 t.2.2
  have calcCell (t : I) : Expr x U 16 (pred t) := by
    rcases t with ⟨⟨i,j⟩,a,b⟩
    have h' : Expr x U _ _ := exprAnd (atom (x := x) (old i.succ j.succ a b))
      (exprAny (fun c => exprAnd (atom (isTrim c)) (exprAnd
        (spokeExpr (x := x) e old i c a) (spokeExpr (x := x) e old j c b))))
    intro km tm hm sm zm om
    simpa only [pred,reduceNet,overlap,trim,Fintype.card_fin,Color] using h' hm sm zm om
  obtain ⟨V,hv,uv,cells⟩ := collect hu (su z) (su o) calcCell
  obtain ⟨W,hw,vw,good⟩ := (exprAny (x := x) (fun c => atom (uv (isTrim c))))
    hv Set.Subset.rfl (uv (su z)) (uv (su o))
  refine ⟨W,hw.relax ?_ Set.Subset.rfl,((su.trans uv).trans vw),
    fun i j a b => vw (cells ((i,j),a,b)),good⟩
  simp [I,Color,Fintype.card_prod]
  nlinarith [Nat.zero_le n,Nat.zero_le (n*n)]

end
end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
noncomputable section
variable {ρ : Type} {N K n : Nat} {x : ρ → Fin N → Bool} {S : Set (Col ρ)}

def firstColor (f : Color → Prop) : Color := if f 0 then 0 else if f 1 then 1 else 2

theorem firstColor_good {f : Color → Prop} (h : ∃ a, f a) : f (firstColor f) := by
  obtain ⟨a,ha⟩ := h
  unfold firstColor
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · fin_cases a <;> tauto

theorem firstExpr (f : ρ → Color → Prop) (taps : ∀ a, signal (fun w => f w a) ∈ S) (a : Color) :
    Expr x S 3 (fun w => firstColor (f w) = a) := by
  fin_cases a
  · change Expr x S 3 (fun w => firstColor (f w) = 0)
    have eq : (fun w => firstColor (f w) = 0) = (fun w => f w 0) := by
      funext w; unfold firstColor; split_ifs <;> simp_all
    rw [eq]; intro k t h st z o; exact reprice (atom (taps 0)) (b:=3) (by decide) h st z o
  · change Expr x S 3 (fun w => firstColor (f w) = 1)
    have eq : (fun w => firstColor (f w) = 1) = (fun w => ¬f w 0 ∧ f w 1) := by
      funext w; unfold firstColor; split_ifs <;> simp_all
    rw [eq]; intro k t h st z o; exact reprice (exprAnd (exprNot (atom (taps 0))) (atom (taps 1))) (b:=3) (by decide) h st z o
  · change Expr x S 3 (fun w => firstColor (f w) = 2)
    have eq : (fun w => firstColor (f w) = 2) = (fun w => ¬f w 0 ∧ ¬f w 1) := by
      funext w; unfold firstColor; split_ifs <;> simp_all
    rw [eq]; intro k t h st z o; exact exprAnd (exprNot (atom (taps 0))) (exprNot (atom (taps 1))) h st z o

def Faces (S : Set (Col ρ)) (m : ρ → Fin n → Color) :=
  ∀ i a, signal (fun w => m w i = a) ∈ S

def extendable (e : Net (n+1)) (m : Fin n → Color) (c : Color) :=
  center e c ∧ ∀ i a, ¬(m i = a ∧ ¬spoke e i c a)

theorem extendable_iff (e : Net (n+1)) (m : Fin n → Color) (c : Color) :
    extendable e m c ↔ center e c ∧ ∀ i, spoke e i c (m i) := by
  unfold extendable
  constructor
  · exact fun h => ⟨h.1,fun i => by_contra (fun no => h.2 i _ ⟨rfl,no⟩)⟩
  · rintro ⟨hc,hi⟩
    exact ⟨hc,fun i a ⟨eq,h⟩ => h (eq ▸ hi i)⟩

theorem backward (e : ρ → Net (n+1)) (m : ρ → Fin n → Color)
    (taps : Taps S e) (faces : Faces S m) (h : Built x K S)
    (z : (fun _ => false) ∈ S) (o : (fun _ => true) ∈ S) :
    ∃ T, Built x (K+500*(n+1)^2) T ∧ S ⊆ T ∧
      Faces T (fun w => Fin.cons (firstColor (extendable (e w) (m w))) (m w)) := by
  have calcCenter (c : Color) : Expr x S (16*n+1) (fun w => extendable (e w) (m w) c) := by
    have ex : Expr x S _ _ := exprAnd (atom (x := x) (taps 0 0 c c)) (exprAll (fun i => exprAll
      (fun a => exprNot (exprAnd (atom (faces i a)) (exprNot (spokeExpr (x := x) e taps i c a))))))
    intro km tm hm sm zm om
    simpa [extendable,center,Color,Nat.mul_comm] using ex hm sm zm om
  obtain ⟨U,hu,su,opts⟩ := collect h z o calcCenter
  obtain ⟨V,hv,uv,picks⟩ := collect hu (su z) (su o) (firstExpr (x := x) _ opts)
  refine ⟨V,hv.relax ?_ Set.Subset.rfl,su.trans uv,?_⟩
  · simp [Color]
    nlinarith [Nat.zero_le n,Nat.zero_le (n*n)]
  · intro i a
    refine Fin.cases ?_ (fun j => ?_) i
    · exact picks a
    · exact uv (su (faces j a))

end
end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
noncomputable section
variable {ρ : Type} {N : Nat} {x : ρ → Fin N → Bool}

def solvable (e : Net n) := ∃ m, Satisfies e m

theorem stepPrice (k n : Nat) : k+500*(n+1)^2+1100*n^3+500*(n+1)^2+1 ≤ k+1100*(n+1)^3 := by
  nlinarith [Nat.zero_le (n*n),Nat.zero_le n]

theorem solve {K : Nat} {S : Set (Col ρ)} {n : Nat} (e : ρ → Net n)
    (closed : ∀ w i j, Closed (e w i j)) (taps : Taps S e) (h : Built x K S)
    (z : (fun _ => false) ∈ S) (o : (fun _ => true) ∈ S) :
    ∃ T, ∃ m : ρ → Fin n → Color, Built x (K + 1100*n^3) T ∧ S ⊆ T ∧
      signal (fun w => solvable (e w)) ∈ T ∧ Faces T m ∧
      ∀ w, solvable (e w) → Satisfies (e w) (m w) := by
  induction n generalizing K S with
  | zero =>
    let m := fun (_ : ρ) (i : Fin 0) => i.elim0 (α := Color)
    have hm (w) : Satisfies (e w) (m w) := fun i => i.elim0
    have eq : signal (fun w => solvable (e w)) = (fun _ => true) := by
      funext w; simp [signal,solvable,show ∃ f, Satisfies (e w) f from ⟨_,hm w⟩]
    exact ⟨S,m,by simpa using h,Set.Subset.rfl,eq ▸ o,fun i => i.elim0,fun w _ => hm w⟩
  | succ n ih =>
    obtain ⟨U,hu,su,red,good⟩ := forward e taps h z o
    obtain ⟨V,f,hv,uv,sat,faces,correct⟩ := ih _ (fun w => reduce_closed (closed w)) red hu (su z) (su o)
    let extend := fun w => extendable (e w) (f w)
    let m : ρ → Fin (n+1) → Color := fun w => Fin.cons (firstColor (extend w)) (f w)
    have old : Taps V e := fun i j a b => uv (su (taps i j a b))
    obtain ⟨W,hw,vw,choices⟩ := backward e f old faces hv (uv (su z)) (uv (su o))
    have combine : Expr x W _ _ := exprAnd (x := x) (atom (vw (uv good))) (atom (vw sat))
    obtain ⟨Z,hZ,wz,final⟩ := combine hw Set.Subset.rfl (vw (uv (su z))) (vw (uv (su o)))
    have agree : signal (fun w => solvable (e w)) =
        signal (fun w => (∃ a,trim (e w) a) ∧ solvable (reduceNet (e w))) := by
      apply congrArg signal; funext w; exact propext (solution_iff (e w) (closed w))
    refine ⟨Z,m,hZ.relax ?_ Set.Subset.rfl,((su.trans uv).trans vw).trans wz,agree ▸ final,
      (fun i a => wz (choices i a)),?_⟩
    · exact stepPrice K n
    · intro w soluble
      obtain ⟨v,sm⟩ := (solution_iff _ (closed w)).mp soluble
      have tail := correct w sm
      obtain ⟨a,ha⟩ := (extend_iff _ (closed w) (f w)).mpr ⟨v,tail⟩
      obtain ⟨feasible,rest⟩ := (cons_iff _ _ _).mp ha
      have existsChoice : ∃ c, extend w c := ⟨a,(extendable_iff _ _ _).mpr feasible⟩
      exact (cons_iff _ _ _).mpr ⟨(extendable_iff _ _ _).mp (firstColor_good existsChoice),rest⟩

end
end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.Bank
open scoped Classical
noncomputable section

variable {ρ : Type} {N n q : Nat} {x : ρ → Fin N → Bool}
variable (u v : Fin q → Fin n) (allow : ρ → Fin n → Color → Prop)
variable (tab : ρ → Fin q → Color → Color → Prop)

def initial (s : Finset (Fin q)) (w : ρ) : Net n := fun i j a b =>
  (i = j → allow w i a) ∧ ∀ e ∈ s, u e = i → v e = j → tab w e a b

theorem initial_closed (s : Finset (Fin q)) (closed : ∀ w e, Closed (tab w e)) :
    ∀ w i j, Closed (initial u v allow tab s w i j) := by
  rintro w i j x y z a b c ⟨hx,ha⟩ ⟨hy,hb⟩ ⟨hz,hc⟩
  refine ⟨fun eq => ?_,fun e he ei ej => closed w e _ _ _ _ _ _ (ha e he ei ej) (hb e he ei ej) (hc e he ei ej)⟩
  rcases vote_mem x y z with h|h <;> rw [h]
  · exact hx eq
  · exact hy eq

theorem initial_iff (w : ρ) (m : Fin n → Color) :
    Satisfies (initial u v allow tab Finset.univ w) m ↔
      (∀ i,allow w i (m i)) ∧ ∀ e,tab w e (m (u e)) (m (v e)) := by
  constructor
  · intro h
    exact ⟨fun i => (h i i).1 rfl,fun e => (h (u e) (v e)).2 e (Finset.mem_univ _) rfl rfl⟩
  · rintro ⟨ha,ht⟩ i j
    exact ⟨fun _ => ha _,fun e _ ei ej => ei ▸ ej ▸ ht e⟩

theorem buildInitial {K : Nat} {S : Set (Col ρ)} (h : Built x K S)
    (z : (fun _ => false) ∈ S) (o : (fun _ => true) ∈ S)
    (ha : ∀ i a, signal (fun w => allow w i a) ∈ S)
    (ht : ∀ e a b, signal (fun w => tab w e a b) ∈ S) (s : Finset (Fin q)) :
    ∃ T, Built x (K+s.card*9) T ∧ S⊆T ∧ Taps T (initial u v allow tab s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨S,by simpa using h,Set.Subset.rfl,?_⟩
    intro i j a b
    by_cases eq : i=j
    · convert ha i a using 1; funext w; simp [signal,initial,eq]
    · convert o using 1; funext w; simp [signal,initial,eq]
  | @insert d s hd ih =>
    obtain ⟨U,hu,su,old⟩ := ih
    let p (t : Color × Color) (w : ρ) :=
      initial u v allow tab s w (u d) (v d) t.1 t.2 ∧ tab w d t.1 t.2
    have gen (t : Color × Color) : Expr x U 1 (p t) :=
      exprAnd (atom (old _ _ _ _)) (atom (su (ht _ _ _)))
    obtain ⟨V,hv,uv,taps⟩ := collect hu (su z) (su o) gen
    refine ⟨V,by simpa [Color,Fintype.card_prod,Finset.card_insert_of_notMem hd,Nat.add_mul,Nat.add_assoc] using hv,su.trans uv,?_⟩
    intro i j a b
    by_cases ei : u d = i
    · subst i
      by_cases ej : v d = j
      · subst j
        convert taps (a,b) using 1; apply congrArg signal; funext w; apply propext
        simp [p,initial]; tauto
      · convert uv (old (u d) j a b) using 1; apply congrArg signal; funext w; simp [initial,ej]
    · convert uv (old i j a b) using 1; apply congrArg signal; funext w; simp [initial,ei]

end
end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175.PinCompat (Compatible med Table)

theorem med_absorb (a b c x y z : Color) :
    med (vote a b c) x y z = med a (med a x y z) (med b x y z) (med c x y z) := by
  by_cases hx : x = y ∨ x = z
  · simp [med,hx]
  · by_cases hy : y=z
    · simp [med,hy]
    · simp [med,hx,hy,vote]

theorem compatClosed (r : Table) : Closed (Compatible r) := by
  intro x y z a b c hx hy hz i j k d f g hi hj hk
  rw [med_absorb,med_absorb]
  exact hx _ _ _ _ _ _ (hx _ _ _ _ _ _ hi hj hk) (hy _ _ _ _ _ _ hi hj hk) (hz _ _ _ _ _ _ hi hj hk)

end PEqualNP.Outside.L_meta_61175_aux

namespace PEqualNP.Outside.L_meta_61175.PinCompat

abbrev distinct (x y z : Color) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

private theorem cover : ∀ x y z a : Color, distinct x y z → a=x ∨ a=y ∨ a=z := by decide
private theorem third : ∀ x y : Color, x ≠ y → ∃ z, distinct x y z := by decide

private theorem duplicate {x y z : Color} (h : ¬ distinct x y z) : x=y ∨ x=z ∨ y=z := by
  by_contra nh
  push Not at nh
  exact h nh

private theorem med_distinct {m x y z : Color} (h : distinct x y z) : med m x y z = m := by
  simp [med,h.1,h.2.1,h.2.2]

private theorem med_first (m x z : Color) : med m x x z = x := by simp [med]
private theorem med_middle (m x y : Color) : med m x y x = x := by simp [med]
private theorem med_last (m x y : Color) : med m x y y = y := by
  by_cases h : x=y <;> simp [med,h]

abbrev FullRows (R : Table) := ∀ x : Color, ∃ a : Color, R x a = true
abbrev FullCols (R : Table) := ∀ a : Color, ∃ x : Color, R x a = true
abbrev DoubleCol (R : Table) (a : Color) :=
  ∃ x y : Color, x ≠ y ∧ R x a = true ∧ R y a = true
abbrev DoubleRow (R : Table) (x : Color) :=
  ∃ a b : Color, a ≠ b ∧ R x a = true ∧ R x b = true
abbrev HasMatching (R : Table) :=
  ∃ a b c : Color, distinct a b c ∧ R 0 a = true ∧ R 1 b = true ∧ R 2 c = true

def Fast (R : Table) (i j : Color) : Prop :=
  (FullRows R → ∀ a, DoubleCol R a → R i a = true) ∧
  (FullCols R → ∀ x, DoubleRow R x → R x j = true) ∧
  (HasMatching R → R i j = true)

private theorem rows {R : Table} {x y z a b c : Color} (d : distinct x y z)
    (rx : R x a=true) (ry : R y b=true) (rz : R z c=true) : FullRows R := by
  intro t
  rcases cover x y z t d with rfl|rfl|rfl
  · exact ⟨a,rx⟩
  · exact ⟨b,ry⟩
  · exact ⟨c,rz⟩

private theorem cols {R : Table} {x y z a b c : Color} (d : distinct a b c)
    (rx : R x a=true) (ry : R y b=true) (rz : R z c=true) : FullCols R :=
  rows (R:=fun a x => R x a) d rx ry rz

private theorem matching {R : Table} {x y z a b c : Color} (dl : distinct x y z)
    (dr : distinct a b c) (rx : R x a=true) (ry : R y b=true) (rz : R z c=true) :
    HasMatching R := by
  let f (t : Color) := if t=x then a else if t=y then b else c
  have fx : f x=a := by simp [f]
  have fy : f y=b := by simp [f,Ne.symm dl.1]
  have fz : f z=c := by simp [f,Ne.symm dl.2.1,Ne.symm dl.2.2]
  have inj : Function.Injective f := by
    intro i j eq
    rcases cover x y z i dl with hi|hi|hi <;>
      rcases cover x y z j dl with hj|hj|hj <;> rw [hi,hj] at eq ⊢ <;> simp_all [distinct]
  have yes (t : Color) : R t (f t) = true := by
    rcases cover x y z t dl with rfl|rfl|rfl
    · rwa [fx]
    · rwa [fy]
    · rwa [fz]
  exact ⟨f 0,f 1,f 2,⟨fun h => by have := inj h; contradiction,
    fun h => by have := inj h; contradiction,fun h => by have := inj h; contradiction⟩,
    yes 0,yes 1,yes 2⟩

theorem fast_iff (R : Table) (i j : Color) : Fast R i j ↔ Compatible R i j := by
  constructor
  · rintro ⟨l,r,m⟩ x y z a b c rx ry rz
    by_cases dl : distinct x y z
    · rw [med_distinct dl]
      by_cases dr : distinct a b c
      · rw [med_distinct dr]
        exact m (matching dl dr rx ry rz)
      · have live := rows dl rx ry rz
        rcases duplicate dr with e|e|e
        · subst b; rw [med_first]; exact l live a ⟨x,y,dl.1,rx,ry⟩
        · subst c; rw [med_middle]; exact l live a ⟨x,z,dl.2.1,rx,rz⟩
        · subst c; rw [med_last]; exact l live b ⟨y,z,dl.2.2,ry,rz⟩
    · by_cases dr : distinct a b c
      · rw [med_distinct dr]
        have live := cols dr rx ry rz
        rcases duplicate dl with e|e|e
        · subst y; rw [med_first]; exact r live x ⟨a,b,dr.1,rx,ry⟩
        · subst z; rw [med_middle]; exact r live x ⟨a,c,dr.2.1,rx,rz⟩
        · subst z; rw [med_last]; exact r live y ⟨b,c,dr.2.2,ry,rz⟩
      · rcases duplicate dl with e|e|e <;> rcases duplicate dr with d|d|d <;> subst_vars <;>
          first
          | simpa only [med_first,med_middle,med_last] using rx
          | simpa only [med_first,med_middle,med_last] using ry
          | simpa only [med_first,med_middle,med_last] using rz
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro live a ⟨x,y,ne,hx,hy⟩
      obtain ⟨z,d⟩ := third x y ne
      obtain ⟨c,hz⟩ := live z
      simpa only [med_distinct d,med_first] using h x y z a a c hx hy hz
    · rintro live x ⟨a,b,ne,ha,hb⟩
      obtain ⟨c,d⟩ := third a b ne
      obtain ⟨z,hc⟩ := live c
      simpa only [med_distinct d,med_first] using h x x z a b c ha hb hc
    · rintro ⟨a,b,c,d,ha,hb,hc⟩
      simpa only [med_distinct d,med_distinct (by decide : distinct 0 1 2)] using
        h 0 1 2 a b c ha hb hc

end PEqualNP.Outside.L_meta_61175.PinCompat

namespace PEqualNP.Outside.L_meta_61175.PinCompat

private def Rectangular (R : Table) : Prop :=
  ∀ i j, Compatible R i j ↔ (∃ b, Compatible R i b) ∧ (∃ a, Compatible R a j)

private def Permutation (R : Table) : Prop :=
  ∃ p : Equiv.Perm Color, ∀ i j, Compatible R i j ↔ j=p i

private theorem rectangle_of_edges (R : Table)
    (edge : ∀ i j, (∃ b, Compatible R i b) → (∃ a, Compatible R a j) →
      HasMatching R → R i j = true) : Rectangular R := by
  intro i j
  constructor
  · intro h; exact ⟨⟨j,h⟩,⟨i,h⟩⟩
  · rintro ⟨⟨b,l⟩,⟨a,r⟩⟩
    exact (fast_iff R i j).mp
      ⟨((fast_iff R i b).mpr l).1,((fast_iff R a j).mpr r).2.1,edge i j ⟨b,l⟩ ⟨a,r⟩⟩

private def slot (a b c : Color) : Color → Color := ![a,b,c]

private theorem slot_injective : ∀ a b c : Color, distinct a b c →
    ∀ i j : Color, slot a b c i = slot a b c j → i=j := by decide

private theorem thirdColor : ∀ a b : Color, a≠b → ∃ c : Color, a≠c ∧ b≠c := by decide

private theorem matching_equiv {R : Table} (h : HasMatching R) :
    ∃ p : Equiv.Perm Color, ∀ i, R i (p i)=true := by
  obtain ⟨a,b,c,h,ha,hb,hc⟩ := h
  have inj : Function.Injective (slot a b c) := slot_injective a b c h
  let p := Equiv.ofBijective (slot a b c) inj.bijective_of_finite
  refine ⟨p,fun i => ?_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem matching_rows {R : Table} (p : Equiv.Perm Color)
    (h : ∀ i, R i (p i)=true) : FullRows R :=
  fun i => ⟨p i,h i⟩

private theorem matching_cols {R : Table} (p : Equiv.Perm Color)
    (h : ∀ i, R i (p i)=true) : FullCols R :=
  fun j => ⟨p.symm j,by simpa only [Equiv.apply_symm_apply] using h (p.symm j)⟩

private theorem matching_is_perm {R : Table} (p : Equiv.Perm Color)
    (hm : HasMatching R) (h : ∀ i, R i (p i)=true)
    (no : ∀ j, ¬ DoubleCol R j) : Permutation R := by
  have edge (i j : Color) (e : R i j=true) : j=p i := by
    by_contra hn
    have eq : i ≠ p.symm j := by
      intro eq
      apply hn
      rw [eq,Equiv.apply_symm_apply]
    have other : R (p.symm j) j=true := by simpa only [Equiv.apply_symm_apply] using h (p.symm j)
    exact no j ⟨i,p.symm j,eq,e,other⟩
  have noRow (i : Color) : ¬ DoubleRow R i := by
    rintro ⟨a,b,ne,ha,hb⟩
    exact ne ((edge i a ha).trans (edge i b hb).symm)
  refine ⟨p,fun i j => ?_⟩
  rw [← fast_iff]
  constructor
  · intro k; exact edge i j (k.2.2 hm)
  · intro e
    refine ⟨fun _ a he => (no a he).elim,fun _ a he => (noRow a he).elim,fun _ => ?_⟩
    rw [e]
    exact h i

private theorem double_columns_full (R : Table) (p : Equiv.Perm Color)
    (hp : ∀ i, R i (p i)=true) (all : ∀ i, ∃ j, Compatible R i j) :
    ∀ a, DoubleCol R a → ∀ i, R i a=true := by
  intro a col i
  obtain ⟨j,hj⟩ := all i
  exact ((fast_iff R i j).mpr hj).1 (matching_rows p hp) a col

private theorem viable_columns_double (R : Table) (p : Equiv.Perm Color)
    (hp : ∀ i, R i (p i)=true) (all : ∀ i, ∃ j, Compatible R i j)
    (a : Color) (da : DoubleCol R a) :
    ∀ b, (∃ i, Compatible R i b) → DoubleCol R b := by
  intro b vi
  by_cases eq : b=a
  · simpa only [eq] using da
  · obtain ⟨c,ac,bc⟩ := thirdColor a b (Ne.symm eq)
    obtain ⟨i,ok⟩ := vi
    have sa : R (p.symm c) a=true := double_columns_full R p hp all a da (p.symm c)
    have sc : R (p.symm c) c=true := by simpa only [Equiv.apply_symm_apply] using hp (p.symm c)
    have sb : R (p.symm c) b=true :=
      ((fast_iff R i b).mpr ok).2.1 (matching_cols p hp) (p.symm c) ⟨a,c,ac,sa,sc⟩
    have rb : R (p.symm b) b=true := by simpa only [Equiv.apply_symm_apply] using hp (p.symm b)
    exact ⟨p.symm b,p.symm c,fun h => bc (p.symm.injective h),rb,sb⟩

private theorem full_left_shape (R : Table) (all : ∀ i, ∃ j, Compatible R i j) :
    Rectangular R ∨ Permutation R := by
  classical
  by_cases hm : HasMatching R
  · obtain ⟨p,hp⟩ := matching_equiv hm
    by_cases hd : ∃ a, DoubleCol R a
    · obtain ⟨a,ha⟩ := hd
      exact Or.inl (rectangle_of_edges R (fun i j _ v _ =>
        double_columns_full R p hp all j (viable_columns_double R p hp all a ha j v) i))
    · exact Or.inr (matching_is_perm p hm hp (fun j d => hd ⟨j,d⟩))
  · exact Or.inl (rectangle_of_edges R (fun _ _ _ _ h => (hm h).elim))

private def transpose (R : Table) : Table := fun a b => R b a

private theorem compatible_transpose (R : Table) (i j : Color) :
    Compatible (transpose R) i j ↔ Compatible R j i := by
  constructor <;> intro h x y z a b c p q r <;> exact h a b c x y z p q r

private theorem full_right_shape (R : Table) (all : ∀ j, ∃ i, Compatible R i j) :
    Rectangular R ∨ Permutation R := by
  have swapped (i : Color) : ∃ j, Compatible (transpose R) i j := by
    obtain ⟨j,ok⟩ := all i
    exact ⟨j,(compatible_transpose R i j).2 ok⟩
  rcases full_left_shape (transpose R) swapped with rect | ⟨p,hp⟩
  · left
    intro i j
    rw [← compatible_transpose R j i, rect]
    simp only [compatible_transpose,and_comm]
  · right
    refine ⟨p.symm,fun i j => ?_⟩
    rw [← compatible_transpose R j i,hp]
    constructor
    · intro e; rw [e,p.symm_apply_apply]
    · intro e; rw [e,p.apply_symm_apply]

private theorem support_card (S : Finset Color) (notFull : ¬ ∀ i, i∈S) :
    S.card ≤ 2 := by
  have ne : S ≠ Finset.univ := by
    intro h
    apply notFull
    simp [h]
  have ht := S.card_lt_iff_ne_univ.mpr ne
  simpa [Color] using (Nat.le_of_lt_succ ht)

theorem compatShape (R : Table) : Shape R := by
  classical
  have lift (s : Rectangular R ∨ Permutation R) : Shape R := by
    rcases s with rect|perm
    · exact Or.inl (by simpa [Rectangular,left,right] using rect)
    · exact Or.inr (Or.inl perm)
  by_cases l : ∀ i, ∃ j, Compatible R i j
  · exact lift (full_left_shape R l)
  by_cases r : ∀ j, ∃ i, Compatible R i j
  · exact lift (full_right_shape R r)
  exact Or.inr (Or.inr ⟨support_card (left R) (by simpa [left] using l),
    support_card (right R) (by simpa [right] using r)⟩)

end PEqualNP.Outside.L_meta_61175.PinCompat

namespace PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175
open PEqualNP.Outside.L_meta_61175.Bank
open PEqualNP.CircuitLowerBounds
open scoped Classical

theorem postedMed (m x y z : Color) :
    @ite Color (x = y ∨ x = z) (Classical.propDecidable _) x
      (@ite Color (y = z) (Classical.propDecidable _) y m) = PinCompat.med m x y z := by
  by_cases h : x = y ∨ x = z <;> simp [PinCompat.med,h]

theorem compatFold (r : PinCompat.Table) (i j : Color) :
    (∀ x y z a b c, r x a = true → r y b = true → r z c = true →
      r (PinCompat.med i x y z) (PinCompat.med j a b c) = true) ↔ PinCompat.Compatible r i j := Iff.rfl

theorem postedLeft (r : PinCompat.Table)
    (d : DecidablePred (fun i => ∃ j, PinCompat.Compatible r i j)) :
    @Finset.filter Color (fun i => ∃ j,PinCompat.Compatible r i j) d Finset.univ = PinCompat.left r := by
  ext i; simp [PinCompat.left]

theorem postedRight (r : PinCompat.Table)
    (d : DecidablePred (fun j => ∃ i, PinCompat.Compatible r i j)) :
    @Finset.filter Color (fun j => ∃ i,PinCompat.Compatible r i j) d Finset.univ = PinCompat.right r := by
  ext j; simp [PinCompat.right]

theorem signal_true {ρ : Type} (p : ρ → Prop) (w : ρ) : signal p w = true ↔ p w := decide_eq_true_iff
theorem signal_false {ρ : Type} (p : ρ → Prop) (w : ρ) (no : ¬p w) : signal p w = false := decide_eq_false no

theorem budget (n q : Nat) : q*9225+q*9+1100*n^3+n*3 ≤ 5000000*(1+n^3+q) := by
  have hn : n ≤ n^3 := by
    cases n with
    | zero => decide
    | succ t => nlinarith [Nat.zero_le (t*t),Nat.zero_le t]
  omega

end PEqualNP.Outside.L_meta_61175_aux

open PEqualNP.Outside.L_meta_61175_aux
open PEqualNP.Outside.L_meta_61175
open PEqualNP.Outside.L_meta_61175.Bank
open PEqualNP.CircuitLowerBounds
open scoped Classical

theorem PEqualNP.Outside.L_meta_61175 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ n q : Nat, let P := Fin n
  let A := Fin 3
  ∀ u v : Fin q → P,
    let inputs := 3*n+9*q+2
    let med := fun (m x y z : A) => if x = y ∨ x = z then x else if y = z then y else m
    ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (pick : P → A → Nat) (tab : Fin q → A → A → Nat),
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack inputs C ∧
      C.size ≤ 5000000*(1+n^3+q) ∧ C.output < inputs+C.size ∧
      (∀ i a, pick i a < inputs+C.size) ∧ (∀ e a b, tab e a b < inputs+C.size) ∧
      ∀ (allow : P → A → Bool) (R : Fin q → A → A → Bool),
        let bits := (List.ofFn (fun i => List.ofFn (allow i))).flatten ++
          (List.ofFn (fun e => (List.ofFn (fun a => List.ofFn (R e a))).flatten)).flatten ++ [false,true]
        let compat := fun e i j => ∀ x y z a b c,
          R e x a = true → R e y b = true → R e z c = true →
            R e (med i x y z) (med j a b c) = true
        let left := fun e => Finset.univ.filter (fun i => ∃ j, compat e i j)
        let right := fun e => Finset.univ.filter (fun j => ∃ i, compat e i j)
        let ok := fun (m : P → A) => (∀ i, allow i (m i) = true) ∧
          ∀ e, compat e (m (u e)) (m (v e))
        let val := fun k => (C.wires bits).getD k false
        (∀ e i j, (val (tab e i j) = true ↔ compat e i j)) ∧
        (∀ e, (∀ i j, compat e i j ↔ i ∈ left e ∧ j ∈ right e) ∨
          (∃ π : Equiv.Perm A, ∀ i j, compat e i j ↔ j = π i) ∨
          ((left e).card ≤ 2 ∧ (right e).card ≤ 2)) ∧
        ((val C.output = true) ↔ ∃ m, ok m) ∧
        ((∃ m, ok m) → ∃ m, ok m ∧ ∀ i a, (val (pick i a) = true ↔ m i = a)) ∧
        ((¬ ∃ m, ok m) → ∀ i a, val (pick i a) = false)) := by
  intro n q
  dsimp only
  intro u v
  let x := Input.matrix n q
  let allow := fun (w : Input.Row n q) i a => w.1 i a = true
  let tab := fun (w : Input.Row n q) e => PinCompat.Compatible (w.2 e)
  let net := initial u v allow tab Finset.univ
  let ok := fun w (m : Fin n → Color) =>
    (∀ i, allow w i (m i)) ∧ ∀ e, tab w e (m (u e)) (m (v e))
  have eqOk (w) (m) : Satisfies (net w) m ↔ ok w m := initial_iff _ _ _ _ _ _
  have satOk (w) : solvable (net w) ↔ ∃ m, ok w m := exists_congr (eqOk w)
  obtain ⟨S,hS,base,ht⟩ := PinCompat.tabSignals (Input.rawBuilt n q) Set.Subset.rfl
  have ha (i a) : signal (fun w => allow w i a) ∈ S := by
    convert base (Input.allowWire i a) using 1
    funext w; simp [signal,allow]
  obtain ⟨T,hT,st,edge⟩ := buildInitial u v allow tab hS (base (Input.zero n q)) (base (Input.one n q)) ha ht Finset.univ
  obtain ⟨U,m,hU,tu,sat,picks,select⟩ := solve net
    (initial_closed u v allow tab _ (fun w e => compatClosed (w.2 e))) edge hT
    (st (base (Input.zero n q))) (st (base (Input.one n q)))
  let bit (p : Fin n × Color) (w : Input.Row n q) := solvable (net w) ∧ m w p.1 = p.2
  have opt (p : Fin n × Color) : Expr x U 1 (bit p) := exprAnd (atom sat) (atom (picks p.1 p.2))
  obtain ⟨V,hV,uv,selected⟩ := collect hU (tu (st (base (Input.zero n q)))) (tu (st (base (Input.one n q)))) opt
  obtain ⟨gs,fan,back,sz,has⟩ := hV
  obtain ⟨out,outlt,outval⟩ := has _ (uv sat)
  choose pick picklt pickval using fun (i : Fin n) (a : Color) => has _ (selected (i,a))
  choose idx idxlt idxval using fun (e : Fin q) (a b : Color) => has _ (uv (tu (st (ht e a b))))
  let C : Circuit := ⟨gs,out⟩
  have evalWire (k : Nat) (f : Col (Input.Row n q)) (eq : Bank.val x gs k = f) (w : Input.Row n q) :
      (C.wires (Input.bits w)).getD k false = f w := by
    simpa only [Bank.val,x,Input.matrixRaw,C,Circuit.wires] using congrFun eq w
  refine ⟨C,pick,idx,fan,back,?_,outlt,picklt,idxlt,?_⟩
  · change gs.length ≤ _
    simp only [Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Color,Nat.mul_one] at sz
    apply sz.trans
    simpa only [Nat.zero_add,PinCompat.tabCost] using budget n q
  · intro al r
    let w : Input.Row n q := (al,r)
    simp only [postedMed,compatFold,postedLeft,postedRight]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro e i j
      change (C.wires (Input.bits w)).getD (idx e i j) false = true ↔ tab w e i j
      rw [evalWire _ _ (idxval e i j) w]; exact decide_eq_true_iff
    · exact fun e => PinCompat.compatShape (r e)
    · change (C.wires (Input.bits w)).getD out false = true ↔ ∃ m,ok w m
      rw [evalWire _ _ outval w]; exact decide_eq_true_iff.trans (satOk w)
    · intro good
      have feasible := (satOk w).mpr good
      refine ⟨m w,(eqOk w _).mp (select w feasible),fun i a => ?_⟩
      change (C.wires (Input.bits w)).getD (pick i a) false = true ↔ m w i = a
      rw [evalWire _ _ (pickval i a) w]; exact (signal_true (bit (i,a)) w).trans (and_iff_right feasible)
    · intro no i a
      have infeasible : ¬solvable (net w) := fun h => no ((satOk w).mp h)
      change (C.wires (Input.bits w)).getD (pick i a) false = false
      rw [evalWire _ _ (pickval i a) w]; exact signal_false (bit (i,a)) w (fun y => infeasible y.1)
