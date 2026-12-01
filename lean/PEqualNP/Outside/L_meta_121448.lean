import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_121448

namespace Projection

section Trace

variable {n : Nat}

def instruction (neg : Bool) (inputs : Finset (BitVec n)) (out : BitVec n) : Prop :=
  if neg then ∃ a, inputs = {a} ∧ out = ~~~a
  else ∃ a b, a ≠ b ∧ inputs = {a,b} ∧ (out = (a &&& b) ∨ out = (a ||| b))

def Build (goal : BitVec n) : Nat → Nat → Nat → Finset (BitVec n) → Prop
  | 0, _, _, available => goal ∈ available
  | t+1, b, r, available => Build goal t b r available ∨
    ∃ neg inputs z, instruction neg inputs z ∧ inputs ⊆ available ∧
      neg.toNat ≤ r ∧ (!neg).toNat ≤ b ∧
      Build goal t (b - (!neg).toNat) (r - neg.toNat) (insert z available)

def Live (goal : BitVec n) : Nat → Nat → Nat → Finset (BitVec n) → Prop
  | 0, b, r, front => b = 0 ∧ r = 0 ∧ front = {goal}
  | t+1, b, r, front =>
    ∃ neg inputs z rest, instruction neg inputs z ∧ z ∉ front ∧
      front = inputs ∪ rest ∧ neg.toNat ≤ r ∧ (!neg).toNat ≤ b ∧
      Live goal t (b - (!neg).toNat) (r - neg.toNat) (insert z rest)

theorem compress {goal : BitVec n} {t b r : Nat} {A : Finset (BitVec n)}
    (trace : Build goal t b r A) :
    ∃ S ⊆ A, ∃ m ≤ t, ∃ j ≤ b, ∃ q ≤ r, Live goal m j q S := by
  induction t generalizing b r A with
  | zero =>
    exact ⟨{goal},Finset.singleton_subset_iff.mpr trace,0,le_rfl,0,Nat.zero_le _,
      0,Nat.zero_le _,rfl,rfl,rfl⟩
  | succ t ih =>
    rcases trace with skip | ⟨neg,inputs,z,op,sub,ncap,bcap,trail⟩
    · obtain ⟨s,hs,m,hm,j,hj,q,hq,live⟩ := ih skip
      exact ⟨s,hs,m,by omega,j,hj,q,hq,live⟩
    · obtain ⟨s,hs,m,hm,j,hj,q,hq,live⟩ := ih trail
      by_cases old : s ⊆ A
      · exact ⟨s,old,m,by omega,j,by omega,q,by omega,live⟩
      have hz : z ∈ s := by
        by_contra hn
        apply old
        intro u hu
        rcases Finset.mem_insert.mp (hs hu) with rfl | ok
        · exact (hn hu).elim
        · exact ok
      have fresh : z ∉ A := by
        intro hzA
        exact old ((Finset.insert_eq_of_mem hzA) ▸ hs)
      let rest := s.erase z
      have restSub : rest ⊆ A := by
        intro w hw
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hw
        exact (Finset.mem_insert.mp (hs mem)).resolve_left ne
      let front := inputs ∪ rest
      have frontSub : front ⊆ A := Finset.union_subset sub restSub
      refine ⟨front,frontSub,m+1,by omega,j+(!neg).toNat,by omega,
        q+neg.toNat,by omega,?_⟩
      refine ⟨neg,inputs,z,rest,op,fun h => fresh (frontSub h),rfl,by omega,by omega,?_⟩
      simpa [rest,Finset.insert_erase hz,Nat.add_sub_cancel] using live

private theorem inputs_size {neg : Bool} {inputs : Finset (BitVec n)} {z : BitVec n}
    (op : instruction neg inputs z) : inputs.card ≤ 1 + (!neg).toNat := by
  cases neg
  · obtain ⟨a,b,ne,rfl,_⟩ := op
    simp [Finset.card_insert_of_notMem,ne]
  · obtain ⟨a,rfl,_⟩ := op
    simp

theorem live_card {goal : BitVec n} {t b r : Nat} {S : Finset (BitVec n)}
    (trace : Live goal t b r S) : S.card ≤ b+1 := by
  induction t generalizing b r S with
  | zero =>
    obtain ⟨rfl,_,rfl⟩ := trace
    simp
  | succ t ih =>
    obtain ⟨neg,inps,z,rest,op,new,rfl,hnot,hbin,sub⟩ := trace
    have noRest : z ∉ rest := fun h => new (Finset.mem_union_right _ h)
    have tail := ih sub
    rw [Finset.card_insert_of_notMem noRest] at tail
    have size := inputs_size op
    have sum := Finset.card_union_le inps rest
    omega

theorem live_length {goal : BitVec n} {t b r : Nat} {S : Finset (BitVec n)}
    (trace : Live goal t b r S) : t = b+r := by
  induction t generalizing b r S with
  | zero =>
    obtain ⟨rfl,rfl,_⟩ := trace
    rfl
  | succ t ih =>
    obtain ⟨neg,_,_,_,_,_,_,nr,nb,tail⟩ := trace
    have bound := ih tail
    cases neg <;> simp at nr nb bound <;> omega

def separates (bothDirections : Bool) (p q : Nat) (w : BitVec n) : Prop :=
  if bothDirections then w.getLsbD p ≠ w.getLsbD q
  else w.getLsbD p = true ∧ w.getLsbD q = false

private theorem separates_binary {two : Bool} {p q : Nat} {a b z : BitVec n}
    (op : z = (a &&& b) ∨ z = (a ||| b)) (hz : separates two p q z) :
    separates two p q a ∨ separates two p q b := by
  rcases op with rfl | rfl <;>
    cases two <;> cases ap : a.getLsbD p <;> cases aq : a.getLsbD q <;>
    cases bp : b.getLsbD p <;> cases bq : b.getLsbD q <;>
    simp_all [separates,BitVec.getLsbD_and,BitVec.getLsbD_or]

theorem live_separates {goal : BitVec n} {t b r p q : Nat} {S : Finset (BitVec n)}
    (trace : Live goal t b r S)
    (pLt : p < n) (qLt : q < n) (hp : goal.getLsbD p = true) (hq : goal.getLsbD q = false) :
    ∃ w ∈ S, separates (r > 0) p q w := by
  induction t generalizing b r S with
  | zero =>
    obtain ⟨_,rfl,rfl⟩ := trace
    exact ⟨goal,by simp,by simp [separates,hp,hq]⟩
  | succ t ih =>
    obtain ⟨neg,inps,z,rest,op,_,rfl,ncap,bcap,tail⟩ := trace
    cases neg
    · change ∃ a b, a ≠ b ∧ inps = {a,b} ∧ _ at op
      obtain ⟨a,c,_,rfl,how⟩ := op
      simp only [Bool.toNat_false,Nat.sub_zero] at tail
      obtain ⟨w,hmem,sep⟩ := ih tail
      rcases Finset.mem_insert.mp hmem with rfl | member
      · rcases separates_binary how sep with ha | hc
        · exact ⟨a,by simp,ha⟩
        · exact ⟨c,by simp,hc⟩
      · exact ⟨w,Finset.mem_union_right _ member,sep⟩
    · change ∃ a, inps = {a} ∧ z = ~~~a at op
      obtain ⟨a,rfl,rfl⟩ := op
      have rpos : r > 0 := by change 1 ≤ r at ncap; omega
      obtain ⟨w,hmem,sep⟩ := ih tail
      have diff : w.getLsbD p ≠ w.getLsbD q := by
        unfold separates at sep
        split at sep
        · exact sep
        · obtain ⟨u,v⟩ := sep
          simp [u,v]
      rcases Finset.mem_insert.mp hmem with rfl | member
      · refine ⟨a,by simp,?_⟩
        simp only [separates,decide_eq_true rpos,ite_true]
        intro eq
        apply diff
        simpa [BitVec.getLsbD_not,pLt,qLt] using congrArg Bool.not eq
      · exact ⟨w,Finset.mem_union_right _ member,by simp [separates,rpos,diff]⟩

end Trace


end Projection

open PEqualNP.CircuitLowerBounds

namespace Projection

def readInputs (g : Gate) : List Nat :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

private theorem eval_reads (g : Gate) (f : Nat → Bool) :
    g.op.eval (g.inputs.map f) = g.op.eval ((readInputs g).map f) := by
  rcases g with ⟨op, inputs⟩
  cases op <;> cases inputs <;> rfl

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval ((readInputs g).map fun i => w.getD i false)]

theorem fold_reads (gs : List Gate) (w : List Bool) :
    gs.foldl step w =
      gs.foldl (fun u g => u ++ [g.op.eval (g.inputs.map fun i => u.getD i false)]) w := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, step, eval_reads g]
    exact ih _

private theorem getD_step (w : List Bool) (g : Gate) (i : Nat) (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  by_cases h : i < w.length
  · simp [step,List.getD_eq_getElem?_getD,List.getElem?_append_left h]
  · have hh : w.length + 1 ≤ i := by omega
    rw [List.getD_eq_default _ _ (by simpa [step] using hh),
      List.getD_eq_default _ _ (by omega)]

theorem avoiding_readers (bad : Set Nat) (gs : List Gate)
    (avoid : ∀ g ∈ gs, ∀ w ∈ readInputs g, w ∉ bad)
    (u v : List Bool) (lengths : u.length = v.length)
    (agree : ∀ w ∉ bad, u.getD w false = v.getD w false) :
    ∀ w ∉ bad, (gs.foldl step u).getD w false = (gs.foldl step v).getD w false := by
  induction gs generalizing u v with
  | nil => exact agree
  | cons g gs ih =>
    have inputs : (readInputs g).map (fun i => u.getD i false) =
        (readInputs g).map (fun i => v.getD i false) := by
      apply List.map_congr_left
      intro i hi
      exact agree i (avoid g (by simp) i hi)
    simp only [List.foldl_cons]
    apply ih (fun z hz => avoid z (List.mem_cons_of_mem _ hz)) (step u g) (step v g)
      (by simp [step,lengths])
    intro i hi
    by_cases last : i = u.length
    · have getLast (l : List Bool) (j : Nat) (hj : j = l.length) :
          (step l g).getD j false = g.op.eval ((readInputs g).map fun i => l.getD i false) := by
        simp [step,List.getD_eq_getElem?_getD,hj]
      rw [getLast u i last,getLast v i (last.trans lengths),inputs]
    · rw [getD_step _ _ _ last,getD_step _ _ _ (by omega)]
      exact agree i hi

theorem step_agrees_outside {u v : List Bool} {bad : Set Nat} (g : Gate)
    (lengths : u.length = v.length) (agree : ∀ i ∉ bad, u.getD i false = v.getD i false) :
    ∀ i ∉ insert u.length bad, (step u g).getD i false = (step v g).getD i false := by
  intro i hi
  have distinct : i ≠ u.length ∧ i ∉ bad := by simpa using hi
  rw [getD_step _ _ _ distinct.1,getD_step _ _ _ (by omega)]
  exact agree i distinct.2

theorem read_path_continues (bad : Set Nat) (gs : List Gate) (out : Nat)
    (u v : List Bool) (lengths : u.length = v.length)
    (agree : ∀ i ∉ bad, u.getD i false = v.getD i false) (outOk : out ∉ bad)
    (changes : (gs.foldl step u).getD out false ≠ (gs.foldl step v).getD out false) :
    ∃ g ∈ gs, ∃ i ∈ readInputs g, i ∈ bad := by
  by_contra! never
  exact changes (avoiding_readers bad gs never u v lengths agree out outOk)

theorem no_reader_agrees (pin : Nat) (gs : List Gate)
    (noReader : ∀ g ∈ gs, pin ∉ readInputs g) (u v : List Bool)
    (lengths : u.length = v.length)
    (agree : ∀ w, w ≠ pin → u.getD w false = v.getD w false) :
    ∀ w, w ≠ pin →
      (gs.foldl step u).getD w false = (gs.foldl step v).getD w false := by
  have avoid : ∀ g ∈ gs, ∀ w ∈ readInputs g, w ∉ ({pin} : Set Nat) := by
    intro g hg w hw he
    have eq : w = pin := Set.mem_singleton_iff.mp he
    exact noReader g hg (eq ▸ hw)
  exact avoiding_readers {pin} gs avoid u v lengths agree

theorem single_reader_has_child (pin out : Nat) (g : Gate) (rest : List Gate)
    (u v : List Bool) (lengths : u.length = v.length)
    (agree : ∀ w, w ≠ pin → u.getD w false = v.getD w false)
    (noPin : ∀ h ∈ rest, pin ∉ readInputs h)
    (outNotPin : out ≠ pin) (outNotNew : out ≠ u.length)
    (changes : (rest.foldl step (step u g)).getD out false ≠
      (rest.foldl step (step v g)).getD out false) :
    ∃ h ∈ rest, u.length ∈ readInputs h := by
  by_contra! noChild
  let bad : Set Nat := {pin,u.length}
  have avoid : ∀ h ∈ rest, ∀ w ∈ readInputs h, w ∉ bad := by
    intro h hh w hw seen
    simp only [bad,Set.mem_insert_iff,Set.mem_singleton_iff] at seen
    rcases seen with rfl | rfl
    · exact noPin h hh hw
    · exact noChild h hh hw
  have stillAgree : ∀ i ∉ bad, (step u g).getD i false = (step v g).getD i false := by
    intro i hi
    have distinct : i ≠ pin ∧ i ≠ u.length := by simpa [bad] using hi
    rw [getD_step _ _ _ distinct.2,getD_step _ _ _ (by omega)]
    exact agree i distinct.1
  exact changes (avoiding_readers bad rest avoid (step u g) (step v g)
    (by simp [step,lengths]) stillAgree out (by simp [bad,outNotPin,outNotNew]))

def table (n : Nat) := Fin n → Bool

def fixed {n : Nat} (value : Bool) : table n := fun _ => value

def readTable {n : Nat} (w : List (table n)) (i : Nat) : table n :=
  w.getD i (fixed false)

def liftGate {n : Nat} (g : Gate) (w : List (table n)) : table n :=
  fun row => g.op.eval ((readInputs g).map fun i => readTable w i row)

def trivial {n : Nat} (w : List (table n)) (z : table n) : Prop :=
  z = fixed false ∨ z = fixed true ∨ ∃ i, z = readTable w i

theorem read_constant_saves {n : Nat} (g : Gate) (w : List (table n)) (pin : Nat)
    (basis : g.op = .and ∨ g.op = .or ∨ g.op = .not) (arity : g.inputs.length ≤ 2)
    (reader : pin ∈ readInputs g) (zero : readTable w pin = fixed false) :
    trivial w (liftGate g w) := by
  rcases g with ⟨op, inputs⟩
  rcases inputs with _ | ⟨i, rest⟩
  · cases op <;> simp [readInputs] at reader
  rcases rest with _ | ⟨j, tail⟩
  · rcases basis with rfl | rfl | rfl <;> simp [readInputs] at reader <;> subst i
    · left
      funext row
      simp [liftGate,readInputs,GateOp.eval,zero,fixed]
    · left
      funext row
      simp [liftGate,readInputs,GateOp.eval,zero,fixed]
    · right
      left
      funext row
      simp [liftGate,readInputs,GateOp.eval,zero,fixed]
  cases tail with
  | cons k ks => simp at arity
  | nil =>
    have binary : op = .and ∨ op = .or → pin = i ∨ pin = j := by
      rintro (rfl | rfl) <;> simpa [readInputs,eq_comm] using reader
    rcases basis with rfl | rfl | rfl
    · rcases binary (.inl rfl) with rfl | rfl <;>
        left <;> funext row <;> simp [liftGate,readInputs,GateOp.eval,zero,fixed]
    · rcases binary (.inr rfl) with rfl | rfl
      · exact .inr (.inr ⟨j,by funext row; simp [liftGate,readInputs,GateOp.eval,zero,fixed]⟩)
      · exact .inr (.inr ⟨i,by funext row; simp [liftGate,readInputs,GateOp.eval,zero,fixed]⟩)
    · have eq : pin = i := by simpa [readInputs] using reader
      subst i
      right
      left
      funext row
      simp [liftGate,readInputs,GateOp.eval,zero,fixed]

theorem read_true_saves {n : Nat} (g : Gate) (w : List (table n)) (pin : Nat)
    (basis : g.op = .and ∨ g.op = .or ∨ g.op = .not) (arity : g.inputs.length ≤ 2)
    (reader : pin ∈ readInputs g) (one : readTable w pin = fixed true) :
    trivial w (liftGate g w) := by
  rcases g with ⟨op, inputs⟩
  rcases inputs with _ | ⟨i, rest⟩
  · cases op <;> simp [readInputs] at reader
  rcases rest with _ | ⟨j, tail⟩
  · rcases basis with rfl | rfl | rfl <;> simp [readInputs] at reader <;> subst i
    · right
      left
      funext row
      simp [liftGate,readInputs,GateOp.eval,one,fixed]
    · right
      left
      funext row
      simp [liftGate,readInputs,GateOp.eval,one,fixed]
    · left
      funext row
      simp [liftGate,readInputs,GateOp.eval,one,fixed]
  cases tail with
  | cons k ks => simp at arity
  | nil =>
    have binary : op = .and ∨ op = .or → pin = i ∨ pin = j := by
      rintro (rfl | rfl) <;> simpa [readInputs,eq_comm] using reader
    rcases basis with rfl | rfl | rfl
    · rcases binary (.inl rfl) with rfl | rfl
      · exact .inr (.inr ⟨j,by funext row; simp [liftGate,readInputs,GateOp.eval,one,fixed]⟩)
      · exact .inr (.inr ⟨i,by funext row; simp [liftGate,readInputs,GateOp.eval,one,fixed]⟩)
    · rcases binary (.inr rfl) with rfl | rfl <;>
        right <;> left <;> funext row <;> simp [liftGate,readInputs,GateOp.eval,one,fixed]
    · have eq : pin = i := by simpa [readInputs] using reader
      subst i
      left
      funext row
      simp [liftGate,readInputs,GateOp.eval,one,fixed]

theorem false_and_is_false {n : Nat} (g : Gate) (w : List (table n)) (pin : Nat)
    (op : g.op = .and) (reader : pin ∈ readInputs g)
    (zero : readTable w pin = fixed false) : liftGate g w = fixed false := by
  funext row
  change g.op.eval ((readInputs g).map fun i => readTable w i row) = false
  rw [op,GateOp.eval]
  apply Bool.eq_false_of_not_eq_true
  intro all
  have member : false ∈ (readInputs g).map (fun i => readTable w i row) :=
    List.mem_map.mpr ⟨pin,reader,by rw [zero]; rfl⟩
  exact Bool.noConfusion (List.all_eq_true.mp all false member)

theorem true_or_is_true {n : Nat} (g : Gate) (w : List (table n)) (pin : Nat)
    (op : g.op = .or) (reader : pin ∈ readInputs g)
    (one : readTable w pin = fixed true) : liftGate g w = fixed true := by
  funext row
  change g.op.eval ((readInputs g).map fun i => readTable w i row) = true
  rw [op,GateOp.eval]
  exact List.any_eq_true.mpr ⟨true,List.mem_map.mpr ⟨pin,reader,by rw [one]; rfl⟩,rfl⟩

theorem fixed_not_is_fixed {n : Nat} (g : Gate) (w : List (table n)) (pin : Nat) (b : Bool)
    (op : g.op = .not) (reader : pin ∈ readInputs g)
    (fixedPin : readTable w pin = fixed b) : liftGate g w = fixed (!b) := by
  rcases g with ⟨operation, inputs⟩
  change operation = .not at op
  subst operation
  rcases inputs with _ | ⟨first,tail⟩
  · simp [readInputs] at reader
  have eq : pin = first := by simpa [readInputs] using reader
  subst first
  funext row
  simp [liftGate,readInputs,GateOp.eval,fixedPin,fixed]

def tableStep {n : Nat} (w : List (table n)) (g : Gate) :=
  w ++ [liftGate g w]

private theorem getD_table {n : Nat} (w : List (table n)) (row : Fin n) (i : Nat) :
    (w.map (fun t => t row)).getD i false = readTable w i row := by
  by_cases h : i < w.length
  · simp [readTable,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
  · simp [readTable,fixed,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem eval_table {n : Nat} (gs : List Gate) (w : List (table n)) (r : Fin n) (out : Nat) :
    readTable (gs.foldl tableStep w) out r =
      (gs.foldl step (w.map (fun f => f r))).getD out false := by
  induction gs generalizing w with
  | nil => exact (getD_table w r out).symm
  | cons g gs ih =>
    have mapStep : (tableStep w g).map (fun f => f r) = step (w.map (fun f => f r)) g := by
      simp only [tableStep,step,liftGate,List.map_append,List.map_cons,List.map_nil,getD_table]
    simp only [List.foldl_cons]
    rw [ih,mapStep]

private theorem table_getD_step {n : Nat} (w : List (table n)) (g : Gate)
    (i : Nat) (hi : i < w.length) :
    readTable (tableStep w g) i = readTable w i := by
  simp [readTable,tableStep,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem pin_stays_fixed {n : Nat} (gs : List Gate) (w : List (table n)) (pin : Nat) (b : Bool)
    (within : pin < w.length) (atPin : readTable w pin = fixed b) :
    readTable (gs.foldl tableStep w) pin = fixed b := by
  induction gs generalizing w with
  | nil => exact atPin
  | cons g gs ih =>
    exact ih (tableStep w g) (by simp [tableStep]; omega)
      ((table_getD_step w g pin within).trans atPin)

theorem new_wire_value {n : Nat} (w : List (table n)) (g : Gate) :
    readTable (tableStep w g) w.length = liftGate g w := by
  simp [readTable,tableStep,List.getD_eq_getElem?_getD]

theorem constant_from_head {n : Nat} (w : List (table n)) (g : Gate) (gs : List Gate)
    (b : Bool) (constant : liftGate g w = fixed b) :
    readTable (gs.foldl tableStep (tableStep w g)) w.length = fixed b := by
  apply pin_stays_fixed gs _ _ b (by simp [tableStep])
  exact (new_wire_value w g).trans constant

theorem pin_stays_zero {n : Nat} (gs : List Gate) (w : List (table n)) (pin : Nat)
    (within : pin < w.length) (zero : readTable w pin = fixed false) :
    readTable (gs.foldl tableStep w) pin = fixed false := by
  induction gs generalizing w with
  | nil => exact zero
  | cons g gs ih =>
    exact ih (tableStep w g) (by simp [tableStep]; omega)
      ((table_getD_step w g pin within).trans zero)

theorem productive_pin_reader {n : Nat} (gs : List Gate) (w : List (table n)) (pin : Nat)
    (within : pin < w.length) (zero : readTable w pin = fixed false)
    (fit : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (used : ∃ g ∈ gs, pin ∈ readInputs g) :
    ∃ before g after, gs = before ++ g :: after ∧
      trivial (before.foldl tableStep w) (liftGate g (before.foldl tableStep w)) := by
  obtain ⟨g,mem,reader⟩ := used
  obtain ⟨before,after,eq⟩ := List.mem_iff_append.mp mem
  obtain ⟨basis,arity⟩ := fit g mem
  exact ⟨before,g,after,eq,read_constant_saves g _ pin basis arity reader
    (pin_stays_zero before w pin within zero)⟩

def negGate (g : Gate) : Bool :=
  match g.op with
  | .not => true
  | _ => false

open Classical in
noncomputable def retained {n : Nat} : List Gate → List (table n) → List Bool
  | [], _ => []
  | g::gs, w =>
    let tail := retained gs (tableStep w g)
    if trivial w (liftGate g w) then tail else negGate g :: tail

private theorem retained_append {n : Nat} (before after : List Gate) (w : List (table n)) :
    retained (before++after) w =
      retained before w ++ retained after (before.foldl tableStep w) := by
  induction before generalizing w with
  | nil => rfl
  | cons g gs ih =>
    classical
    simp only [List.cons_append,List.foldl_cons,retained,ih]
    split <;> rfl

private theorem retained_trivial {n : Nat} (g : Gate) (gs : List Gate) (w : List (table n))
    (saved : trivial w (liftGate g w)) :
    retained (g::gs) w = retained gs (tableStep w g) := by
  classical
  simp [retained,saved]

theorem retained_length_le {n : Nat} (gs : List Gate) (w : List (table n)) :
    (retained gs w).length ≤ gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    classical
    have bound := ih (tableStep w g)
    by_cases saved : trivial w (liftGate g w) <;> simp [retained,saved] <;> omega

theorem retained_nonneg_le {n : Nat} (gs : List Gate) (w : List (table n)) :
    (retained gs w).countP (!·) ≤ gs.countP (fun g => !negGate g) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    classical
    have bound := ih (tableStep w g)
    by_cases saved : trivial w (liftGate g w)
    · rw [retained_trivial g gs w saved,List.countP_cons]
      split <;> omega
    · simp only [retained,ite_eq_right saved,List.countP_cons]
      exact Nat.add_le_add_right bound _

theorem retain_loses_one {n : Nat} (before after : List Gate) (g : Gate) (w : List (table n))
    (saved : trivial (before.foldl tableStep w) (liftGate g (before.foldl tableStep w))) :
    (retained (before ++ g :: after) w).length + 1 ≤ (before ++ g :: after).length := by
  rw [retained_append,retained_trivial g after _ saved,List.length_append,List.length_append,List.length_cons]
  have left := retained_length_le before w
  have right := retained_length_le after (tableStep (before.foldl tableStep w) g)
  omega

theorem retain_loses_two {n : Nat} (before middle after : List Gate) (g h : Gate)
    (w : List (table n))
    (savedG : trivial (before.foldl tableStep w) (liftGate g (before.foldl tableStep w)))
    (savedH : let u := middle.foldl tableStep (tableStep (before.foldl tableStep w) g)
      trivial u (liftGate h u)) :
    (retained (before ++ (g :: (middle ++ h :: after))) w).length + 2 ≤
      (before ++ (g :: (middle ++ h :: after))).length := by
  rw [retained_append,retained_trivial g _ _ savedG,retained_append,
    retained_trivial h _ _ savedH]
  simp only [List.length_append,List.length_cons]
  have first := retained_length_le before w
  have second := retained_length_le middle (tableStep (before.foldl tableStep w) g)
  have last := retained_length_le after
    (tableStep (middle.foldl tableStep (tableStep (before.foldl tableStep w) g)) h)
  omega

theorem retain_loses_two_nonneg {n : Nat} (before middle after : List Gate) (g h : Gate)
    (w : List (table n))
    (gNot : negGate g = false) (hNot : negGate h = false)
    (omitG : trivial (before.foldl tableStep w) (liftGate g (before.foldl tableStep w)))
    (omitH : let u := middle.foldl tableStep (tableStep (before.foldl tableStep w) g)
      trivial u (liftGate h u)) :
    (retained (before ++ (g :: (middle ++ h :: after))) w).countP (!·) + 2 ≤
      (before ++ (g :: (middle ++ h :: after))).countP (fun e => !negGate e) := by
  rw [retained_append,retained_trivial g _ _ omitG,retained_append,
    retained_trivial h _ _ omitH]
  simp only [List.countP_append,List.countP_cons,gNot,hNot,Bool.not_false,ite_true]
  have left := retained_nonneg_le before w
  have mid := retained_nonneg_le middle (tableStep (before.foldl tableStep w) g)
  have right := retained_nonneg_le after
    (tableStep (middle.foldl tableStep (tableStep (before.foldl tableStep w) g)) h)
  omega



end Projection

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_121448.Projection (table fixed readInputs readTable liftGate trivial tableStep negGate retained Build instruction)

namespace Compile

def packTable {n : Nat} (w : Fin n → Bool) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn w)).setWidth n

theorem packed_cell {n : Nat} (w : Fin n → Bool) (r : Fin n) :
    (packTable w).getLsbD r.val = w r := by
  rw [packTable,BitVec.getLsbD_setWidth,decide_eq_true r.isLt,
    Bool.true_and,BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos r.isLt,Option.getD_some,Fin.eta]

theorem pack_injective {n : Nat} : Function.Injective (@packTable n) := by
  intro a b eq
  funext r
  rw [←packed_cell a r,←packed_cell b r,eq]

private theorem pack_and {n : Nat} (a b : table n) :
    packTable (fun r => a r && b r) = packTable a &&& packTable b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  let r : Fin n := ⟨j,hj⟩
  change (packTable (fun r => a r && b r)).getLsbD r.val =
    (packTable a &&& packTable b).getLsbD r.val
  rw [BitVec.getLsbD_and,packed_cell (fun t => a t && b t) r,packed_cell a r,packed_cell b r]

private theorem pack_or {n : Nat} (a b : table n) :
    packTable (fun r => a r || b r) = packTable a ||| packTable b := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  let r : Fin n := ⟨j,hj⟩
  change (packTable (fun r => a r || b r)).getLsbD r.val =
    (packTable a ||| packTable b).getLsbD r.val
  rw [BitVec.getLsbD_or,packed_cell (fun t => a t || b t) r,packed_cell a r,packed_cell b r]

private theorem pack_not {n : Nat} (a : table n) :
    packTable (fun r => !a r) = ~~~(packTable a) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  let r : Fin n := ⟨j,hj⟩
  change (packTable (fun r => !a r)).getLsbD r.val = (~~~(packTable a)).getLsbD r.val
  rw [BitVec.getLsbD_not,decide_eq_true r.isLt,Bool.true_and,
    packed_cell (fun t => !a t) r,packed_cell a r]

private theorem table_read_carrier {n : Nat} (w : List (table n)) (i : Nat) :
    readTable w i = fixed false ∨ readTable w i ∈ w := by
  by_cases hi : i < w.length
  · right
    simp [readTable,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  · left
    exact List.getD_eq_default _ _ (by omega)

def Covers {n : Nat} (A : Finset (BitVec n)) (w : List (table n)) : Prop :=
  ∀ i, readTable w i = fixed false ∨ readTable w i = fixed true ∨ packTable (readTable w i) ∈ A

private theorem known_of_trivial {n : Nat} {w : List (table n)} {z : table n} {A : Finset (BitVec n)}
    (covered : Covers A w) (saved : trivial w z) :
    z = fixed false ∨ z = fixed true ∨ packTable z ∈ A := by
  rcases saved with eq | eq | ⟨i,eq⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  · rw [eq]
    exact covered i

private theorem covers_append {n : Nat} {w : List (table n)} {z : table n}
    {A : Finset (BitVec n)} (covered : Covers A w)
    (fresh : z = fixed false ∨ z = fixed true ∨ packTable z ∈ A) : Covers A (w++[z]) := by
  intro i
  by_cases hi : i < w.length
  · have eq : readTable (w++[z]) i = readTable w i := by
      simp [readTable,List.getD_eq_getElem?_getD,List.getElem?_append_left hi]
    rw [eq]
    exact covered i
  · by_cases head : i = w.length
    · rw [head,show readTable (w++[z]) w.length = z by simp [readTable,List.getD_eq_getElem?_getD]]
      exact fresh
    · left
      exact List.getD_eq_default _ _ (by simp; omega)

private theorem covers_mono {n : Nat} {w : List (table n)} {A B : Finset (BitVec n)}
    (sub : A ⊆ B) (covered : Covers A w) : Covers B w := by
  intro i
  exact (covered i).imp_right (Or.imp_right (fun m => sub m))

private def combined {n : Nat} (useAnd : Bool) (a b : table n) : table n :=
  fun r => if useAnd then a r && b r else a r || b r

private theorem combine_saves_of_constant {n : Nat} (w : List (table n)) (i j : Nat)
    (useAnd b : Bool) (left : readTable w i = fixed b) :
    trivial w (combined useAnd (readTable w i) (readTable w j)) := by
  cases useAnd <;> cases b
  · exact .inr (.inr ⟨j,by funext r; simp [combined,left,fixed]⟩)
  · exact .inr (.inl (by funext r; simp [combined,left,fixed]))
  · exact .inl (by funext r; simp [combined,left,fixed])
  · exact .inr (.inr ⟨j,by funext r; simp [combined,left,fixed]⟩)

private theorem combined_swap {n : Nat} (useAnd : Bool) (a b : table n) :
    combined useAnd a b = combined useAnd b a := by
  funext r
  cases useAnd <;> simp [combined,Bool.and_comm,Bool.or_comm]

private theorem combine_is_instruction {n : Nat} (A : Finset (BitVec n)) (w : List (table n))
    (i j : Nat) (useAnd : Bool) (covered : Covers A w)
    (fresh : ¬ trivial w (combined useAnd (readTable w i) (readTable w j))) :
    ∃ sources ⊆ A, instruction false sources (packTable (combined useAnd (readTable w i) (readTable w j))) := by
  have left : packTable (readTable w i) ∈ A := by
    rcases covered i with no | yes | ok
    · exact (fresh (combine_saves_of_constant w i j useAnd false no)).elim
    · exact (fresh (combine_saves_of_constant w i j useAnd true yes)).elim
    · exact ok
  have right : packTable (readTable w j) ∈ A := by
    have swap : ¬ trivial w (combined useAnd (readTable w j) (readTable w i)) := by
      rw [combined_swap]
      exact fresh
    rcases covered j with no | yes | ok
    · exact (swap (combine_saves_of_constant w j i useAnd false no)).elim
    · exact (swap (combine_saves_of_constant w j i useAnd true yes)).elim
    · exact ok
  have distinct : packTable (readTable w i) ≠ packTable (readTable w j) := by
    intro eq
    apply fresh
    exact .inr (.inr ⟨i,by
      have eq' : readTable w i = readTable w j := pack_injective eq
      rw [←eq']
      funext r
      cases useAnd <;> cases cell : readTable w i r <;> simp [combined,cell]⟩)
  refine ⟨{packTable (readTable w i),packTable (readTable w j)},Finset.insert_subset left (Finset.singleton_subset_iff.mpr right),?_⟩
  refine ⟨_,_,distinct,rfl,?_⟩
  cases useAnd
  · exact .inr (pack_or _ _)
  · exact .inl (pack_and _ _)

private theorem negate_is_instruction {n : Nat} (A : Finset (BitVec n)) (w : List (table n))
    (i : Nat) (covered : Covers A w)
    (fresh : ¬ trivial w (fun r => !(readTable w i r))) :
    ∃ sources ⊆ A, instruction true sources (packTable (fun r => !(readTable w i r))) := by
  have available : packTable (readTable w i) ∈ A := by
    rcases covered i with no | yes | ok
    · exact (fresh (.inr (.inl (by funext r; simp [no,fixed])))).elim
    · exact (fresh (.inl (by funext r; simp [yes,fixed]))).elim
    · exact ok
  exact ⟨{packTable (readTable w i)},by simpa using available,_,rfl,pack_not _⟩

theorem normalize_gate {n : Nat} (A : Finset (BitVec n)) (w : List (table n)) (g : Gate)
    (fit : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (covered : Covers A w) (fresh : ¬ trivial w (liftGate g w)) :
    ∃ sources ⊆ A, instruction (negGate g) sources (packTable (liftGate g w)) := by
  obtain ⟨op,inputs⟩ := g
  rcases fit with ⟨how,arity⟩
  change op = .and ∨ op = .or ∨ op = .not at how
  change inputs.length ≤ 2 at arity
  rcases inputs with _ | ⟨i,rest⟩
  · exfalso
    apply fresh
    rcases how with rfl | rfl | rfl
    · exact .inr (.inl (by funext r; rfl))
    · exact .inl (by funext r; rfl)
    · exact .inr (.inl (by funext r; rfl))
  rcases how with rfl | rfl | rfl
  · rcases rest with _ | ⟨j,tail⟩
    · exfalso
      apply fresh
      exact .inr (.inr ⟨i,by funext r; simp [liftGate,readInputs,GateOp.eval]⟩)
    rcases tail with _ | ⟨k,ks⟩
    · have shape : liftGate (⟨GateOp.and,[i,j]⟩ : Gate) w =
          combined true (readTable w i) (readTable w j) := by
        funext r
        simp [liftGate,readInputs,GateOp.eval,combined]
      rw [shape] at fresh ⊢
      exact combine_is_instruction A w i j true covered fresh
    · simp at arity
  · rcases rest with _ | ⟨j,tail⟩
    · exfalso
      apply fresh
      exact .inr (.inr ⟨i,by funext r; simp [liftGate,readInputs,GateOp.eval]⟩)
    rcases tail with _ | ⟨k,ks⟩
    · have shape : liftGate (⟨GateOp.or,[i,j]⟩ : Gate) w =
          combined false (readTable w i) (readTable w j) := by
        funext r
        simp [liftGate,readInputs,GateOp.eval,combined]
      rw [shape] at fresh ⊢
      exact combine_is_instruction A w i j false covered fresh
    · simp at arity
  · exact negate_is_instruction A w i covered fresh

theorem compile_tables {n : Nat} (gs : List Gate) (w : List (table n)) (A : Finset (BitVec n))
    (o : Nat) (covered : Covers A w)
    (fit : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (output : table n) (same : readTable (gs.foldl tableStep w) o = output)
    (nonZero : output ≠ fixed false) (nonOne : output ≠ fixed true) :
    Build (packTable output) (retained gs w).length
      ((retained gs w).countP (!·)) ((retained gs w).countP id) A := by
  induction gs generalizing w A with
  | nil =>
    rw [show (retained [] w).length = 0 by rfl]
    change packTable output ∈ A
    rw [←same]
    exact ((covered o).resolve_left (same ▸ nonZero)).resolve_left (same ▸ nonOne)
  | cons g gs ih =>
    classical
    let v := tableStep w g
    let z := liftGate g w
    let next := retained gs v
    have hv : readTable (gs.foldl tableStep v) o = output := same
    have allowed : ∀ e ∈ gs, (e.op = .and ∨ e.op = .or ∨ e.op = .not) ∧
        e.inputs.length ≤ 2 := fun e he => fit e (List.mem_cons_of_mem _ he)
    by_cases saved : trivial w z
    · have retainedEq : retained (g::gs) w = next := by simp [retained,v,z,saved,next]
      rw [retainedEq]
      exact ih v A (covers_append covered (known_of_trivial covered saved)) allowed hv
    · have retainedEq : retained (g::gs) w = negGate g :: next := by simp [retained,v,z,saved,next]
      obtain ⟨ins,sub,legal⟩ := normalize_gate A w g (fit g (by simp)) covered saved
      have cov : Covers (insert (packTable z) A) v :=
        covers_append (covers_mono (Finset.subset_insert _ _) covered) (.inr (.inr (by simp [z])))
      have tail := ih v (insert (packTable z) A) cov allowed hv
      rw [retainedEq,List.length_cons]
      apply Or.inr
      refine ⟨negGate g,ins,packTable z,legal,sub,?_,?_,?_⟩
      · cases he : negGate g <;> simp [List.countP_cons,he]
      · cases he : negGate g <;> simp [List.countP_cons,he]
      · cases he : negGate g <;> simpa [List.countP_cons,he,Nat.add_sub_cancel] using tail



end Compile

namespace Generic

inductive TraceTerm (α : Type) where
  | constant : Bool → TraceTerm α
  | atom : α → TraceTerm α
  | inv : TraceTerm α → TraceTerm α
  | bin : Bool → TraceTerm α → TraceTerm α → TraceTerm α

def combine (mode x y : Bool) : Bool := if mode then x && y else x || y

namespace TraceTerm

variable {α : Type} [DecidableEq α]

def eval (x : α → Bool) : TraceTerm α → Bool
  | .constant b => b
  | .atom i => x i
  | .inv f => !(f.eval x)
  | .bin k f g => combine k (f.eval x) (g.eval x)

def occurrences (i : α) : TraceTerm α → Nat
  | .constant _ => 0
  | .atom j => if i = j then 1 else 0
  | .inv f => occurrences i f
  | .bin _ f g => occurrences i f + occurrences i g

theorem evalCongr (f : TraceTerm α) {x y : α → Bool}
    (agree : ∀ i, 0 < f.occurrences i → x i = y i) : f.eval x = f.eval y := by
  induction f with
  | constant => rfl
  | atom i => exact agree i (by simp [occurrences])
  | inv f ih => exact congrArg Bool.not (ih agree)
  | bin k f g ihf ihg =>
    apply congrArg₂ (combine k)
    · apply ihf
      intro i used
      exact agree i (by simp only [occurrences]; omega)
    · apply ihg
      intro i used
      exact agree i (by simp only [occurrences]; omega)

abbrev shapeOne (sign low high : Bool) : Prop :=
  low = high ∨ (low = !sign ∧ high = sign)

private theorem shapeNeg : ∀ s a b : Bool, shapeOne s a b → shapeOne (!s) (!a) (!b) := by
  decide +kernel

private theorem shapeBinLeft : ∀ k s a b c : Bool, shapeOne s a b →
    shapeOne s (combine k a c) (combine k b c) := by decide +kernel

private theorem shapeBinRight : ∀ k s a b c : Bool, shapeOne s a b →
    shapeOne s (combine k c a) (combine k c b) := by decide +kernel

theorem updateUnused (f : TraceTerm α) {i : α} (absent : f.occurrences i = 0)
    (x : α → Bool) (a : Bool) : f.eval (Function.update x i a) = f.eval x := by
  apply evalCongr
  intro j seen
  by_cases eq : j = i
  · subst j
    omega
  · exact Function.update_of_ne eq _ _

theorem singleShape (f : TraceTerm α) (i : α) (once : f.occurrences i ≤ 1) :
    ∃ sign : Bool, ∀ x : α → Bool,
      shapeOne sign (f.eval (Function.update x i false)) (f.eval (Function.update x i true)) := by
  induction f with
  | constant c => exact ⟨true,fun _ => .inl rfl⟩
  | atom j =>
    refine ⟨true,fun x => ?_⟩
    by_cases same : j = i
    · subst j
      simp [eval,shapeOne]
    · simp [eval,shapeOne,Function.update_of_ne same]
  | inv f ih =>
    obtain ⟨sign,property⟩ := ih once
    exact ⟨!sign, fun x => shapeNeg _ _ _ (property x)⟩
  | bin k f g ihf ihg =>
    simp only [occurrences] at once
    by_cases noF : f.occurrences i = 0
    · obtain ⟨sign,view⟩ := ihg (by omega)
      refine ⟨sign,fun x => ?_⟩
      simp only [eval,f.updateUnused noF]
      exact shapeBinRight _ _ _ _ _ (view x)
    · have noG : g.occurrences i = 0 := by omega
      obtain ⟨sign,view⟩ := ihf (by omega)
      refine ⟨sign,fun x => ?_⟩
      simp only [eval,g.updateUnused noG]
      exact shapeBinLeft _ _ _ _ _ (view x)

def pinPair (x : α → Bool) (i j : α) (a b : Bool) : α → Bool :=
  Function.update (Function.update x j b) i a

def profile (f : TraceTerm α) (i j : α) (x : α → Bool) : Bool → Bool → Bool :=
  fun a b => f.eval (pinPair x i j a b)

theorem profileOnlyLeft (f : TraceTerm α) {j : α} (off : f.occurrences j = 0)
    (i : α) (x : α → Bool) (a b : Bool) :
    f.profile i j x a b = f.eval (Function.update x i a) := by
  apply f.evalCongr
  intro k seen
  have neq : k ≠ j := by rintro rfl; omega
  by_cases eq : k = i
  · subst k
    simp [pinPair]
  · simp [pinPair,Function.update_of_ne eq,Function.update_of_ne neq]

theorem profileOnlyRight (f : TraceTerm α) {i : α} (off : f.occurrences i = 0)
    (j : α) (x : α → Bool) (a b : Bool) :
    f.profile i j x a b = f.eval (Function.update x j b) :=
  f.updateUnused off _ _

theorem profileConstant (f : TraceTerm α) {i j : α}
    (offi : f.occurrences i = 0) (offj : f.occurrences j = 0)
    (x : α → Bool) (a b : Bool) : f.profile i j x a b = f.eval x :=
  (f.profileOnlyRight offi j x a b).trans (f.updateUnused offj x b)

def Classified (p g : Bool → Bool → Bool) : Prop :=
  (∀ a b, g a b = g false b) ∨ (∀ a b, g a b = g a false) ∨
    ∃ h : Bool → Bool, ∀ a b, g a b = h (p a b)

theorem Classified.mapUnary {p g : Bool → Bool → Bool} (fit : Classified p g) (f : Bool → Bool) :
    Classified p (fun a b => f (g a b)) := by
  rcases fit with left | right | ⟨h,hh⟩
  · exact .inl (fun a b => congrArg f (left a b))
  · exact .inr (.inl (fun a b => congrArg f (right a b)))
  · exact .inr (.inr ⟨fun z => f (h z),fun a b => congrArg f (hh a b)⟩)

private theorem unaryView {s : Bool} {g : Bool → Bool} (fit : shapeOne s (g false) (g true)) :
    (∀ a, g a = g false) ∨ (∀ a, g a = (a == s)) := by
  rcases fit with eq | ⟨off,on⟩
  · exact .inl (fun a => by cases a <;> simp [eq])
  · exact .inr (fun a => by cases a <;> cases s <;> simp_all)

private theorem pairSplit (f g : TraceTerm α) (k : Bool) (i j : α)
    (fi : f.occurrences i ≤ 1) (fj : f.occurrences j = 0)
    (gi : g.occurrences i = 0) (gj : g.occurrences j ≤ 1) :
    ∃ p : Bool → Bool → Bool, ∀ x,
      Classified p (fun a b => combine k (f.profile i j x a b) (g.profile i j x a b)) := by
  obtain ⟨sf,hf⟩ := f.singleShape i fi
  obtain ⟨sg,hg⟩ := g.singleShape j gj
  refine ⟨fun a b => combine k (a == sf) (b == sg),fun x => ?_⟩
  simp only [f.profileOnlyLeft fj,g.profileOnlyRight gi]
  rcases unaryView (g := fun a => f.eval (Function.update x i a)) (hf x) with constF | litF
  · exact .inl (fun a b => by simp only [constF a])
  rcases unaryView (g := fun b => g.eval (Function.update x j b)) (hg x) with constG | litG
  · exact .inr (.inl (fun a b => by simp only [constG b]))
  exact .inr (.inr ⟨id,fun a b => by simp only [litF a,litG b,id_eq]⟩)

private theorem commCombine (k a b : Bool) : combine k a b = combine k b a := by
  cases k <;> simp [combine,Bool.and_comm,Bool.or_comm]

theorem stablePair (f : TraceTerm α) (i j : α)
    (onceI : f.occurrences i ≤ 1) (onceJ : f.occurrences j ≤ 1) :
    ∃ p : Bool → Bool → Bool, ∀ x, Classified p (f.profile i j x) := by
  induction f with
  | constant c => exact ⟨fun _ _ => false,fun _ => .inl (fun _ _ => rfl)⟩
  | atom k =>
    refine ⟨fun _ _ => false,fun x => ?_⟩
    by_cases eq : k = i
    · exact .inr (.inl (fun a b => by simp [profile,pinPair,eval,eq]))
    · exact .inl (fun a b => by simp [profile,pinPair,eval,Function.update_of_ne eq])
  | inv f ih =>
    obtain ⟨p,hp⟩ := ih onceI onceJ
    exact ⟨p,fun x => (hp x).mapUnary Bool.not⟩
  | bin k f g ihf ihg =>
    simp only [occurrences] at onceI onceJ
    by_cases fi : f.occurrences i = 0 <;> by_cases fj : f.occurrences j = 0
    · obtain ⟨p,hp⟩ := ihg (by omega) (by omega)
      refine ⟨p,fun x => ?_⟩
      change Classified p (fun a b => combine k (f.profile i j x a b) (g.profile i j x a b))
      simp only [f.profileConstant fi fj]
      exact (hp x).mapUnary (combine k (f.eval x))
    · have gj : g.occurrences j = 0 := by omega
      obtain ⟨p,hp⟩ := pairSplit g f k i j (by omega) gj fi (by omega)
      refine ⟨p,fun x => ?_⟩
      change Classified p (fun a b => combine k (f.profile i j x a b) (g.profile i j x a b))
      have swap : (fun a b => combine k (f.profile i j x a b) (g.profile i j x a b)) =
          (fun a b => combine k (g.profile i j x a b) (f.profile i j x a b)) :=
        funext fun a => funext fun b => commCombine _ _ _
      rw [swap]
      exact hp x
    · exact pairSplit f g k i j (by omega) fj (by omega) (by omega)
    · have gi : g.occurrences i = 0 := by omega
      have gj : g.occurrences j = 0 := by omega
      obtain ⟨p,hp⟩ := ihf (by omega) (by omega)
      refine ⟨p,fun x => ?_⟩
      change Classified p (fun a b => combine k (f.profile i j x a b) (g.profile i j x a b))
      simp only [g.profileConstant gi gj]
      exact (hp x).mapUnary (fun z => combine k z (g.eval x))

theorem incompatibleProfiles (p : Bool → Bool → Bool)
    (low : Classified p (· && ·)) (high : Classified p (· || ·)) : False := by
  rcases low with low | low | ⟨a,ha⟩
  · exact Bool.noConfusion (low true true)
  · exact Bool.noConfusion (low true true)
  rcases high with high | high | ⟨b,hb⟩
  · exact Bool.noConfusion (high true false)
  · exact Bool.noConfusion (high false true)
  have different₁ : p false true ≠ p true true := by
    intro eq
    exact Bool.noConfusion ((ha false true).trans (eq ▸ (ha true true).symm))
  have different₂ : p false true ≠ p false false := by
    intro eq
    exact Bool.noConfusion ((hb false true).trans (eq ▸ (hb false false).symm))
  have different₃ : p true true ≠ p false false := by
    intro eq
    exact Bool.noConfusion ((ha true true).trans (eq ▸ (ha false false).symm))
  cases h₁ : p false true <;> cases h₂ : p true true <;> cases h₃ : p false false <;> simp_all

end TraceTerm
end Generic

namespace Generic

namespace TraceTerm

def atoms : TraceTerm α → List α
  | .constant _ => []
  | .atom x => [x]
  | .inv x => x.atoms
  | .bin _ l r => l.atoms ++ r.atoms

def substitute (us : α → TraceTerm β) : TraceTerm α → TraceTerm β
  | .constant b => .constant b
  | .atom x => us x
  | .inv f => .inv (f.substitute us)
  | .bin k f g => .bin k (f.substitute us) (g.substitute us)

def rename (r : α → β) (f : TraceTerm α) : TraceTerm β :=
  f.substitute (fun i => .atom (r i))

theorem evalSubstitute (f : TraceTerm α) (s : α → TraceTerm β) (x : β → Bool) :
    (f.substitute s).eval x = f.eval (fun i => (s i).eval x) := by
  induction f <;> simp_all [eval,substitute]

theorem atomsSubstitute (f : TraceTerm α) (s : α → TraceTerm β) :
    (f.substitute s).atoms = f.atoms.flatMap (fun i => (s i).atoms) := by
  induction f <;> simp_all [atoms,substitute]

theorem evalRename (f : TraceTerm α) (r : α → β) (x : β → Bool) :
    (f.rename r).eval x = f.eval (x ∘ r) := f.evalSubstitute _ x

theorem atomsRename (f : TraceTerm α) (r : α → β) :
    (f.rename r).atoms = f.atoms.map r := by
  rw [rename,atomsSubstitute]
  induction f.atoms with
  | nil => rfl
  | cons i is ih => exact congrArg (List.cons (r i)) ih

theorem countAtoms [DecidableEq α] (f : TraceTerm α) (i : α) :
    f.atoms.count i = f.occurrences i := by
  induction f with
  | constant => rfl
  | atom j => by_cases same : i = j <;> simp [same,atoms,occurrences,eq_comm]
  | inv f ih => exact ih
  | bin k f g hf hg => simp [atoms,occurrences,hf,hg]

end TraceTerm

inductive LetTrace : Type → Type 1 where
  | answer {α : Type} : TraceTerm α → LetTrace α
  | bind {α : Type} : TraceTerm α → LetTrace (Option α) → LetTrace α

namespace LetTrace

def extend (x : α → Bool) (bound : Bool) : Option α → Bool
  | none => bound
  | some i => x i

def eval : {α : Type} → LetTrace α → (α → Bool) → Bool
  | _, .answer f, x => f.eval x
  | _, .bind f rest, x => rest.eval (extend x (f.eval x))

def freeAtoms : {α : Type} → LetTrace α → List α
  | _, .answer f => f.atoms
  | _, .bind f rest => f.atoms ++ rest.freeAtoms.filterMap id

def bindings : {α : Type} → LetTrace α → Nat
  | _, .answer _ => 0
  | _, .bind _ rest => rest.bindings + 1

def usage (p : LetTrace α) : Nat := p.freeAtoms.length + p.bindings

def promote (s : α → TraceTerm β) : Option α → TraceTerm (Option β)
  | none => .atom none
  | some i => (s i).rename some

def substitute : {α β : Type} → LetTrace α → (α → TraceTerm β) → LetTrace β
  | _, _, .answer f, s => .answer (f.substitute s)
  | _, _, .bind f rest, s => .bind (f.substitute s) (rest.substitute (promote s))

def rename (p : LetTrace α) (r : α → β) : LetTrace β :=
  p.substitute (fun i => .atom (r i))

private theorem promoteEval (s : α → TraceTerm β) (x : β → Bool) (v : Bool) :
    (fun i => (promote s i).eval (extend x v)) = extend (fun i => (s i).eval x) v := by
  funext i
  cases i with
  | none => rfl
  | some j =>
    rw [promote, TraceTerm.evalRename]
    rfl

theorem evalSubstitute {α β : Type} (p : LetTrace α) (s : α → TraceTerm β) (x : β → Bool) :
    (p.substitute s).eval x = p.eval (fun i => (s i).eval x) := by
  induction p generalizing β with
  | answer f => exact f.evalSubstitute s x
  | bind f rest ih =>
    simp only [substitute,eval,ih,TraceTerm.evalSubstitute,promoteEval]

theorem evalRename (p : LetTrace α) (r : α → β) (x : β → Bool) :
    (p.rename r).eval x = p.eval (x ∘ r) := p.evalSubstitute _ x

theorem bindingsSubstitute {α β : Type} (p : LetTrace α) (s : α → TraceTerm β) :
    (p.substitute s).bindings = p.bindings := by
  induction p generalizing β with
  | answer => rfl
  | bind f rest ih => simp [bindings,substitute,ih]

private theorem filterMapSome (xs : List α) : (xs.map some).filterMap id = xs := by
  induction xs <;> simp_all

private theorem promotedAtoms {α β : Type} (xs : List (Option α)) (s : α → TraceTerm β) :
    (xs.flatMap (fun i => (promote s i).atoms)).filterMap id =
      (xs.filterMap id).flatMap (fun i => (s i).atoms) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none => simpa [promote,TraceTerm.atoms] using ih
    | some i =>
      have right : (some i :: xs).filterMap id = i :: xs.filterMap id := rfl
      rw [List.flatMap_cons,List.filterMap_append,right,List.flatMap_cons]
      change (((s i).rename some).atoms.filterMap id) ++
          ((xs.flatMap fun i => (promote s i).atoms).filterMap id) =
        (s i).atoms ++ (xs.filterMap id).flatMap (fun i => (s i).atoms)
      rw [TraceTerm.atomsRename,filterMapSome,ih]

theorem freeAtomsSubstitute {α β : Type} (p : LetTrace α) (s : α → TraceTerm β) :
    (p.substitute s).freeAtoms = p.freeAtoms.flatMap (fun i => (s i).atoms) := by
  induction p generalizing β with
  | answer f => exact f.atomsSubstitute s
  | bind f rest ih =>
    simp only [substitute,freeAtoms,TraceTerm.atomsSubstitute,ih,promotedAtoms,List.flatMap_append]

theorem freeAtomsRename (p : LetTrace α) (r : α → β) :
    (p.rename r).freeAtoms = p.freeAtoms.map r := by
  rw [rename,freeAtomsSubstitute]
  induction p.freeAtoms with
  | nil => rfl
  | cons i is ih => exact congrArg (List.cons (r i)) ih

end LetTrace
end Generic

namespace Generic

namespace LetTrace

variable {α : Type} [DecidableEq α]

def abstract (z a : α) : Option α := if a = z then none else some a

def forget (xs : List α) (z : α) : List α := xs.filter (fun a => decide (a ≠ z))

def selectTerm (z : α) (f : TraceTerm α) (a : α) : TraceTerm α :=
  if a = z then f else .atom a

def bindWire (p : LetTrace α) (z : α) (f : TraceTerm α) : LetTrace α :=
  .bind f (p.rename (abstract z))

def resolve (p : LetTrace α) (z : α) (f : TraceTerm α) : LetTrace α :=
  if p.freeAtoms.count z ≤ 1 then p.substitute (selectTerm z f) else p.bindWire z f

private theorem abstractEnv (x : α → Bool) (z : α) (v : Bool) :
    extend x v ∘ abstract z = Function.update x z v := by
  funext a
  by_cases eq : a = z
  · subst a
    simp [abstract,extend]
  · simp [abstract,extend,eq,Function.update_of_ne eq]

theorem evalBindWire (p : LetTrace α) (z : α) (f : TraceTerm α) (x : α → Bool) :
    (p.bindWire z f).eval x = p.eval (Function.update x z (f.eval x)) := by
  rw [bindWire,eval,evalRename,abstractEnv]

theorem evalResolve (p : LetTrace α) (z : α) (f : TraceTerm α) (x : α → Bool) :
    (p.resolve z f).eval x = p.eval (Function.update x z (f.eval x)) := by
  by_cases unique : p.freeAtoms.count z ≤ 1
  · rw [resolve,if_pos unique,evalSubstitute]
    congr 1
    funext a
    by_cases eq : a = z
    · subst a
      simp [selectTerm]
    · simp [selectTerm,eq,TraceTerm.eval,Function.update_of_ne eq]
  · rw [resolve,if_neg unique,evalBindWire]

theorem forgetMem (xs : List α) (z a : α) :
    a ∈ forget xs z ↔ a ∈ xs ∧ a ≠ z := by simp [forget]

private theorem filterAbstract (xs : List α) (z : α) :
    (xs.map (abstract z)).filterMap id = forget xs z := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases eq : a = z
    · simpa [abstract,forget,eq] using ih
    · have hl : ((a::xs).map (abstract z)).filterMap id =
          a :: (xs.map (abstract z)).filterMap id := by
        simp only [List.map_cons,List.filterMap_cons,abstract,ite_eq_right eq,id_eq]
      have hr : forget (a::xs) z = a :: forget xs z := by simp [forget,eq]
      rw [hl,hr,ih]

theorem freeBindWire (p : LetTrace α) (z : α) (f : TraceTerm α) :
    (p.bindWire z f).freeAtoms = f.atoms ++ forget p.freeAtoms z := by
  rw [bindWire,freeAtoms,freeAtomsRename,filterAbstract]

private theorem lengthForget (xs : List α) (z : α) :
    (forget xs z).length + xs.count z = xs.length := by
  induction xs with
  | nil => simp [forget]
  | cons a xs ih =>
    by_cases h : a = z
    · simp [forget,List.count_cons,h] at ih ⊢
      omega
    · simp [forget,List.count_cons,h] at ih ⊢
      omega

private theorem inlineLength (xs : List α) (z : α) (f : TraceTerm α) :
    (xs.flatMap fun i => (selectTerm z f i).atoms).length + xs.count z =
      xs.length + xs.count z * f.atoms.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a = z
    · simp [selectTerm,h,List.count_cons,Nat.add_mul] at ih ⊢
      omega
    · simp [selectTerm,h,List.count_cons,TraceTerm.atoms] at ih ⊢
      omega

theorem usageBindWire (p : LetTrace α) (z : α) (f : TraceTerm α)
    (multiple : 2 ≤ p.freeAtoms.count z) :
    (p.bindWire z f).usage ≤ p.usage + (f.atoms.length - 1) := by
  have count := lengthForget p.freeAtoms z
  unfold usage
  rw [freeBindWire,List.length_append]
  have slots : (p.bindWire z f).bindings = p.bindings + 1 := by
    simp only [bindWire,bindings,rename,bindingsSubstitute]
  rw [slots]
  omega

theorem usageResolve (p : LetTrace α) (z : α) (f : TraceTerm α) :
    (p.resolve z f).usage ≤ p.usage + (f.atoms.length - 1) := by
  by_cases unique : p.freeAtoms.count z ≤ 1
  · rw [resolve,if_pos unique,usage,bindingsSubstitute,freeAtomsSubstitute]
    have count := inlineLength p.freeAtoms z f
    have d : p.freeAtoms.count z = 0 ∨ p.freeAtoms.count z = 1 := by omega
    unfold usage
    rcases d with zero | one
    · rw [zero,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at count
      omega
    · rw [one,Nat.one_mul] at count
      omega
  · rw [resolve,if_neg unique]
    exact usageBindWire p z f (by omega)

theorem freeResolveMem (p : LetTrace α) (z : α) (f : TraceTerm α) (a : α)
    (mem : a ∈ (p.resolve z f).freeAtoms) : a ∈ f.atoms ∨ (a ∈ p.freeAtoms ∧ a ≠ z) := by
  by_cases low : p.freeAtoms.count z ≤ 1
  · rw [resolve,if_pos low,freeAtomsSubstitute] at mem
    obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp mem
    by_cases eq : i = z
    · exact .inl (by simpa [selectTerm,eq] using inside)
    · have h : a = i := by simpa [selectTerm,eq,TraceTerm.atoms] using inside
      subst i
      exact .inr ⟨hi,eq⟩
  · rw [resolve,if_neg low,freeBindWire,List.mem_append] at mem
    exact mem.imp id ((forgetMem _ _ _).mp)

end LetTrace
end Generic

namespace Generic

open PEqualNP.Outside.L_meta_121448.Projection (instruction Live)

private theorem operationTerm {n : Nat} {neg : Bool} {args : Finset (BitVec n)} {z : BitVec n}
    (op : instruction neg args z) :
    ∃ f : TraceTerm (BitVec n), (∀ a ∈ f.atoms, a ∈ args) ∧
      f.atoms.length - 1 = (!neg).toNat ∧
      ∀ k : Fin n, f.eval (fun w => w.getLsbD k.val) = z.getLsbD k.val := by
  cases neg
  · obtain ⟨a,b,_neq,rfl, rfl|rfl⟩ := op
    · refine ⟨.bin true (.atom a) (.atom b), ?_, rfl, ?_⟩
      · simp [TraceTerm.atoms]
      · intro k
        simp [TraceTerm.eval,combine,BitVec.getLsbD_and]
    · refine ⟨.bin false (.atom a) (.atom b), ?_, rfl, ?_⟩
      · simp [TraceTerm.atoms]
      · intro k
        simp [TraceTerm.eval,combine,BitVec.getLsbD_or]
  · obtain ⟨a,rfl,rfl⟩ := op
    refine ⟨.inv (.atom a), ?_, rfl, ?_⟩
    · simp [TraceTerm.atoms]
    · intro k
      simp [TraceTerm.eval,k.isLt]

theorem liveHasProgram {n : Nat} {goal : BitVec n} {t b r : Nat} {front : Finset (BitVec n)}
    (live : Live goal t b r front) :
    ∃ p : LetTrace (BitVec n), p.usage ≤ b + 1 ∧
      (∀ a ∈ p.freeAtoms, a ∈ front) ∧
      ∀ k : Fin n, p.eval (fun w => w.getLsbD k.val) = goal.getLsbD k.val := by
  induction t generalizing b r front with
  | zero =>
    obtain ⟨rfl,_,rfl⟩ := live
    refine ⟨.answer (.atom goal), Nat.le_refl 1, ?_, fun _ => rfl⟩
    simp [LetTrace.freeAtoms,TraceTerm.atoms]
  | succ t ih =>
    obtain ⟨neg,args,z,rest,op,_fresh,rfl,nlim,blim,tail⟩ := live
    obtain ⟨f,fArgs,fArity,fSound⟩ := operationTerm op
    obtain ⟨p,usage,pArgs,pSound⟩ := ih tail
    refine ⟨p.resolve z f, ?_, ?_, ?_⟩
    · have increased := p.usageResolve z f
      rw [fArity] at increased
      omega
    · intro a mem
      rcases p.freeResolveMem z f a mem with fromGate | ⟨fromTail,neq⟩
      · exact Finset.mem_union_left _ (fArgs a fromGate)
      · exact Finset.mem_union_right _ ((Finset.mem_insert.mp (pArgs a fromTail)).resolve_left neq)
    · intro k
      rw [p.evalResolve,fSound]
      have same : Function.update (fun w : BitVec n => w.getLsbD k.val) z (z.getLsbD k.val) =
          fun w => w.getLsbD k.val := by
        funext w
        by_cases h : w = z
        · subst w
          simp
        · exact Function.update_of_ne h _ _
      rw [same]
      exact pSound k

end Generic

namespace Generic

namespace LetTrace

variable {α : Type} [DecidableEq α]

theorem evalCongr (p : LetTrace α) {x y : α → Bool}
    (agree : ∀ i ∈ p.freeAtoms, x i = y i) : p.eval x = p.eval y := by
  classical
  induction p with
  | answer f =>
    apply f.evalCongr
    intro i used
    exact agree i (List.count_pos_iff.mp ((f.countAtoms i).symm ▸ used))
  | bind f rest ih =>
    have same : f.eval x = f.eval y := by
      apply f.evalCongr
      intro i used
      exact agree i (List.mem_append_left _ (List.count_pos_iff.mp ((f.countAtoms i).symm ▸ used)))
    apply ih
    intro i used
    cases i with
    | none => exact same
    | some j =>
      apply agree j
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨some j,used,rfl⟩)

def duplicate (p : LetTrace α) (i : α) : LetTrace α :=
  if p.freeAtoms.count i ≤ 1 then p else p.bindWire i (.atom i)

theorem duplicateUsage (p : LetTrace α) (i : α) : (p.duplicate i).usage ≤ p.usage := by
  by_cases low : p.freeAtoms.count i ≤ 1
  · simp [duplicate,low]
  · rw [duplicate,ite_eq_right low]
    exact p.usageBindWire i (.atom i) (by omega)

theorem duplicateEval (p : LetTrace α) (i : α) (x : α → Bool) : (p.duplicate i).eval x = p.eval x := by
  by_cases low : p.freeAtoms.count i ≤ 1
  · simp [duplicate,low]
  · rw [duplicate,ite_eq_right low,evalBindWire]
    have same : Function.update x i (x i) = x := by
      funext j
      by_cases eq : j = i
      · subst j
        simp
      · exact Function.update_of_ne eq _ _
    rw [show (TraceTerm.atom i).eval x = x i from rfl, same]

theorem duplicateLow (p : LetTrace α) (i : α) : (p.duplicate i).freeAtoms.count i ≤ 1 := by
  by_cases low : p.freeAtoms.count i ≤ 1
  · simpa [duplicate,low] using low
  · rw [duplicate,ite_eq_right low,freeBindWire]
    have count : (forget p.freeAtoms i).count i = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro mem
      exact ((forgetMem _ _ _).mp mem).2 rfl
    simp [TraceTerm.atoms,count]

theorem duplicatePreserves (p : LetTrace α) (i j : α) (different : j ≠ i) :
    (p.duplicate i).freeAtoms.count j = p.freeAtoms.count j := by
  by_cases low : p.freeAtoms.count i ≤ 1
  · simp [duplicate,low]
  · rw [duplicate,ite_eq_right low,freeBindWire]
    have same : (forget p.freeAtoms i).count j = p.freeAtoms.count j :=
      List.count_filter (p := fun a => decide (a ≠ i)) (by simp [different])
    simp [TraceTerm.atoms,same,Ne.symm different]

def singleize : List α → LetTrace α → LetTrace α
  | [], p => p
  | i::is, p => singleize is (p.duplicate i)

theorem singleizeUsage (is : List α) (p : LetTrace α) : (singleize is p).usage ≤ p.usage := by
  induction is generalizing p with
  | nil => exact le_rfl
  | cons i is ih => exact (ih (p.duplicate i)).trans (p.duplicateUsage i)

theorem singleizeEval (is : List α) (p : LetTrace α) (x : α → Bool) :
    (singleize is p).eval x = p.eval x := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih =>
    exact (ih (p.duplicate i)).trans (p.duplicateEval i x)

theorem singleizeCount (is : List α) (p : LetTrace α) (j : α) :
    (j ∈ is → (singleize is p).freeAtoms.count j ≤ 1) ∧
    (j ∉ is → (singleize is p).freeAtoms.count j = p.freeAtoms.count j) := by
  induction is generalizing p with
  | nil => simp [singleize]
  | cons i is ih =>
    obtain ⟨finish,keep⟩ := ih (p.duplicate i)
    simp only [singleize]
    constructor
    · intro seen
      by_cases present : j ∈ is
      · exact finish present
      · obtain rfl := (List.mem_cons.mp seen).resolve_right present
        rw [keep present]
        exact p.duplicateLow j
    · intro absent
      have ne : j ≠ i := fun same => absent (List.mem_cons.mpr (.inl same))
      have no : j ∉ is := fun rest => absent (List.mem_cons.mpr (.inr rest))
      exact (keep no).trans (p.duplicatePreserves i j ne)

end LetTrace
end Generic

open PEqualNP.CircuitLowerBounds

namespace Graph

abbrev Inputs := Fin 8 → Bool
abbrev edges : List Nat := [0,3,1,3,0,4,1,4,0,5,1,5,2,5,3,5,0,6,1,6,3,6,4,6,0,7,1,7,2,7,3,7,4,7]

def target (x : Inputs) : Bool :=
  decide (∃ i < edges.length / 2, (List.ofFn x).getD (edges.getD (2*i) 0) false = true ∧
    (List.ofFn x).getD (edges.getD (2*i+1) 0) false = true)

abbrev edgeAt : Fin 17 → Fin 8 × Fin 8 :=
  ![(0,3),(1,3),(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(3,6),(4,6),(0,7),(1,7),(2,7),(3,7),(4,7)]

def fastTarget (x : Inputs) : Bool :=
  (List.ofFn edgeAt).any fun (a,b) => x a && x b

theorem rawRead (x : Inputs) (i : Fin 8) : (List.ofFn x).getD i.val false = x i := by
  fin_cases i <;> rfl

theorem edgeEndpoints (i : Fin 17) :
    edges.getD (2*i.val) 0 = (edgeAt i).1.val ∧ edges.getD (2*i.val+1) 0 = (edgeAt i).2.val := by
  decide +kernel +revert

theorem targetFast (x : Inputs) : target x = fastTarget x := by
  apply Bool.eq_iff_iff.mpr
  rw [target,decide_eq_true_iff,fastTarget,List.any_eq_true]
  constructor
  · intro ⟨i,within,left,right⟩
    let j : Fin 17 := ⟨i,within⟩
    have ep := edgeEndpoints j
    rw [ep.1,rawRead] at left
    rw [ep.2,rawRead] at right
    exact ⟨edgeAt j,List.mem_ofFn.mpr ⟨j,rfl⟩,Bool.and_eq_true_iff.mpr ⟨left,right⟩⟩
  · intro ⟨ab,mem,hit⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp hit
    have ep := edgeEndpoints j
    exact ⟨j.val,j.isLt,by rw [ep.1,rawRead]; exact left,by rw [ep.2,rawRead]; exact right⟩

abbrev Mask := Fin 256

def row (x : Mask) : Inputs := fun i => x.val.testBit i.val

def asMask (x : Inputs) : Mask := ((BitVec.ofBoolListLE (List.ofFn x)).setWidth 8).toFin

theorem rowAsMask (x : Inputs) (i : Fin 8) : row (asMask x) i = x i := by
  change ((BitVec.ofBoolListLE (List.ofFn x)).setWidth 8).getLsbD i.val = x i
  rw [BitVec.getLsbD_setWidth,decide_eq_true i.isLt,Bool.true_and,BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some,Fin.eta]

def monotoneTwelve : Circuit :=
  ⟨[⟨.or,[0,1]⟩,⟨.or,[6,7]⟩,⟨.or,[3,4]⟩,⟨.or,[5,7]⟩,⟨.or,[8,3]⟩,⟨.or,[8,9]⟩,⟨.or,[2,12]⟩,⟨.and,[14,11]⟩,⟨.and,[10,13]⟩,⟨.and,[12,9]⟩,⟨.or,[15,16]⟩,⟨.or,[18,17]⟩],19⟩

theorem monotoneTwelveLength : monotoneTwelve.gates.length = 12 := rfl

theorem monotoneTwelveLegal : ∀ g ∈ monotoneTwelve.gates,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g member
  simp only [monotoneTwelve, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxHeartbeats 5000000 in
theorem monotoneRows : ∀ k : Mask, monotoneTwelve.eval (List.ofFn (row k)) = fastTarget (row k) := by
  decide +kernel

theorem monotoneTwelveEval (x : Inputs) : monotoneTwelve.eval (List.ofFn x) = target x := by
  rw [targetFast]
  have same : row (asMask x) = x := funext (rowAsMask x)
  rw [← same]
  exact monotoneRows _

end Graph

namespace Graph

def joinMask (a b : Mask) : Mask :=
  ⟨a.val ||| b.val,Nat.or_lt_two_pow (n := 8) a.isLt b.isLt⟩

def restMask (a b : Mask) : Mask :=
  ⟨255 - (joinMask a b).val,by omega⟩

abbrev Within (a b : Mask) : Prop := a.val &&& b.val = a.val
abbrev DisjointMask (a b : Mask) : Prop := a.val &&& b.val = 0

def conflictPairs : List Mask := [9,10,17,18,33,34,40,65,66,72,80,129,130,132,136,144]

def conflictFree (s : Mask) : Bool :=
  conflictPairs.all fun e => !(decide (Within e s))

structure ProfileRows where
  a : Mask
  b : Mask
  c : Mask
  ab : Mask
  ac : Mask
  bc : Mask

def response (p a b : Mask) : Bool := fastTarget (row (joinMask (joinMask p a) b))

abbrev ThreeProfiles (vary ctx pin : Mask) (w : ProfileRows) : Prop :=
  Within w.a vary ∧ Within w.b vary ∧ Within w.c vary ∧
  Within w.ab ctx ∧ Within w.ac ctx ∧ Within w.bc ctx ∧
  response pin w.a w.ab ≠ response pin w.b w.ab ∧
  response pin w.a w.ac ≠ response pin w.c w.ac ∧
  response pin w.b w.bc ≠ response pin w.c w.bc

def profileTable : List (Mask × Mask × Mask × ProfileRows) := [
  (3,28,0,⟨0,4,8,32,32,64⟩),
  (3,224,0,⟨0,32,64,4,8,4⟩),
  (0,5,0,⟨0,1,4,8,32,8⟩),
  (0,6,0,⟨0,2,4,8,32,8⟩),
  (0,7,0,⟨0,1,4,8,32,8⟩),
  (0,12,0,⟨0,4,8,32,1,1⟩),
  (0,20,0,⟨0,4,16,32,1,1⟩),
  (0,24,0,⟨0,8,16,1,1,32⟩),
  (0,28,0,⟨0,4,8,32,1,1⟩),
  (0,36,0,⟨0,4,32,128,1,1⟩),
  (0,48,0,⟨0,16,32,1,1,4⟩),
  (0,52,0,⟨0,4,16,128,1,1⟩),
  (0,68,0,⟨0,4,64,32,1,1⟩),
  (0,96,0,⟨0,32,64,1,1,4⟩),
  (0,100,0,⟨0,4,32,128,1,1⟩),
  (0,160,0,⟨0,32,128,1,1,16⟩),
  (0,192,0,⟨0,64,128,1,1,4⟩),
  (0,224,0,⟨0,32,64,1,1,4⟩),
  (1,6,0,⟨0,2,4,8,32,8⟩),
  (1,12,0,⟨0,4,8,32,2,2⟩),
  (1,20,0,⟨0,4,16,32,2,2⟩),
  (1,24,0,⟨0,8,16,2,2,32⟩),
  (1,28,0,⟨0,4,8,32,2,2⟩),
  (1,36,0,⟨0,4,32,128,2,2⟩),
  (1,48,0,⟨0,16,32,2,2,4⟩),
  (1,52,0,⟨0,4,16,128,2,2⟩),
  (1,68,0,⟨0,4,64,32,2,2⟩),
  (1,96,0,⟨0,32,64,2,2,4⟩),
  (1,100,0,⟨0,4,32,128,2,2⟩),
  (1,160,0,⟨0,32,128,2,2,16⟩),
  (1,192,0,⟨0,64,128,2,2,4⟩),
  (1,224,0,⟨0,32,64,2,2,4⟩),
  (2,5,0,⟨0,1,4,8,32,8⟩),
  (2,12,0,⟨0,4,8,32,1,1⟩),
  (2,20,0,⟨0,4,16,32,1,1⟩),
  (2,24,0,⟨0,8,16,1,1,32⟩),
  (2,28,0,⟨0,4,8,32,1,1⟩),
  (2,36,0,⟨0,4,32,128,1,1⟩),
  (2,48,0,⟨0,16,32,1,1,4⟩),
  (2,52,0,⟨0,4,16,128,1,1⟩),
  (2,68,0,⟨0,4,64,32,1,1⟩),
  (2,96,0,⟨0,32,64,1,1,4⟩),
  (2,100,0,⟨0,4,32,128,1,1⟩),
  (2,160,0,⟨0,32,128,1,1,16⟩),
  (2,192,0,⟨0,64,128,1,1,4⟩),
  (2,224,0,⟨0,32,64,1,1,4⟩),
  (7,24,0,⟨0,8,16,32,64,32⟩),
  (7,224,0,⟨0,32,64,8,8,16⟩),
  (11,20,0,⟨0,4,16,32,64,32⟩),
  (11,52,0,⟨0,4,16,128,64,64⟩),
  (11,192,0,⟨0,64,128,16,4,4⟩),
  (11,224,0,⟨0,32,64,4,16,4⟩),
  (3,12,0,⟨0,4,8,32,32,64⟩),
  (19,12,0,⟨0,4,8,32,32,64⟩),
  (19,224,0,⟨0,32,64,4,8,4⟩),
  (3,20,0,⟨0,4,16,32,64,32⟩),
  (3,24,0,⟨0,8,16,32,64,32⟩),
  (35,28,0,⟨0,4,8,128,64,64⟩),
  (35,192,0,⟨0,64,128,8,4,4⟩),
  (3,36,0,⟨0,4,32,128,8,8⟩),
  (3,48,0,⟨0,16,32,64,4,4⟩),
  (3,52,0,⟨0,4,16,128,64,64⟩),
  (67,28,0,⟨0,4,16,32,128,32⟩),
  (67,160,0,⟨0,32,128,4,4,16⟩),
  (3,68,0,⟨0,4,64,32,8,8⟩),
  (3,96,0,⟨0,32,64,4,8,4⟩),
  (3,100,0,⟨0,4,32,128,8,8⟩),
  (131,24,0,⟨0,8,16,32,64,32⟩),
  (131,28,0,⟨0,4,8,32,32,64⟩),
  (131,96,0,⟨0,32,64,4,8,4⟩),
  (131,100,0,⟨0,32,36,8,0,0⟩),
  (3,160,0,⟨0,32,128,4,4,16⟩),
  (3,192,0,⟨0,64,128,8,4,4⟩),
  (4,24,0,⟨0,8,16,1,1,32⟩),
  (4,48,0,⟨0,16,32,1,1,8⟩),
  (4,96,0,⟨0,32,64,1,1,16⟩),
  (4,160,0,⟨0,32,128,1,1,16⟩),
  (4,192,4,⟨0,64,128,1,0,0⟩),
  (4,224,0,⟨0,32,64,1,1,16⟩),
  (8,5,0,⟨0,1,4,16,32,16⟩),
  (8,6,0,⟨0,2,4,16,32,16⟩),
  (8,7,0,⟨0,1,4,16,32,16⟩),
  (24,7,0,⟨0,1,4,32,32,64⟩),
  (24,224,0,⟨0,32,64,1,1,4⟩),
  (8,20,0,⟨0,4,16,32,1,1⟩),
  (8,36,0,⟨0,4,32,128,1,1⟩),
  (8,48,0,⟨0,16,32,1,1,4⟩),
  (8,52,0,⟨0,4,16,128,1,1⟩),
  (8,68,0,⟨0,4,64,32,1,1⟩),
  (8,96,0,⟨0,32,64,1,1,4⟩),
  (8,100,0,⟨0,4,32,128,1,1⟩),
  (8,160,0,⟨0,32,128,1,1,16⟩),
  (8,192,0,⟨0,64,128,1,1,4⟩),
  (8,224,0,⟨0,32,64,1,1,4⟩),
  (16,5,0,⟨0,1,4,8,32,8⟩),
  (16,6,0,⟨0,2,4,8,32,8⟩),
  (16,7,0,⟨0,1,4,8,32,8⟩),
  (16,12,0,⟨0,4,8,32,1,1⟩),
  (16,36,0,⟨0,4,32,128,1,1⟩),
  (16,68,0,⟨0,4,64,32,1,1⟩),
  (16,96,0,⟨0,32,64,1,1,4⟩),
  (16,100,0,⟨0,4,32,128,1,1⟩),
  (16,160,16,⟨0,32,128,4,0,0⟩),
  (16,192,0,⟨0,64,128,1,1,4⟩),
  (16,224,0,⟨0,32,64,1,1,4⟩),
  (32,5,0,⟨0,1,4,8,128,8⟩),
  (32,6,0,⟨0,2,4,8,128,8⟩),
  (32,7,0,⟨0,1,4,8,128,8⟩),
  (32,12,0,⟨0,4,8,128,1,1⟩),
  (32,20,0,⟨0,4,16,128,1,1⟩),
  (32,24,32,⟨0,8,16,0,64,0⟩),
  (32,28,0,⟨0,4,8,128,1,1⟩),
  (32,68,0,⟨0,4,64,128,1,1⟩),
  (32,192,0,⟨0,64,128,1,1,4⟩),
  (64,5,0,⟨0,1,4,8,32,8⟩),
  (64,6,0,⟨0,2,4,8,32,8⟩),
  (64,7,0,⟨0,1,4,8,32,8⟩),
  (64,12,0,⟨0,4,8,32,1,1⟩),
  (64,20,0,⟨0,4,16,32,1,1⟩),
  (64,24,0,⟨0,8,16,1,1,32⟩),
  (64,28,0,⟨0,4,8,32,1,1⟩),
  (64,36,0,⟨0,4,32,128,1,1⟩),
  (64,48,0,⟨0,16,32,1,1,4⟩),
  (64,52,0,⟨0,4,16,128,1,1⟩),
  (64,160,0,⟨0,32,128,1,1,16⟩),
  (128,5,0,⟨0,1,4,8,32,8⟩),
  (128,6,0,⟨0,2,4,8,32,8⟩),
  (128,7,0,⟨0,1,4,8,32,8⟩),
  (128,12,0,⟨0,4,8,32,1,1⟩),
  (128,20,0,⟨0,4,16,32,1,1⟩),
  (128,24,0,⟨0,8,16,1,1,32⟩),
  (128,28,0,⟨0,4,8,32,1,1⟩),
  (128,36,0,⟨0,32,36,1,0,0⟩),
  (128,48,0,⟨0,16,32,1,1,4⟩),
  (128,52,0,⟨0,16,32,1,1,8⟩),
  (128,68,0,⟨0,4,64,32,1,1⟩),
  (128,96,0,⟨0,32,64,1,1,4⟩),
  (128,100,0,⟨0,32,36,1,0,0⟩)]

def witnessAt (prev m : Mask) : Bool :=
  profileTable.any fun (p,n,z,w) => p == prev && n == m && decide (Within z prev) &&
    decide (ThreeProfiles m (restMask prev m) z w)

def lastEntry (prev c : Mask) : Bool :=
  !(decide (DisjointMask prev c)) || !conflictFree c || !conflictFree (restMask prev c) || witnessAt prev c

def middleEntry (a b : Mask) : Bool :=
  !(decide (DisjointMask a b)) || !conflictFree b || witnessAt a b ||
    (List.finRange 256).all (lastEntry (joinMask a b))

def catalogEntry (a : Mask) : Bool :=
  !conflictFree a || witnessAt 0 a || (List.finRange 256).all (middleEntry a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
theorem catalogVerified : ∀ a : Mask, catalogEntry a = true := by
  decide +kernel

abbrev OneBitInterface (vary ctx pin : Mask) : Prop :=
  ∃ signal : Mask → Bool, ∃ body : Bool → Mask → Bool,
    ∀ a b, Within a vary → Within b ctx → response pin a b = body (signal a) b

abbrev Compatible (prev m : Mask) : Prop :=
  ∀ pin : Mask, Within pin prev → OneBitInterface m (restMask prev m) pin

theorem noThreeOneBit {vary ctx pin : Mask} {w : ProfileRows}
    (trip : ThreeProfiles vary ctx pin w) (iface : OneBitInterface vary ctx pin) : False := by
  obtain ⟨result,out,sound⟩ := iface
  obtain ⟨wa,wb,wc,ab,ac,bc,neAB,neAC,neBC⟩ := trip
  have lab : result w.a ≠ result w.b := by
    intro eq
    exact neAB ((sound _ _ wa ab).trans (eq ▸ (sound _ _ wb ab).symm))
  have lac : result w.a ≠ result w.c := by
    intro eq
    exact neAC ((sound _ _ wa ac).trans (eq ▸ (sound _ _ wc ac).symm))
  have lbc : result w.b ≠ result w.c := by
    intro eq
    exact neBC ((sound _ _ wb bc).trans (eq ▸ (sound _ _ wc bc).symm))
  cases ha : result w.a <;> cases hb : result w.b <;> cases hc : result w.c <;> simp_all

theorem witnessContradicts {prev m : Mask} (found : witnessAt prev m = true)
    (compatible : Compatible prev m) : False := by
  obtain ⟨⟨p,n,pin,w⟩,_,hw⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true_iff] at hw
  exact noThreeOneBit (of_decide_eq_true hw.2) (compatible pin (of_decide_eq_true hw.1.2))

theorem noThreeInterfaces (a b c : Mask)
    (ab : DisjointMask a b) (abc : DisjointMask (joinMask a b) c)
    (fa : conflictFree a = true) (fb : conflictFree b = true)
    (fc : conflictFree c = true) (fd : conflictFree (restMask (joinMask a b) c) = true)
    (first : Compatible 0 a) (second : Compatible a b) (third : Compatible (joinMask a b) c) : False := by
  have check := catalogVerified a
  simp only [catalogEntry,fa,Bool.not_true,Bool.false_or] at check
  rcases Bool.or_eq_true_iff.mp check with found | tail
  · exact witnessContradicts found first
  have bcheck := List.all_eq_true.mp tail b (List.mem_finRange b)
  simp only [middleEntry,decide_eq_true ab,fb,Bool.not_true,Bool.false_or] at bcheck
  rcases Bool.or_eq_true_iff.mp bcheck with found | tail
  · exact witnessContradicts found second
  have ccheck := List.all_eq_true.mp tail c (List.mem_finRange c)
  simp only [lastEntry,decide_eq_true abc,fc,fd,Bool.not_true,Bool.false_or] at ccheck
  exact witnessContradicts ccheck third

end Graph

namespace Graph

open PEqualNP.Outside.L_meta_121448.Generic (TraceTerm)
open PEqualNP.Outside.L_meta_121448.Generic.TraceTerm (occurrences profile pinPair Classified)

abbrev Port := Fin 8 ⊕ Fin 3
abbrev Term := TraceTerm Port

def bank (x : Inputs) (a b c : Bool) : Port → Bool
  | .inl i => x i
  | .inr i => if i = 0 then a else if i = 1 then b else c

def interpret (f : Term) (x : Inputs) (a b c : Bool) : Bool := f.eval (bank x a b c)

def wt (f : Term) (i : Fin 8) : Nat := f.occurrences (.inl i)

theorem interpretCongr (f : Term) {x y : Inputs} (a b c : Bool)
    (agree : ∀ i, 0 < wt f i → x i = y i) : interpret f x a b c = interpret f y a b c := by
  apply f.evalCongr
  intro u h
  cases u with
  | inl i => exact agree i h
  | inr i => rfl

theorem interpretPinAbsent (f : Term) {i j : Fin 8} (hi : wt f i = 0) (hj : wt f j = 0)
    (x : Inputs) (u v a b c : Bool) :
    interpret f (pinPair x i j u v) a b c = interpret f x a b c := by
  apply interpretCongr
  intro k used
  have ki : k ≠ i := by rintro rfl; omega
  have kj : k ≠ j := by rintro rfl; omega
  simp [pinPair,Function.update_of_ne ki,Function.update_of_ne kj]

theorem interpretPin (f : Term) (x : Inputs) (i j : Fin 8) (u v a b c : Bool) :
    interpret f (pinPair x i j u v) a b c =
      f.profile (.inl i) (.inl j) (bank x a b c) u v := by
  apply f.evalCongr
  intro k _
  cases k with
  | inl z =>
    by_cases hi : z = i <;> by_cases hj : z = j <;> simp_all [bank,pinPair]
  | inr z => simp [bank,pinPair,Function.update_of_ne]

structure Forest where
  first : Term
  second : Term
  third : Term
  output : Term

namespace Forest

def evalMixed (f : Forest) (x y z w : Inputs) : Bool :=
  let a := interpret f.first x false false false
  let b := interpret f.second y a false false
  let c := interpret f.third z a b false
  interpret f.output w a b c

def eval (f : Forest) (x : Inputs) : Bool := f.evalMixed x x x x

def component (f : Forest) (k : Fin 4) : Term :=
  if k = 0 then f.first else if k = 1 then f.second else if k = 2 then f.third else f.output

abbrev UnsharedRaw (f : Forest) : Prop :=
  ∀ i, wt f.first i + wt f.second i + wt f.third i + wt f.output i = 1

theorem groupPairStable (f : Forest) (unique : f.UnsharedRaw) (k : Fin 4) (i j : Fin 8)
    (hi : 0 < wt (f.component k) i) (hj : 0 < wt (f.component k) j) :
    ∃ p : Bool → Bool → Bool, ∀ x : Inputs,
      Classified p (fun u v => f.eval (pinPair x i j u v)) := by
  have ci := unique i
  have cj := unique j
  fin_cases k
  · simp [component] at hi hj
    have secondI : wt f.second i = 0 := by omega
    have secondJ : wt f.second j = 0 := by omega
    have thirdI : wt f.third i = 0 := by omega
    have thirdJ : wt f.third j = 0 := by omega
    have outputI : wt f.output i = 0 := by omega
    have outputJ : wt f.output j = 0 := by omega
    obtain ⟨p,hp⟩ := f.first.stablePair (.inl i) (.inl j)
      (show wt f.first i ≤ 1 by omega) (show wt f.first j ≤ 1 by omega)
    refine ⟨p,fun x => ?_⟩
    simp only [eval,evalMixed,interpretPinAbsent f.second secondI secondJ,
      interpretPinAbsent f.third thirdI thirdJ,
      interpretPinAbsent f.output outputI outputJ,interpretPin f.first]
    exact (hp (bank x false false false)).mapUnary
      (fun v => interpret f.output x v (interpret f.second x v false false) (interpret f.third x v (interpret f.second x v false false) false))
  · simp [component] at hi hj
    have firstI : wt f.first i = 0 := by omega
    have firstJ : wt f.first j = 0 := by omega
    have thirdI : wt f.third i = 0 := by omega
    have thirdJ : wt f.third j = 0 := by omega
    have outputI : wt f.output i = 0 := by omega
    have outputJ : wt f.output j = 0 := by omega
    obtain ⟨p,hp⟩ := f.second.stablePair (.inl i) (.inl j)
      (show wt f.second i ≤ 1 by omega) (show wt f.second j ≤ 1 by omega)
    refine ⟨p,fun x => ?_⟩
    simp only [eval,evalMixed,interpretPinAbsent f.first firstI firstJ,
      interpretPinAbsent f.third thirdI thirdJ,
      interpretPinAbsent f.output outputI outputJ,interpretPin f.second]
    exact (hp (bank x (interpret f.first x false false false) false false)).mapUnary
      (fun v => interpret f.output x (interpret f.first x false false false) v (interpret f.third x (interpret f.first x false false false) v false))
  · simp [component] at hi hj
    have firstI : wt f.first i = 0 := by omega
    have firstJ : wt f.first j = 0 := by omega
    have secondI : wt f.second i = 0 := by omega
    have secondJ : wt f.second j = 0 := by omega
    have outputI : wt f.output i = 0 := by omega
    have outputJ : wt f.output j = 0 := by omega
    obtain ⟨p,hp⟩ := f.third.stablePair (.inl i) (.inl j)
      (show wt f.third i ≤ 1 by omega) (show wt f.third j ≤ 1 by omega)
    refine ⟨p,fun x => ?_⟩
    simp only [eval,evalMixed,interpretPinAbsent f.first firstI firstJ,
      interpretPinAbsent f.second secondI secondJ,
      interpretPinAbsent f.output outputI outputJ,interpretPin f.third]
    exact (hp (bank x (interpret f.first x false false false) (interpret f.second x (interpret f.first x false false false) false false) false)).mapUnary
      (fun v => interpret f.output x (interpret f.first x false false false) (interpret f.second x (interpret f.first x false false false) false false) v)
  · simp [component] at hi hj
    have firstI : wt f.first i = 0 := by omega
    have firstJ : wt f.first j = 0 := by omega
    have secondI : wt f.second i = 0 := by omega
    have secondJ : wt f.second j = 0 := by omega
    have thirdI : wt f.third i = 0 := by omega
    have thirdJ : wt f.third j = 0 := by omega
    obtain ⟨p,hp⟩ := f.output.stablePair (.inl i) (.inl j)
      (show wt f.output i ≤ 1 by omega) (show wt f.output j ≤ 1 by omega)
    refine ⟨p,fun x => ?_⟩
    simp only [eval,evalMixed,interpretPinAbsent f.first firstI firstJ,
      interpretPinAbsent f.second secondI secondJ,
      interpretPinAbsent f.third thirdI thirdJ,interpretPin f.output]
    exact hp _

theorem mixedAgrees (f : Forest) (x a b c d : Inputs)
    (first : ∀ i, 0 < wt f.first i → x i = a i)
    (second : ∀ i, 0 < wt f.second i → x i = b i)
    (third : ∀ i, 0 < wt f.third i → x i = c i)
    (output : ∀ i, 0 < wt f.output i → x i = d i) :
    f.eval x = f.evalMixed a b c d := by
  simp only [eval,evalMixed,interpretCongr f.first _ _ _ first,
    interpretCongr f.second _ _ _ second,interpretCongr f.third _ _ _ third,
    interpretCongr f.output _ _ _ output]

end Forest

def probeData : List (Mask × Fin 8 × Fin 8 × Mask) :=
  [(9,0,3,32),(10,1,3,32),(17,0,4,64),(18,1,4,64),(33,0,5,8),(34,1,5,8),(40,3,5,1),(65,0,6,8),(66,1,6,8),(72,3,6,1),(80,4,6,1),(129,0,7,8),(130,1,7,8),(132,2,7,48),(136,3,7,1),(144,4,7,1)]

abbrev PairProbe (s : Mask) (i j : Fin 8) (r : Mask) : Prop :=
  row s i = true ∧ row s j = true ∧
  (∀ a b : Bool, fastTarget (pinPair (fun _ => false) i j a b) = (a && b)) ∧
  (∀ a b : Bool, fastTarget (pinPair (row r) i j a b) = (a || b))

theorem probeCheck : probeData.all (fun (s,i,j,r) => decide (PairProbe s i j r)) = true := by
  decide +kernel

theorem conflictFor (s : Mask) (mem : s ∈ conflictPairs) : ∃ i j r, PairProbe s i j r := by
  have listed : probeData.map Prod.fst = conflictPairs := rfl
  rw [← listed] at mem
  obtain ⟨⟨t,i,j,r⟩,member,rfl⟩ := List.mem_map.mp mem
  exact ⟨i,j,r,of_decide_eq_true (List.all_eq_true.mp probeCheck _ member)⟩

theorem rowWithin {p m : Mask} (h : Within p m) (i : Fin 8)
    (on : row p i = true) : row m i = true := by
  unfold row at on ⊢
  have he := congrArg (fun k : Nat => k.testBit i.val) h
  rw [Nat.testBit_and,on] at he
  simpa using he

theorem Forest.groupConflictFree (f : Forest) (unique : f.UnsharedRaw)
    (solves : ∀ x, f.eval x = fastTarget x) (q : Fin 4) (m : Mask)
    (exactSupport : ∀ i, row m i = true → 0 < wt (f.component q) i) : conflictFree m = true := by
  apply List.all_eq_true.mpr
  intro s mem
  cases field : decide (Within s m) with
  | false => rfl
  | true =>
    have inside := of_decide_eq_true field
    obtain ⟨i,j,r,si,sj,low,high⟩ := conflictFor s mem
    obtain ⟨p,shape⟩ := f.groupPairStable unique q i j
      (exactSupport i (rowWithin inside i si)) (exactSupport j (rowWithin inside j sj))
    have no : Classified p (· && ·) := by
      convert shape (fun _ => false) using 1
      funext a b
      rw [solves,low]
    have yes : Classified p (· || ·) := by
      convert shape (row r) using 1
      funext a b
      rw [solves,high]
    exact (PEqualNP.Outside.L_meta_121448.Generic.TraceTerm.incompatibleProfiles p no yes).elim

end Graph

namespace Graph

theorem rowJoin (a b : Mask) (i : Fin 8) : row (joinMask a b) i = (row a i || row b i) :=
  Nat.testBit_or _ _ _

theorem rowRest (a b : Mask) (i : Fin 8) : row (restMask a b) i = !(row a i || row b i) := by
  let v : BitVec 8 := ⟨joinMask a b⟩
  change (255 - v.toNat).testBit i.val = _
  rw [← show (~~~v).toNat = 255 - v.toNat from BitVec.toNat_not,
    BitVec.testBit_toNat,BitVec.getLsbD_not,decide_eq_true i.isLt,Bool.true_and,← rowJoin]
  rfl

theorem rowZero (i : Fin 8) : row 0 i = false := by simp [row]

theorem rowOff {p m : Mask} (h : Within p m) (i : Fin 8)
    (off : row m i = false) : row p i = false := by
  cases value : row p i with
  | false => rfl
  | true =>
    have impossible := rowWithin h i value
    rw [off] at impossible
    contradiction

theorem disjointMasksOfBits (a b : Mask) (diff : ∀ i, (row a i && row b i) = false) :
    DisjointMask a b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases low : j < 8
  · simpa only [Nat.zero_testBit,row] using diff ⟨j,low⟩
  · have high (m : Mask) : m.val.testBit j = false :=
      Nat.testBit_lt_two_pow (m.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_of_not_gt low)))
    simp [high]

theorem responseInput (prev here p a b : Mask) (split : DisjointMask prev here)
    (hp : Within p prev) (ha : Within a here) (hb : Within b (restMask prev here)) (i : Fin 8) :
    row (joinMask (joinMask p a) b) i =
      if row prev i then row p i else if row here i then row a i else row b i := by
  have separate := congrArg (fun k : Nat => k.testBit i.val) split
  simp only [Nat.testBit_and,Nat.zero_testBit] at separate
  change (row prev i && row here i) = false at separate
  cases prevOn : row prev i with
  | true =>
    have hereOff : row here i = false := by simpa [prevOn] using separate
    have restOff : row (restMask prev here) i = false := by simp [rowRest,prevOn]
    simp [rowJoin,prevOn,rowOff ha i hereOff,rowOff hb i restOff]
  | false =>
    cases hereOn : row here i with
    | true =>
      have restOff : row (restMask prev here) i = false := by simp [rowRest,hereOn]
      simp [rowJoin,prevOn,hereOn,rowOff hp i prevOn,rowOff hb i restOff]
    | false =>
      simp [rowJoin,prevOn,hereOn,rowOff hp i prevOn,rowOff ha i hereOn]

namespace Forest

def groupMask (f : Forest) (k : Fin 4) : Mask :=
  asMask (fun i => decide (0 < wt (f.component k) i))

theorem rowGroupMask (f : Forest) (k : Fin 4) (i : Fin 8) :
    row (f.groupMask k) i = decide (0 < wt (f.component k) i) := rowAsMask _ _

theorem rowOutput (f : Forest) (unique : f.UnsharedRaw) (i : Fin 8) :
    row (restMask (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2)) i =
      decide (0 < wt f.output i) := by
  have n := unique i
  have slots : (wt f.first i = 1 ∧ wt f.second i = 0 ∧ wt f.third i = 0 ∧ wt f.output i = 0) ∨
      (wt f.first i = 0 ∧ wt f.second i = 1 ∧ wt f.third i = 0 ∧ wt f.output i = 0) ∨
      (wt f.first i = 0 ∧ wt f.second i = 0 ∧ wt f.third i = 1 ∧ wt f.output i = 0) ∨
      (wt f.first i = 0 ∧ wt f.second i = 0 ∧ wt f.third i = 0 ∧ wt f.output i = 1) := by omega
  rcases slots with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩ <;>
    simp [rowRest,rowJoin,rowGroupMask,component,a,b,c,d]

theorem firstSecondDisjoint (f : Forest) (unique : f.UnsharedRaw) :
    DisjointMask (f.groupMask 0) (f.groupMask 1) := by
  apply disjointMasksOfBits
  intro i
  have n := unique i
  by_cases a : 0 < wt f.first i
  · have b : wt f.second i = 0 := by omega
    simp [rowGroupMask,component,a,b]
  · simp [rowGroupMask,component,a]

theorem firstTwoThirdDisjoint (f : Forest) (unique : f.UnsharedRaw) :
    DisjointMask (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) := by
  apply disjointMasksOfBits
  intro i
  have n := unique i
  by_cases c : 0 < wt f.third i
  · have a : wt f.first i = 0 := by omega
    have b : wt f.second i = 0 := by omega
    simp [rowJoin,rowGroupMask,component,a,b,c]
  · simp [rowJoin,rowGroupMask,component,c]

theorem firstCompatible (f : Forest) (unique : f.UnsharedRaw)
    (solves : ∀ x, f.eval x = fastTarget x) : Compatible 0 (f.groupMask 0) := by
  intro p hp
  refine ⟨fun av => interpret f.first (row av) false false false, fun signal ctx =>
      let v := interpret f.second (row ctx) signal false false
      let w := interpret f.third (row ctx) signal v false
      interpret f.output (row ctx) signal v w,?_⟩
  intro av ctx hav hctx
  have split : DisjointMask 0 (f.groupMask 0) := by simp [DisjointMask]
  unfold response
  rw [← solves]
  apply f.mixedAgrees
  · intro i used
    rw [responseInput 0 (f.groupMask 0) p av ctx split hp hav hctx]
    simp [rowZero,rowGroupMask,component,used]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    rw [responseInput 0 (f.groupMask 0) p av ctx split hp hav hctx]
    simp [rowZero,rowGroupMask,component,used,off0]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    rw [responseInput 0 (f.groupMask 0) p av ctx split hp hav hctx]
    simp [rowZero,rowGroupMask,component,used,off0]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    rw [responseInput 0 (f.groupMask 0) p av ctx split hp hav hctx]
    simp [rowZero,rowGroupMask,component,used,off0]

theorem secondCompatible (f : Forest) (unique : f.UnsharedRaw)
    (solves : ∀ x, f.eval x = fastTarget x) : Compatible (f.groupMask 0) (f.groupMask 1) := by
  intro p hp
  let u := interpret f.first (row p) false false false
  refine ⟨fun av => interpret f.second (row av) u false false, fun signal ctx =>
      let w := interpret f.third (row ctx) u signal false
      interpret f.output (row ctx) u signal w,?_⟩
  intro av ctx hav hctx
  have split : DisjointMask (f.groupMask 0) (f.groupMask 1) := f.firstSecondDisjoint unique
  unfold response
  rw [← solves]
  apply f.mixedAgrees
  · intro i used
    rw [responseInput (f.groupMask 0) (f.groupMask 1) p av ctx split hp hav hctx]
    simp [rowGroupMask,component,used]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    rw [responseInput (f.groupMask 0) (f.groupMask 1) p av ctx split hp hav hctx]
    simp [rowGroupMask,component,used,off0]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    have off1 : wt f.second i = 0 := by omega
    rw [responseInput (f.groupMask 0) (f.groupMask 1) p av ctx split hp hav hctx]
    simp [rowGroupMask,component,used,off0,off1]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    have off1 : wt f.second i = 0 := by omega
    rw [responseInput (f.groupMask 0) (f.groupMask 1) p av ctx split hp hav hctx]
    simp [rowGroupMask,component,used,off0,off1]

theorem thirdCompatible (f : Forest) (unique : f.UnsharedRaw)
    (solves : ∀ x, f.eval x = fastTarget x) : Compatible (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) := by
  intro p hp
  let u := interpret f.first (row p) false false false
  let v := interpret f.second (row p) u false false
  refine ⟨fun av => interpret f.third (row av) u v false, fun signal ctx =>
      interpret f.output (row ctx) u v signal,?_⟩
  intro av ctx hav hctx
  have split : DisjointMask (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) := f.firstTwoThirdDisjoint unique
  unfold response
  rw [← solves]
  apply f.mixedAgrees
  · intro i used
    rw [responseInput (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) p av ctx split hp hav hctx]
    simp [rowJoin,rowGroupMask,component,used]
  · intro i used
    rw [responseInput (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) p av ctx split hp hav hctx]
    simp [rowJoin,rowGroupMask,component,used]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    have off1 : wt f.second i = 0 := by omega
    rw [responseInput (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) p av ctx split hp hav hctx]
    simp [rowJoin,rowGroupMask,component,used,off0,off1]
  · intro i used
    have n := unique i
    have off0 : wt f.first i = 0 := by omega
    have off1 : wt f.second i = 0 := by omega
    have off2 : wt f.third i = 0 := by omega
    rw [responseInput (joinMask (f.groupMask 0) (f.groupMask 1)) (f.groupMask 2) p av ctx split hp hav hctx]
    simp [rowJoin,rowGroupMask,component,used,off0,off1,off2]

theorem noForest (f : Forest) (unique : f.UnsharedRaw) (solves : ∀ x, f.eval x = fastTarget x) :
    False := by
  apply noThreeInterfaces (f.groupMask 0) (f.groupMask 1) (f.groupMask 2)
    (f.firstSecondDisjoint unique) (f.firstTwoThirdDisjoint unique)
  · exact f.groupConflictFree unique solves 0 (f.groupMask 0)
      (fun i h => of_decide_eq_true ((f.rowGroupMask 0 i).symm.trans h))
  · exact f.groupConflictFree unique solves 1 (f.groupMask 1)
      (fun i h => of_decide_eq_true ((f.rowGroupMask 1 i).symm.trans h))
  · exact f.groupConflictFree unique solves 2 (f.groupMask 2)
      (fun i h => of_decide_eq_true ((f.rowGroupMask 2 i).symm.trans h))
  · apply f.groupConflictFree unique solves 3
    intro i hi
    rw [f.rowOutput unique] at hi
    simpa [component] using of_decide_eq_true hi
  · exact f.firstCompatible unique solves
  · exact f.secondCompatible unique solves
  · exact f.thirdCompatible unique solves

end Forest
end Graph

namespace Graph

open PEqualNP.Outside.L_meta_121448.Generic (LetTrace TraceTerm)
open PEqualNP.Outside.L_meta_121448.Generic.LetTrace

private def rawPort : Fin 8 → Port := Sum.inl

private def firstPort : Option (Fin 8) → Port
  | none => .inr 0
  | some i => rawPort i

private def secondPort : Option (Option (Fin 8)) → Port
  | none => .inr 1
  | some i => firstPort i

private def thirdPort : Option (Option (Option (Fin 8))) → Port
  | none => .inr 2
  | some i => secondPort i

private theorem rawPortEval (x : Inputs) (a b c : Bool) : bank x a b c ∘ rawPort = x := rfl

private theorem firstPortEval (x : Inputs) (a b c : Bool) :
    bank x a b c ∘ firstPort = extend x a := by
  funext k
  cases k <;> rfl

private theorem secondPortEval (x : Inputs) (a b c : Bool) :
    bank x a b c ∘ secondPort = extend (extend x a) b := by
  funext k
  cases k with
  | none => rfl
  | some j => cases j <;> rfl

private theorem thirdPortEval (x : Inputs) (a b c : Bool) :
    bank x a b c ∘ thirdPort = extend (extend (extend x a) b) c := by
  funext k
  cases k with
  | none => rfl
  | some j =>
    cases j with
    | none => rfl
    | some l => cases l <;> rfl

private theorem weightRename {α : Type} [BEq α] [LawfulBEq α] (f : TraceTerm α)
    (r : α → Port) (v : α) (i : Fin 8)
    (reflect : ∀ a, r a = .inl i ↔ a = v) :
    wt (f.rename r) i = f.atoms.count v := by
  induction f with
  | constant => rfl
  | atom a =>
    by_cases h : a = v
    · subst a
      have same := (reflect v).mpr rfl
      simp [wt,TraceTerm.rename,TraceTerm.substitute,TraceTerm.occurrences,TraceTerm.atoms,same]
    · have ne : r a ≠ .inl i := fun same => h ((reflect a).mp same)
      simp [wt,TraceTerm.rename,TraceTerm.substitute,TraceTerm.occurrences,TraceTerm.atoms,Ne.symm ne,h]
  | inv f ih => exact ih
  | bin k f g hf hg =>
    change wt (f.rename r) i + wt (g.rename r) i = (f.atoms ++ g.atoms).count v
    rw [hf,hg,List.count_append]

private theorem rawPortWeight (f : TraceTerm (Fin 8)) (i : Fin 8) :
    wt (f.rename rawPort) i = f.atoms.count i :=
  weightRename _ _ _ _ (by intro a; simp [rawPort])

private theorem firstPortWeight (f : TraceTerm (Option (Fin 8))) (i : Fin 8) :
    wt (f.rename firstPort) i = f.atoms.count (some i) :=
  weightRename f firstPort (some i) i (by intro a; cases a <;> simp [firstPort,rawPort])

private theorem secondPortWeight (f : TraceTerm (Option (Option (Fin 8)))) (i : Fin 8) :
    wt (f.rename secondPort) i = f.atoms.count (some (some i)) := by
  apply weightRename
  intro a
  cases a with
  | none => simp [secondPort]
  | some b => cases b <;> simp [secondPort,firstPort,rawPort]

private theorem thirdPortWeight (f : TraceTerm (Option (Option (Option (Fin 8))))) (i : Fin 8) :
    wt (f.rename thirdPort) i = f.atoms.count (some (some (some i))) := by
  apply weightRename
  intro a
  cases a with
  | none => simp [thirdPort]
  | some b =>
    cases b with
    | none => simp [thirdPort,secondPort]
    | some c => cases c <;> simp [thirdPort,secondPort,firstPort,rawPort]

private theorem filterCount {α : Type} [BEq α] (xs : List (Option α)) (a : α) :
    (xs.filterMap id).count a = xs.count (some a) := by
  rw [List.count_filterMap,List.count_eq_countP]
  rfl

private theorem constWt (i : Fin 8) : wt (.constant false) i = 0 := rfl

theorem threeBindingsForest (p : LetTrace (Fin 8)) (small : p.bindings ≤ 3) :
    ∃ f : Forest, (∀ x, f.eval x = p.eval x) ∧
      ∀ i, wt f.first i + wt f.second i + wt f.third i + wt f.output i = p.freeAtoms.count i := by
  cases p with
  | answer out =>
    refine ⟨⟨.constant false,.constant false,.constant false,out.rename rawPort⟩, ?_, ?_⟩
    · intro x
      simp only [Forest.eval,Forest.evalMixed,interpret,TraceTerm.evalRename,LetTrace.eval,rawPortEval]
    · intro i
      simp only [LetTrace.freeAtoms,List.count_append,filterCount,rawPortWeight,constWt,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
  | bind t0 tail =>
    cases tail with
    | answer out =>
      refine ⟨⟨t0.rename rawPort,.constant false,.constant false,out.rename firstPort⟩, ?_, ?_⟩
      · intro x
        simp only [Forest.eval,Forest.evalMixed,interpret,TraceTerm.evalRename,LetTrace.eval,rawPortEval,firstPortEval]
      · intro i
        simp only [LetTrace.freeAtoms,List.count_append,filterCount,rawPortWeight,firstPortWeight,constWt,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
    | bind t1 tail =>
      cases tail with
      | answer out =>
        refine ⟨⟨t0.rename rawPort,t1.rename firstPort,.constant false,out.rename secondPort⟩, ?_, ?_⟩
        · intro x
          simp only [Forest.eval,Forest.evalMixed,interpret,TraceTerm.evalRename,LetTrace.eval,rawPortEval,firstPortEval,secondPortEval]
        · intro i
          simp only [LetTrace.freeAtoms,List.count_append,filterCount,rawPortWeight,firstPortWeight,secondPortWeight,constWt,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
      | bind t2 tail =>
        cases tail with
        | answer out =>
          refine ⟨⟨t0.rename rawPort,t1.rename firstPort,t2.rename secondPort,out.rename thirdPort⟩, ?_, ?_⟩
          · intro x
            simp only [Forest.eval,Forest.evalMixed,interpret,TraceTerm.evalRename,LetTrace.eval,rawPortEval,firstPortEval,secondPortEval,thirdPortEval]
          · intro i
            simp only [LetTrace.freeAtoms,List.count_append,filterCount,rawPortWeight,firstPortWeight,secondPortWeight,thirdPortWeight,constWt,Nat.add_zero,Nat.zero_add,Nat.add_assoc]
        | bind t3 tail =>
          simp only [bindings] at small
          omega

end Graph

open PEqualNP.CircuitLowerBounds
open PEqualNP.Outside.L_meta_121448.Projection (table readTable tableStep fixed retained negGate
  eval_table fold_reads retained_nonneg_le compress)
open PEqualNP.Outside.L_meta_121448.Compile (packTable packed_cell Covers compile_tables)

namespace Graph

open PEqualNP.Outside.L_meta_121448.Generic (LetTrace liveHasProgram)

def allColumns : List (table 256) := List.ofFn fun i : Fin 8 => fun r => row r i
def rawTable (i : Fin 8) : BitVec 256 := packTable fun r => row r i
def initialTables : Finset (BitVec 256) := Finset.univ.image rawTable

private theorem coversRaw : Covers initialTables allColumns := by
  intro i
  have cell : allColumns[i]? = if h : i < 8 then some (fun r => row r ⟨i,h⟩) else none :=
    List.getElem?_ofFn (i := i) (f := fun (j : Fin 8) (r : Fin 256) => row r j)
  by_cases small : i < 8
  · have eq : readTable allColumns i = fun r => row r ⟨i,small⟩ := by
      rw [readTable,List.getD_eq_getElem?_getD,cell,dite_eq_left small]
      rfl
    refine .inr (.inr ?_)
    rw [eq]
    exact Finset.mem_image.mpr ⟨⟨i,small⟩,Finset.mem_univ _,rfl⟩
  · exact .inl (by rw [readTable,List.getD_eq_getElem?_getD,cell,dite_eq_right small]; rfl)

private noncomputable def indexOf (w : BitVec 256) : Fin 8 :=
  if h : ∃ i, rawTable i = w then h.choose else 0

private theorem indexSound (w : BitVec 256) (member : w ∈ initialTables) :
    rawTable (indexOf w) = w := by
  obtain ⟨i,_,hw⟩ := Finset.mem_image.mp member
  have found : ∃ i, rawTable i = w := ⟨i,hw⟩
  unfold indexOf
  rw [dite_eq_left found]
  exact found.choose_spec

private theorem onAllRows (C : Circuit) (solves : ∀ x : Inputs, C.eval (List.ofFn x) = target x) :
    readTable (C.gates.foldl tableStep allColumns) C.output = fun r => fastTarget (row r) := by
  funext r
  rw [eval_table]
  have same : allColumns.map (fun f => f r) = List.ofFn (row r) := rfl
  rw [same,fold_reads]
  change C.eval (List.ofFn (row r)) = fastTarget (row r)
  rw [solves,targetFast]

private theorem lowAndHigh : response 0 0 0 = false ∧ response 0 1 8 = true := by decide +kernel

private theorem targetNotConstant (b : Bool) : (fun r : Mask => fastTarget (row r)) ≠ fixed b := by
  intro eq
  cases b
  · have clash := congrFun eq 9
    exact Bool.noConfusion (show true = false from lowAndHigh.2.symm.trans clash)
  · have clash := congrFun eq 0
    exact Bool.noConfusion (show false = true from lowAndHigh.1.symm.trans clash)

def neighbor (i : Fin 8) : Fin 8 := (![3,3,5,0,0,0,0,0] : Fin 8 → Fin 8) i
def withoutCoord (i : Fin 8) : Inputs := fun j => decide (j = neighbor i)
def withCoord (i : Fin 8) : Inputs := Function.update (withoutCoord i) i true

private theorem coordinateChanges : ∀ i, fastTarget (withoutCoord i) = false ∧
    fastTarget (withCoord i) = true := by decide +kernel

private theorem usesAllInputs (p : LetTrace (Fin 8)) (solves : ∀ x, p.eval x = fastTarget x)
    (i : Fin 8) : i ∈ p.freeAtoms := by
  by_contra missing
  have eq : p.eval (withoutCoord i) = p.eval (withCoord i) := by
    apply p.evalCongr
    intro j present
    have ne : j ≠ i := fun same => missing (same ▸ present)
    exact (Function.update_of_ne ne _ _).symm
  rw [solves,solves,(coordinateChanges i).1,(coordinateChanges i).2] at eq
  contradiction

theorem noCheapProgram (p : LetTrace (Fin 8)) (room : p.usage ≤ 11)
    (solves : ∀ x, p.eval x = fastTarget x) : False := by
  let q := LetTrace.singleize (List.finRange 8) p
  have qsolves (x : Inputs) : q.eval x = fastTarget x := (p.singleizeEval (List.finRange 8) x).trans (solves x)
  have qroom : q.usage ≤ 11 := (LetTrace.singleizeUsage _ _).trans room
  have once (i : Fin 8) : q.freeAtoms.count i = 1 := by
    have lower := List.count_pos_iff.mpr (usesAllInputs q qsolves i)
    have upper := (LetTrace.singleizeCount (List.finRange 8) p i).1 (List.mem_finRange i)
    change q.freeAtoms.count i ≤ 1 at upper
    exact Nat.le_antisymm upper lower
  have sub : (Finset.univ : Finset (Fin 8)) ⊆ q.freeAtoms.toFinset := by
    intro i _
    exact List.mem_toFinset.mpr (usesAllInputs q qsolves i)
  have full : 8 ≤ q.freeAtoms.length := by
    have volume := (Finset.card_le_card sub).trans (List.toFinset_card_le q.freeAtoms)
    simpa using volume
  have three : q.bindings ≤ 3 := by unfold LetTrace.usage at qroom; omega
  obtain ⟨f,sem,rawOnce⟩ := threeBindingsForest q three
  exact f.noForest (fun i => (rawOnce i).trans (once i)) (fun x => (sem x).trans (qsolves x))

abbrev Fit (C : Circuit) : Prop :=
  ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

theorem binaryLower (C : Circuit) (fit : Fit C) (solves : ∀ x : Inputs, C.eval (List.ofFn x) = target x) :
    11 ≤ C.gates.countP (fun g => !negGate g) := by
  by_contra! lower
  have built := compile_tables C.gates allColumns initialTables C.output coversRaw fit
    (fun r => fastTarget (row r)) (onAllRows C solves) (targetNotConstant false) (targetNotConstant true)
  obtain ⟨front,sub,t,_,b,bCap,r,_,live⟩ := compress built
  obtain ⟨p,small,support,model⟩ := liveHasProgram live
  have cap := retained_nonneg_le C.gates allColumns
  have atMostEleven : (p.rename indexOf).usage ≤ 11 := by
    unfold LetTrace.usage at small ⊢
    rw [LetTrace.rename,LetTrace.bindingsSubstitute,← LetTrace.rename,LetTrace.freeAtomsRename,List.length_map]
    omega
  apply noCheapProgram (p.rename indexOf) atMostEleven
  intro x
  let k := asMask x
  have xEq : row k = x := funext (rowAsMask x)
  rw [← xEq,LetTrace.evalRename]
  have same : p.eval (row k ∘ indexOf) = p.eval (fun w => w.getLsbD k.val) := by
    apply p.evalCongr
    intro w used
    have rwKnown := indexSound w (sub (support w used))
    have bit := packed_cell (fun r => row r (indexOf w)) k
    change (rawTable (indexOf w)).getLsbD k.val = row k (indexOf w) at bit
    rw [rwKnown] at bit
    exact bit.symm
  exact same.trans ((model k).trans (packed_cell _ k))

theorem replacement (C : Circuit) (fit : Fit C) (solves : ∀ x : Inputs, C.eval (List.ofFn x) = target x) :
    ∃ C' : Circuit, (∀ g ∈ C'.gates, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      C'.gates.length ≤ C.gates.length ∧ ∀ x : Inputs, C'.eval (List.ofFn x) = target x := by
  by_cases has : ∃ g ∈ C.gates, g.op = .not
  · obtain ⟨g,member,neg⟩ := has
    have pos : 1 ≤ C.gates.countP negGate :=
      List.countP_pos_iff.mpr ⟨g,member,by simp [negGate,neg]⟩
    have bnd := binaryLower C fit solves
    have count : C.gates.length = C.gates.countP negGate + C.gates.countP (fun g => !negGate g) := by
      have flags : (fun g : Gate => decide (¬ (negGate g = true))) = (fun g => !negGate g) := by
        funext g
        cases negGate g <;> rfl
      simpa only [flags] using (List.length_eq_countP_add_countP negGate (l := C.gates))
    exact ⟨monotoneTwelve,monotoneTwelveLegal,by rw [monotoneTwelveLength]; omega,monotoneTwelveEval⟩
  · refine ⟨C,?_,le_rfl,solves⟩
    intro g mem
    obtain ⟨kind,len⟩ := fit g mem
    exact ⟨kind.elim Or.inl (fun h => .inr (h.resolve_right (fun eq => has ⟨g,mem,eq⟩))),len⟩

end Graph

end PEqualNP.Outside.L_meta_121448

theorem PEqualNP.Outside.L_meta_121448 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 3, 1, 3, 0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fit once solves
  obtain ⟨C', legal, small, detects⟩ := PEqualNP.Outside.L_meta_121448.Graph.replacement ⟨gates,o⟩ fit solves
  exact ⟨C'.gates,C'.output,legal,small,detects⟩
