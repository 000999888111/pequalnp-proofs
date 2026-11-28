import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1577_aux

namespace Lib1577Step

abbrev OperandLabel := Fin 2 × Bool

def binary (isAnd a b : Bool) : Bool := if isAnd then a && b else a || b

def choices (isAnd a b : Bool) : Finset OperandLabel :=
  if isAnd then
    if a then (if b then {(0,true),(1,true)} else {(1,false)})
    else {(0,false)}
  else
    if a then {(0,true)}
    else (if b then {(1,true)} else {(0,false),(1,false)})

def operand (a b : Bool) (i : Fin 2) : Bool := if i=0 then a else b

def requested {α : Type*} (on : Bool) (S : Finset α) : Finset α :=
  if on then S else ∅

def sourceLabels (isAnd a b c d useX useY : Bool) : Finset OperandLabel :=
  requested useX (choices isAnd a b) ∪ requested useY (choices isAnd c d)

def outputSigns (isAnd a b c d useX useY : Bool) : Finset Bool :=
  requested useX {binary isAnd a b} ∪ requested useY {binary isAnd c d}

theorem choices_true : ∀ isAnd a b, ∀ z ∈ choices isAnd a b,
    operand a b z.1 = z.2 := by decide

theorem choices_force : ∀ isAnd a b a' b',
    (∀ z ∈ choices isAnd a b, operand a' b' z.1 = z.2) →
    binary isAnd a' b' = binary isAnd a b := by decide

theorem joint_card : ∀ isAnd a b c d useX useY,
    (sourceLabels isAnd a b c d useX useY).card ≤
      (outputSigns isAnd a b c d useX useY).card + 1 := by decide

theorem not_card : ∀ a b useX useY,
    (requested useX {!a} ∪ requested useY {!b}).card =
      (requested useX {a} ∪ requested useY {b}).card := by decide

theorem replacement_card {α : Type*} [DecidableEq α]
    (F removed added : Finset α) (cost : Nat) (hr : removed ⊆ F)
    (hcost : added.card ≤ removed.card + cost) :
    ((F \ removed) ∪ added).card ≤ F.card + cost := by
  have he := Finset.card_sdiff_add_card_eq_card hr
  have hu := Finset.card_union_le (F \ removed) added
  omega

def mappedInputs (i j : Nat) (S : Finset OperandLabel) : Finset (Nat × Bool) :=
  S.image (fun z => (if z.1=0 then i else j,z.2))

def mappedOutputs (wire : Nat) (S : Finset Bool) : Finset (Nat × Bool) :=
  S.image (fun b => (wire,b))

theorem mappedOutputs_card (wire : Nat) (S : Finset Bool) :
    (mappedOutputs wire S).card = S.card := by
  apply Finset.card_image_iff.mpr
  intro a ha b hb h
  exact congrArg Prod.snd h

theorem binary_replace_card (F : Finset (Nat × Bool)) (wire i j : Nat)
    (isAnd a b c d useX useY : Bool)
    (hr : mappedOutputs wire (outputSigns isAnd a b c d useX useY) ⊆ F) :
    ((F \ mappedOutputs wire (outputSigns isAnd a b c d useX useY)) ∪
      mappedInputs i j (sourceLabels isAnd a b c d useX useY)).card ≤ F.card+1 := by
  apply replacement_card F _ _ 1 hr
  calc
    (mappedInputs i j (sourceLabels isAnd a b c d useX useY)).card
        ≤ (sourceLabels isAnd a b c d useX useY).card := Finset.card_image_le
    _ ≤ (outputSigns isAnd a b c d useX useY).card+1 := joint_card _ _ _ _ _ _ _
    _ = (mappedOutputs wire (outputSigns isAnd a b c d useX useY)).card+1 := by
      rw [mappedOutputs_card]

end Lib1577Step

namespace Lib1577Step
open PEqualNP.CircuitLowerBounds

def gateValue (g : Gate) (v : Nat → Bool) : Bool := g.op.eval (g.inputs.map v)
def signedLabels (v : Nat → Bool) (S : Finset Nat) : Finset (Nat × Bool) :=
  S.image (fun i => (i,v i))
def wireAt (i j : Nat) (z : Fin 2) : Nat := if z=0 then i else j
def choiceWires (isAnd : Bool) (i j : Nat) (v : Nat → Bool) : Finset Nat :=
  (choices isAnd (v i) (v j)).image (fun z => wireAt i j z.1)

def gateSupport (g : Gate) (v : Nat → Bool) : Finset Nat :=
  match g.op,g.inputs with
  | .and,[i,j] => choiceWires true i j v
  | .or,[i,j] => choiceWires false i j v
  | _,[] => ∅
  | _,i::_ => {i}

def GateShape (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def binaryCost (g : Gate) : Nat :=
  match g.op with
  | .and | .or => if g.inputs.length=2 then 1 else 0
  | _ => 0

lemma inputs_cases (L : List Nat) (h : L.length ≤ 2) :
    L=[] ∨ (∃i,L=[i]) ∨ ∃i j,L=[i,j] := by
  rcases L with _ | ⟨i,_ | ⟨j,_ | ⟨a,tail⟩⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i,rfl⟩)
  · exact Or.inr (Or.inr ⟨i,j,rfl⟩)
  · simp only [List.length_cons] at h
    omega

lemma operand_wireAt (v : Nat → Bool) (i j : Nat) (z : Fin 2) :
    operand (v i) (v j) z = v (wireAt i j z) := by
  simp only [operand,wireAt]
  split <;> rfl

lemma choiceWires_subset (isAnd : Bool) (i j : Nat) (v : Nat → Bool) :
    choiceWires isAnd i j v ⊆ ({i,j} : Finset Nat) := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  simp only [wireAt]
  split <;> simp

lemma choiceWires_force (isAnd : Bool) (i j : Nat) (v w : Nat → Bool)
    (h : ∀a∈choiceWires isAnd i j v,w a=v a) :
    binary isAnd (w i) (w j) = binary isAnd (v i) (v j) := by
  apply choices_force
  intro z hz
  rw [operand_wireAt]
  rw [h _ (Finset.mem_image.mpr ⟨z,hz,rfl⟩)]
  exact (operand_wireAt v i j z.1).symm.trans (choices_true isAnd (v i) (v j) z hz)

lemma signedLabels_choiceWires (isAnd : Bool) (i j : Nat) (v : Nat → Bool) :
    signedLabels v (choiceWires isAnd i j v) =
      mappedInputs i j (choices isAnd (v i) (v j)) := by
  simp only [signedLabels,choiceWires,Finset.image_image,mappedInputs]
  apply Finset.image_congr
  intro z hz
  apply Prod.ext
  · rfl
  · exact (operand_wireAt v i j z.1).symm.trans (choices_true isAnd (v i) (v j) z hz)

lemma requested_image {α β : Type*} [DecidableEq β] (r : Bool) (S : Finset α)
    (f : α → β) : (requested r S).image f = requested r (S.image f) := by
  cases r <;> rfl

lemma signedLabels_requested (v : Nat → Bool) (r : Bool) (S : Finset Nat) :
    signedLabels v (requested r S) = requested r (signedLabels v S) :=
  requested_image r S _

lemma choiceWires_joint_card (isAnd : Bool) (i j : Nat) (v w : Nat → Bool)
    (p q : Bool) :
    (signedLabels v (requested p (choiceWires isAnd i j v)) ∪
      signedLabels w (requested q (choiceWires isAnd i j w))).card ≤
      (requested p {binary isAnd (v i) (v j)} ∪
        requested q {binary isAnd (w i) (w j)}).card+1 := by
  rw [signedLabels_requested,signedLabels_requested,
      signedLabels_choiceWires,signedLabels_choiceWires]
  have he : requested p (mappedInputs i j (choices isAnd (v i) (v j))) ∪
      requested q (mappedInputs i j (choices isAnd (w i) (w j))) =
      mappedInputs i j (sourceLabels isAnd (v i) (v j) (w i) (w j) p q) := by
    simp only [mappedInputs,sourceLabels,Finset.image_union,requested_image]
  rw [he]
  exact Finset.card_image_le.trans (joint_card isAnd (v i) (v j) (w i) (w j) p q)

lemma singleton_joint_card (i : Nat) : ∀ a b p q flip : Bool,
    (requested p {(i,a)} ∪ requested q {(i,b)}).card =
      (requested p {if flip then !a else a} ∪ requested q {if flip then !b else b}).card := by
  intro a b p q flip
  cases a <;> cases b <;> cases p <;> cases q <;> cases flip <;> simp [requested]

theorem gateSupport_subset (g : Gate) (hg : GateShape g) (v : Nat → Bool) :
    gateSupport g v ⊆ g.inputs.toFinset := by
  rcases g with ⟨op,L⟩
  rcases hg with ⟨hop,hlen⟩
  rcases hop with rfl | rfl | rfl <;>
    rcases inputs_cases L hlen with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
  all_goals first
    | simpa [gateSupport] using choiceWires_subset true i j v
    | simpa [gateSupport] using choiceWires_subset false i j v
    | simp [gateSupport]

theorem gateSupport_force (g : Gate) (hg : GateShape g) (v w : Nat → Bool)
    (h : ∀i∈gateSupport g v,w i=v i) : gateValue g w=gateValue g v := by
  rcases g with ⟨op,L⟩
  rcases hg with ⟨hop,hlen⟩
  rcases hop with rfl | rfl | rfl <;>
    rcases inputs_cases L hlen with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
  all_goals first
    | exact (by simpa [gateValue,GateOp.eval,binary] using
        choiceWires_force true i j v w (by simpa [gateSupport] using h))
    | exact (by simpa [gateValue,GateOp.eval,binary] using
        choiceWires_force false i j v w (by simpa [gateSupport] using h))
    | (have hi := h i (by simp [gateSupport]); simpa [gateValue,GateOp.eval,hi])
    | simp [gateValue,GateOp.eval]

theorem gateSupport_card (g : Gate) (hg : GateShape g) (v w : Nat → Bool)
    (p q : Bool) :
    (signedLabels v (requested p (gateSupport g v)) ∪
      signedLabels w (requested q (gateSupport g w))).card ≤
      (requested p {gateValue g v} ∪ requested q {gateValue g w}).card + binaryCost g := by
  rcases g with ⟨op,L⟩
  rcases hg with ⟨hop,hlen⟩
  rcases hop with rfl | rfl | rfl <;>
    rcases inputs_cases L hlen with rfl | ⟨i,rfl⟩ | ⟨i,j,rfl⟩
  all_goals first
    | simpa [gateSupport,gateValue,GateOp.eval,binaryCost,binary] using
        choiceWires_joint_card true i j v w p q
    | simpa [gateSupport,gateValue,GateOp.eval,binaryCost,binary] using
        choiceWires_joint_card false i j v w p q
    | (rw [signedLabels_requested,signedLabels_requested];
       simpa [gateSupport,gateValue,GateOp.eval,binaryCost,signedLabels] using
         (singleton_joint_card i (v i) (w i) p q false).le)
    | (rw [signedLabels_requested,signedLabels_requested];
       simpa [gateSupport,gateValue,GateOp.eval,binaryCost,signedLabels] using
         (singleton_joint_card i (v i) (w i) p q true).le)
    | (cases p <;> cases q <;> simp [gateSupport,signedLabels,requested])

end Lib1577Step


namespace Lib1577Sweep

def signed (P : Finset Nat) (v : Nat → Bool) : Finset (Nat × Bool) := P.image (fun i=>(i,v i))

theorem mem_signed (P : Finset Nat) (v : Nat → Bool) (i : Nat) (b : Bool) :
    (i,b) ∈ signed P v ↔ i∈P ∧ v i=b := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have hj' : j=i := congrArg Prod.fst he
    subst j
    exact ⟨hj,congrArg Prod.snd he⟩
  · rintro ⟨hi,hv⟩
    exact Finset.mem_image.mpr ⟨i,hi,by simp [hv]⟩

theorem signed_union (P Q : Finset Nat) (v : Nat → Bool) :
    signed (P∪Q) v=signed P v∪signed Q v := Finset.image_union _ _

def removed (P Q : Finset Nat) (v u : Nat → Bool) (wire : Nat) : Finset (Nat × Bool) :=
  (if wire∈P then {(wire,v wire)} else ∅) ∪ (if wire∈Q then {(wire,u wire)} else ∅)

theorem removed_subset (P Q : Finset Nat) (v u : Nat → Bool) (wire : Nat) :
    removed P Q v u wire ⊆ signed P v∪signed Q u := by
  intro z hz
  rcases Finset.mem_union.mp hz with hp | hq
  · by_cases h : wire∈P
    · simp only [if_pos h,Finset.mem_singleton] at hp
      subst z
      exact Finset.mem_union_left _ ((mem_signed _ _ _ _).mpr ⟨h,rfl⟩)
    · simp only [if_neg h] at hp
      exact (Finset.notMem_empty z hp).elim
  · by_cases h : wire∈Q
    · simp only [if_pos h,Finset.mem_singleton] at hq
      subst z
      exact Finset.mem_union_right _ ((mem_signed _ _ _ _).mpr ⟨h,rfl⟩)
    · simp only [if_neg h] at hq
      exact (Finset.notMem_empty z hq).elim

theorem erase_signed (P Q : Finset Nat) (v u : Nat → Bool) (wire : Nat) :
    signed (P.erase wire) v∪signed (Q.erase wire) u =
      (signed P v∪signed Q u) \ removed P Q v u wire := by
  ext z
  obtain ⟨i,b⟩ := z
  by_cases hi : i=wire
  · subst i
    by_cases hp : wire∈P <;> by_cases hq : wire∈Q <;>
      simp [mem_signed,removed,hp,hq] <;> aesop
  · by_cases hp : wire∈P <;> by_cases hq : wire∈Q <;>
      simp [mem_signed,removed,hi,hp,hq]

theorem signed_congr (P : Finset Nat) (v u : Nat → Bool) (h : ∀ i∈P,v i=u i) :
    signed P v=signed P u := by
  apply Finset.image_congr
  intro i hi
  change (i,v i)=(i,u i)
  rw [h i hi]

theorem replacement_bound (P Q S T : Finset Nat) (v u : Nat → Bool) (wire cost : Nat)
    (hs : (signed S v∪signed T u).card ≤ (removed P Q v u wire).card+cost) :
    (signed (P.erase wire∪S) v∪signed (Q.erase wire∪T) u).card ≤
      (signed P v∪signed Q u).card+cost := by
  have he : signed (P.erase wire∪S) v∪signed (Q.erase wire∪T) u =
      ((signed P v∪signed Q u) \ removed P Q v u wire) ∪ (signed S v∪signed T u) := by
    rw [signed_union,signed_union,←erase_signed]
    ext z
    simp only [Finset.mem_union]
    tauto
  rw [he]
  have hd := Finset.card_sdiff_add_card_eq_card (removed_subset P Q v u wire)
  have hu := Finset.card_union_le ((signed P v∪signed Q u) \ removed P Q v u wire)
    (signed S v∪signed T u)
  omega

end Lib1577Sweep


namespace Lib1577Eval

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma circuit_wires_eq (C : Circuit) (x : List Bool) :
    C.wires x = wiresFrom C.gates x := rfl

lemma wiresFrom_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wiresFrom (g :: gs) w =
      wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma wiresFrom_append (gs1 gs2 : List Gate) (w : List Bool) :
    wiresFrom (gs1 ++ gs2) w = wiresFrom gs2 (wiresFrom gs1 w) := by
  simp [wiresFrom, List.foldl_append]

lemma wiresFrom_length (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wiresFrom]
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    simp
    omega

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right {α : Type*} (l1 l2 : List α) (i : ℕ) (d : α) (hi : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

lemma wiresFrom_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (wiresFrom gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wiresFrom_cons, ih]
    · exact getD_append_left _ _ k false hk
    · simp; omega

lemma gateAt_eq_getElem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

lemma wiresFrom_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (wiresFrom gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (wiresFrom (gs.take j) w).getD i false) := by
  have hsplit : gs = gs.take j ++ gs[j] :: gs.drop (j + 1) := by
    have h1 : gs.take j ++ gs.drop j = gs := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    exact h1.symm
  conv_lhs => rw [hsplit]
  rw [wiresFrom_append, wiresFrom_cons]
  have hlen : (wiresFrom (gs.take j) w).length = w.length + j := by
    rw [wiresFrom_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  rw [wiresFrom_getD_lt _ _ (w.length + j) (by simp [hlen])]
  rw [getD_append_right _ _ (w.length + j) false (by omega)]
  simp [hlen]

lemma wiresFrom_getD_gate_readsBack (gs : List Gate) (w : List Bool)
    (hrb : ReadsBack w.length ⟨gs, 0⟩) (j : ℕ) (hj : j < gs.length) :
    (wiresFrom gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (wiresFrom gs w).getD i false) := by
  rw [wiresFrom_getD_gate gs w j hj]
  congr 1
  refine List.map_congr_left (fun i hi => ?_)
  have hi_lt : i < w.length + j := by
    have h := hrb j hj
    rw [gateAt_eq_getElem _ j hj] at h
    exact h i hi
  have hsplit : gs = gs.take j ++ gs.drop j := (List.take_append_drop j gs).symm
  conv_rhs => rw [hsplit, wiresFrom_append]
  have hlen : (wiresFrom (gs.take j) w).length = w.length + j := by
    rw [wiresFrom_length, List.length_take, Nat.min_eq_left (le_of_lt hj)]
  symm
  exact wiresFrom_getD_lt (gs.drop j) (wiresFrom (gs.take j) w) i (by omega)

def inputs {n : Nat} (x : Fin n → Bool) : List Bool := List.ofFn x++[false,true]

theorem inputs_length {n : Nat} (x : Fin n → Bool) : (inputs x).length=n+2 := by
  simp [inputs]

def val {n : Nat} (C : Circuit) (x : Fin n → Bool) (i : Nat) : Bool :=
  (C.wires (inputs x)).getD i false

theorem val_raw {n : Nat} (C : Circuit) (x : Fin n → Bool) (i : Fin n) : val C x i.val=x i := by
  unfold val
  rw [circuit_wires_eq,wiresFrom_getD_lt _ _ i.val (by rw [inputs_length];omega)]
  have inside : i.val < (List.ofFn x).length := by simpa using i.isLt
  simp only [inputs,List.getD_eq_getElem?_getD,List.getElem?_append_left inside]
  simp [List.getElem?_ofFn,i.isLt]

theorem val_false {n : Nat} (C : Circuit) (x : Fin n → Bool) : val C x n=false := by
  unfold val
  rw [circuit_wires_eq,wiresFrom_getD_lt _ _ n (by rw [inputs_length];omega)]
  simp [inputs,List.getD_eq_getElem?_getD]

theorem val_true {n : Nat} (C : Circuit) (x : Fin n → Bool) : val C x (n+1)=true := by
  unfold val
  rw [circuit_wires_eq,wiresFrom_getD_lt _ _ (n+1) (by rw [inputs_length];omega)]
  have outside : (List.ofFn x).length ≤ n+1 := by simp
  simp [inputs,List.getD_eq_getElem?_getD,List.getElem?_append_right outside]

theorem val_gate {n : Nat} (C : Circuit) (hr : ReadsBack (n+2) C)
    (x : Fin n → Bool) (j : Nat) (hj : j < C.size) :
    val C x (n+2+j) = (gateAt C j).op.eval ((gateAt C j).inputs.map (val C x)) := by
  have hr' : ReadsBack (inputs x).length ⟨C.gates,0⟩ := by
    simpa only [inputs_length,ReadsBack,gateAt] using hr
  have h := wiresFrom_getD_gate_readsBack C.gates (inputs x) hr' j hj
  rw [gateAt_eq_getElem C j hj]
  change (C.wires (inputs x)).getD (n+2+j) false =
    (C.gates[j]).op.eval ((C.gates[j]).inputs.map (fun i=>(C.wires (inputs x)).getD i false))
  simpa only [circuit_wires_eq,inputs_length] using h

def Cert {n : Nat} (C : Circuit) (P : Finset Nat) (x : Fin n → Bool)
    (S : Finset (Fin n)) : Prop :=
  ∀ w : Fin n → Bool,(∀ i∈S,w i=x i) → ∀ j∈P,val C w j=val C x j

end Lib1577Eval

namespace Lib1577Sweep
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover Lib1577Step

noncomputable def counted (g : Gate) : Bool :=
  @decide ((g.op=.and ∨ g.op=.or) ∧ g.inputs.length=2) (Classical.propDecidable _)

noncomputable def cost (gs : List Gate) : Nat := (gs.filter counted).length

theorem counted_cost (g : Gate) : (if counted g then 1 else 0)=binaryCost g := by
  classical
  obtain ⟨op,L⟩ := g
  cases op <;> simp [counted,binaryCost]

theorem cost_cons (g : Gate) (gs : List Gate) : cost (g::gs)=binaryCost g+cost gs := by
  have hc := counted_cost g
  unfold cost
  simp only [List.filter_cons]
  cases h : counted g <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at hc ⊢
  · rw [←hc,Nat.zero_add]
  · rw [←hc,List.length_cons,Nat.add_comm 1]

theorem cost_take_succ (gs : List Gate) (j : Nat) (hj : j < gs.length) :
    cost (gs.take (j+1)) = cost (gs.take j)+binaryCost (gs.getD j ⟨.or,[]⟩) := by
  induction gs generalizing j with
  | nil => simp at hj
  | cons g gs ih =>
    cases j with
    | zero =>
      change cost [g]=cost []+binaryCost g
      rw [cost_cons]
      have hz : cost []=0 := rfl
      simp only [hz,Nat.zero_add,Nat.add_zero]
    | succ j =>
      have h := ih j (by simpa using hj)
      simpa only [List.take_succ_cons,cost_cons,List.getD_cons_succ,Nat.add_assoc] using
        congrArg (fun a=>binaryCost g+a) h

noncomputable def prefixCost (C : Circuit) (j : Nat) : Nat := cost (C.gates.take j)

theorem prefixCost_zero (C : Circuit) : prefixCost C 0=0 := rfl

theorem prefixCost_succ (C : Circuit) (j : Nat) (hj : j < C.size) :
    prefixCost C (j+1)=prefixCost C j+binaryCost (gateAt C j) :=
  cost_take_succ C.gates j hj

theorem prefixCost_full (C : Circuit) : prefixCost C C.size=cost C.gates := by
  simp only [prefixCost,Circuit.size,List.take_length]

end Lib1577Sweep

namespace Lib1577Sweep
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Lib1577Step Lib1577Eval

noncomputable def frontierNext (P : Finset Nat) (wire : Nat) (g : Gate) (v : Nat → Bool) : Finset Nat :=
  P.erase wire ∪ requested (decide (wire∈P)) (gateSupport g v)

theorem next_bound (P : Finset Nat) (wire : Nat) (g : Gate) (hg : GateShape g) (v : Nat → Bool)
    (hp : ∀ i∈P,i < wire+1) (hi : ∀ i∈g.inputs,i < wire) : ∀ i∈frontierNext P wire g v,i < wire := by
  classical
  intro i him
  rcases Finset.mem_union.mp him with h | h
  · obtain ⟨hne,hp'⟩ := Finset.mem_erase.mp h
    have hh := hp i hp'
    omega
  · by_cases hw : wire∈P
    · simp only [requested,hw,decide_true,ite_true] at h
      exact hi i (List.mem_toFinset.mp (gateSupport_subset g hg v h))
    · simp [requested,hw] at h

theorem next_card (P Q : Finset Nat) (wire : Nat) (g : Gate) (hg : GateShape g)
    (v u : Nat → Bool) (hv : v wire=gateValue g v) (hu : u wire=gateValue g u) :
    (signed (frontierNext P wire g v) v∪signed (frontierNext Q wire g u) u).card ≤
      (signed P v∪signed Q u).card+binaryCost g := by
  classical
  have hc := gateSupport_card g hg v u (decide (wire∈P)) (decide (wire∈Q))
  have he : removed P Q v u wire =
      mappedOutputs wire (requested (decide (wire∈P)) {gateValue g v} ∪
        requested (decide (wire∈Q)) {gateValue g u}) := by
    by_cases hp : wire∈P <;> by_cases hq : wire∈Q <;>
      simp [removed,mappedOutputs,requested,hp,hq,hv,hu]
  apply replacement_bound P Q _ _ v u wire (binaryCost g)
  rw [he,mappedOutputs_card]
  exact hc

theorem next_cert {n : Nat} (C : Circuit) (P : Finset Nat) (x : Fin n → Bool)
    (S : Finset (Fin n)) (wire : Nat) (g : Gate) (hg : GateShape g)
    (he : ∀ w : Fin n → Bool,val C w wire=gateValue g (val C w))
    (hc : Cert C (frontierNext P wire g (val C x)) x S) : Cert C P x S := by
  classical
  intro w hw i hi
  by_cases heq : i=wire
  · subst i
    rw [he w,he x]
    apply gateSupport_force g hg (val C x) (val C w)
    intro j hj
    apply hc w hw j
    apply Finset.mem_union_right
    simpa only [requested,hi,decide_true,ite_true] using hj
  · exact hc w hw i (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq,hi⟩))

def rawSigned {n : Nat} (S : Finset (Fin n)) (x : Fin n → Bool) : Finset (Fin n × Bool) :=
  S.image (fun i=>(i,x i))

def rawPart {n : Nat} (P : Finset Nat) : Finset (Fin n) := Finset.univ.filter (fun i=>i.val∈P)

theorem base_cert {n : Nat} (C : Circuit) (P : Finset Nat) (x : Fin n → Bool)
    (hp : ∀ i∈P,i < n+2) : Cert C P x (rawPart P) := by
  intro w hw i hi
  by_cases hn : i < n
  · let a : Fin n := ⟨i,hn⟩
    change val C w a.val=val C x a.val
    rw [val_raw,val_raw]
    exact hw a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  · have hbound := hp i hi
    have hcase : i=n ∨ i=n+1 := by omega
    rcases hcase with rfl | rfl
    · rw [val_false,val_false]
    · rw [val_true,val_true]

theorem base_card {n : Nat} (C : Circuit) (P Q : Finset Nat) (x y : Fin n → Bool) :
    (rawSigned (rawPart P) x∪rawSigned (rawPart Q) y).card ≤
      (signed P (val C x)∪signed Q (val C y)).card := by
  classical
  let emb : Fin n × Bool → Nat × Bool := fun z=>(z.1.val,z.2)
  have inj : Function.Injective emb := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun z : Nat × Bool=>z.1) h
    · exact congrArg (fun z : Nat × Bool=>z.2) h
  let S := rawSigned (rawPart P) x∪rawSigned (rawPart Q) y
  have he : (S.image emb).card=S.card := Finset.card_image_iff.mpr (fun _ _ _ _ h=>inj h)
  rw [←he]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_union_left
    apply (mem_signed _ _ _ _).mpr
    exact ⟨(Finset.mem_filter.mp hi).2,val_raw C x i⟩
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_union_right
    apply (mem_signed _ _ _ _).mpr
    exact ⟨(Finset.mem_filter.mp hi).2,val_raw C y i⟩

theorem sweep {n : Nat} (C : Circuit) (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (x y : Fin n → Bool) (j : Nat) (hj : j ≤ C.size)
    (P Q : Finset Nat) (hp : ∀ i∈P,i < n+2+j) (hq : ∀ i∈Q,i < n+2+j) :
    ∃ S T : Finset (Fin n),Cert C P x S ∧ Cert C Q y T ∧
      (rawSigned S x∪rawSigned T y).card ≤ prefixCost C j+
        (signed P (val C x)∪signed Q (val C y)).card := by
  classical
  induction j generalizing P Q with
  | zero =>
    refine ⟨rawPart P,rawPart Q,base_cert C P x (by simpa using hp),
      base_cert C Q y (by simpa using hq),?_⟩
    simpa only [prefixCost_zero,Nat.zero_add] using base_card C P Q x y
  | succ j ih =>
    have jlt : j < C.gates.length := by change j+1 ≤ C.gates.length at hj;omega
    let g := gateAt C j
    have hg : GateShape g := by
      have hm : g∈C.gates := by
        rw [show g=C.gates[j] from gateAt_eq_getElem C j jlt]
        exact List.getElem_mem jlt
      obtain ⟨hop,hlen⟩ := hf g hm
      exact ⟨by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hop,hlen⟩
    let wire := n+2+j
    have hb : ∀ i∈g.inputs,i < wire := hr j jlt
    have hev : ∀ w : Fin n → Bool,val C w wire=gateValue g (val C w) :=
      fun w=>val_gate C hr w j jlt
    have px : ∀ i∈frontierNext P wire g (val C x),i < n+2+j :=
      next_bound P wire g hg _ (by simpa only [wire,Nat.add_assoc] using hp) hb
    have qy : ∀ i∈frontierNext Q wire g (val C y),i < n+2+j :=
      next_bound Q wire g hg _ (by simpa only [wire,Nat.add_assoc] using hq) hb
    obtain ⟨S,T,hS,hT,hcard⟩ := ih (by omega) (frontierNext P wire g (val C x))
      (frontierNext Q wire g (val C y)) px qy
    refine ⟨S,T,next_cert C P x S wire g hg hev hS,next_cert C Q y T wire g hg hev hT,?_⟩
    have hn := next_card P Q wire g hg (val C x) (val C y) (hev x) (hev y)
    rw [prefixCost_succ C j jlt]
    change (rawSigned S x∪rawSigned T y).card ≤ prefixCost C j+binaryCost g+_
    omega

end Lib1577Sweep

namespace Lib1577Sweep
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Lib1577Eval

theorem labelEmb_injective {N : Nat} :
    Function.Injective (fun z : Fin N × Bool=>(z.1.val,z.2)) := by
  intro a b h
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun z : Nat × Bool=>z.1) h
  · exact congrArg (fun z : Nat × Bool=>z.2) h

theorem signed_image {N : Nat} (P : Finset (Fin N)) (v : Nat → Bool) :
    signed (P.image Fin.val) v =
      (P.image (fun i=>(i,v i.val))).image (fun z : Fin N × Bool=>(z.1.val,z.2)) := by
  simp only [signed,Finset.image_image]
  rfl

theorem signed_lift_card {N : Nat} (P Q : Finset (Fin N)) (v u : Nat → Bool) :
    (signed (P.image Fin.val) v∪signed (Q.image Fin.val) u).card =
      (P.image (fun i=>(i,v i.val))∪Q.image (fun i=>(i,u i.val))).card := by
  rw [signed_image,signed_image,←Finset.image_union]
  apply Finset.card_image_iff.mpr
  intro a ha b hb h
  exact labelEmb_injective h

theorem certificates (n : Nat) (C : Circuit) (hf : FanInTwo C) (hr : ReadsBack (n+2) C)
    (P Q : Finset (Fin (n+2+C.size))) (x y : Fin n → Bool) :
    ∃ S T : Finset (Fin n),
      (∀ w : Fin n → Bool,(∀ i∈S,w i=x i) → ∀ r∈P,val C w r.val=val C x r.val) ∧
      (∀ w : Fin n → Bool,(∀ i∈T,w i=y i) → ∀ r∈Q,val C w r.val=val C y r.val) ∧
      (S.image (fun i=>(i,x i))∪T.image (fun i=>(i,y i))).card ≤ cost C.gates+
        (P.image (fun i=>(i,val C x i.val))∪Q.image (fun i=>(i,val C y i.val))).card := by
  classical
  have hp : ∀ i∈P.image Fin.val,i < n+2+C.size := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    exact r.isLt
  have hq : ∀ i∈Q.image Fin.val,i < n+2+C.size := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hi
    exact r.isLt
  obtain ⟨S,T,hS,hT,hcard⟩ := sweep C hf hr x y C.size le_rfl
    (P.image Fin.val) (Q.image Fin.val) hp hq
  refine ⟨S,T,?_,?_,?_⟩
  · intro w hw r hr
    exact hS w hw r.val (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
  · intro w hw r hr
    exact hT w hw r.val (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
  · rw [prefixCost_full,signed_lift_card] at hcard
    exact hcard

end Lib1577Sweep

end PEqualNP.Outside.L_lib_1577_aux

open PEqualNP.Outside.L_lib_1577_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_1577 :
  ∀ (n : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit),
    PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+2) C →
    ∀ (P Q : Finset (Fin (n+2+C.size))) (x y : Fin n → Bool),
      let val := fun (r : Fin (n+2+C.size)) (z : Fin n → Bool) =>
        (C.wires (List.ofFn z ++ [false,true])).getD r.val false
      let cert := fun (R : Finset (Fin (n+2+C.size))) (z : Fin n → Bool)
          (S : Finset (Fin n)) =>
        ∀ w : Fin n → Bool, (∀ i ∈ S, w i = z i) → ∀ r ∈ R, val r w = val r z
      let binary := (C.gates.filter (fun g => @decide
        ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) (Classical.propDecidable _))).length
      ∃ S T : Finset (Fin n), cert P x S ∧ cert Q y T ∧
        ((S.image (fun i => (i,x i))) ∪ (T.image (fun i => (i,y i)))).card ≤
          binary + ((P.image (fun i => (i,val i x))) ∪ (Q.image (fun i => (i,val i y)))).card := by
  intro n C hf hr P Q x y
  dsimp only
  exact Lib1577Sweep.certificates n C hf hr P Q x y
