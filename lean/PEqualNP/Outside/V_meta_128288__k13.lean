import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128288__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero : Sig:=0
def one : Sig:=BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop:=a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop:=d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem hh8 {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a:=by
  rcases hh8 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hh80 {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases hh8 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S=>S = {target} ∧ proper target
  | k + 1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma hh42 {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hh4b {u target k S} (h : Live u target k S) : S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i : Row) (a : Sig) : Bool:=a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i,bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig:=if u && bit 0 a then neg a else a
theorem hh85 (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh78 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh79 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact hh78 h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem hh24 (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh86 (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,hh24,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute : List Gate → List Sig → List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def hha (w : List Sig) (v : Sig) : Prop:=v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop:=hha w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero:=by decide
private lemma hh2f {w : List Sig} {a : Sig} (h : hha w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : hha w a) (hb : hha w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    hha w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz : hha w zero:=Or.inr (fun h=>h.1 rfl)
  have ro : hha w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases hh2f ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases hh2f hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases hh8 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem hh44 (a : Sig) : nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem hh68 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh85] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh86 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh44 a,hh44 b⟩)
theorem hh21 {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh79 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none=>exact hh21 (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v : Sig) : prime d v (if d then zero else one) = v:=by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh24,bit_one,Bool.and_true]; simp only [ite_true,hh24,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (hh21 (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact hh68 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh21 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh69 {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : hha w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=hh42 h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs,isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : hha (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=hh69 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [hh24]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh24]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma hh5f (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type):=R → Bool
def inv {R} (a : Wire R) : Wire R:=fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a = fun _=>b
noncomputable def cost {R} (a : Wire R) : Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat:=(xs.map cost).sum
def hh3 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,hh3 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ hh3 u bank a ∧
      hh3 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : hh3 u bank a) (hb : hh3 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : hh3 u bank a)
      (hb : hh3 u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h; exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α):=if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem hh2b {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh66 {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh18 {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh18 h,hh18⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh17 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh3 u bank a) : hh3 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh18 h))
  · exact Or.inl h
theorem hh51 {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh53 {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : hh3 u bank a) (hb : hh3 u bank b) : hh3 u bank (combine op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [combine,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [combine,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.or_true]⟩)
theorem hhf {R u} {bank v} (w : Wire R) (h : hh3 u bank v) : hh3 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh74 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh3 u bank a) (hb : hh3 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh3 u next (combine op a b) ∧
      (∀ v,hh3 u bank v → hh3 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,hh53 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,hh51 op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h=>c (Or.inl h)
    have cb : ¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhf _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh52 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh3 u bank a) (hb : hh3 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh3 u bank x ∧ hh3 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh17 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh17 hu ha,hb,cost_inv a,rfl⟩
theorem hh6d {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh3 u bank a) (hb : hh3 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh3 u next (comb d a b) ∧
      (∀ v,hh3 u bank v → hh3 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,← cx,← cy]
  exact hh74 roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh41 {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh3 u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh6d roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh66 a (kept kb b rest) ka
    have hlen' := hh66 b rest kb
    rw [hh2b] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh2b,hh2b]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh13 (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh22 (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh13 (observe v) ⟨j,hj⟩
theorem hh58 (f : Wire Row) : observe (table f) = f:=by funext r; exact hh13 f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma hh1c (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2)),
           fun hj=>if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun ha=>ha ▸ aa) (fun h=>h.2.2),
           fun hj=>if ha : j = a then Or.inl ha else Or.inr ⟨fun hb=>bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h=>h.elim (fun hb=>hb ▸ bb) (fun h=>h.2.2),
           fun hj=>if hb : j = b then Or.inl hb else Or.inr ⟨hb,fun ha=>aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩=>hj,fun hj=>⟨fun hb=>bb (hb ▸ hj),fun ha=>aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar : a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am : a ∉ mid:=by
      cases h : kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht : tail.toFinset = U:=by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact hh1c a b U
    have hf : bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem hh88 (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← hh22 (neg (table f)),obs_neg,hh58]
theorem hh71 (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh13,hh24,hh13,hh13]; cases d <;> rfl
theorem hh1d {u} {bank : List (Wire Row)} {a} (h : hh3 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh21
    cases b
    · exact Or.inl (bit_ext fun i=>(hh13 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh13 _ i).trans (bit_one i).symm)
  · have:=hh88 a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem hh4d {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,hh71] at sub
    have rep:=hh68 d (hh1d ha) (hh1d hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh69 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def hhc (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all hhc = true) : w.map (nrm u) = w:=by
  have e : w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [hhc,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem hh7a {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (h : Reach u (roots.map observe) p bank) (hit : hh3 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1d hit
  rw [hh22] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [hhc,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh4d h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh22,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh14 {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem hh3a {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=hh14 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh2c {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases hh8 hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [ite_true,Bool.and_eq_true,Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a,Finset.mem_insert_self ..,hp.1,hn⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a,Finset.mem_insert_self ..,hp,hn.1⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp,hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → hh3 u bank (observe T) → L ≤ p
def hh6 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def hh48 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem hh37 {u roots T L} (hp : proper T) (nT : hhc T = true) (nR : roots.all hhc = true)
    (essential : ∀ a ∈ roots,hh48 T roots a)
    (noRun : hh6 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh7a hp nT nR h ha
  have he : roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact hh3a run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem hh19 {v : Sig} (hv : proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr : Repr false [] v:=by
    apply hh21
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig:=BitVec.ofNat 64 a
def full : Nat:=18446744073709551615
def tbF (w p : Nat) : Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0=>12297829382473034410
  | 1=>14757395258967641292
  | 2=>17361641481138401520
  | 3=>18374966859414961920
  | 4=>18446462603027742720
  | _=>18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false:=by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem hh27 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b):=by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0:=by omega
      have h1 : o ≠ 1:=by omega
      have h2 : o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W full = one:=by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig:=R.map fun i=>W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop:=Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ hhc (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all hhc = true ∧
  (∀ a ∈ rootsW R,hh48 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh23 {T R E} (h : baseOK T R E = true) : BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ rootsW R,hh48 (W T) (rootsW R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [bit_W,bit_W]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [hhc,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [hhc,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=hh23 hB
  exact hh37 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh62 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh7f {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      hh6 u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    hh6 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=hh42 tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,hh62 (hn.erase _) b,hh62 hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact hh1c a b U
    have rn : rest.Nodup:=(hn.erase _).erase _
    have ar : a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest:=by cases hkb : kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=hh4b tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u || Nat.blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem hh35 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem hh54 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem hh76 {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh63 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [hh35,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,hh54]
def nth : List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α},nth l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hh7d {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh73 (u T k) : LevelN u T k []:=fun _ h=>by cases h
theorem hh4f {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma hh10 {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem hh4 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh5 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh59 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh5 rows) = kept k (hh5 rows a) (ws.map (hh5 rows)):=by cases k <;> rfl
theorem hh30 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh5 rows (comb d a b) = comb d (hh5 rows a) (hh5 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh60 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh5 rows goal) s (ws.map (hh5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh30] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh40 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh5 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh5 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh3 u bs (hh5 rows goal) → L ≤ q) :
    L + mass (ws.map (hh5 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh60 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh31 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh3 u (roots.map observe) (hh5 f (observe a))) ∧
    ¬Constant (hh5 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh3 u bank (hh5 f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=hh5 f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,hh3 u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _=>false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) : RF f d = fun _=>true:=by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : hh3 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh17 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh3 u bank (RF f a)) (hb : hh3 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh3 u next (RF f (nb o a b)) ∧ ∀ v,hh3 u bank v → hh3 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh30]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhf _ (hP v hv),?_,fun v hv=>hhf _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh3 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh84 {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>hhf _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def cutNorm (u : Bool) (d v : Nat) : Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  P.contains (cutNorm u d m)
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat:=bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    hh3 u bank (RF f v):=by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm : cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=hh17 hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem hh34 {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,hh3 u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=hh34 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=hh34 dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,hh2b]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh65 {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (hh5 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh5 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh3 u bank (hh5 f (observe (W T))) → c.2.1 ≤ p
theorem hh7e {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=hh34 dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh3 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh3 u bank v → hh3 u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh5 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh3 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=hh40 f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,hh2b] at bound
    have m1:=hh65 dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh65 dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem hh5e {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP : PS u f bank P) : PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  split
  · rename_i hn
    rw [rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact hh17 hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,hh31 u R T s)
    (hC : C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi : q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=hh84 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh5e dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem hhe (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=hh13 _ _
theorem hh7b (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhe,bit_bin]
theorem hh7c (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhe,hhe,hr] at he
  exact he
theorem hh3b (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhe f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhe f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh6e {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh7c f onto
  obtain ⟨fz,fo⟩:=hh3b f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh7b] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM : Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM : Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM : Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def hh6c (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh3c : ∀ (i : Fin 5) (r : Row),hh6c i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh6c; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,hhe,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))):=by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (hh3c ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat:=l.foldl (fun v i=>swapN i v) v
theorem hh67 : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=hh67 l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhe,hhe,(hh3c ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh77 {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : hh6 u (W T) k ((s.map (permN l)).map W).toFinset) : hh6 u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : hh6 u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      hh6 u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : hh6 u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i):=fun r=>⟨sig i r,(hh3c ⟨i,hi⟩ r).2⟩
      have r2:=hh6e run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T = true → bit n T = false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n,owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig):={o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop:=H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n,bit p T = true → bit n T = false → ∃ v,H.owns v p n:=H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false:=H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w:=H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T):=by
  refine ⟨⟨fun v p n=>v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn; exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩; exact ⟨Finset.mem_singleton_self _,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩; exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T):=by
  classical
  let z:=bin d a b
  let own : Sig → Row → Row → Prop:=fun v p n=>(v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row),(if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U:=by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩:=H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩:=H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true,Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hp.1,hna⟩
        · rw [hna] at hn; simp only [Bool.true_and,Bool.true_eq_false,ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true,ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.elim False.elim id,hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hpa,hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d = 0
      · simp only [h,ite_true] at e2 ⊢; exact e2
      · simp only [h,ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T):=by
  induction k generalizing S with
  | zero=>obtain ⟨rfl,_⟩:=run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩:=run
    have fresh : bin d a b ∉ U:=fun h=>hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li:=hh4b tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1:=Finset.card_insert_le a (insert b U)
    have le2:=Finset.card_insert_le b U
    have ha : a ∉ U:=by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U:=by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1:=by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩:=ih tail eq
    have d01 : d = 0 ∨ d = 1:=by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a,[]=>(true,a)
  | a,w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false,0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1:=kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2:=kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩:=h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩:=H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩:=H.valid hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem hh1b (p : Nat) : (Nat.pow 2 p).testBit p = true:=by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem hh2d {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false:=by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not,Ne.symm h,not_false_eq_true]
theorem hh1a (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem hh50 {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)):=by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,hh1b] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,hh1b] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and,Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p:=by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land,tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp,hh1b]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq,hh2d hip]; rfl
        · rw [hh2d hip,hh2d hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,hh1b,Bool.or_true,Bool.true_and,hh2d hpq.symm] at e
    exact Bool.noConfusion e
theorem hh64 {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws,(Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws):=by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _=>rfl,fun _ hw=>False.elim (by cases hw),Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false:=Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1,ih2,ih3⟩:=ih a h
      refine ⟨ih1,fun x hx hcx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc,↓reduceIte] at h ⊢
      have hw0 : w ≠ 0:=by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e:=Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e:=Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0,Bool.false_eq_true,↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw,Bool.false_eq_true,↓reduceIte] at h
        · simp only [haw,↓reduceIte] at h ⊢
          have eaw : a = w:=Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1,ih2,ih3⟩:=ih a h
          refine ⟨ih1,fun x hx hcx => ?_,?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0=>by rw [h0,Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0,↓reduceIte] at h ⊢
        have ea0 : a = 0:=Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1,ih2,_⟩:=ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w:=ih1 hw0
        refine ⟨fun ha=>absurd ea0 ha,fun x hx hcx => ?_,Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem hh25 {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l,Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨hp,hn⟩,fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [hh50 hpn,hwp,hwn]; rfl),Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : hh6 false (W T) k (l.map W).toFinset:=by
  intro k' hk run
  have lb:=hh4b run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩:=kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hq1⟩,hp1⟩,hq2⟩,hp2⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩:=hT
  have ne_T : ∀ x y,T.testBit x = true → T.testBit y = false → x ≠ y:=fun x y hx hy e=>by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1:=ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1:=ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1:=ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1:=ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1:=ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1,hrest⟩:=h
  obtain ⟨_,cov1,mem1_r⟩:=hh64 (hh1a q.1) (hh1a q.2.2.2.1) l 0 hr1
  have ho1:=hh25 hp hq1 pq1 l (fun w hw hc=>cov1 w hw (Or.inl hc))
  have ho2:=hh25 hp1 hn p1n l (fun w hw hc=>cov1 w hw (Or.inr hc))
  obtain ⟨_,_,o1⟩:=only_own H ho1 t1 t5
  obtain ⟨_,_,o2⟩:=only_own H ho2 t2 t4
  have own:=H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64:=by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at hrest
    obtain ⟨hr2,hneq⟩:=hrest
    obtain ⟨_,cov2,mem2_r⟩:=hh64 (hh1a q.1) (hh1a q.2.2.2.2.2) l 0 hr2
    have ho3:=hh25 hp hq2 pq2 l (fun w hw hc=>cov2 w hw (Or.inl hc))
    have ho4:=hh25 hp2 hn p2n l (fun w hw hc=>cov2 w hw (Or.inr hc))
    obtain ⟨_,_,o3⟩:=only_own H ho3 t1 t6
    obtain ⟨_,_,o4⟩:=only_own H ho4 t3 t4
    have ee:=H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64:=by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have:=W_inj r1_lt r2_lt ee
    rw [this,Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc,Bool.cond_true,Bool.not_eq_true',hh50 pn] at hrest
    have v:=(H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at hrest
    exact Bool.noConfusion hrest
theorem hh28 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2:=by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem hh49 (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=hh28 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh26 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh15 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=hh49 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem hh46 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem hh5b {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem hh47 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← hh5b hv]
  rw [hh15,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem hh11 {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq : m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt,decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem hh38 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=hh38 N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem hh39 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1 : N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact hh39 N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh27]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,packU,tb_lor,hh27]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge : i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem hh2e (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh2e w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh27]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem hh45 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,hh27]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact hh45 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem hh4a {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    hh6 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=hh11 hlt hne
  have hQpos : 0 < Q.length:=by
    by_contra hq0
    have he0 : Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi : i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length:=Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=hh2c run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh14 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α : Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs : List α) : Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid : Nat) (left right : Index α) : Index α := .node (.inr mid) left right
def hh2a : Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh2a fuel mid (xs.take mid)) (hh2a fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α:=hh2a 16 l.length l
def get16 : Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem hh1f {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
    x ∈ Index.flatten tree:=by
  induction tree generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact nth_mem h
    | inr mid =>
      simp only [get16] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
theorem hh4c (xs : List α) (fuel n : Nat) : Index.flatten (hh2a fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [hh2a]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
theorem hh82 {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l :=
  hh4c l 16 l.length ▸ hh1f h
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV:=t.1
def Tabs.kws (t : Tabs) : List KwD:=t.2.1
def Tabs.perms (t : Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t : Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat:=t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c=>cutEval u k rest a b z ka kb c
    | none=>false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q=>kwFast (kidRaw rest a b z ka kb) q
      | none=>false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (permN l w) s))
    | _,_=>false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | []=>none
def hhb (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none=>none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none=>none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else hhb true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else hhb false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def hh29 (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh29 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def hh5a (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : hh5a T t = true) : TabsP u R T t:=by
  simp only [hh5a,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hh75 {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ s ∈ next,hh6 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    hh6 u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none=>rw [hp1,hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
            cases hel : l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0 : l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l,j < 5:=by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← hh35]
          apply hh77 l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup:=by
            have hgen : ∀ kr : List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil=>intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,hh67 l hlt5 he⟩
            exact hgen _ (hh63 nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (hnx ▸ hh1f hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu,ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none=>rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← hh35]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (hh82 hg)
          have hqok : kwOK T q = true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1:=by
            rw [hh54]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (hh63 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh7e (ht.1 q (hct ▸ hh1f hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem hh55 (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem hh9 {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem hh12 {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N):=packU_lt N w P
  have hvw : vw < 2 ^ (M * N):=hh38 N M (packVraw w (Q.map (Nat.pow 2))) (hh2e w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact hh46
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [hh39 N M (packVraw w (Q.map (Nat.pow 2))) (hh2e w Q) i j hi hj,hh45 w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,hh47 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem hh6b (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh55 u P Q
  | x :: xs,hxs=>by
    have ih:=hh6b u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=hh12 (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact hh9 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using hh9 hx ih
theorem hh56 {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ hh46
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,hh47 hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hh75 ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact hh4a ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem hh5c {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : hhb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    hh6 u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk : opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases hh76 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold hhb at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem hh6f {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    hh6 u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    hh5c ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (hh12 ha) (hh12 hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=hh56 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=hh10 hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=hh56 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else hhb true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh26 ua ub _ ha.1) (@hh26 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh15,hh15,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh26 ub ua _ hb.1) (@hh26 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh15,hh15,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=hh6b u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=hh9 hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=hh9 (hh12 hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    hh6 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=hh23 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh7d ha
    have lt:=(asc_ok ha).2
    have hTm : W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply hh7f ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac : a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc : xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (hh55 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        hh6 u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact hh6f ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hh80 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh36 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hh29 u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh29 at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact hh36 hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : Index CutV) (kwms : Index KwM) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem hh2 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem hh3f {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : (Index.flatten nx) = next)
    (h : hh29 u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact hh36 hB ht ecuts hnx hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat:=if T.testBit 0 then T ^^^ full else T
def hh7 : List Sig:=rootsW [0,1,2,3,4,5]
def sample (r : Row) (i : Fin 6) : Bool:=bit r (hh7.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6=>hh7.getD i.val zero) = hh7:=rfl
theorem sampled (r : Row) : List.ofFn (sample r) = hh7.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6=>(p : Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k : Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem hh6a (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh87 (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (hh6a r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh87]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh5f _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh61 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh6a]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0 : a0 ≤ 1:=by cases b0 <;> decide
  have c1 : a1 ≤ 1:=by cases b1 <;> decide
  have c2 : a2 ≤ 1:=by cases b2 <;> decide
  have c3 : a3 ≤ 1:=by cases b3 <;> decide
  have c4 : a4 ≤ 1:=by cases b4 <;> decide
  have c5 : a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem hh70 (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh61]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh72 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh70 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh23 hB
  have goalEq : (execute C.gates hh7).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp:=by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu : u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr : full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates hh7) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates hh7 legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold hh7 at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = hh7.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact hh3a run hh7 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k hh7.toFinset:=by
  intro k small run
  have nd : hh7.Nodup:=(hh23 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh41 (hh19 (hh23 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh81 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh16 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact hh81 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma hh3e (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma hh33 (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma hh32 (p q : Nat) (hle : p &&& q = p) :
    ∀ i,(List.ofFn fun j : Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6 : i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma hh57 {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma hh20 (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true:=by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma hh5d (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem hh3d {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0,1,2,3,4,5] E = true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01 : p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot:=by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1:=by omega
    let x:=fun p : Nat=>List.ofFn fun i : Fin 6=>p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,isNot g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        hh16 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh32 p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=hh3e C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not:=by cases hgo : g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w : List Bool) (q : Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p : Nat=>pre.foldl stepW (x p)
      let gval:=fun p : Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        hh16 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh32 p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh16 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh32 p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh16 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh32 p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [hh33,hh33]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [hh33,hh33]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false:=by
          by_contra hv2t
          have h2t : gval p2 = true:=by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=hh20 g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false:=by
          by_contra hv3t
          have h3t : gval p3 = true:=by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=hh20 g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=hh57 l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply hh16 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=hh20 g hgop hpre01 hv1
        have hstep01:=hh57 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh16 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=hh5d C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def hh83 (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i : Nat) : Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def hh43 (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : hh43 R T R' G d vs m fl = true) : hh31 true R T (d,k,vs,fl):=by
  have bp:=hh23 b
  simp only [hh43,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f : Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,hh3 true ((rootsW R').map observe) (hh5 f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc : Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad; cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av : hh3 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : hh5 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact hh17 rfl av
  have e : hh5 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [bit_W]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (bit_W _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (mapRow m r.val) = !(bit r (W G))
      rw [bit_W,← hr,Bool.not_not]
  refine ⟨⟨f,rootsW R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact hh19 bp.2.2.2.2.2
    · intro hc
      apply hh19 bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact hh18 hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change hh3 true bank (inv (observe (W G))) at ha
      have hh:=hh17 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
abbrev IL := @Index.leaf
abbrev IB := @Index.branch
def U (b n : Nat) (ws : List Nat) : List Nat:=hh83 b n ws
def hh1e (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=hh1e w
    let d:=hh1e (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,hh1e (Nat.div w 65536)]
      | _=>[a,d,hh1e (Nat.div w 65536),hh1e (Nat.div w 16777216)])
def wireRows (dict : Index Nat) (bound : Nat) : List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x bound then wireRows dict bound xs ((get16 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict : Index Nat) (bound : Nat) (ws : List Nat) : List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=hh73 true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=hh4f hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh29 true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  hh3f hs hc hp hn hx h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value : Nat) : Code := .node (some value) .nil .nil
abbrev J (left right : Code) : Code := .node none left right
def readCode : Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def hh4e (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: hh4e tree escape b fuel (Nat.div rest b)
      else v :: hh4e tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (hh4e tree escape b 512)
def G (base : Nat) (pairs : Index (Nat × Nat)) (tokens : List Nat) : List Nat :=
  tokens.flatMap fun h =>
    if Nat.blt h base then [h]
    else match get16 pairs (Nat.sub h base) with
      | some (a,b)=>[a,b]
      | none=>[]
abbrev hh0 R T (ss : List SliceD) := ∀ s ∈ ss,hh31 true R T s
theorem zNil {R T} : hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : hh31 true R T s) (hs : hh0 R T ss) :
    hh0 R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha : hh0 R T a) (hb : hh0 R T b) :
    hh0 R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=baseOK T R E = true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t : Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z : List SliceD) : Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem hh1 (z b) : Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd : Index Nat:=(IB 281 (IB 140 (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xf0f0c00,0xaaaaaaaa,0xaaeeaaee,0xcc00cc00,0xcccccccc,0xeeeeeeee,0xf0f0c000,0xf0f0f0f0]) (IB 4 (IL [0xffccffcc,0xffff0000,0xffffcc00,0xffffcc44]) (IL [0xffffcccc,0xffffeeaa,0xc0f0f0c0c,0xcc0000cccc,0xcccccccccc]))) (IB 9 (IB 4 (IL [0xccffffcccc,0xf0000000f0,0xf0f0f0f0f0,0x303000003030]) (IL [0x30f0f0f0f0f0,0x333000003330,0x33ff00000000,0x444400004444,0x554400005544])) (IB 4 (IL [0x888a0000888a,0xaaaa0000aaaa,0xbaba0000baba,0xbbba0000bbba]) (IL [0xcc000000cc00,0xcc440000cc44,0xcccc0000cccc,0xccee0000ccee,0xccff0000cccc])))) (IB 17 (IB 8 (IL [0xddcc0000ddcc,0xeeaa0000eeaa,0xeeee0000eeee,0xf0000000f000,0xf0f00000f0f0,0xfccc0000fccc,0xfcfc0000fcfc,0xfefe0000fefe]) (IB 4 (IL [0xffc00000ffc0,0xffcc0000cccc,0xffcc0000ffcc,0xffee0000ffee]) (IL [0xfff00000fff0,0xffff00000000,0x22002200220022,0x30003000300030,0x300030f0f0f0f0]))) (IB 9 (IB 4 (IL [0x32003200320032,0x88008800880088,0xaa008800aa0088,0xaa00aa00aa00aa]) (IL [0xaa00aa00ee00ee,0xaa00aa00fa00fa,0xaaccee00aaccee,0xae00ae00ae00ae,0xba00ba00ba00ba])) (IB 4 (IL [0xcc00cc00cc00cc,0xcc00cc00cccccc,0xcc00cc00fc00fc,0xcc00ccc0ccc0cc]) (IL [0xcc00cccccccccc,0xcc00ccffccffcc,0xcc44cc00cc44cc,0xccf0fc00ccf0fc,0xee00ee00ee00ee]))))) (IB 35 (IB 17 (IB 8 (IL [0xf000f000f000f0,0xf000f0f0f0f0f0,0xf050f000f050f0,0xf0f0f000f0f0f0,0xf800f800f800f8,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xfe00fe00fe00fe]) (IB 4 (IL [0xff000000ff0000,0xff008800ff0088,0xff00aa00ff00aa,0xff00cc00ff00cc]) (IL [0xff00ccffffcccc,0xff00ee00ff00ee,0xff00f000ff00f0,0xff00ff00000000,0xff00ff00cc00cc]))) (IB 9 (IB 4 (IL [0xff00ff00ff0000,0xffccff0000cccc,0x2aa02aa02aa02aa,0x300030003000300]) (IL [0x3cc03cc03cc03cc,0x500050005000500,0x808080808080808,0xa0a0a0a0a0a0a0a,0xa8a0a8a0a8a0a8a])) (IB 4 (IL [0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xb0a0b0a0b0a0b0a,0xc0c0c0c0c0c0c0c]) (IL [0xc0c0ccc0c0c0ccc,0xccc0c8c0ccc0c8c,0xccc0ccc0ccc0ccc,0xd0c0d0c0d0c0d0c,0xe0a0e0a0e0a0e0a])))) (IB 17 (IB 8 (IL [0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf020f020f020f02,0xf080f080f080f08,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f000a0f0f000a]) (IB 4 (IL [0xf0f0a0a0f0f0a0a,0xf0f0c000f0f0c00,0xf0f0c0c0f0f0c0c,0xfaa0faa0faa0faa]) (IL [0xff00ff00ff00ff0,0xfff0aaa0fff0aaa,0x1010101010101010,0x1030103010301030,0x10ba10ba10ba10ba]))) (IB 9 (IB 4 (IL [0x10fe10fe10fe10fe,0x1100110011001100,0x1110111011101110,0x11aa11aa11aa11aa]) (IL [0x11ee11ee11ee11ee,0x2222222222222222,0x22aa22aa22aa22aa,0x22aa22aa32fa32fa,0x22ee22ee22ee22ee])) (IB 4 (IL [0x22f222f222f222f2,0x2300230023002300,0x2322232223222322,0x23dc23dc23dc23dc]) (IL [0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa,0x2f222f222f222f22,0x3000300030003000,0x3010301030103010])))))) (IB 70 (IB 35 (IB 17 (IB 8 (IL [0x3030303030303030,0x30303030f0f0f0f0,0x3030333030303330,0x3032303230323032,0x30ba30ba30ba30ba,0x30f030f0f0f0f0f0,0x30fe30fe30fe30fe,0x3200320032003200]) (IB 4 (IL [0x3230323032303230,0x3232323232323232,0x3272327232723272,0x32fa32fa32fa32fa]) (IL [0x3300330033003300,0x33003300ff00ff00,0x3302330233023302,0x3322332233223322,0x3330333033303330]))) (IB 9 (IB 4 (IL [0x3330bbba3330bbba,0x3332333233323332,0x3333222233332222,0x3333303033333030]) (IL [0x3333330033333300,0x3333333033333330,0x3333333300000000,0x3366336633663366,0x33aa33aa33aa33aa])) (IB 4 (IL [0x33ff000033ff0000,0x33ff00ccffffcccc,0x33ff33ff00000000,0x33ff33ff00cc00cc]) (IL [0x3b0a3b0a3b0a3b0a,0x3f003f003f003f00,0x3f2a3f2a3f2a3f2a,0x3f3f2a2a3f3f2a2a,0x4400440044004400])))) (IB 17 (IB 8 (IL [0x44004400cc00cc00,0x4444444400440044,0x4444444444444444,0x4444444455445544,0x44444444cccccccc,0x44444444eeeeeeee,0x44444444ff44ff44,0x44444444ffeeffee]) (IB 4 (IL [0x4444554444445544,0x4444ff444444ff44,0x44cc44cc44cc44cc,0x44ee44ee44ee44ee]) (IL [0x44ff44ee44ff44ee,0x4500450045004500,0x4e4e4e4e4e4e4e4e,0x50504000f0f0c000,0x5050505050505050]))) (IB 9 (IB 4 (IL [0x50505050f0f0f0f0,0x5454545454545454,0x5500550055005500,0x55005500ff00ff00]) (IL [0x5540554055405540,0x5544554455445544,0x55445544ffccffcc,0x5550555055505550,0x5554555455545554])) (IB 4 (IL [0x555544000f0f0c00,0x5555440055554400,0x55554400ffffcc00,0x5555444455554444]) (IL [0x55554444ffffcccc,0x5555550055555500,0x55555500ffffff00,0x5555554455555544,0x55555544ffffffcc]))))) (IB 35 (IB 17 (IB 8 (IL [0x5555555500000000,0x5555555544444444,0x5555555555550000,0x55aa55aa55aa55aa,0x55cc55cc55cc55cc,0x55ff44cc55ff44cc,0x55ff44ee55ff44ee,0x5f005f005f005f00]) (IB 4 (IL [0x66ee66ee66ee66ee,0x7070707070707070,0x7272727272727272,0x7676767676767676]) (IL [0x7700770077007700,0x7722772277227722,0x7766776677667766,0x7770777077707770,0x77ee77ee77ee77ee]))) (IB 9 (IB 4 (IL [0x77ff440077ff4400,0x77ff44cc77ff44cc,0x8080808080808080,0x8800880088008800]) (IL [0x8888888888888888,0x88888888c8c8c8c8,0x88888888cc88cc88,0x888888aa888888aa,0x8888ff888888ff88])) (IB 4 (IL [0x888a888a888a888a,0x88aa88aa88aa88aa,0x88aa88aac8fac8fa,0x88cc88cc00cc00cc]) (IL [0x88cc88cc88cc88cc,0x88f888f888f888f8,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0x8f008f008f008f00])))) (IB 18 (IB 9 (IB 4 (IL [0x8f888f888f888f88,0x9898989898989898,0x9988998899889988,0xa0a0a0a0a0a0a0a0]) (IL [0xa0eca0eca0eca0ec,0xa0f0a0f0a0f0a0f0,0xa2a2a2a2a2a2a2a2,0xa8a8a8a8a8a8a8a8,0xa8fca8fca8fca8fc])) (IB 4 (IL [0xaa00aa00aa00aa00,0xaa00aa22aa00aa22,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22]) (IL [0xaa80aa80aa80aa80,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaa8aaa8aaa8aaa8,0xaaaa0a0aaaaa0a0a]))) (IB 9 (IB 4 (IL [0xaaaa8800aaaa8800,0xaaaa8888aaaa8888,0xaaaaaa2200002222,0xaaaaaaaa00000000]) (IL [0xaaaaaaaa000022aa,0xaaaaaaaa00220022,0xaaaaaaaa00aa00aa,0xaaaaaaaa22aa22aa,0xaaaaaaaaaaaaaaaa])) (IB 4 (IL [0xaaaaaaaaeeaaeeaa,0xaaaaaaaaeeeeeeee,0xaaaaaaaaf0f0e2aa,0xaaaaaaaaf0f0f0f0]) (IL [0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa,0xaaaaaaaaffeeffee,0xaaaaaaaaffffeeaa,0xaaaaeeee0000cccc]))))))) (IB 141 (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xaaaaeeeeaaaaeeee,0xaaaaffaaaaaaffaa,0xaaeeaaee00cc00cc,0xaaeeaaee00ee00ee,0xaaeeaaeeaaeeaaee,0xaaeeaaeeeeeeeeee,0xaaeeaaeefafefafe,0xaafeaafeaafeaafe]) (IB 4 (IL [0xaaff88cc00ff00cc,0xaaff88ccaaff88cc,0xaaffaaee00000000,0xaaffaaee00ff00cc]) (IL [0xaaffaaeeaaffaaee,0xaaffaaeeffffeeee,0xaaffaaff88cc88cc,0xaaffaaffaaeeaaee,0xab00ab00ab00ab00]))) (IB 9 (IB 4 (IL [0xab54ab54ab54ab54,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae,0xaf8caf8caf8caf8c]) (IL [0xafaaafaaafaaafaa,0xafaeafaeafaeafae,0xb0b0b0b0b0b0b0b0,0xba00ba00ba00ba00,0xba30ba30ba30ba30])) (IB 4 (IL [0xbabababababababa,0xbb00bb00bb00bb00,0xbb88bb88bb88bb88,0xbbaabbaabbaabbaa]) (IL [0xbbb0bbb0bbb0bbb0,0xbbbabbbabbbabbba,0xbbbbbbaabbbbbbaa,0xc000c000f0f0f0f0,0xc0c0c0c0c0c0c0c0])))) (IB 17 (IB 8 (IL [0xc0c0c0c0f0f0f0f0,0xc0f0c0f0c0f0c0f0,0xc4c4c4c4c4c4c4c4,0xc8c8c8c8c8c8c8c8,0xcc00cc0000000000,0xcc00cc00cc00cc00,0xcc00cc00ccc0ccc0,0xcc00cc00cccccccc]) (IB 4 (IL [0xcc00cc00f0f0f0f0,0xcc00cc00fcf0fcf0,0xcc00cc00ff00ff00,0xcc00cc44cc00cc44]) (IL [0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88,0xccc0ccc0ccc0ccc0,0xcccc00cccccc00cc]))) (IB 9 (IB 4 (IL [0xcccc0c0ccccc0c0c,0xcccc8888cccc8888,0xccccc0c0ccccc0c0,0xcccccc00cccccc00]) (IL [0xcccccc00ffffff00,0xcccccccc00000000,0xcccccccc000000cc,0xcccccccc00440044,0xcccccccc00cc00cc])) (IB 4 (IL [0xcccccccc0c0c0c0c,0xcccccccc44444444,0xcccccccccc00cc00,0xcccccccccccc0000]) (IL [0xcccccccccccccccc,0xccccccccfcfcfcfc,0xccccccccffccffcc,0xccccfcfcccccfcfc,0xccccffcc0000ff00]))))) (IB 35 (IB 17 (IB 8 (IL [0xccccffccccccffcc,0xcccf888acccf888a,0xcceecceecceeccee,0xccfcccfcccfcccfc,0xccfeccfeccfeccfe,0xccff88aaccff88aa,0xccffc0f0ccffc0f0,0xccffccffcccccccc]) (IB 4 (IL [0xcd00cd00cd00cd00,0xcececececececece,0xcfcccfcccfcccfcc,0xcfcf8a8acfcf8a8a]) (IL [0xdc00dc00dc00dc00,0xdcdcdcdcdcdcdcdc,0xdd00dd00dd00dd00,0xddccddccddccddcc,0xdddddd00dddddd00]))) (IB 9 (IB 4 (IL [0xe0eee0eee0eee0ee,0xeaeaeaeaeaeaeaea,0xecececececececec,0xee00ee00ee00ee00]) (IL [0xee0eee0eee0eee0e,0xee22ee22ee22ee22,0xeeaaeeaacc00cc00,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc])) (IB 4 (IL [0xeee0eee0eee0eee0,0xeeee00eeeeee00ee,0xeeeeee00eeeeee00,0xeeeeeeee00ee00ee]) (IL [0xeeeeeeeecccccccc,0xeeeeeeeeee00ee00,0xeeeeeeeeeeeeeeee,0xeeeeeeeeffeeffee,0xefaaefaaefaaefaa])))) (IB 18 (IB 9 (IB 4 (IL [0xefeeefeeefeeefee,0xf000a000f000a000,0xf000f000f000f000,0xf000f050f000f050]) (IL [0xf010f010f010f010,0xf030f030f030f030,0xf032f032f032f032,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0])) (IB 4 (IL [0xf0f00000f0f00000,0xf0f000f0f0f000f0,0xf0f03030f0f03030,0xf0f0a0a0f0f0a0a0]) (IL [0xf0f0c000f0f0c000,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f0f000,0xf0f0f0f0f0f0f0f0,0xf0f0fff0f0f0fff0]))) (IB 9 (IB 4 (IL [0xf0f2f0f2f0f2f0f2,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf0fef0fef0fef0fe]) (IL [0xf0ffa0aaf0ffa0aa,0xf2f2f2f2f2f2f2f2,0xf3a2f3a2f3a2f3a2,0xf3c0f3c0f3c0f3c0,0xf3f0f3f0f3f0f3f0])) (IB 4 (IL [0xf3f3f0f2f3f3f0f2,0xf3f3f2f2f3f3f2f2,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500]) (IL [0xf5a0f5a0f5a0f5a0,0xf5f0f5f0f5f0f5f0,0xf800f800f800f800,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00])))))) (IB 70 (IB 35 (IB 17 (IB 8 (IL [0xfa32fa32fa32fa32,0xfa50fa50fa50fa50,0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfaeafaeafaeafaea,0xfaf0faf0faf0faf0,0xfaf2faf2faf2faf2,0xfaf8faf8faf8faf8]) (IB 4 (IL [0xfafafafafafafafa,0xfafefafefafefafe,0xfc00fc00fc00fc00,0xfc30fc30fc30fc30]) (IL [0xfc54fc54fc54fc54,0xfcccfcccfcccfccc,0xfcdcfcdcfcdcfcdc,0xfcfcfc00fcfcfc00,0xfcfcfcfcfcfcfcfc]))) (IB 9 (IB 4 (IL [0xfe10fe10fe10fe10,0xfe32fe32fe32fe32,0xfeaafeaafeaafeaa,0xfeccfeccfeccfecc]) (IL [0xfef0fef0fef0fef0,0xfefafefafefafefa,0xfefcfefcfefcfefc,0xfefefefefefefefe,0xff00aa00ff00aa00])) (IB 4 (IL [0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff0000003300,0xff00ff00ff00ff00]) (IL [0xff00ffccff00ffcc,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0eff0eff0eff0e,0xff22ff22ff22ff22])))) (IB 17 (IB 8 (IL [0xff2aff2aff2aff2a,0xff32ff32ff32ff32,0xff33ff22ff33ff22,0xff44ff44ff44ff44,0xff54ff54ff54ff54,0xff80ff80ff80ff80,0xff88ff88ff88ff88,0xff8aff8aff8aff8a]) (IB 4 (IL [0xffaaffaaff00ff00,0xffaaffaaffaaffaa,0xffaaffaaffeeffee,0xffaeffaeffaeffae]) (IL [0xffbaffbaffbaffba,0xffc00000ffc00000,0xffc0ffc0ffc0ffc0,0xffc8ffc8ffc8ffc8,0xffccffcc00000000]))) (IB 9 (IB 4 (IL [0xffccffcc000033cc,0xffccffcc55445544,0xffccffcccccccccc,0xffccffcccfcccfcc]) (IL [0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff03330fff03330,0xfff0aaa0fff0aaa0,0xfff0fff0fff0fff0])) (IB 4 (IL [0xfff2fff2fff2fff2,0xfffabbbafffabbba,0xfffafffafffafffa,0xfffcfffcfffcfffc]) (IL [0xffff0000ffff0000,0xffff0000ffffcc00,0xffff0030ffff0030,0xffff00aaffff00aa,0xffff00ccffff00cc]))))) (IB 35 (IB 17 (IB 8 (IL [0xffff00ccffffcccc,0xffff00eeffff00ee,0xffff00f0ffff00f0,0xffff00feffff00fe,0xffff00ffffff0000,0xffff0e0effff0e0e,0xffff3000ffff3000,0xffff3030ffff3030]) (IB 4 (IL [0xffff3300ffff3300,0xffff3330ffff3330,0xffff4400ffff4400,0xffff4444ffff4444]) (IL [0xffff4444ffffcccc,0xffff5500ffff5500,0xffff8888ffff8888,0xffff888affff888a,0xffffaaaaffffaaaa]))) (IB 9 (IB 4 (IL [0xffffaaeeffffaaee,0xffffbabaffffbaba,0xffffbbbaffffbbba,0xffffc0c0ffffc0c0]) (IL [0xffffc0f0ffffc0f0,0xffffcc0000000000,0xffffcc000f0f0c00,0xffffcc0033ff0000,0xffffcc0055554400])) (IB 4 (IL [0xffffcc00f0f0c000,0xffffcc00ffff0000,0xffffcc00ffffcc00,0xffffcc44ffffcc44]) (IL [0xffffcccc00000000,0xffffcccc0f0f0c0c,0xffffccccf0f0c0c0,0xffffccccffff0000,0xffffccccffff0c0c])))) (IB 18 (IB 9 (IB 4 (IL [0xffffccccffffcc00,0xffffccccffffcccc,0xffffcceeffffccee,0xffffeeaa0f0f0e0a]) (IL [0xffffeeaa0f0f2eaa,0xffffeeaaffffeeaa,0xffffeeeeffffeeee,0xfffff000fffff000,0xfffff0c0fffff0c0])) (IB 4 (IL [0xfffff0f0fffff0f0,0xfffffcf0f0f0f0f0,0xfffffcfcf0f0f0f0,0xfffffcfcfffffcfc]) (IL [0xffffff0000000000,0xffffff000f0f0f00,0xffffff00f0f0f000,0xffffff00f0f0f300,0xffffff00ffff0000]))) (IB 9 (IB 4 (IL [0xffffff00ffffff00,0xffffffaaffffffaa,0xffffffccffff0000,0xffffffccffffff00]) (IL [0xffffffccffffffcc,0xfffffff0f0f0f0f0,0xfffffff0fffffff0,0xffffffff00000000,0xffffffff0f0f0c00])) (IB 4 (IL [0xffffffffaaaaaaaa,0xffffffffaaeeaaee,0xffffffffcc00cc00,0xffffffffcccccccc]) (IL [0xfffffffff0f0c000,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffffff0000,0xffffffffffffcc00]))))))))
def n0T:=0x2e2e2e2e2e2e2e2e
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (V 271) (V 346)) (J (V 402) (V 579)))
def n0d2:=F Wd 563 (Y n0w 579 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n0B q2 (by decide +kernel)
def n1T:=0x1a1a1a1a1a1a1a1a
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 3 5 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (V 271) (J (J (V 383) (V 564)) (V 563))) (J (V 402) (J (J (V 579) (J (V 140) (V 177))) (J (J (V 304) (V 315)) (J (V 346) (V 369))))))
def n1d1:=F Wd 563 (Y n1w 579 1024 [0x2ff1c])
def n1x1:=(B n1d1)
def n1d2:=F Wd 563 (Y n1w 579 1024 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 563 ((U 512 56 [0x64ab50f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0x2ce02ce02ce02ce
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (C 65536 1 2 512 [0x0]))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 6 10 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n2d3:=F Wd 563 (Y n2w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n2B q3 (by decide +kernel)
def n3T:=0x606060606060606
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 2 6 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (J (V 579) (V 94)) (J (V 271) (V 346))) (J (J (V 438) (V 563)) (J (J (V 99) (V 430)) (V 402))))
def n3d1:=F Wd 563 (Y n3w 579 1024 [0x26e9c])
def n3x1:=(B n3d1)
def n3d2:=F Wd 563 (Y n3w 579 1024 [0x27abf4])
def n3x2:=(B n3d2)
def n3d3:=F Wd 563 ((U 512 56 [0x64ab50f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n3B q3 (by decide +kernel)
def n4T:=0x1e1e1e1e1e1e1e1e
def n4R : List Nat:=[0,1,2]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 4 4 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (V 383) (J (V 271) (V 346))) (J (J (V 563) (J (V 127) (V 579))) (V 402)))
def n4d1:=F Wd 563 ((U 512 56 [0x3257f]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 563 (Y n4w 579 1024 [0x70e23e5])
def n4x2:=(B n4d2)
def n4d3:=F Wd 563 ((U 512 56 [0x64ab50f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh4 n4B q3 (by decide +kernel)
def n5T:=0x2de02de02de02de
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zNil)))))
def n5C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 4 7 9 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (V 402) (V 451)) (J (J (V 94) (V 579)) (J (V 271) (V 346))))
def n5d4:=F Wd 563 (Y n5w 579 512 [0x31d9])
def n5x4:=(B n5d4)
def n5d5:=F Wd 563 (Y n5w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 6:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n5d4.length:=by decide +kernel
  have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh4 n5B q5 (by decide +kernel)
def n6T:=0x1aa01aa01aa01aa
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n6C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 5 5 11 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n6d4:=F Wd 563 (Y n6w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh4 n6B q4 (by decide +kernel)
def n7T:=0x256025602560256
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil))
def n7C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 3 5 11 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n7d4:=F Wd 563 (Y n7w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh4 n7B q4 (by decide +kernel)
def n8T:=0x2e002e002e002e
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 12 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n8d3:=F Wd 563 (Y n8w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n8B q3 (by decide +kernel)
def n9T:=0x2ee02ee02ee02ee
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 7 9 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n9d3:=F Wd 563 (Y n9w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n9B q3 (by decide +kernel)
def n10T:=0x24e024e024e024e
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x624) n0B n0L (by decide +kernel)) (zNil)))
def n10C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 2 5 11 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=(J (J (V 346) (V 402)) (J (J (V 61) (V 451)) (J (V 579) (V 271))))
def n10d3:=F Wd 563 (Y n10w 579 512 [0x639])
def n10x3:=(B n10d3)
def n10d4:=F Wd 563 (Y n10w 579 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh4 n10B q4 (by decide +kernel)
def n11T:=0x246024602460246
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 5 4 12 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n11d4:=F Wd 563 (Y n11w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh4 n11B q4 (by decide +kernel)
def n12T:=0xa30ba000a30ba
def n12R : List Nat:=[0,1,2,3,4]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,4,20)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0xaaaaaaaa,4,[4,2,1,3],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x38561) n9B n9L (by decide +kernel)) (zNil))
def n12C:=(BC (C 65536 1 2 512 [0x0]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,3,4,5,7,12,13,17,19],[0,2,6,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 1 9 23 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n12d4:=F Wd 563 (Y n12w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5:=by
  have f4:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 3) rfl rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n12B q4 (by decide +kernel)
def n13T:=0xa303a000a303a
def n13R : List Nat:=[0,1,2,3,4]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,4,20)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xaaaaaaaa,4,[1,2,4,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x68531) n2B n2L (by decide +kernel)) (zNil))
def n13C:=(BC (C 65536 2 131072 30 [0x200820000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,3,4,5,12,13,17,19],[0,2,6,7,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 2 8 24 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n13d4:=F Wd 563 (Y n13w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 2 512 [0x2]) (by decide +kernel))
  exact hh4 n13B q4 (by decide +kernel)
def n14T:=0xaee0aee0aee0aee
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 0 8 8 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n14d3:=F Wd 563 (Y n14w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n14B q3 (by decide +kernel)
def n15T:=0x25a025a025a025a
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil))))))
def n15C:=(BC (C 65536 11 4194304 23 [0x1004724011a0000024011410044040084900414000018000000000080000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 11 5 11 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (V 451) (J (J (J (J (V 96) (V 106)) (J (V 217) (V 248))) (J (J (V 254) (V 388)) (J (V 430) (V 466)))) (V 563))) (J (J (V 271) (J (J (J (V 482) (V 565)) (J (V 566) (V 567))) (J (J (V 579) (V 94)) (J (V 191) (J (V 70) (V 75)))))) (J (V 346) (V 402))))
def n15h : Code:=(J (V 0) (J (J (J (V 3) (J (V 8) (J (V 4) (V 5)))) (V 1)) (J (J (J (J (V 6) (V 7)) (J (V 9) (V 10))) (V 2)) (V 11))))
def n15d3:=F Wd 563 (Y n15w 579 1024 [0xf652c76161bb6eecfd])
def n15x3:=(B n15d3)
def n15d4:=F Wd 563 (Y n15w 579 1024 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n15x4:=(B n15d4)
def n15d5:=F Wd 563 (Y n15w 579 512 [0x9d9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (Y n15h 11 32 [0x16f5fa78f0a50bb9f877767977f0a]) (by decide +kernel))
  exact hh4 n15B q5 (by decide +kernel)
def n16T:=0xa30fa000a30fa
def n16R : List Nat:=[0,1,2,3,4]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,4,20)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xaaaaaaaa,4,[4,2,1,3],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0x330033,3,[0,2,4],false),(0xffff,4,[2,0,1,3],false),(0xaaaa5555,6,[2,1,0,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x38561) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68412) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x8264) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x68246) n15B n15L (by decide +kernel)) (zNil)))))))
def n16C:=(BC (C 65536 7 4194304 23 [0x2900428000010000020000180000a4010c00000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,3,4,5,6,7,12,13,17,19],[0,2,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 7 10 22 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n16d5:=F Wd 563 (Y n16w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 8 170 [0xd5c8e3408]) (by decide +kernel))
  exact hh4 n16B q5 (by decide +kernel)
def n17T:=0x1818181818181818
def n17R : List Nat:=[0,1,2]
def n17E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 2 6 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=(J (J (V 402) (J (J (J (V 430) (V 565)) (J (V 579) (V 94))) (J (J (V 231) (V 383)) (J (V 564) (J (V 127) (V 135)))))) (J (J (J (J (J (V 140) (V 149)) (J (V 191) (V 248))) (J (J (V 252) (V 304)) (J (V 370) (V 409)))) (V 271)) (J (V 563) (V 346))))
def n17d2:=F Wd 563 (Y n17w 579 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n17x2:=(B n17d2)
def n17d3:=F Wd 563 (Y n17w 579 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n17x3:=(B n17d3)
def n17d4:=F Wd 563 ((U 512 56 [0x64ab50f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 5:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2 : L n17T 2 n17d2:=(f2 n17d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n17B q4 (by decide +kernel)
def n18T:=0x188018801880188
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zNil)))
def n18C:=(BC (C 65536 12 1048576 25 [0x100471004610045100441004310042100411004080000100211002000000]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 12 3 13 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n18d5:=F Wd 563 (Y n18w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 6:=by
  have f5:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 4) rfl rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact hh4 n18B q5 (by decide +kernel)
def n19T:=0x3e003e003e003e
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n19C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 5 5 11 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n19d4:=F Wd 563 (Y n19w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh4 n19B q4 (by decide +kernel)
def n20T:=0x676067606760676
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n3B n3L (by decide +kernel)) (zNil))))))))
def n20C:=(BC (C 65536 8 4194304 23 [0x40000280000800003000004401148000000000180000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 8 7 9 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 402) (V 451)) (J (J (V 271) (V 346)) (J (J (V 383) (V 430)) (J (V 565) (V 579)))))
def n20d4:=F Wd 563 (Y n20w 579 1024 [0x6b1e0e9])
def n20x4:=(B n20d4)
def n20d5:=F Wd 563 (Y n20w 579 512 [0x629])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4 : 2 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0x70020262b2010151912181]) (by decide +kernel))
  exact hh4 n20B q5 (by decide +kernel)
def n21T:=0x8e8e8e8e8e8e8e8e
def n21R : List Nat:=[0,1,2]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  zNil
def n21C:=(BC [])
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 0 4 4 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d3:=F Wd 563 ((U 512 56 [0x64ab50f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 4:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n21B q3 (by decide +kernel)
def n22T:=0x67e067e067e067e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[0,3,1],true),(0xff,5,[1,2,0],true),(0xff00,4,[0,1,2],false),(0x9999,4,[0,2,3],false)]
def n22z1 : List SliceD:=[(0xaa55,4,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n22Z : List SliceD:=(n22z0 ++ n22z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (zAppend (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n22R n22T n22z1 from zCons (mkMap (m:=0x6426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil))))
def n22C:=(IC 16 (BC (C 65536 16 4194304 23 [0xa9950e90041c4010b10045a9010790041a40102a4140e0000200000a00003000006000010000020000000000])) (BC (C 65536 13 8388608 22 [0x29002354d44684008148023aa6a2252008b20000148010c00000420044c4010548022290043])))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[0]],[1,2,3,4,5,6,9,10],[0,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 29 8 8 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (J (V 271) (V 563)) (J (J (J (J (V 430) (J (V 70) (V 94))) (J (J (V 99) (V 127)) (J (J (V 55) (V 75)) (J (V 109) (V 135))))) (J (J (J (J (V 242) (V 251)) (J (V 252) (V 257))) (J (J (V 259) (V 260)) (J (V 329) (V 372)))) (J (J (J (V 406) (V 463)) (J (J (V 97) (V 131)) (J (V 144) (V 172)))) (J (J (J (V 189) (V 220)) (J (V 241) (V 249))) (J (J (V 301) (V 311)) (J (V 315) (V 328))))))) (J (J (J (J (J (J (V 330) (V 377)) (J (V 410) (V 417))) (J (J (V 419) (V 422)) (J (V 425) (V 428)))) (V 420)) (J (V 438) (V 579))) (J (V 231) (J (V 383) (V 482)))))) (J (J (V 346) (V 402)) (J (J (J (J (V 565) (J (V 140) (V 466))) (J (J (J (J (V 429) (V 464)) (V 74)) (V 567)) (V 566))) (J (J (J (V 568) (J (V 219) (V 225))) (J (J (V 248) (V 478)) (V 105))) (V 564))) (V 451))))
def n22h : Code:=(J (J (V 0) (V 1)) (J (J (V 4) (J (J (J (J (V 19) (J (V 15) (V 16))) (J (J (J (V 22) (V 14)) (V 9)) (J (V 12) (V 23)))) (J (J (J (J (V 17) (V 24)) (J (V 26) (V 27))) (J (J (V 28) (J (V 10) (V 11))) (V 7))) (J (J (V 18) (V 25)) (J (J (J (V 20) (V 21)) (V 8)) (V 13))))) (J (V 2) (V 5)))) (J (V 29) (J (V 6) (V 3)))))
def n22d2:=F Wd 563 (Y n22w 579 1024 [0x3f2f5c76b93])
def n22x2:=(B n22d2)
def n22d3:=F Wd 563 (Y n22w 579 1024 [0x1f7a9d3d7b2e7dc3f33b7dc97ae579d273bb5a2])
def n22x3:=(B n22d3)
def n22d4:=F Wd 563 (Y n22w 579 1024 [0xe3f4f94f48ad4f7f4294eb11be423729f7237ebb5cf482d4f86a77e9036fd2d5be3446fad5dbf48eb7eb89628b523748256526a46e90e939e6237ebcedf235a2,0x1138543f5e3553854954eb51953854a54e153153d237538d105731d389fa42a7a42ea7582bbfa9cd7cfcd5e74f48cb9e974ea7af392e7a476a7a436a7ad411c,0x7ef307c279fe367d8d9fa367e6ce62367d0d43f60c1fbd477e9bd6fd27a])
def n22x4:=(B n22d4)
def n22d5:=F Wd 563 (Y n22w 579 1024 [0x331fa77f0bab16e2ec2fd3eb5cfd5a3621fa53ed86fd2edfa4b1db7e904b14f481776948b29ebc46fd21dbf48a48a70a9df5a90fd2fa1bf4847bf4825bf4e232,0xd0fef5e227a4554f482a9e91953d2100da7a4254f488a957e90573d3bf480a9ebdbeb50fe17342fd3f3521d3d21c9731fa4239e91e53ef48a53d21ca7a46b,0x7d5b36dfc2eafd3eb059f9b3ecced9f6576])
def n22x5:=(B n22d5)
def n22d6:=F Wd 563 (Y n22w 579 1024 [0xfd4f1fcf8543f5e227a415cf4874f48473d2294f48c53d2114f4832])
def n22x6:=(B n22d6)
def n22d7:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f2:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 1) rfl rfl
  have q2 : L n22T 2 n22d2:=(f2 n22d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n22d2.length:=by decide +kernel
  have f3:=S n22cfg (nx:=n22x2) q2 e2 rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 32 102 [0xf7bbd]) (by decide +kernel))
  have e3 : 7 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (Y n22h 29 64 [0x21a452a3d31b694a85e2a6785c4c15579dd756819139f7ab4ca16d0bbaeb85bee075abaa4dbe7be129ebcfaeb8dceb]) (by decide +kernel))
  have e4 : 55 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (Y n22h 29 256 [0x124d51e8eb71e694e88f33d71f6df209eb3a4c1f84c5943a9ac6a142a357357b66a7b0ccf3d949dddb7da3c308cdff868ce975e7ed68c4cf50bea04438050c070,0x1809e297153f5f5a888e98836784740a023a121a780b2ed6099c43cbf81a04079232667ab81101fe0785eaf057fc4ac91937da47422731a00522646c2d5551249,0x9d3e837c8269d08e2731a0103a56fb48396e0d0d9837c93997377f75e7ee770c9b8d3a13c86901100c2125ccbdd109a6ffb4a07596bffaa2c7f749ed34f68d,0x274b4bf7777fffff7ffffca87cc71cf3c7fca87ec71cf3ce84721a781751e676eeb55163aad543a61b30e596adfed6df7c4ccf1b2b2fb7377ff3b670c274ba9b,0xbeb9199db295088ec467048e8d3c0607e11159f0471498d3c038abed1185a98d23c71458d2002e33b208e434f004367f4242731a781150426d3a123c6900d8cf,0x13d791ddf2833d666f22b5a7ca46e7569273f7a6f21b73c7d24859ef5358fb5361edf6b5b101d27a8a8a1366ffc407f9a310a490a1edf6af3777101192d96b7f,0xbbbbffffffffd5555545d]) (by decide +kernel))
  have e5 : 51 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (Y n22h 29 256 [0x3d2a75656fcf2c64ec770b9249249e97777249e9777756646c9592324b92eecf9f24a2331892493d24923ec7990b2066a890eb089c4454e4892c91e19f3c93a4,0xfffbfffffa033f7ff7c13bffff148d9abc5fffff5c7ffff1111f55e77fc3fe3ff894ffca8e9f96ae62ded545983b572865ade1d619387aa70a5c454ceda9097b,0x1721772a696fe7bb85cdca524678e97dbedf5d6d3d7ed888a98e0e26f87cfebb4a4276fa39c327625b396e537fc7777ffff7ffffff2a8fb376557777ffffefff9,0x6abbdae574e6f173b9551a6be5faa9d9cec0d31bc44eaaaaa7aaa70749495a4392d1abb519ba9effffffffbeaaaaaaa8f9fd3bbb8554da0b0abbbbc4538f511d,0x924f4924973e49f2f4c924bb23816f12628ec924b98b4e6ed0cd5a433c718d1d54f124fd54f2e249376c6e01ba3aaa8d464eaaaa8999]) (by decide +kernel))
  have e6 : 11 = n22d6.length:=by decide +kernel
  have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (U 64 85 [0x15e9c5168c4586ac2e15d985b1f963ae0922]) (by decide +kernel))
  exact hh4 n22B q7 (by decide +kernel)
def n23T:=0x1ea01ea01ea01ea
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n23C:=(BC (C 65536 13 4194304 23 [0x10047800000267410401049004744011c90044298511800000400850000000000080000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 13 6 10 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (V 451) (J (J (J (V 438) (V 564)) (J (V 565) (J (V 76) (V 90)))) (J (J (J (V 110) (V 331)) (J (V 361) (V 426))) (J (J (V 432) (V 441)) (J (V 486) (V 567)))))) (J (J (V 346) (V 402)) (J (J (V 563) (J (V 478) (V 482))) (J (J (V 566) (J (V 579) (V 106))) (V 271)))))
def n23h : Code:=(J (J (V 13) (V 0)) (J (J (J (J (V 10) (V 3)) (V 8)) (V 1)) (J (J (J (J (V 4) (V 6)) (V 9)) (J (V 12) (J (J (V 5) (V 11)) (V 7)))) (V 2))))
def n23d3:=F Wd 563 (Y n23w 579 1024 [0x159b48ba9])
def n23x3:=(B n23d3)
def n23d4:=F Wd 563 (Y n23w 579 1024 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n23x4:=(B n23d4)
def n23d5:=F Wd 563 (Y n23w 579 1024 [0xac382a7cca7f7])
def n23x5:=(B n23d5)
def n23d6:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 7:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 8 170 [0x3d]) (by decide +kernel))
  have e3 : 2 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 32 102 [0x20e01182d420f03214a52008]) (by decide +kernel))
  have e4 : 11 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (Y n23h 13 64 [0x69112103ac778ed13455444c39d9ce99c1a2c2a75caa23deaa21c6f8d1fcf3ccf5ad7ff3c8e142ab5db]) (by decide +kernel))
  have e5 : 3 = n23d5.length:=by decide +kernel
  have f6:=S n23cfg (nx:=n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6:=(f6 n23d6 (Y n23h 13 32 [0x5a791e04f2f38adb6fb6fb5b6]) (by decide +kernel))
  exact hh4 n23B q6 (by decide +kernel)
def n24T:=0x25e025e025e025e
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n3B n3L (by decide +kernel)) (zNil))))))
def n24C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 6 6 10 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=(J (J (V 451) (J (V 346) (V 438))) (J (J (J (V 94) (V 563)) (J (J (V 76) (V 430)) (J (V 564) (V 579)))) (J (V 271) (V 402))))
def n24d3:=F Wd 563 (Y n24w 579 1024 [0x4cc67765])
def n24x3:=(B n24d3)
def n24d4:=F Wd 563 (Y n24w 579 1024 [0x137695e9c9d31])
def n24x4:=(B n24d4)
def n24d5:=F Wd 563 (Y n24w 579 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh4 n24B q5 (by decide +kernel)
def n25T:=0x3ea03ea03ea03ea
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x6420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n25C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 10 7 9 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n25d5:=F Wd 563 (Y n25w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh4 n25B q5 (by decide +kernel)
def n26T:=0x1ee01ee01ee01ee
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n26C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 7 9 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n26d4:=F Wd 563 (Y n26w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh4 n26B q4 (by decide +kernel)
def n27T:=0x7e007e007e007e
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0xff,5,[1,2,0],true),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xc3c3,4,[0,1,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x427) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n3B n3L (by decide +kernel)) (zNil)))))
def n27C:=(BC (C 65536 10 2097152 24 [0x30000010021080104000002008a10044400000401042008000000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,4,5,6],[0,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 10 6 10 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n27d5:=F Wd 563 (Y n27w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 6:=by
  have f5:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 4) rfl rfl
  have q5 : L n27T 5 n27d5:=(f5 n27d5 (U 16 128 [0x998700000066543321]) (by decide +kernel))
  exact hh4 n27B q5 (by decide +kernel)
def n28T:=0x3e7f7e003e7f7e
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,6,22)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x55555555,6,[1,3,2,4],true),(0x33333333,4,[0,3,2,4],true),(0xcccccccc,4,[2,0,3,4],false),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,4,[1,0,3,4],false),(0xffff,6,[1,2,3,0],true),(0xffff0000,5,[0,1,2,3],false),(0x99999999,6,[0,2,3,4],false)]
def n28z1 : List SliceD:=[(0x11111111,3,[2,3,4],false),(0xa5a5a5a5,6,[0,1,3,4],false),(0x5050505,3,[1,3,4],false),(0xaa55aa55,8,[1,2,0,4],false),(0x550055,4,[1,4,2],true),(0x55550000,4,[1,2,3],false),(0xc3c3c3c3,6,[0,3,1,4],false),(0x3030303,3,[0,3,4],false)]
def n28z2 : List SliceD:=[(0xcc33cc33,6,[4,0,2,1],true),(0xcccc3333,5,[2,3,0,1],true),(0xf00ff00f,6,[4,0,1,2],true),(0xff0000ff,6,[0,1,2,3],false),(0xff,5,[1,2,0],true),(0xff0000,4,[2,0,1],true),(0x9999,4,[2,3,0],true),(0x99990000,4,[0,2,3],false)]
def n28z3 : List SliceD:=[(0xa5a5,4,[1,3,0],true),(0x88448844,4,[2,4,0],true),(0xa050a050,4,[1,4,0],true),(0xc300c3,4,[0,4,1],false),(0xc3c3,4,[1,3,0],true),(0xcc33,5,[1,2,0],true),(0x30033003,3,[0,2,4],false),(0x30300303,4,[3,0,2],true)]
def n28Z : List SliceD:=((n28z0 ++ n28z1) ++ (n28z2 ++ n28z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (zAppend (zAppend (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x94630) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x94603) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86315) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86135) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x6429) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n20B n20L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z1 from zCons (mkMap (m:=0x64200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x50630) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84662) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n28R n28T n28z2 from zCons (mkMap (m:=0x29694) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x94296) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x29964) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x88642) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x427) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x10274) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4277) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16422) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z3 from zCons (mkMap (m:=0x4727) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x47217) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x47127) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x40662) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4227) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2427) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x64402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x72704) n1B n1L (by decide +kernel)) (zNil)))))))))))
def n28C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0xa00000700000590021590020600000480000380000000000300000c80000680000400000200000180000100000080000])) (IC 16 (BC (C 65536 16 16777216 21 [0xa90045328542310021c000003289223100225a46425a4542090041310041780000500000980000900000280000800000])) (BC (C 65536 16 16777216 21 [0x690041d000005a20425a4120b800002a82665a82465a46415900425900415a89225a8b210100415a46225a4520290061])))) (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x2a452091006b2a2120710045d80000290020a100205a8920290060b00000e80000a800005800005a89235a4145290062])) (BC (C 65536 16 16777216 21 [0x6a45413100695a4620690045610022a221202a20215a2120e900428100605a8b202a41202a8a20e100212a8920810063]))) (IC 16 (BC (C 65536 16 16777216 21 [0x810069290041a10042a100222a4522590022e000002a89222a8d222a8921290021a1002129002231006681006b326965])) (BC (C 65536 11 16777216 21 [0x8800002900423100652a8741f00000a26922990065990069290045910069f80000])))))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[],[1]],[1,2,3,4,5,6,8,9,10,11,12,13,14,17,18,19,20,21],[0,7,15,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 107 18 14 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (J (J (J (V 471) (V 482)) (J (V 566) (J (J (V 177) (V 383)) (J (V 446) (V 512))))) (V 402)) (J (J (J (J (J (J (V 76) (V 105)) (J (V 171) (V 173))) (J (J (V 191) (V 243)) (J (V 303) (V 319)))) (J (J (J (V 331) (V 470)) (J (V 486) (J (V 77) (V 113)))) (J (J (J (V 115) (V 140)) (J (V 149) (V 159))) (J (J (V 196) (V 200)) (J (V 328) (V 333)))))) (J (V 565) (J (J (J (J (V 334) (V 335)) (J (V 349) (V 354))) (J (J (V 362) (V 364)) (J (V 369) (V 394)))) (V 438)))) (J (J (V 478) (J (V 568) (V 508))) (V 271)))) (J (J (V 451) (J (V 563) (J (V 315) (V 564)))) (J (V 487) (J (J (J (J (J (J (V 460) (V 466)) (V 45)) (J (V 61) (V 110))) (J (J (V 193) (V 197)) (J (V 300) (V 528)))) (J (J (J (V 569) (V 579)) (V 567)) (J (J (J (V 485) (V 43)) (V 99)) (V 430)))) (V 346)))))
def n28h : Code:=(J (J (J (V 107) (J (J (V 16) (V 52)) (J (J (J (V 9) (V 18)) (J (V 94) (J (J (J (V 106) (V 10)) (V 38)) (V 53)))) (J (V 59) (J (V 8) (J (V 60) (V 83))))))) (J (J (J (J (J (J (J (V 56) (V 61)) (J (V 85) (J (V 12) (V 13)))) (J (J (J (V 24) (V 31)) (J (V 33) (V 35))) (J (J (V 42) (V 62)) (J (V 67) (V 70))))) (J (J (J (J (V 79) (V 80)) (J (V 82) (V 86))) (J (J (V 88) (V 91)) (J (V 98) (V 99)))) (J (J (J (V 103) (J (V 22) (V 25))) (J (J (V 26) (V 27)) (J (V 28) (V 30)))) (J (J (J (V 40) (V 41)) (J (V 44) (V 45))) (J (J (V 49) (V 50)) (J (V 51) (V 54))))))) (V 11)) (J (J (V 57) (J (J (J (J (J (V 55) (V 68)) (J (V 69) (V 71))) (J (J (V 72) (V 73)) (J (V 74) (V 77)))) (J (J (J (V 81) (V 89)) (J (V 90) (V 93))) (J (J (V 100) (V 101)) (J (V 102) (V 104))))) (J (V 58) (V 65)))) (V 2))) (V 1))) (J (J (J (V 21) (V 3)) (J (J (J (J (V 15) (V 23)) (V 17)) (J (J (J (V 19) (J (V 63) (V 105))) (V 6)) (J (V 20) (V 14)))) (V 7))) (J (V 0) (J (J (V 5) (J (J (J (J (V 32) (V 46)) (J (V 48) (V 64))) (J (J (V 75) (V 87)) (J (J (V 34) (V 36)) (J (V 39) (V 47))))) (J (J (J (J (V 66) (V 76)) (J (V 78) (V 84))) (J (J (V 92) (V 95)) (J (V 96) (V 97)))) (J (V 43) (J (V 29) (V 37)))))) (V 4)))))
def n28d4:=F Wd 563 (Y n28w 579 1024 [0x7665c357c3075d7003a8125d379596f5c959eeda757072d2756372d30acf5d84acb79a4a67b176066f43a82b9e9bd37])
def n28x4:=(B n28d4)
def n28d5:=F Wd 563 (Y n28w 579 1024 [0x99fd84afa6f212b81bfbacff1163aecccf825d99effd6676cadd596f012b339648eb034419daf518c419edee99fd4fd33fb1fa67f5bc3a82b80cf501633dbd37,0x19ec4acc67b3af8608a6616bfae06825d66338bae0653522a65c29811e16d9d7603d29c0d8538190e004024a7b79598cea25609fc72565bc4eacf76f5c0b78c2b,0x3b32e27aeccf7f6ab31])
def n28x5:=(B n28d5)
def n28d6:=F Wd 563 (Y n28w 579 1024 [0xcfeb82ccc67a998de30ae7b7909599fc325667f7495accc67f63ab33fa095c0a19ee8e717d9accc67f759fe22b75667f012b3de7a998deeb33a648ea658cfe87,0xa9989afeb33e35d66786baccff975ace067897599ef2eb33f8bacf4a702867a433dd0c15f9c5fc0becd6665980cf6f599ecfcaccfea256633fa9d599fc4eacf7,0x1d99963d599eceae0643021b892e86a55d82bb71a5ca19708d99ea29c0cb0a663694ccad29999a])
def n28x6:=(B n28d6)
def n28d7:=F Wd 563 (Y n28w 579 1024 [0x79d6d9d7662867a8a6658feb33dbcaccfe30accfeb75667f23ab33f82097])
def n28x7:=(B n28d7)
def n28d8:=F Wd 563 (Y n28w 579 512 [0x2ccfe])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 9:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 128 73 [0x5e142]) (by decide +kernel))
  have e4 : 14 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (Y n28h 107 256 [0x5c87f8d5ffd9ab888b15ac58b162c57112ec25c00bff171b9ee16e54bffb1456c5589dc476111ab976d0dbf4597cda0af8af97d8edc0eefe175784d828d62997,0xc44e38e3811045b06ee61ce38f8e83378dffbfde06f8b15b03a817c6ee1c62fffdbb8700de0358810e17c734084ab8957c2ac2b092b0a9d43846162ad4c64fff,0x2222f01e0456e16a9deaeee37e26dca7b053682a22]) (by decide +kernel))
  have e5 : 44 = n28d5.length:=by decide +kernel
  have f6:=S n28cfg (nx:=n28x5) q5 e5 rfl
  have q6 : L n28T 6 n28d6:=(f6 n28d6 (Y n28h 107 256 [0x16facb6e636fc52220b72f11fda646a88ecbb80d9d051d46db15f6730e2363ef5c572c594dea8af4a15f65f15f378ce42ad539ce739cfb1f777777777776ddddd,0x13cce9f9f9996a3bbbc06f22f43d67776f1f9b3e4c6ca9498f35ffc62fb4ceb47ffff1f99d845dc088a8e8eda73a7b3f1abeec1f8b572c4a6910aa6d8bfff653,0x7ef32e00b7d9f06d3edcad29414426769f7a13f33ff2ceccc9fbcece71f4bd4b19f333351545233b4b8f86bcca6e499d332664a9946f3326bcced3ef227e2c5,0x16dbe8d3709d1e9b7af7effde8a651195e56cd2763ce9eccc9a4ecf67f279d9a4d2093cea76664d2665ecf52791886275533b4bd89967674c93b39c4d2cff33f7,0x46a8e9ce9ecf6cc4217fb5d9ab58b001ac514c536351dad08e9ab53a5e9c37f1e214af1397173c55e24e97da5ebb57f0db57fb8bfe0035f7edb5c4df596d9dbf,0x594ec4440914db5f97f7eaffdff53b4f6757f77f8bffdfc667dffb6cc26e0c69fce2f16dfcaf5d5647a79b79b19edb88d55b6ff5f35f810d7eadaf33b4a3a32,0x7e67e546b50022ffc58bf17db0420d4287621b8b1a7d4e483914f4dbd7bf7fef7e53b2284add2484487e0f5cbb2ec951820eeee41ab6860f672446b0d58ad428,0xb8302f891f57c957c081d1837bff73e0a4aa575ad31a271454702a1826e9bb8e4a4542894cf2a509fc4388de371d9e79e79b6e66dfe7b36aa17d98d318277fb5,0x591b995ebcd908de72db7effdd006ddcc809d5bcc929934e57af323d3cdb7fedc78732bd75591e72db7ef7b8138caa05870e77031a30d2a7141be871c58880dc,0x11db75d6d876fc39e1c39ed0edad876fcd468f5d1ce7ae4c8f396dbf7fef4153d74639ebaac8f4e5b7f4f16c63f6f4afdefe0d1ee9e7ae4c8f4f36fdb3bf18fdb,0x1b5f134edb4609da14b0c333b61c32386241e581c2fa77cdd8df0e0717ca5fdfabe02fd33acf3f77d69b6f0e1c3873d8fad8476dd75b61d98e11c3870e79ec4d6,0xf8f9fdffbdbbb0a8aec8b22c3a76da344eb5f6f15dd6d1a2a2a57514575373a753353359e646468abc05e5780bc577454a2289b9d6d4ce79b6e3917ffbfedd2e,0x1d529501c8075bd6ef8f91c2c843094a52ea6e1d9d9d9d5d5aecd4cd4cd753ec64647a62fabfb3e08780bf5ed74ffdeeeeacdd1d1a0d075eb2323162f7f7cfe7,0x1f90a427a12c1eec63ddd28c1072c5577777abc8c8c8c8d5dbbb71c986e0b9eaeafeeff17ffbf8ccfbff66aa842c5817a2750d1344174c93094a76fdbbe0d5e0,0xffbdc2e22f772bdfdefef7]) (by decide +kernel))
  have e6 : 58 = n28d6.length:=by decide +kernel
  have f7:=S n28cfg (nx:=n28x6) q6 e6 rfl
  have q7 : L n28T 7 n28d7:=(f7 n28d7 (Y n28h 107 256 [0x2e526bd2118521328091e881239119fc8ed9e47bbbb2ee8e8d0683a366eeeba51d28c58bdfdf3f9fc7cfeffdeee8596eeba014ddd79a075e801d72eb3feb3feb,0xb88197513effdcbf9af6554ae4e11ce87263e0bacb05d5bc3f5f18e8c420ebe77959532b951a0c8428e568e946421084236d02c5b83cafd3e5f2f1f6f1ee5ff2,0x3e7f93cf75e5e2f3e003cf773f8cf3b95df5e9e572911db0649de8118f4808c673b7833ff1c2dff2464669c0bb091fc6e81b8dc8371c1eb3d5fe7b98f8bfaaaf,0x8cad5af6204ac2c9f014474227845085127d7aebaf56d5f0e3caf60bedc6be2c35d3e87f8a3d8c67f991e769739d2e97138c85fc0a5d9dc9bf0756058be867,0x1cee3e706c91fbf7efdf5e37ec51e73e3bcfa407fabf2fba0f3de3cf1833c679f3c3fb514535356b0c68aa81a8d18034d4e24329b83c710c1f5d7571c318460,0x119f1a4323232323d7ace1c3870f5ebbaeeb31c3184601416853610556af059bc0813e9c18e233223b085ce70b85ce70bcaa44d094bb7f74be4cebfdb34be6c,0xd28b1e43c099a7c6cc19602c82d100b2d4a532c2131310920b2b019c86c710c164a8b1d78207d6cc7955ab295c896a093f096d2920b37cdd052ed1dd2893380,0x3bbb2ebd0dddddce1bbbbb2a52568377776506eeeeca9495687313621c69f777774fa739e8739ce7de0739ce7a40738ae6b1ad829ba5942ac58b25458b08422c,0x77769bbb74b77775ec6eedd9e37777694a5365dbb7765dd4a53533a0d120fbbb71f77776ad539ce739cfb1f7769bbbbb2dd]) (by decide +kernel))
  have e7 : 10 = n28d7.length:=by decide +kernel
  have f8:=S n28cfg (nx:=n28x7) q7 e7 rfl
  have q8 : L n28T 8 n28d8:=(f8 n28d8 (U 128 73 [0x223c79123d7f111fdbe0f23afa111fb390fefb78ef22239911e2198ff023d08dc23808]) (by decide +kernel))
  exact hh4 n28B q8 (by decide +kernel)
def n29T:=0x198019801980198
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x4260) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x527) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n4B n4L (by decide +kernel)) (zNil)))))))
def n29C:=(IC 32 (IC 16 (BC (C 65536 16 4194304 23 [0x8401162634524010424541291506000004400849004240000190045040115800002000001004204010400000])) (BC (C 65536 16 4194304 23 [0x4401021002109051510020488086900224884828000004011a9002309190a90021499d049004544010590041]))) (IC 16 (BC (C 65536 16 4194304 23 [0x6919051004544008926a2249a88d2692349a4891004764010824246690915a454229051626b2184008d26345])) (BC (C 65536 13 4194304 23 [0x1100464995012614444010d10023840119a41462401192604549891190046490d0910042]))))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[0]],[3,4,7,8],[0,1,2,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 61 4 12 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (J (J (V 566) (V 478)) (J (J (J (J (J (V 442) (J (V 49) (V 60))) (J (J (V 61) (V 165)) (J (V 246) (V 305)))) (J (J (J (V 308) (V 359)) (J (V 407) (V 423))) (J (V 119) (V 197)))) (V 438)) (V 565))) (J (J (J (V 430) (J (J (J (V 440) (V 460)) (J (J (V 439) (V 55)) (V 123))) (V 446))) (J (V 466) (J (J (V 231) (V 456)) (J (J (V 155) (V 310)) (J (V 364) (V 458)))))) (J (V 563) (V 271)))) (J (J (J (J (J (J (J (V 482) (J (V 69) (V 156))) (J (J (V 259) (V 285)) (J (V 300) (V 319)))) (J (J (J (V 373) (V 421)) (V 463)) (J (V 140) (V 371)))) (V 383)) (V 579)) (J (V 564) (V 402))) (J (J (J (J (J (J (J (V 75) (V 127)) (J (V 254) (V 321))) (V 479)) (J (J (J (V 366) (V 422)) (V 568)) (V 307))) (J (V 567) (J (V 152) (J (V 149) (J (V 375) (V 376)))))) (V 346)) (V 451))))
def n29h : Code:=(J (J (J (J (V 10) (J (J (V 12) (J (J (V 32) (J (V 59) (J (V 28) (V 42)))) (V 29))) (V 13))) (V 4)) (J (J (V 2) (J (J (J (J (J (J (V 43) (V 51)) (V 34)) (V 36)) (V 9)) (J (V 16) (V 17))) (J (V 23) (J (V 39) (J (V 50) (V 40)))))) (J (J (J (V 15) (J (J (V 48) (J (V 31) (V 35))) (J (J (J (V 22) (V 38)) (J (V 55) (J (V 47) (V 49)))) (J (J (J (V 52) (V 54)) (J (V 58) (J (V 26) (V 27)))) (V 25))))) (J (J (V 33) (V 30)) (J (J (V 45) (J (J (J (J (V 37) (V 44)) (J (V 56) (V 60))) (V 24)) (V 41))) (V 14)))) (V 3)))) (J (V 61) (J (J (J (V 7) (V 1)) (J (J (V 6) (J (J (V 8) (V 11)) (J (V 19) (J (J (V 53) (V 57)) (V 20))))) (J (V 5) (J (J (V 21) (V 46)) (V 18))))) (V 0))))
def n29d1:=F Wd 563 ((U 512 56 [0x39fb7]).take 2)
def n29x1:=(B n29d1)
def n29d2:=F Wd 563 (Y n29w 579 1024 [0xfd022a8496d2a9e6fc2c46e5234df23825b88a4969212dac6b8f8874da4e0adac6cd9424aac166e511cdaf88696ec4d26888f32ca10ad0f0b2350e4816c67584,0xa849942516])
def n29x2:=(B n29d2)
def n29d3_0:=F Wd 563 (Y n29w 579 1024 [0x6f1adf17938468c8f92c659148ac308cb1d8916791dac5e358d60ac539172bc17072f1b358bc1068583373588b0ac472f49917e444a93704c925f0692de9c884,0xd8fb2df4d0f92def87a96f1b1e65a87c5788797f09a5e6b4991a29c2dcb45162962ccb29a89cfa4b515dd2aaf399b980da8762b1964533b6939deb97e46902ca,0x7c4c19557cfc74bf5ccdcdbeaf89396f7c494b78dac5f2df332425ad71d2dae66c2de9c8bf1b381b6df0fd2db1])
def n29d3_1:=F Wd 563 (Y n29w 579 1024 [0xab6d557c4bcb2bd92d2caf15f9dbc9ce2cfaf3557d62be760671524b55752a5558a162b706bc59eee97c71af04ce259de79d639c560f3dd60834049cbf8dd973,0x5bec4f59687f25eddce752457eaf3269bec4e096f9f2cfb137659402c16dd11bef1492d6b73e3e27a5ad6f605941f3de3592dcf8f8e985a4b56ca6f99b2b142c,0x1edece45a652aeacdf117bd5079a1fa2c77a20b7a08d7b633c7e4b7d89ef2de2c4])
def n29d3_2:=F Wd 563 (Y n29w 579 1024 [0x1656c442d43b1e168f1c6dc4961cd9c86116a8b1f228d94aaa8d8caf12cf238ac65c2bf2cecfc88d64b218497ce237a587a5ae5794b1523cfa90e76226d78263e,0x1857c9a87e51])
def n29d3:=(n29d3_0 ++ (n29d3_1 ++ n29d3_2))
def n29x3:=(I 64 (B n29d3_0) (I 64 (B n29d3_1) (B n29d3_2)))
def n29d4_0:=F Wd 563 (Y n29w 579 1024 [0x1dbe5fb663cac27f6f914402d0d8de52f99af0e20fb6e6be37917d97ccd857637a4be36c8b1bc31caf1580d7ec73d3889526e20fb7cbef9cc34968f4e5fb7c884,0x7ec4d2edf335f7cc2bb7da4bef99102def1f611bedf0772d011f62bf2c808e2c816e7c83d021a71b1b5e2be0afbc6bf6d82bf6e82b011e9914dc8a0765a41c69,0x224f6f8c295127b7ccd7df3980da3639f20e20ea40869a93fa1d869be5])
def n29d4_1:=F Wd 563 (Y n29w 579 1024 [0xf8e43e1f86f97c4d2fbed2646b5b7c35cb5adbe5fb134354b7d89a1a65bebcec6896fb7c30cb7d79daab6f06bf6ee85e96f4b1665940ae2b584d42084d5b7c03,0xb7dbe2265bedf10b2ddeaf8849657a5afdbba5f78d7eda5d2b1e9cbf6f91787a07db30657ef60555ef3f336181b7dbe1f25be57cbf626b49bfcf3fcef878968,0x3ef99b9b7be2525bdf399272def89096f7c47cb2bc6d63c73fcf2d0434ed70ff30e2305b643ac3378aea54e7bbae58be41afbee45527c3df1d30b75866f88b9])
def n29d4_2:=F Wd 563 (Y n29w 579 1024 [0x49a96f90766642d6877abce2e0e7bc7ccdb87107dbe25e595f15c58afb6bc3e41c41f63909a93fa4f879087887925e70e20fb83cf78f97df1852bc3883ef3373,0x18f4e3f25bedf1eb2df2c014e1f0f96c57ec784d37dbe3865bedf1552ca4f6fa88cafbc4f4b47de5fbc6b02cafb155715ac34e3ee7d8e7a07105a4fedf1d37dbe,0xc3fb6b1e9c4168a645372280e34edf20dbd03edf1fb2de91b5])
def n29d4_3:=F Wd 563 (Y n29w 579 1024 [0x15c26d7eda712bf6d3795f40e2bba58fa9aca8805b624584dd594d5c3e41e378d7da652bef1f1163eb057eda572be81f6d2095ed7c8715d079a3eda0b2d1f6241,0x10e291e426a148723b33391d959c8eca4e3c72980a70d38b410d375253fae12420ed4c87918766a773eb0539f20eddc8752473eaf339dbc90e279e7c821ef0e7d,0x3f62b4cac7d5a2563eac32b0d357cb24821a709bb129c927f5c3820b23b5b39c4d4ce7])
def n29d4_4:=F Wd 563 (Y n29w 579 1024 [0xec5a3e4b0d380857a2c7a3672be8d8cac51b095e08258ecfcac766e7563e591e991c591f62bdbd9cf4cedec87a6fcd7ec442b1b1e15f4cf4dcfb111ac7cf17ae,0x185050f])
def n29d4:=((n29d4_0 ++ n29d4_1) ++ (n29d4_2 ++ (n29d4_3 ++ n29d4_4)))
def n29x4:=(I 128 (I 64 (B n29d4_0) (B n29d4_1)) (I 64 (B n29d4_2) (I 64 (B n29d4_3) (B n29d4_4))))
def n29d5_0:=F Wd 563 (Y n29w 579 1024 [0x16fb1be1a6595f6d63ede7dbc1f2fdbe662f4b7107dbe01b7d0fb1be40b716716e7d8dafa042603471d3f4dbe5dbe66bef9857edf0c72bf6f8895268fb7c84,0x7edf39b426ae1e37cbef906bef8c295f7ccd85bed9012cafb6be8003471d3f4dbe5fb7ccd7df30c0dbec6fb49bc6f99195f6f86d96fb1be5fb7c697edf40c6a9,0x7de35fb6974afdb60afdba0f347dbe20b7a0427e9b7c836f4be3f25bec5407edf1a6fb7d816551fdbe3a6f40e20f44f8b43ec6f99b70e20])
def n29d5_1:=F Wd 563 (Y n29w 579 1024 [0x53e2ced5ce714873b4939d999cecace5a0869bcb34603470e8e28d49d0a769371678451ab8b73e41c4003470e8d547d3f927c5b1cfaf3cfb1e1b5fb774bb624e,0x18f458f4d58fb15fbf35f96426a])
def n29d5:=(n29d5_0 ++ n29d5_1)
def n29x5:=(I 64 (B n29d5_0) (B n29d5_1))
def n29d6:=F Wd 563 (Y n29w 579 1024 [0xf1600a6ae1c5b9f637cdf6f906df6f8d37dbe66def985bedf40dbedf0d52df6f85e96fb7d52])
def n29x6:=(B n29d6)
def n29d7:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8:=by
  have f1:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 0) rfl rfl
  have q1 : L n29T 1 n29d1:=(f1 n29d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n29d1.length:=by decide +kernel
  have f2:=S n29cfg (nx:=n29x1) q1 e1 rfl
  have q2 : L n29T 2 n29d2:=(f2 n29d2 (U 64 85 [0x14f543159158d5f7d]) (by decide +kernel))
  have e2 : 26 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3 : L n29T 3 n29d3:=(A (f3 n29d3_0 (U 128 73 [0x292b3248cce824938259fc01a35f96a144ac2168cabe18fa8147b778253a8b79d19b4e9d4c3110b4c9250b4c2ca9d8d145c41c54e9db504a8c1c2d154d99d068,0x4a8b2a4f654]) (by decide +kernel)) (A (f3 n29d3_1 (U 128 73 [0x75dd083242a208a4f185a785031e246468d1c59c39ecb17311829a9a50d1c2db0b162e24717591c88cbe2af1c2ea482b4ca95]) (by decide +kernel)) (f3 n29d3_2 (U 128 73 [0xb1851f402efcb8e1d5875354933e71830636aa886661874a20418c60c41946501612a29]) (by decide +kernel))))
  have e3 : 155 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4 : L n29T 4 n29d4:=(A (A (f4 n29d4_0 (Y n29h 61 512 [0x91111d74465d721b323b24374139e3aa76494efd9d120adb46e4829099ce0891ad8ad04d5d2a312a880b7ef90123dba97a2cbe3e4b41a3d59edd963d67494505,0x78866ba3468208ac41556725c51114514829bd5b48755963ae59a1310282224748a92d252d8c9d5a5423344654e92d6daf64b484e3ec88f622a487b4dd24122,0xcedaba98cd1218a2b314515b6eceb6db631558a8a8a292544accce6536cacca4b5cd94521a5379b25231412a824949c94f5115515311359c744c48d1a0acc568,0xb65d5f096560b89bdd53638fbdde385b5ecc2ca5e7ccaf6b6fedea91dd37a5a5ea9b12ba58464ebc06c84c51598a2a3cdb6ddc16f8155e4b4809592aa515d12a,0x3d9a2aecd0bec30ad42fa6046c20d2c175]) (by decide +kernel)) (f4 n29d4_1 (Y n29h 61 512 [0x2d650c56c09159a160a674d091a9198a7e659a5dccdc48299deb25b9a787aec61ad30d5ab195ac645d14e739aa31a60557ea86abab1950cabc2f0dcfe17d157,0x1c17ac8ac2d7d2c1350410e291599edd96715b9d2511961539ccae7186738db234c51b3bd9648276704e4b5f636a5da14c86c699d69689169aa08a73222125b4d,0x12db35d816b393eebe94e65588b4e2d888a7545aea4fbe6baf275f685dbc5077ca24ecefd9cd6b6b6b6b50a9e5ae4f7ec940ce7547f6bfde4ddf7baca82c49c1,0x38c115244245a7088f0a192363a2754888ec94c8bb76229c22eef6a8888696d348b114e111cdf6453db11585]) (by decide +kernel))) (A (f4 n29d4_2 (Y n29h 61 512 [0x9b2fdc608a78ed308e491e8f9ed8edd918f64138c255c211693842b116a4d7a88a524bd1443a32eddb090488f63bec778c76ec817b763cb217dec47622584664,0xa6582bf7223da8d7b55a31ed568e522aa546c60516aa1ad8a29541fb7624b382284874f8ce73f9ff624259e9c20924b3aa60f2a453c2f5db049048a708bb2192,0x41a8d6abc36ad7769b0b9d3db57ff6b6bfed733d2d431e31cd6bed7fb12d2e7637b35ec49c9bbec4a4ba8b8ec494e09579c60619368c984a657056309a60a1f,0x3a346820892b42668c753ae66f4e1f7115cc820895ab2796558be629b59562ab67ebf5ccdaab958aad5bf32a9f59a1f32c16a3eb6e0a97fbf6d34a854eb4d7b,0x15c3415709128482264972764ce8d1a286d11226ccd5]) (by decide +kernel)) (A (f4 n29d4_3 (Y n29h 61 512 [0xa0569a6b8fca01c630d0c0534d0c7f780a2cac093969aa470ba6eb4f3822896deb29911165da4535e244588897492f5aea432c9a97e7e66dd1e7056565782db,0x386e3fde5b6596a57df51beda0ce9ecf674aaedb47aea39639bf761ebd91115cca6b04a6456af4a2b92b42256578422566c592f6c4ec8c2a7837a51a28d1758d,0x33fe5b7cbeed4a4ac57633c61bb5bd436de1b2dbc141edda9c2fd8f56c66864b2db2c7376c630587a9cdd27b6958095e30ca70f58b430b]) (by decide +kernel)) (f4 n29d4_4 (Y n29h 61 512 [0x660cb99ce6a896bf8e5af34bdaaf64b095b7e35b8ebeac3ad5b456d124646b215b203643dbe565631bcd6133c67aced62ab7482256965a58a8e73b725739133,0x5fabd16f5dd38598bd2d5332f45d632b588ac40c58fd2c618b59bb88225697d32eac96654662ccb8d62e653662f2fb7cbedbd16a829d69832f6739f70ca739d6,0x1fedbfcd77fadab62f2d44d4b59c60b2cb2cac95521ae905cad2e3ed70f71659659044ad2fd90d74b16fe78b]) (by decide +kernel)))))
  have e4 : 283 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(A (f5 n29d5_0 (Y n29h 61 1024 [0x890892962222129993110ba9136a2e22b922218c88b949888455d00aacf8b88e77689e212aea21ad930acf16df796cb8bcbb3dc71787c87af48d491bb4a14e9,0x5bee6db6db6f9b6db6db0151ee87e71c0165149e0d8c88cef748df7694bc9d22c24ddd4dd472f9c739312113969a14514169a13d6c1a069a69ae69a68e941a,0x1129185fe637ff2f3fbffc4e44245a459457498ab4e739cc665d4e630b28339259219ce49cfa70d339cc1a12511516916115d14d6db6db6c654635b6db1a117d,0x1ee8445d0c28a32ba8ca8c88c26a262e8665d0bccdcff35bffffba0744ce86fc5046344b5d133a744cabbae375fffc04746040465d0ccba18913d10d1a119d17d,0x930ff111924187947e49a0f68fa934920dff9384061c7b8c7c6e58d46d5905894725884755234734631c1920e88fbfefddc6c47346b47647759246f6523287ee,0x23fd52a581215d4aa677879b955fc3e96dc70f8f5e9abc9da3842bc86421271de1e7b5c84460e75be49061e92011e183e222241240a3fb09a483604161d71c63,0x14fd9692351ad24123d585245221196b12b2b2b22392b288db293d622654b0a0ecad5150d571c22944d88e3393c7cae9148e78793c08b47393ef852be5422546d,0x1bb4a952136269fd13b1da3f38e7264bad72850365fa3690e6ebc97788987888a66c4450246c57a5888b44b248b8888632232136221b1023525558911d25148d,0xfffffffffbbdfb2612898a5e01fffe6855798dfc4f26c5328927126d9ce7dd39ce286b4e7293273398c739c939f4e73265e8b1f3824c8e13c93af6c3a46f0491,0x1229a9888864341925311d6759622c445c58b07b5162d75d6baeeb7cd2c3bacb77716e1212c4bbdddc588b158916faefafa35983fa2c0001ddddddddddddfffff,0x3c56bdefd962c588b113096eea1ea1ead5283ab56a965425d4586d4b34b716c9109496ef7717714a1ca1c46d85d2a54a96141d9458ab488b1162ee222d52c522,0x6718fc3686c5ea6126d3124c0969a09b1426d533101014850ec72fe771b49c63fdc5b8b77715491669092956f16cdd8e16bbbb54debbbb42d222a12a529de2cd,0xf09ef7048dea43e5a4bf4bc7065a6238301135234932926ddc119e98c918a87e992974c90866c3305283c30c74be4c366249813134586cdb266a3082a648d8c4,0x7ab4eb220cc7a461b0360bf4be4bc4db4d7451466866be966c621164193546fc61a5c50f46ecb21f4390072562c7940bd78507ea106401c83796d1b90fa36d,0x64e4b2893da56138d5b92a5391395ef7c3adafb389f6542d653a702d6d34e2a6fadc270bdeffe6f3c390691a71bc03b2ed6eeaddf5c27359db4db7b8725654d,0xd69c9ecde364fa639ce6453e63c1f31288de9de9da91cf98894f14ee7cdff559ffffffadbf399e805e782763e71c8596f4e77ea493ea1329ccf0c7dd24eefa,0xbbcce73ad37c17bd9ce49cfba735198c59ce73068ab5a04fa4f94f85b6db6db6e046055b6dbee6db6db6cf954ceebdee7ce39c9f288af29e6c27c99ce72733d1,0x7b806952243f95249fbfe17195995249ddddddc7152378c6e0b244011f7fc2db2aae4a7fbdddc7dbcfc5b7213f57e16dbbb4c1e0ad58fa6b1f0a98a73ad377d,0x9ace10b70df235285282b832130588424f9a2ea52ca84a58281296141d218c613540fc3fd524fc5228e3c01aa4909f65764e411]) (by decide +kernel)) (f5 n29d5_1 (Y n29h 61 1024 [0x247a8ab291a4715427bcbafe3b50f61ecac5107bb5fb80720f9baa46f0681a72d21197196d43d28596900eeeeee0000eee0e69ca40a690d50c5ae6b9a0681a,0x780e2a4680c72a488da3e521eeffcc6ffdfbffc72a4a33179d3b91f4e1c83331e95c3f018dad6488ba3e0eefdf80001d057339890ccc2cbea2cae6eeeeee0451,0x71318755364618e562446d1af8a9299e99a98ca36c1effe65657c7c7ff92cc88c238782039a8a24829ca70abdafe230277a1c91bc3921a9384e1797a7ba2ccaf,0x7f92490dc7a3d7970612754ffffff820311f47e420e0f8b2cb18dbb83803ea10707f57e4aa3b29ca8aa395297d54b4cf4ce4c66731899997a97a5785c63133c5,0x79525fd7cdaaaeff07066ebc91bdefdea9410e1fffe6e557f31bfc1c1f77777777ffffffeab3dff838322ddb24ced8dd792378d97da48fb2c9939fffffffff,0xfb2d1db7b9498edf7fffffffffffe39a38b070671a6ebefd966ca2bfcbf0b6db9ca6c8c7d66a3a1865809543f3c1c04f55c392d9c6c2ebfacdef748dfedb389,0x461a6a464ad8b30dc6e3187e493bbbbbbbbbbffffffffff924369c254e0c86624c7fe687ffffffffe49065c54a518b864927fffffffffe463b649ddb1bcfb495,0x26fb84d9c2e4c26994a708dc6ffffabb72f995f248361357064331263ff373fcffffe4900000bb64927fc3ffffffffe0d24920c325898ec199e46c29c8c98b8,0x7ff2486dac0b855594dc43218fb233339c14e19c78d989a36cf18820b12f48052c46186c0d832d2d554b94d7ede9b3c654645b9b56eeeedbd5497f83831fd4ad,0x12cb1dd965dd965dd975bb8584f95eb4bbb2cbbbee0fc380ee828492296aaa5a96c00fe7ebc684675b55d6dd25497b80000000093550d1aa3aa2aa8ff87ffffff,0x3ddc58eecb1aa296ceace25a9ed67fd0f95513edac2d22caa927d359ed5ec4b5552cf37b8b2c00b2cb0]) (by decide +kernel)))
  have e5 : 101 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (Y n29h 61 512 [0x8e4927fca2ff3fffffff0ffa2dffa699ff7fdbeffffe04c44408280f922a434080930fd232424983fffffff24a487ffff23bfa39fc63fff4ab3fffbfede7ffff,0x78bc96deff97dffffffeffffdc487ffa51463ffe31fffa599ffe837fff849248000039248000039248b84a69552a212493a48e0674f243db3c924272a44a093d,0x9b1e020a0000c77e89c9b535bf5c5a4d4f7770c20400079a01c000fc87030bc6678c490132a6378b2991e18c637fa318c633e23194d362ea6c5a78b8f16536,0x1537ff87ffffffff87e31fffa659ffec57bffd3cb95fffff9516a0e4b51ddddddddddffffffffff9cdefc3fe8d7fe31fffa5d9fffdfffc00003b803b8c2fd71b9,0x12c24b494a4d42a07f4632bb2a1494eb110a091ca352ac793eba5e3232b9d8b99effb3d23be08a11ec965743a817f77777e737bf00000003b2006354cb44ee9d5,0x1d400001f87ecb75145f0660aa6d44bd8297df04508f9098c902483920e7fcd6a9d452da4cece92741c9241c68a487c1544be0e0e0e7f3f603d02f2ab290cca0,0x1924924090e2ce9274054af64072491accf24f0088a4501c9246125d50c9c9ffc2b23d51248f506a48a06f4e0f28949a9079ba82a95428f5b68195d4b5602bbd,0xc26b1309b555a9c5b89a534313ac6cad3492f8329b78c6361bd0ef83]) (by decide +kernel))
  have e6 : 13 = n29d6.length:=by decide +kernel
  have f7:=S n29cfg (nx:=n29x6) q6 e6 rfl
  have q7 : L n29T 7 n29d7:=(f7 n29d7 (U 128 73 [0x7e1e407852aa51821e5d6a61e7bd8f127077d263079b022c3]) (by decide +kernel))
  exact hh4 n29B q7 (by decide +kernel)
def n30T:=0x7f207f207f207f2
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zNil))))))
def n30C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 10 8 8 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 402) (J (J (J (V 482) (V 564)) (J (V 566) (V 579))) (V 563))) (J (J (V 271) (V 451)) (J (J (J (V 94) (V 416)) (J (J (V 106) (V 254)) (J (V 430) (V 453)))) (V 346))))
def n30d3:=F Wd 563 (Y n30w 579 1024 [0x6673bb54ce3])
def n30x3:=(B n30d3)
def n30d4:=F Wd 563 (Y n30w 579 1024 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n30x4:=(B n30d4)
def n30d5:=F Wd 563 (Y n30w 579 512 [0xd39])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh4 n30B q5 (by decide +kernel)
def n31T:=0x7f0020007f002
def n31R : List Nat:=[0,1,2,3,4]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x11111111,5,[2,3,4],false),(0xaaaaaaaa,5,[2,3,1,4],false),(0xcccccccc,6,[2,3,0,4],false),(0xffff,5,[3,0,1,2],false),(0xaaaa5555,6,[2,3,1,0],false),(0xcccc3333,8,[2,3,0,1],false),(0xf00ff00f,6,[0,1,2,4],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x64200) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x84361) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x84216) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2965) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x84268) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x84286) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n30B n30L (by decide +kernel)) (zNil))))))))
def n31C:=(BC (C 65536 14 4194304 23 [0xa4019a90065a4018a90061c0000290021a4008200000a40116900410000018000040000080000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,12,13,14,15,16,17,18],[0,2,3,4,5,6,7,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 14 8 24 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n31h : Code:=(J (J (V 3) (J (J (J (V 11) (V 12)) (J (V 13) (V 14))) (V 2))) (J (V 1) (J (V 0) (J (J (V 9) (J (V 4) (V 5))) (J (J (V 6) (V 7)) (J (V 8) (V 10)))))))
def n31d7:=F Wd 563 (Y n31w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 8:=by
  have f7:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 6) rfl rfl
  have q7 : L n31T 7 n31d7:=(f7 n31d7 (Y n31h 14 16 [0x72a5b0bfc73bf7e5c8aa8aacf7986ec60bb1ab1]) (by decide +kernel))
  exact hh4 n31B q7 (by decide +kernel)
def n32T:=0x2ccce0002ccce
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xaaaaaaaa,4,[2,1,3,4],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x86341) n2B n2L (by decide +kernel)) (zNil))
def n32C:=(BC (C 65536 2 131072 30 [0x200820000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,6,7,10,11,14,15,17],[0,4,5,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 2 10 22 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n32d4:=F Wd 563 (Y n32w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 2 512 [0x4]) (by decide +kernel))
  exact hh4 n32B q4 (by decide +kernel)
def n33T:=0x2dcde0002dcde
def n33R : List Nat:=[0,1,2,3,4]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0xaaaaaaaa,4,[2,1,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,5,[3,0,2,1],true),(0xa0a0a0a,3,[3,1,4],false),(0xaa00aa,3,[2,1,4],false),(0xf000f,3,[0,1,4],false)]
def n33z1 : List SliceD:=[(0xff,4,[0,2,1],true)]
def n33Z : List SliceD:=(n33z0 ++ n33z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (zAppend (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x86341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x2685) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n33R n33T n33z1 from zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zNil)))
def n33C:=(BC (C 65536 9 8388608 22 [0x3800004000006000020000028000060000040000040000000000]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,3,4,6,7,10,11,12,14,15,17],[0,5,8,9,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 9 12 20 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n33h : Code:=(J (J (V 0) (J (V 7) (V 2))) (J (J (V 3) (J (J (V 9) (V 5)) (J (V 6) (J (V 4) (V 8))))) (V 1)))
def n33d6:=F Wd 563 (Y n33w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 7:=by
  have f6:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 5) rfl rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (Y n33h 9 16 [0x1451596a9cdf77fe7f3eff084349523a63f3]) (by decide +kernel))
  exact hh4 n33B q6 (by decide +kernel)
def n34T:=0x7f007f007f007f0
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x6241) n1B n1L (by decide +kernel)) (zNil))
def n34C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 5 7 9 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n34d4:=F Wd 563 (Y n34w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh4 n34B q4 (by decide +kernel)
def n35T:=0x6f606f606f606f6
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x643) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil)))))))
def n35C:=(BC (C 65536 13 4194304 23 [0x280000a4010a10042a9190a9004584011624542a91506000004000018000000000080000]))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 13 8 8 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (V 402) (V 451)) (J (J (V 438) (J (V 94) (V 271))) (J (J (V 346) (V 563)) (J (J (V 99) (V 430)) (J (V 564) (V 579))))))
def n35h : Code:=(J (J (V 1) (J (V 4) (V 2))) (J (J (V 3) (V 0)) (J (V 13) (J (J (J (V 5) (V 6)) (J (V 7) (V 8))) (J (J (V 9) (V 10)) (J (V 11) (V 12)))))))
def n35d3:=F Wd 563 (Y n35w 579 1024 [0x31b9711f075])
def n35x3:=(B n35d3)
def n35d4:=F Wd 563 (Y n35w 579 1024 [0xc4db835])
def n35x4:=(B n35d4)
def n35d5:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 16 128 [0x569]) (by decide +kernel))
  have e3 : 3 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 16 128 [0x228733efbade1101]) (by decide +kernel))
  have e4 : 2 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (Y n35h 13 32 [0xafd24b1c73d973c694ad641d294]) (by decide +kernel))
  exact hh4 n35B q5 (by decide +kernel)
def n36T:=0x246f2660246f266
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,2,10),(4,5,21)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,4,[2,3,4,1],false),(0xaaaaaaaa,4,[4,2,3,1],false),(0x33333333,4,[4,2,3,0],false),(0xcccccccc,4,[2,3,4,0],false),(0xf0f,4,[0,3,1],false),(0xf0f0f0f0,6,[1,3,0,4],false),(0xff00ff,5,[2,4,1,0],false),(0xff00ff00,4,[0,2,1,4],false)]
def n36z1 : List SliceD:=[(0xffff,6,[0,1,3,2],true),(0xffff0000,5,[0,1,2,3],false),(0x50505050,3,[1,3,4],false),(0xaa55aa55,6,[2,4,0,1],false),(0xaa00aa00,3,[1,2,4],false),(0x5555,3,[1,3,2],true),(0xc0c0c0c0,3,[0,3,4],false),(0x33003300,3,[0,2,4],false)]
def n36z2 : List SliceD:=[(0xcccc,3,[0,3,2],true),(0xf00ff00f,6,[0,1,2,4],false),(0xf000f0,4,[1,4,0],false),(0xf0f0,4,[0,1,3],true)]
def n36Z : List SliceD:=(n36z0 ++ (n36z1 ++ n36z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (zAppend (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x65290) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x37581) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x37509) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x65218) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84126) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x40268) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x81462) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z1 from zCons (mkMap (m:=0x6852) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x47297) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x61431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4630) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z2 from zCons (mkMap (m:=0x4612) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x40126) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n3B n3L (by decide +kernel)) (zNil)))))))
def n36C:=(IC 16 (BC (C 65536 16 16777216 21 [0x390042580000800000700000600000780000480000980000680000380000300000180000100000080000000000500000])) (BC (C 65536 11 16777216 21 [0x280000400000490066990046490061900000880000990041290042410023200000])))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,2,5,6,9,12,13,14,15,17,18,22,25],[0,3,4,7,8,10,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 27 13 19 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 487) (J (V 271) (V 346))) (J (J (V 402) (V 451)) (J (J (V 563) (J (V 127) (V 177))) (J (J (J (V 61) (V 231)) (J (V 383) (V 466))) (J (J (V 478) (V 565)) (J (V 567) (V 579)))))))
def n36h : Code:=(J (J (J (J (V 5) (V 4)) (J (J (J (J (V 24) (V 25)) (J (V 26) (V 13))) (V 12)) (V 6))) (J (V 3) (J (V 9) (V 0)))) (J (J (J (V 8) (J (V 11) (J (V 10) (V 21)))) (J (J (J (J (V 14) (J (V 15) (V 17))) (J (J (V 18) (V 19)) (J (V 22) (V 23)))) (V 7)) (J (V 27) (J (V 16) (V 20))))) (J (V 2) (V 1))))
def n36d5:=F Wd 563 (Y n36w 579 512 [0x4a76b])
def n36x5:=(B n36d5)
def n36d6:=F Wd 563 (Y n36w 579 1024 [0x10f7cde9bca57c8ca729cca72d994e4b329c87])
def n36x6:=(B n36d6)
def n36d7:=F Wd 563 (Y n36w 579 512 [0x4a72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 8:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 16 128 [0x2f1121]) (by decide +kernel))
  have e5 : 1 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (Y n36h 27 32 [0x17ce9fa5b6fafdc93faf5f5ecfcfdfbbff92e2edabbf56cd2f1baf9fedf7263b3b6affd7d7807e173fefddffc2673ce0624972a71286a933250bdf521e492edf,0x31922a9529d11488858a90fbf096ccd8d5b2e7fcf22f9bf5fb810dac65b7f3d2b65d28f23abc69]) (by decide +kernel))
  have e6 : 7 = n36d6.length:=by decide +kernel
  have f7:=S n36cfg (nx:=n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7:=(f7 n36d7 (U 64 85 [0x20924521a24964815420520924815b84540821020924814e80540821075c7de]) (by decide +kernel))
  exact hh4 n36B q7 (by decide +kernel)
def n37T:=0x3d5c00003d5c0
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x55555555,7,[3,1,2,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[3,4,0,2],false),(0xf0f0f0f,5,[3,4,0,1],false),(0x550055,5,[1,2,4],false),(0x3030303,4,[4,0,3],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x82640) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x42806) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x42086) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x26004) n1B n1L (by decide +kernel)) (zNil)))))))
def n37C:=(BC (C 65536 9 4194304 23 [0x1006b0401a410067040196800008000008000060000100000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[6,7,8,10,12,14,15,16,17],[0,1,2,3,4,5,9,11,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 9 9 23 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 487) (V 579)) (J (J (V 271) (V 346)) (J (V 402) (V 451))))
def n37h : Code:=(J (J (V 0) (V 3)) (J (J (J (J (V 8) (V 9)) (J (J (V 4) (V 5)) (J (V 6) (V 7)))) (V 1)) (V 2)))
def n37d7:=F Wd 563 (Y n37w 579 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 8:=by
  have f7:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 6) rfl rfl
  have q7 : L n37T 7 n37d7:=(f7 n37d7 (Y n37h 9 16 [0x6a8379b5ab252445093bfffeefd3c]) (by decide +kernel))
  exact hh4 n37B q7 (by decide +kernel)
def n38T:=0x22e022e022e022e
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x4271) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n3B n3L (by decide +kernel)) (zNil)))))
def n38C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 4 5 11 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (V 127) (V 271)) (J (V 563) (J (V 76) (V 438)))) (J (J (V 346) (J (J (V 482) (V 566)) (J (V 579) (V 61)))) (J (V 451) (V 402))))
def n38d2:=F Wd 563 ((U 512 56 [0x648fe4c]).take 3)
def n38x2:=(B n38d2)
def n38d3:=F Wd 563 (Y n38w 579 1024 [0x5f70b98c9f1d])
def n38x3:=(B n38d3)
def n38d4:=F Wd 563 (Y n38w 579 1024 [0x12babee627c84f99d])
def n38x4:=(B n38d4)
def n38d5:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6:=by
  have f2:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 1) rfl rfl
  have q2 : L n38T 2 n38d2:=(f2 n38d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n38d2.length:=by decide +kernel
  have f3:=S n38cfg (nx:=n38x2) q2 e2 rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh4 n38B q5 (by decide +kernel)
def n39T:=0x6ee06ee06ee06ee
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xff00,4,[0,1,2],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x1642) n3B n3L (by decide +kernel)) (zNil))
def n39C:=(BC (C 65536 1 2 512 [0x0]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 1 8 8 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n39d4:=F Wd 563 (Y n39w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n39B q4 (by decide +kernel)
def n40T:=0x3ce03ce03ce03ce
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n40C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 4 7 9 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n40d4:=F Wd 563 (Y n40w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 5:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh4 n40B q4 (by decide +kernel)
def n41T:=0xfb88a000fb88a
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x55555555,6,[2,4,1,3],false),(0xaaaaaaaa,5,[2,3,1,4],true),(0xcccccccc,4,[2,4,3,0],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xf0f0f0f0,4,[3,1,0,4],false),(0xff00ff,4,[0,4,1,2],false),(0xff00ff00,4,[2,1,0,4],false),(0xffff,6,[3,1,2,0],false)]
def n41z1 : List SliceD:=[(0x99999999,6,[0,2,3,4],false),(0x11111111,5,[2,3,4],false),(0x22222222,4,[2,4,3],false),(0xaaaa,4,[2,3,1],true),(0xc3c3c3c3,5,[1,4,3,0],false),(0xc0c0c0c,3,[0,4,3],false),(0xcc33cc33,5,[1,4,2,0],false),(0xcc00cc,3,[0,4,2],false)]
def n41z2 : List SliceD:=[(0x3333,4,[3,0,2],false),(0xf00ff00f,5,[1,4,0,2],true),(0xf0f0,3,[3,1,0],false),(0xff00,3,[2,1,0],false),(0xa500a5,4,[4,1,0],false),(0xa050a05,4,[4,1,0],false),(0x82828282,3,[3,1,4],false),(0x44441111,5,[2,3,1],false)]
def n41z3 : List SliceD:=[(0x50055005,4,[4,1,2],false),(0x30033003,4,[4,0,2],true)]
def n41Z : List SliceD:=((n41z0 ++ n41z1) ++ (n41z2 ++ n41z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (zAppend (zAppend (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x48360) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x94261) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x56319) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x48072) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x82147) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x40872) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x81247) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x2749) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n41R n41T n41z1 from zCons (mkMap (m:=0x86422) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46301) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x56339) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x46012) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x53639) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n41R n41T n41z2 from zCons (mkMap (m:=0x2705) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x49926) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x2147) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20656) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26056) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63441) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64260) n17B n17L (by decide +kernel)) (zNil))))))))) (show hh0 n41R n41T n41z3 from zCons (mkMap (m:=0x26640) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27704) n1B n1L (by decide +kernel)) (zNil)))))
def n41C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0x10060390040800000480000500000380000400000000000580000300000280000200000180000080000100000900000])) (IC 16 (BC (C 65536 16 16777216 21 [0x10066a80000028663028b61010061026160a00000010063c80000010062010042980000780000110041490020680000])) (BC (C 65536 16 16777216 21 [0x900690100454900224900218900474a20218900455900425a4642b00000410062410061810023b80000010041510022])))) (IC 16 (BC (C 65536 16 16777216 21 [0x2614271004101006b028b2259004602856b0285424900414a692202826b6100414a2120c10047028b6060000009006a])) (IC 16 (BC (C 65536 16 16777216 21 [0x28562028962c00000428a624286620288618900600260618800008900228a8e22010047028f21010065010021024262])) (BC (C 65536 3 262144 28 [0x10022a01968b21])))))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[2]],[1,3,7,11,12,13,15,16,17,18,19],[0,2,4,5,6,8,9,10,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 83 11 21 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (J (J (V 564) (J (J (J (J (V 40) (V 41)) (J (V 138) (V 307))) (J (J (V 317) (V 394)) (J (V 398) (V 430)))) (J (J (J (V 481) (V 494)) (V 140)) (V 528)))) (J (V 271) (J (J (J (V 438) (J (V 500) (V 152))) (V 567)) (J (V 568) (J (V 70) (V 499)))))) (J (V 402) (J (J (J (J (J (V 312) (V 435)) (J (V 480) (V 534))) (J (J (J (V 28) (V 29)) (J (V 38) (V 39))) (J (J (V 47) (V 80)) (J (V 84) (V 191))))) (J (J (J (J (V 199) (V 236)) (J (V 331) (V 354))) (J (J (V 356) (V 401)) (J (V 408) (V 424)))) (J (J (J (V 484) (V 498)) (J (V 507) (V 510))) (V 536)))) (V 563)))) (J (J (V 451) (J (J (V 579) (V 565)) (V 346))) (J (J (J (J (J (J (J (V 511) (V 539)) (V 156)) (V 501)) (V 388)) (V 508)) (J (J (V 566) (J (V 569) (J (V 545) (J (V 27) (V 32))))) (V 482))) (V 487))))
def n41h : Code:=(J (J (J (V 3) (V 83)) (J (V 1) (J (V 2) (J (J (J (V 17) (J (J (V 45) (V 47)) (J (J (V 82) (J (V 29) (V 30))) (V 65)))) (J (V 44) (J (J (J (J (V 32) (V 38)) (J (V 42) (V 57))) (J (J (V 60) (V 61)) (J (V 67) (V 74)))) (J (J (J (V 75) (J (V 24) (V 31))) (J (J (V 35) (V 36)) (J (V 41) (V 43)))) (J (J (J (V 50) (V 51)) (J (V 54) (V 55))) (J (J (V 58) (V 59)) (J (V 62) (V 63)))))))) (V 19))))) (J (J (V 0) (J (V 16) (J (J (V 5) (J (V 23) (V 14))) (V 6)))) (J (J (V 4) (J (J (V 13) (J (J (J (J (J (J (V 64) (V 66)) (J (V 69) (V 70))) (J (J (V 72) (V 73)) (J (V 76) (V 77)))) (V 71)) (V 9)) (V 12))) (V 11))) (J (J (J (V 8) (J (J (V 21) (J (J (J (J (V 78) (V 79)) (J (V 80) (V 81))) (V 33)) (V 22))) (J (J (V 68) (J (V 39) (V 49))) (V 40)))) (J (J (J (V 46) (J (V 27) (J (V 25) (V 26)))) (V 10)) (J (V 18) (J (J (J (V 37) (V 48)) (J (J (V 34) (V 52)) (J (V 53) (V 56)))) (J (V 15) (V 28)))))) (J (V 7) (V 20))))))
def n41d3:=F Wd 563 (Y n41w 579 1024 [0x15b432bb8d91a3e9ef423a19526])
def n41x3:=(B n41d3)
def n41d4:=F Wd 563 (Y n41w 579 1024 [0x3ca06e87cb1a50e8d184dbef53a1f2a2dc03b16dca0e52c050e513a583ee5158133ed027f79963a7f7a91d33af223a65687dea04772a0e4ddf0ad13743e50345,0xf1b6f9501c3f5e36462ba7f70c13e311ef43])
def n41x4:=(B n41d4)
def n41d5_0:=F Wd 563 (Y n41w 579 1024 [0x3d3e46567dbf2ad0f9cea04f9db0f3a65684cad43374cad0e0aab595a81cea3c88ee56a0477dea29ba60aafdc69ebee56d81374c155fb8f439506ebee5202c5,0x940c81ecfb2a2c1ca40b41f72908e2f4fecd794b51741339556bfbd409f2abf699963a7cad0fbd448e9f2b4395a83b17bad4cc7374fa8f43a8f52cdd3e568905,0x185cae4025721b936f671825f2da94be5acabf756afdd45719c9b9f65fdf5a3af29652e87dc6960edce94277290a22f4f9413e5687b3eca0609b90dce557ee3af,0x2f496c])
def n41d5_1:=F Wd 563 (Y n41w 579 1024 [0x4d67cc3567cb5904f955013e530a509fdd67cb44613e530650e515827cacb6f4f95a51df6568377cf67d95b91dc7c2e1f2fa3141c7dc618df75fb86aa67dad4,0x3b6f9cb9f18])
def n41d5:=(n41d5_0 ++ n41d5_1)
def n41x5:=(I 64 (B n41d5_0) (B n41d5_1))
def n41d6_0:=F Wd 563 (Y n41w 579 1024 [0x1e845f31ea073a961e772b50322f72b50cddcad488efb25f62b5039d479a6ee56a29bbecaaf2a340e523cf5f7d955e547a1cad78ebee3955e56a0285ee56a0245,0x772038e4be462afd92dad5f657f3b9f656a0729332c772b5123bb2be56a39ba7cad0e56a59bb95a82617b95a82597a7cad0e3955edc97c8c2feececae6af9b39,0xe32b9abee7d9b39e8b39eb28ebcacb5794ae9743eca4b072b4a13b95a87d17becad40b77d95a9e6eecaf95a85017bd9f6557b9f656a41f7290952f4f95a1ca])
def n41d6_1:=F Wd 563 (Y n41w 579 1024 [0x25fdbbc52e272b9037319cf8e4c7b3bcc5b3857357f64b6be4617cc317cb4452f9670a5f2c99555ad5f2aad5e5345794c616bcaa8af29892d7ecbfbb3b72a3d4,0x67f66b3e46209f29a027ca8f7b95b91d03e397c7d9af1c8c41c72a306bfb])
def n41d6:=(n41d6_0 ++ n41d6_1)
def n41x6:=(I 64 (B n41d6_0) (B n41d6_1))
def n41d7:=F Wd 563 (Y n41w 579 1024 [0x33e56f71ca0ece70e4fd9f64be4617cf42af2a3d4ee56a79bb95a963b95a8f3b95a9a6ee527afb95aeb])
def n41x7:=(B n41d7)
def n41d8:=F Wd 563 (Y n41w 579 512 [0x3cad4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 9:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 128 73 [0x53ab529a796000452e00034aa48990ad593924f50954a7325d6]) (by decide +kernel))
  have e4 : 24 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(A (f5 n41d5_0 (Y n41h 83 128 [0xec8e498e4375884923924a4be49494b621ad1579d3255492410ddb93f4b7eb569270ac955c70ad256ade77d483bbc9fb127bb89253726e3cb927eff7bb09292,0x15f128a5cf1bad4b31bc6b6e13947dc1bb7b52e4e90aceb3aeb51bdb8dddbb76edf9c7ee6eddbd985dd96b76eddebbd98de7b9be28b5bb76eddb96dc4ec45e7,0xfc1b2fcb8260a99b76e4aad24e8ac9356eeb492514bee6f4c1092eed56608b2cfba5dfdfbe35fbe08b0ccb0945232a4d49526addbaafdfef7e2c33c957dd2f6e,0x207d2effff5bbdc68450eed8a143bb32e4ace20f415ef5bb7247fa3ebdeb76ff]) (by decide +kernel)) (f5 n41d5_1 (Y n41h 83 128 [0xa1ddaa40b6749792e755f777d512ffc9ef1c91569cd309449fae24ae271cf9257688a54b76ea4a920124b76e4924d68ddbcad6b76eb5bb7aef9e2d6f7dc156dc,0x477a939e77d50739a57873c59dfff2e4e684925bb8926cccf3ffd9771debbb65dd726f6ab6277]) (by decide +kernel)))
  have e5 : 86 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6:=(A (f6 n41d6_0 (Y n41h 83 256 [0xbcffead3ff24bdffbf93bffd3fc77fd16bc952e755f22dc59694cc2d79792a171749f4e4b9c0f1697822cb45b8b46aea092abab4999203ebfffc7400a901c30,0x3ffbcffeb33ff248ef99ff3bfd556fd6adfed6fc92493f24925567c92a90ae24b3b5df5c4a5de48e7eab3e4edda49ffc76d1db1dbdaf778ef1ffff93fffc9c4e,0x9a000a03c0016a1a36aeddbb41a005480e18124927e4924ac4f9267724ce574bc2b89d9daefae27eb13e4edda49ffc76d9dccf3b99d5470e1c3876c76ffff93f,0x133249618582199a3a6833054e22b7b2588e5761332b90a2bd0a2495f8437246f7a6827b320a29ef2588e4920124aa926649a16a1a3de300d8c01f5ffc8008f8,0x2180ff6f8f9a00fa85ffc8f83002a4070c156bdc7cd1f50bffc3434300b557c4e628a05618e1a00500738f050001b000fa5dffde52929f4ba824aaead2664bbd,0x1fb9f6f9ffc93b7fbfcf4fafd557fe555ffd5252bf52aaa2eb4e500d3557fffff6fc9335c8a69ab5402732c2a66aaaa0cc153306482c621a00141edeeced3f0c,0x1ef59e7ffbefffd6ef5b3b8deffbde8331b4ba6f7acdde99ffc97ffeefba903306a5df77dde933fffff6eb69cf7fd3306636974d0ddd3ffec93fff93fffd8a32c,0xa49ea240364340e439b621ee2a3a23504955d5a4cc91999a7fff4cfff699dfffadb8d1fe998331b4ba3f5badf6fffffffda236fffdfdbe7ff3ffd1c27fbfefff,0x15be35bb6435b99fbd7f03845bda8bab62760adfce68be73f9c0da44fb291eef37005b3a9ad012f350bf16aaadd3cbadbe2719e491a2727492c789752aadd5b92,0x2f537179790495593a5b5e46973aaf913965bd2492294cc2d2f2f2542e2e93e9c914bc601a04a274592092e7e7f3840177bded9d779ba79bb7f2e739efeef74c,0x6721f3fc6a6a6a6a5eccc7ccde53352f4f7af2f254689d93322727def9f9d8a39cdef65b7cd98dc77eb36e5199b7b25967ce7fedb37b279c0f6d2f0492bcda27,0x5ee2f2ea5469de7dd3f47888c993d3e933333799d325d619fdc9d9aeea9f9da3ec4b915d5e469573fc5c97dca8f88d5d411a4aaead266494d2e5ef8f614fc97,0x150af60c43c1a0c00a9030c197759b331c2ed3bb9cd6f9cfe755f16978d165a4a728b46aea08d25575693325df77c6a6a7d352a93ef011f21f77be53352a714c4,0x290489d3d192ab414e557c8a2ba8d468148244b255664c9e9f499999c1ce992f50d72eeae327667db84143400b55222420d9a018091a409d3b157b80ec03cd0f,0x3110807ecf0dbd821e3540c1eec3b0e04343411b4180072a541efb40ec0c4ad471e9d4742c1d4700aa96a2ba8d4682d5d]) (by decide +kernel)) (f6 n41d6_1 (Y n41h 83 256 [0x801ea9507b0606c0c992b504ac8882572b95aac45b2d14bcc533838b5b205948a0aace5e8a43c2cb99f2e08ae1605aabcb9830601959800a9983301490660fff,0x14a86ddb94e00ec03d97061e0d1d003d42a541ec00600d8301f340063e1e6806001f50a950ffc0ec00899d0448c0606fa02439547248d01d4900ec3e07487831d,0xa3264c19a4ccd33251adf8c96330c66a6a60cd5333522af50d1a3069192a66a64c18334999a664ba4346b67bf192c6638ef4cf46d022a7418da0c07f40036a85,0x57be355c8adaafbc6c71b1823e1e3e4da5d891cc993d00999988686825ea1a35b3daf7c64b198ebaa322ecf9a94b7115d46aaca4f29a407246a480ea68c9558e,0x1f73983d9639c738639d313cb794517330b58f0b2587eee3b54461cb2f3766e03a699bde9830012b6beb33eb7fff8edf569f8a7ffd14575194f5122592ab348b,0x1fffa3bbef57fd5e8899d1f5ef7abd56edfff327d3381868d6cf64b198e4a3d48d466aa69148d92ab240e9f4d34d306003f959f2b6b7b76b0ec3edda974de9be,0xaa92abef13ef7965a7949a7122e8a493d24bd0a452f2f248155f25269c90ba8e55969e55494aed5f2aaeddaa2f4e5e9e87f7bde9ef4454e827a57a4f7ae1093d,0x1a187f453e5ae335043b76927ffdbb5b66e9a6dfe7f9e1e3c26a04f7bd3d79792a0cf6666f337833066499925e88a3e4bc9524a557d4e485c95c4a9c451659249,0x24979249f92493453e498085fe13b3bc99f7386a7258ecafc24bc93f3f50ec96584924ec93b679662f7dd4a18497bcde4ffe82333dfbdef7bdbddeed13de5f4,0xa5c9634f0b0c]) (by decide +kernel)))
  have e6 : 98 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7 : L n41T 7 n41d7:=(f7 n41d7 (Y n41h 83 512 [0x4b70b51fadf5def799de67799de67afacbd7af7af5ef5ebdebd7b33bde677d7aef7d7aef5c42b42c42bc7eb2eb96fd65eb2f597acbae3bde3bc778ef1de3bc7,0x4706bd72fae4bd0bc12ec05f842d72eba952d4b0aa0d77d779799cf338121eaa67572f42fa84a703fa12e40f78da952045c5d81cb062387d7aef7d7aef5dc2cc,0x26882572b959a674c9029662d3645faf7ab4c7029aa28f95a69cdb0cf3fb3bbdd38d399605aaba77fca702967de1430d33a90864836a62811917607d3b06e2b,0x9f22d9d62f2d7ed9f6753dc5b1bd64e7e9b27f13efc09f6364e91393bcb2a44a68778f4eb9e3144ff9e3a45bd8d67b8871f593b258463ecdd5aeffbff976035c,0x11c0e557bbdef7bc3c32e10d02bdef57aed7615433d999999987666660caacf660f660ea8cc2011980ec36ac36ac1998bf1e678b2c1e2163c6380f50ed02d7b,0x76849c0c68699204ac7b44a447c7ed2e40a78928f0c88c68699a192052d41cac8a38df29a1541d20daa7e2ec6d2bc7bac62463dcd7bbc21a1ee8e8180ef7646c,0x3bf36ead321ea75335da55397bcb1bcb1bcb19ba331be231932665868e8c3997bdef3bdef67f8db66363d6db6d99ecbd998b33333333318ecccccc3b6d35eb0d,0x11cd8c74bba277a97434334bae4bae4b9f28279e8c10aa227962446f9e5244f99e2cd4cb53354586435decd6bdab622bcbc7b9ad1ee2d9ebda9d753ace6cfaa7,0x1e934c334e997e186c32cb8c886cb86699d4ac7b44a447c25b8b95d1470a0e20a2062026cd490f5a2a6d737236275553ab8f50ed0e190d712c44bad228a1643c,0x5999f719ef7bda51999993319ef7bd930cf14512336ccccdb67bdef7bf7bdef7bded9999877b33d999876661d99876661d99876661d9e66185530de7ac19f55c,0x15b450a88bf3fc5f8b52a44a888b57a96be551c57bd3d6b2f7b7edede88bf43e22fc7c88b556c45ab3ead321c5de5bcb7bfc2eff28bbd5ef174f42e2ecf638466,0x9aa61bf23f61af5cbde6f32f42fae4cd70d121b0d2710910b366a887b2cd72eb965b70b8142cf10ccb678e6c63f38d77d7797f39fce799f39fce7f3b7bd97e,0xad22c66d9b6fafbae5bdc137159b3f4dace6f5eb2cb5bc88c2df5ebbcb2ac57c2df5ebbd9d0d915d1591e2ef177d77d77bde2ef1778bbc5cbd2b939439c5ac,0x238ef38c668a47d7aef69c665947d7aef67c36c]) (by decide +kernel))
  have e7 : 15 = n41d7.length:=by decide +kernel
  have f8:=S n41cfg (nx:=n41x7) q7 e7 rfl
  have q8 : L n41T 8 n41d8:=(f8 n41d8 (U 128 73 [0x159370a1556f8acb5ae591550660bc3330cd432b8cb6305531186e88ce23488b022d081820608]) (by decide +kernel))
  exact hh4 n41B q8 (by decide +kernel)
def n42T:=0x18a018a018a018a
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n17B n17L (by decide +kernel)) (zNil)))))
def n42C:=(BC (C 65536 5 2097152 24 [0x190043c00004000010000000000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 5 4 12 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42w : Code:=(J (J (V 402) (J (V 563) (J (V 55) (V 194)))) (J (J (J (J (V 155) (V 254)) (J (V 466) (V 579))) (V 271)) (J (V 346) (V 451))))
def n42h : Code:=(J (V 0) (J (V 1) (J (J (V 4) (J (V 2) (V 3))) (V 5))))
def n42d3:=F Wd 563 (Y n42w 579 1024 [0x3ca143e6])
def n42x3:=(B n42d3)
def n42d4:=F Wd 563 (Y n42w 579 1024 [0xa78eae3b15c77971d6])
def n42x4:=(B n42d4)
def n42d5:=F Wd 563 (Y n42w 579 512 [0xf1d])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 6:=by
  have f3:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 2) rfl rfl
  have q3 : L n42T 3 n42d3:=(f3 n42d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n42d3.length:=by decide +kernel
  have f4:=S n42cfg (nx:=n42x3) q3 e3 rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (Y n42h 5 16 [0x554006ebe3bf550]) (by decide +kernel))
  exact hh4 n42B q5 (by decide +kernel)
def n43T:=0x2fe02fe02fe02fe
def n43R : List Nat:=[0,1,2,3]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n43C:=(BC (C 65536 1 2 512 [0x0]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 1 8 8 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=(J (J (V 402) (V 451)) (J (V 579) (J (V 271) (V 346))))
def n43d3:=F Wd 563 (Y n43w 579 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 4:=by
  have f3:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3:=(f3 n43d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n43B q3 (by decide +kernel)
def n44T:=0x246f2760246f276
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xaaaaaaaa,4,[4,2,3,1],false),(0x330033,3,[0,2,4],false),(0xcccccccc,4,[2,3,4,0],false),(0xf0f,4,[0,3,1],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[2,4,1,0],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff,6,[0,3,1,2],true)]
def n44z1 : List SliceD:=[(0xffff0000,5,[0,1,2,3],false),(0xaa55aa55,6,[0,1,2,4],true),(0xaa00aa00,3,[1,2,4],false),(0xc3c3c3c3,6,[3,4,1,0],false),(0xc0c0c0c0,3,[0,3,4],false),(0x33003300,3,[0,2,4],false),(0xcccc,3,[0,3,2],true),(0xf00ff00f,6,[0,1,2,4],false)]
def n44z2 : List SliceD:=[(0xf000f0,3,[4,1,0],true),(0xf0f0000,4,[0,3,1],false),(0xff,4,[1,2,0],true),(0xff0000,4,[1,2,0],false),(0xf00f,4,[0,1,2],true),(0xf00f0000,4,[0,1,2],false)]
def n44Z : List SliceD:=(n44z0 ++ (n44z1 ++ n44z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (zAppend (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x37581) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x65218) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86153) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x40268) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x81462) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4872) n24B n24L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n44R n44T n44z1 from zCons (mkMap (m:=0x18642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x93643) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x61431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42779) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4612) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n35B n35L (by decide +kernel)) (zNil))))))))) (show hh0 n44R n44T n44z2 from zCons (mkMap (m:=0x20147) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x14062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10426) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6643) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16642) n3B n3L (by decide +kernel)) (zNil)))))))))
def n44C:=(IC 16 (BC (C 65536 16 16777216 21 [0x4800003900403a4047500000210046600000280000900000400000700000300000180000000000080000200000100000])) (IC 16 (BC (C 65536 16 16777216 21 [0x410045a90046424566426645a10045890047790046190047110042410040410042800000780000390043310042680000])) (BC (C 65536 6 16777216 21 [0x980000380000590043390047410066580000]))))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,2,4,5,6,9,12,13,14,15,17,18,22,25],[0,3,7,8,10,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 38 14 18 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=(J (J (J (J (V 564) (J (V 39) (V 231))) (J (J (V 252) (J (V 68) (V 94))) (J (J (V 127) (V 177)) (J (J (V 69) (V 76)) (J (V 383) (V 391)))))) (J (V 487) (V 346))) (J (J (J (J (J (J (V 406) (V 430)) (J (V 491) (V 579))) (V 438)) (V 563)) (V 402)) (J (V 271) (J (J (J (V 565) (V 566)) (V 61)) (V 451)))))
def n44h : Code:=(J (J (J (V 10) (J (J (J (V 33) (J (V 15) (J (V 36) (V 16)))) (V 11)) (V 4))) (J (J (V 5) (J (V 20) (V 23))) (V 3))) (J (J (V 0) (J (J (J (V 8) (J (V 19) (V 37))) (J (J (J (V 17) (V 21)) (J (V 26) (V 34))) (J (J (J (V 13) (V 14)) (J (V 18) (V 22))) (J (J (V 25) (V 27)) (J (V 28) (V 29)))))) (J (V 6) (J (J (J (J (V 30) (V 31)) (J (V 32) (V 35))) (V 9)) (V 24))))) (J (J (V 1) (V 2)) (J (V 38) (J (V 12) (V 7))))))
def n44d3:=F Wd 563 (Y n44w 579 1024 [0x316a5e592e8])
def n44x3:=(B n44d3)
def n44d4:=F Wd 563 (Y n44w 579 1024 [0x155902e6a5e7f320458f5e2e8])
def n44x4:=(B n44d4)
def n44d5:=F Wd 563 (Y n44w 579 1024 [0x2bee649573b92ae6725468e80ce86cebe660abc02accbcfc730fb9e03ee7607e7a05cee8])
def n44x5:=(B n44d5)
def n44d6:=F Wd 563 (Y n44w 579 1024 [0x57c675f068ebebcce57dcf12bee764afb9992bee7a4ab9de7ee68])
def n44x6:=(B n44d6)
def n44d7:=F Wd 563 (Y n44w 579 512 [0x15f73])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 8:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3 : L n44T 3 n44d3:=(f3 n44d3 (U 32 102 [0x1b]) (by decide +kernel))
  have e3 : 2 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 64 85 [0x9a76265e65de5dd72728b]) (by decide +kernel))
  have e4 : 5 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5 : L n44T 5 n44d5:=(f5 n44d5 (Y n44h 38 64 [0x3644ff7dbf7d7bec8815913e671a87d284dddddddd806965ef7bc5454bf5a9dd5ad6b5ad50fa8ecce30c6180a50067ad6d4ce57549de9a1e899fd0141a201297,0xd0f5399919206c4933bb694a1a1a9daaa4ebed00a51f6440ac84f6d55f6d222]) (by decide +kernel))
  have e5 : 14 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6 : L n44T 6 n44d6:=(f6 n44d6 (Y n44h 38 64 [0x49e1899c41aad366ce76f0736f11ed787fb75b9363deab4ae710ad7f4af70428b6f2791a8d4267ca32ab01d4e615972ab27733cca1c0a5d5ffab3fff81ffffff,0x1a5e6b63dddd8189cdbfdd915e19dec4d0eb5bb18ed9bbfaf16cc7af6c056ef24f2721d8b4b48b64a4224133b599de54ccc0528f63031a67ff99a5b3348467b59,0x9fb49c6939391296cd4ed3333b2783a892492671d9befff6c6ec5accf1bc1dadfb6d8f60066e6ec5cb616f63c09c5fb6d8e]) (by decide +kernel))
  have e6 : 9 = n44d6.length:=by decide +kernel
  have f7:=S n44cfg (nx:=n44x6) q6 e6 rfl
  have q7 : L n44T 7 n44d7:=(f7 n44d7 (U 64 85 [0x1071c41261c79044d32441071c4227249248120b841071c420f248128b44aa9b2b]) (by decide +kernel))
  exact hh4 n44B q7 (by decide +kernel)
def n45T:=0xf7222000f7222
def n45R : List Nat:=[0,1,2,3,4]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,8,12),(3,4,12),(4,0,16)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x11111111,5,[2,3,4],false),(0xaaaaaaaa,4,[2,4,3,1],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[2,4,0,3],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xf0f0f0f0,4,[3,0,1,4],false),(0xff00ff,4,[0,4,1,2],false),(0xff00ff00,4,[2,0,1,4],false)]
def n45z1 : List SliceD:=[(0xffff,4,[3,0,2,1],false),(0xa0a0a0a,3,[1,4,3],false),(0xaa00aa,3,[1,4,2],false),(0x3030303,3,[0,4,3],false),(0xcccc3333,6,[0,2,3,1],false),(0xf00ff00f,6,[0,1,4,2],false),(0xf0f0,3,[3,0,1],false),(0xff00,3,[2,0,1],false)]
def n45z2 : List SliceD:=[(0x22221111,5,[2,3,0],false)]
def n45Z : List SliceD:=(n45z0 ++ (n45z1 ++ n45z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (zAppend (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x64200) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x56381) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x48316) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x82164) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n8B n8L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n45R n45T n45z1 from zCons (mkMap (m:=0x2784) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46031) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x2164) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z2 from zCons (mkMap (m:=0x64206) n17B n17L (by decide +kernel)) (zNil))))
def n45C:=(IC 16 (BC (C 65536 16 8388608 22 [0xf000014000038000048000000000060000088031110061700000c000014000020000020000160000200000080000])) (BC (C 65536 15 16777216 21 [0x1004719006611006b1a8f21128b65190021110065600000800000190061110045680000190060010020190045])))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[],[2]],[1,5,9,12,13,14,16,17,18,19],[0,2,3,4,6,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 31 10 22 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (V 563) (J (J (V 567) (V 579)) (J (V 565) (J (V 39) (V 73))))) (J (V 271) (V 346))) (J (J (J (J (J (V 78) (V 84)) (J (V 388) (V 395))) (J (J (V 482) (V 508)) (J (V 534) (V 536)))) (V 402)) (J (V 451) (V 487))))
def n45h : Code:=(J (J (J (V 5) (J (J (V 19) (V 14)) (V 31))) (J (J (J (J (J (V 30) (V 10)) (J (V 16) (V 20))) (J (J (V 22) (V 23)) (J (V 24) (V 28)))) (V 7)) (J (V 0) (J (J (J (J (V 9) (V 17)) (J (V 18) (V 21))) (J (J (V 25) (V 26)) (J (V 27) (V 29)))) (V 6))))) (J (J (J (V 3) (V 11)) (J (V 12) (J (V 2) (J (V 15) (V 8))))) (J (J (V 1) (V 13)) (V 4))))
def n45d5:=F Wd 563 (Y n45w 579 1024 [0xb3ddc87b9423bcbc])
def n45x5:=(B n45d5)
def n45d6:=F Wd 563 (Y n45w 579 1024 [0x1a7bb873c9c9759ddc59dd4721ddc811ddc9c])
def n45x6:=(B n45d6)
def n45d7:=F Wd 563 (Y n45w 579 512 [0xf772])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 8:=by
  have f5:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 4) rfl rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (U 32 102 [0x148d6b5adde8210858c]) (by decide +kernel))
  have e5 : 3 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6:=(f6 n45d6 (Y n45h 31 64 [0x7f33e3db4bb799f569ea4bb755bf3bff27b9f8738ffb53bb5be39595baa9fabd5666660abbb97bd55c0e2daaa5caaa669893551fffdb6ed5547f7affb7b7ab37,0x13a3a6acca6b6745b545eb37be9fbea2f4e8ebb45bb5fe0c140107801cfba1900dbb60d3765cc8583bafec00393deef100dbb60d2b5419d8bf3f7c78b3df92bf,0x643a68cd4]) (by decide +kernel))
  have e6 : 7 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7 : L n45T 7 n45d7:=(f7 n45d7 (U 64 85 [0x826ae99df9224d38e10c30ca0c30c30c30c30c32cb2e52cb2cb2cb2cb2cb0ca0c30c3]) (by decide +kernel))
  exact hh4 n45B q7 (by decide +kernel)
def n46T:=0x7e607e607e607e6
def n46R : List Nat:=[0,1,2,3]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0x9999,5,[0,2,3],false),(0xf00f,4,[0,1,2],false)]
def n46Z : List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n3B n3L (by decide +kernel)) (zNil)))))))))
def n46C:=(BC (C 65536 12 4194304 23 [0xa4008a10045c4010b00000a0000310021e00002000006000010000020000000000]))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 12 8 8 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46w : Code:=(J (J (J (J (J (J (V 405) (V 420)) (J (V 455) (V 463))) (V 566)) (V 563)) (J (J (J (J (V 478) (V 482)) (V 453)) (J (J (V 579) (V 55)) (J (V 94) (V 109)))) (V 271))) (J (J (V 346) (V 402)) (J (J (J (J (V 231) (V 383)) (J (V 430) (V 466))) (J (J (V 565) (V 567)) (J (J (V 69) (V 75)) (J (V 105) (V 108))))) (V 451))))
def n46h : Code:=(J (J (V 12) (J (J (V 5) (V 2)) (J (J (V 8) (J (V 9) (J (V 11) (V 6)))) (V 7)))) (J (V 0) (J (J (J (V 3) (V 10)) (V 4)) (V 1))))
def n46d3:=F Wd 563 (Y n46w 579 1024 [0x50a7491dd4e77b])
def n46x3:=(B n46d3)
def n46d4:=F Wd 563 (Y n46w 579 1024 [0x194615cbc7823814e817b839e3d3ba9e9cee67e97ec65a9e9d6e7a71b9d3a6a])
def n46x4:=(B n46d4)
def n46d5:=F Wd 563 (Y n46w 579 1024 [0x18abcfc74e97ec674f4e0e7a7353d3aa])
def n46x5:=(B n46d5)
def n46d6:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 7:=by
  have f3:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 2) rfl rfl
  have q3 : L n46T 3 n46d3:=(f3 n46d3 (U 2 512 []) (by decide +kernel))
  have e3 : 3 = n46d3.length:=by decide +kernel
  have f4:=S n46cfg (nx:=n46x3) q3 e3 rfl
  have q4 : L n46T 4 n46d4:=(f4 n46d4 (U 16 128 [0xdac51a61ada05e4a709]) (by decide +kernel))
  have e4 : 14 = n46d4.length:=by decide +kernel
  have f5:=S n46cfg (nx:=n46x4) q4 e4 rfl
  have q5 : L n46T 5 n46d5:=(f5 n46d5 (Y n46h 12 64 [0xbd54ce91fdfb9cc7fd7fde503f88e71f947fd187ffb6f6fcd3f744f6e8353cfff4d4d28310a6a79606d587aadad40b553cee5645c5ed2357954c167b6aa348d5,0x2444445763a1d7]) (by decide +kernel))
  have e5 : 7 = n46d5.length:=by decide +kernel
  have f6:=S n46cfg (nx:=n46x5) q5 e5 rfl
  have q6 : L n46T 6 n46d6:=(f6 n46d6 (U 32 102 [0x392443cf07252e43b22723604421ee]) (by decide +kernel))
  exact hh4 n46B q6 (by decide +kernel)
def n47T:=0x7ffe7e007ffe7e
def n47R : List Nat:=[0,1,2,3,4]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,7,15),(4,0,16)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0x55555555,4,[1,4,2,3],true),(0xaaaaaaaa,4,[2,3,1,4],true),(0x33333333,4,[0,4,2,3],true),(0xcccccccc,4,[2,3,0,4],true),(0xf0f0f0f,4,[0,4,1,3],true),(0xf0f0f0f0,4,[1,3,0,4],true),(0xff00ff,6,[1,2,4,0],true),(0xffff,6,[0,1,3,2],true)]
def n47z1 : List SliceD:=[(0x99999999,7,[0,2,3,4],false),(0x11111111,3,[2,4,3],false),(0x88888888,3,[2,3,4],false),(0xa5a5a5a5,7,[0,1,3,4],false),(0x5050505,3,[1,4,3],false),(0xa0a0a0a0,3,[1,3,4],false),(0xaa55aa55,5,[4,1,2,0],true),(0xaaaa5555,6,[3,1,2,0],true)]
def n47z2 : List SliceD:=[(0xc3c3c3c3,7,[0,1,3,4],false),(0x3030303,3,[0,4,3],false),(0xc0c0c0c0,3,[0,3,4],false),(0xcccc3333,6,[3,0,2,1],true),(0xf0f00f0f,6,[3,0,1,2],true),(0xff0000ff,6,[0,1,2,3],false),(0xff,5,[1,2,0],true),(0x50500505,3,[1,2,3],false)]
def n47Z : List SliceD:=(n47z0 ++ (n47z1 ++ n47z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (zAppend (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x49630) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x49603) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x94217) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x94127) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60429) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6853) n18B n18L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n47R n47T n47z1 from zCons (mkMap (m:=0x86422) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64131) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x29649) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x92649) n25B n25L (by decide +kernel)) (zNil))))))))) (show hh0 n47R n47T n47z2 from zCons (mkMap (m:=0x86442) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x92694) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x92964) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x88642) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x427) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46420) n0B n0L (by decide +kernel)) (zNil)))))))))))
def n47C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0x428920a00000980000800000780000380000300000580000400000a80000280000200000180000100000080000000000])) (IC 16 (BC (C 65536 16 16777216 21 [0x310060410042b100404100419000008100226000004800008289228100205000006800005900204100208289205a8920])) (BC (C 65536 16 16777216 21 [0xb100453100655900217900673241604100613900208800004100215a21202900404100230100417900633289603a8b20])))) (IC 16 (BC (C 65536 16 16777216 21 [0x3900213900654100623a8b21328961410022428d22828f215a8f21428f217900608100213a2142b10041700000310061])) (IC 16 (BC (C 65536 16 16777216 21 [0x3a8d22b26543590061590042a90061a900623100693a826b328e23b26a23b10047310067b00000390041390042590041])) (BC (C 65536 6 16777216 21 [0x31006b590062a90066990063328769b80000])))))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,18,19,20,21,22],[0,7,8,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 86 20 12 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (J (J (J (J (J (V 566) (J (V 37) (V 42))) (J (J (V 53) (V 54)) (J (V 69) (V 77)))) (J (J (J (V 79) (V 81)) (J (V 95) (V 101))) (J (J (V 105) (V 109)) (J (V 112) (V 113))))) (J (J (J (J (V 193) (V 256)) (J (V 262) (V 315))) (J (J (V 327) (V 413)) (J (V 414) (V 430)))) (J (J (J (V 455) (V 457)) (J (V 462) (V 463))) (J (J (V 479) (V 494)) (J (V 495) (V 497)))))) (V 271)) (J (V 346) (V 451))) (J (J (V 402) (J (J (J (J (J (V 506) (V 528)) (J (V 529) (V 533))) (J (V 27) (V 55))) (V 567)) (J (J (J (V 231) (V 383)) (J (V 438) (V 466))) (J (J (V 508) (V 564)) (J (J (V 579) (V 83)) (V 80)))))) (J (V 487) (J (V 563) (J (J (V 490) (V 565)) (J (J (V 568) (J (V 135) (V 229))) (J (J (V 446) (V 482)) (J (V 493) (V 536)))))))))
def n47h : Code:=(J (J (J (V 86) (J (V 5) (J (J (J (J (J (V 17) (V 19)) (J (V 28) (V 37))) (J (J (V 39) (V 43)) (J (V 45) (V 52)))) (J (J (J (V 55) (V 56)) (J (V 61) (V 63))) (J (J (V 70) (V 75)) (J (V 78) (V 81))))) (J (J (J (J (J (V 15) (V 23)) (J (V 26) (V 32))) (J (J (V 36) (V 38)) (J (V 44) (V 46)))) (J (J (J (V 47) (V 51)) (J (V 54) (V 57))) (J (J (V 58) (V 60)) (J (V 62) (V 64))))) (J (J (J (J (V 71) (V 72)) (J (V 76) (V 77))) (J (J (V 79) (V 80)) (J (V 82) (V 83)))) (V 27)))))) (J (V 1) (J (J (V 10) (J (J (V 29) (V 50)) (J (J (V 31) (V 68)) (J (V 85) (V 48))))) (J (V 11) (V 2))))) (J (J (J (V 21) (J (V 20) (V 25))) (J (J (J (J (J (V 49) (J (V 14) (V 18))) (J (J (V 22) (V 30)) (J (V 33) (V 42)))) (V 73)) (V 3)) (V 24))) (J (V 0) (J (J (J (J (V 8) (J (J (V 53) (V 74)) (V 69))) (V 4)) (V 9)) (J (J (J (V 6) (J (J (J (V 84) (V 12)) (V 34)) (J (V 35) (V 40)))) (V 7)) (J (V 67) (J (V 65) (J (J (V 41) (V 59)) (J (V 66) (J (V 13) (V 16)))))))))))
def n47d4:=F Wd 563 (Y n47w 579 1024 [0x9faa2f78c5477fa9e54bd766687d])
def n47x4:=(B n47d4)
def n47d5:=F Wd 563 (Y n47w 579 1024 [0x5ac55cc558c637dc633547ff794df77b714bee7e2a383bc5283b2a5eb9d3e7957b28a2f65644faeca820ef15381de3f2ae9e54fb95d9524281de2a603bc50425,0x179a2f7faa29f5f875])
def n47x5:=(B n47d5)
def n47d6:=F Wd 563 (Y n47w 579 1024 [0x12a443c2bc01e5a6fff67ddfe2a0d778a9beef1517dde2a783bc54b0778a860e74fb2a7d778a8c0ef19aaebdb53f55e5a54caef15081de2a203bcb4a975e286a5,0xbbfdd179f5c53e0aeace2af630078fca8ef15121de])
def n47x6:=(B n47d6)
def n47d7:=F Wd 563 (Y n47w 579 1024 [0x275d5edc6f78cd51de2a0d778a995de2a25])
def n47x7:=(B n47d7)
def n47d8:=F Wd 563 (Y n47w 579 512 [0xbc54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 9:=by
  have f4:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 3) rfl rfl
  have q4 : L n47T 4 n47d4:=(f4 n47d4 (U 2 512 []) (by decide +kernel))
  have e4 : 5 = n47d4.length:=by decide +kernel
  have f5:=S n47cfg (nx:=n47x4) q4 e4 rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (U 128 73 [0x274f9c54285060ec3baf2dc91203cb992a54a15317c00b8d1cc4608100007761ab5956ca4902550a26b64c18332a9d270ddb18]) (by decide +kernel))
  have e5 : 24 = n47d5.length:=by decide +kernel
  have f6:=S n47cfg (nx:=n47x5) q5 e5 rfl
  have q6 : L n47T 6 n47d6:=(f6 n47d6 (Y n47h 86 256 [0x169b5ce386de2decb2cf2dd17cc78f6dce6c5ced1f9b75aed6966a5b5859bbaacdd487ed6d9d127f3af9a4f5583dcf3dd5e9ff72ce36d96cbd62de5bbeadb7fdb,0x35aa43c7eeb60adba94e893f9d7cd272e7b6d605dd5a1bed9d6f752e7eeef9d17cd3f69369a6dc9b6b2257282b6de5e8f7ee579797af5b7ad686e5dcae1cf75,0xea151a825d19c225e477d53cd15e91aa7a5248a42924fd24a11ea5958027e97e97e2fc5f8a45742a7a7e9292850cb2d3d7c3fa3bb04a7402f0118812a4fedcf6,0xb3373bb680ef9db4de17cda6dbf67b2bc414c74a2489f93b725d31d12c2f92b0a2a9e689c91e3a5b20a24854c749ddb225ead7cd276c137e256a9a9449374dcd,0x2cfc633f224e08cecf22cecfad6f41b7852c7e245a346509f89168f1024eca3cfa3de22cfe75a1b864edbc2f999b9ddb4873bf36f3f37e6ea399d6c8276df9b,0xb9e3cef5a6e7778ee769f9d5b71e5b671f75db4edbd666e69db3bceda6ea879bbeadb7ef08d32989155e2d51fc7e088898b08be8ad79e394fbd915526555398c,0x8f11ec562a4e93d557def269b6ab272d44a755484b08f6d2749cb0d557def0304b0a69b7ff888a30452b84e4b615ee82248a1555ad798955a092499889226553,0x14df888c3a3e712894fc5f12db25965631983199732e5ec6b58d9765dced70d73730572bcbcbd7ad6b0855921e87dfefe894eab5ab54a55924a5c5aa6d7009611,0x14c8b888ee888974]) (by decide +kernel))
  have e6 : 29 = n47d6.length:=by decide +kernel
  have f7:=S n47cfg (nx:=n47x6) q6 e6 rfl
  have q7 : L n47T 7 n47d7:=(f7 n47d7 (Y n47h 86 256 [0x587cbb078236f77eac877bb33b19d8d9365db2fe4da6d76d7f73aae35ce739ce6ecfb7df627e5e5cc3566bd560cce75dce6fb9cf7c65cc3e5cf086b9dfae6673,0x16d0377b0043b0e2ca1df7fafbdbfbdef7bbfcbf9be6f97fafedf6fb9d5a1afdf6fbec141415705eef29e37a197b456ba3598cfbf73710fad87c7bbae0bef0c87,0x56a5d1b9216b316af91b7deaf57d6fbefd3f9b16363fe59c64db2cc323203cd207c3e1f0917cd007c2ac1d18162c58c31d10177faf77df7e985cdbc099dc5643,0x29f7df4ffbdd5d2e0bdef75ee279824a460e4843acf6adec9cb09d6273827d9c9606b8046dba5e1adc15f43a611ad8107daed76b2e363c577995daee0dbefaad,0x88984c2f8ca291be0e7272738c6327df7d4b9e24afa09e2a154605c9f7df467fdef7bae0bdd2fa5fec4121d45841d29ba6e2f8bfdfc0de9b82bc46e37148de8,0x1739cbe1803ef8f4fabbf794d2ca6965630942a8d083a5264992fa658002ffa700af]) (by decide +kernel))
  have e7 : 6 = n47d7.length:=by decide +kernel
  have f8:=S n47cfg (nx:=n47x7) q7 e7 rfl
  have q8 : L n47T 8 n47d8:=(f8 n47d8 (U 128 73 [0x142618915bb98a13bf909158b38a138f30918335ea155ad8a135ed091022fde0e1ecd8]) (by decide +kernel))
  exact hh4 n47B q8 (by decide +kernel)
def n48T:=0x180018001800180
def n48R : List Nat:=[0,1,2,3]
def n48E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0x9999,5,[0,2,3],false),(0xa5a5,5,[0,1,3],false),(0xc3c3,5,[0,1,3],false)]
def n48Z : List SliceD:=n48z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x6422) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n17B n17L (by decide +kernel)) (zNil))))
def n48C:=(IC 16 (BC (C 65536 16 2097152 24 [0x8011890d0a4c08a100418801149a48a2004090020080104000012008610043480210401090000000000])) (BC (C 65536 16 2097152 24 [0x92323a9a8892008026a22521a144011c4ca801002293511a9090c200811002148010a4010420042a2120])))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 32 2 14 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48w : Code:=(J (J (J (V 563) (J (J (V 565) (V 566)) (J (J (J (J (V 438) (V 443)) (J (V 455) (V 457))) (V 106)) (J (J (V 96) (V 109)) (J (V 152) (V 194)))))) (J (V 271) (V 451))) (J (J (J (J (J (J (V 388) (V 579)) (V 254)) (J (V 466) (V 567))) (V 564)) (V 402)) (J (V 346) (J (J (J (J (V 55) (V 478)) (J (V 482) (J (V 53) (V 95)))) (J (J (J (V 110) (V 117)) (J (V 155) (V 231))) (J (J (V 248) (V 256)) (J (V 259) (V 383))))) (J (J (J (J (V 427) (V 430)) (J (J (V 69) (V 90)) (J (V 92) (V 98)))) (J (J (J (V 102) (V 103)) (J (V 105) (V 111))) (J (J (V 116) (V 135)) (J (V 136) (V 156))))) (J (J (J (J (V 171) (V 197)) (J (V 213) (V 229))) (J (J (V 230) (V 244)) (J (V 258) (V 297)))) (J (J (J (V 302) (V 321)) (J (V 330) (V 366))) (J (J (V 371) (V 376)) (J (V 394) (V 435))))))))))
def n48d2:=F Wd 563 (Y n48w 579 1024 [0x1bef9aaf2c5ce0af39c39787])
def n48x2:=(B n48d2)
def n48d3:=F Wd 563 (Y n48w 579 1024 [0x40164cbf239fa96a19c95ee06ade5c26f2d4bd8335cf1bff653d23d11ae6bf935bc9aec9d45e706af9c278f25dfb9ad3f35c7e6bf92d0bcb5726b6787153c67,0x1c1f7f9d184cca265735f7d0cff6ee356df15aaf8d5bbc6a56a5c568de335af])
def n48x3:=(B n48d3)
def n48d4:=F Wd 563 (Y n48w 579 1024 [0xa2f8d5acf8d5a0f8d5ab78471d4d5ab813ea6b4a05a9ad4339a37b06ad2bc6a4d40b9d5a38356a9e35689e35f7731f1471d5a9d5c33b1ac95af935ab038d5a67,0x14fa3c8efc1c51c5cf83a99be8349a9fdceac7e847d5bb8d5ab708eae707d23e28e3ab508c1954eae1d71ab])
def n48x4:=(B n48d4)
def n48d5:=F Wd 563 (Y n48w 579 1024 [0x147526beed0d5a846ad6b8d5ab06ad07])
def n48x5:=(B n48d5)
def n48d6:=F Wd 563 ((U 512 56 [0xe1e4ab50f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 7:=by
  have f2:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 1) rfl rfl
  have q2 : L n48T 2 n48d2:=(f2 n48d2 (U 2 512 []) (by decide +kernel))
  have e2 : 5 = n48d2.length:=by decide +kernel
  have f3:=S n48cfg (nx:=n48x2) q2 e2 rfl
  have q3 : L n48T 3 n48d3:=(f3 n48d3 (U 64 85 [0x64a5cdb16a1ecc1c017d6aa406271b8e18006ce58e]) (by decide +kernel))
  have e3 : 40 = n48d3.length:=by decide +kernel
  have f4:=S n48cfg (nx:=n48x3) q3 e3 rfl
  have q4 : L n48T 4 n48d4:=(f4 n48d4 (U 256 64 [0xcda4013448051218e34400002b302c2f032e2b2a31012d2e01e9711a4950150223255000224a24002424030200b6214f4927d5e8ad70ab26b51b21483c207002,0xb6120c03a9470388b2b4cfa6375fb5d0a80301020011100f095c080000df0102020908070bb845000722363901733822373a05ed3a01c41a0500c4c47b2b0034,0x11401283b0104040501040005e100000c1413110346000015ef01055a0089420404350103a1001d15]) (by decide +kernel))
  have e4 : 44 = n48d4.length:=by decide +kernel
  have f5:=S n48cfg (nx:=n48x4) q4 e4 rfl
  have q5 : L n48T 5 n48d5:=(f5 n48d5 (U 512 56 [0x8e8000000001a6d4690d064794486910211881460ee193e4680615a740c014191402212a1345023120884e250195404292489de601009318e00000807c25,0xc4d85d202d84a421f874d0151e2dd6cde6e374020100904ceb2582c40000001b476261297128091ead078084a800000000001d220240edd001,0x138986c371a804ec0190006091c3118cc2002500138004026170b75c09c843f093ec18cf6d8a89446008bc8e01409dc28ed0000052cf09c640000]) (by decide +kernel))
  have e5 : 6 = n48d5.length:=by decide +kernel
  have f6:=S n48cfg (nx:=n48x5) q5 e5 rfl
  have q6 : L n48T 6 n48d6:=(f6 n48d6 (U 64 85 [0x878f7b9ecc6f186db4ce0963041aa8000922]) (by decide +kernel))
  exact hh4 n48B q6 (by decide +kernel)
def n49T:=0x77ff77ee0f0f3fee
def n49R : List Nat:=[0,1,2,3,4,5]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,0,16),(5,11,43)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[3,4,5,1,2],true),(0x3333333333333333,5,[0,2,4,3,5],true),(0xcccccccccccccccc,6,[0,4,5,3,2],true),(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false),(0xff00ff00ff00ff,5,[0,2,4,1,5],true),(0xff00ff00ff00ff00,6,[0,4,5,1,2],true),(0xffff0000ffff,8,[5,2,1,3,0],true),(0xffff0000ffff0000,5,[3,5,0,1,2],true)]
def n49z1 : List SliceD:=[(0xffffffff,7,[1,4,3,0,2],true),(0xf0f0f0f00000000,6,[1,3,4,0],true),(0x9999999999999999,8,[3,0,5,4,2],true),(0x1111111111111111,4,[2,4,5,3],true),(0x8888888888888888,4,[2,5,4,3],true),(0xa5a5a5a5a5a5a5a5,8,[5,1,3,4,0],true),(0x5050505050505050,6,[1,4,3,5],true),(0xaa55aa55aa55aa55,8,[1,0,5,4,2],true)]
def n49z2 : List SliceD:=[(0x55005500550055,4,[2,4,5,1],true),(0xaa00aa00aa00aa00,4,[2,5,4,1],true),(0x555500005555,5,[1,2,5,3],true),(0xaaaa0000aaaa0000,4,[3,5,1,2],true),(0xaaaaaaaa55555555,9,[2,4,1,3,0],true),(0x55555555,6,[1,4,3,2],true),(0x3030303030303030,4,[0,4,3,5],true),(0xc0c0c0c0c0c0c0c0,4,[3,4,0,5],true)]
def n49z3 : List SliceD:=[(0xcc33cc33cc33cc33,8,[0,1,5,4,2],true),(0x33003300330033,4,[2,4,5,0],true),(0xcc000000cc00,3,[2,5,0],true),(0xcccc3333cccc3333,8,[5,2,0,3,1],true),(0xcccc0000cccc,4,[2,5,0,3],true),(0xcccc0000cccc0000,4,[3,5,0,2],true),(0xcccccccc33333333,8,[4,2,0,3,1],true),(0x33333333,4,[0,4,3,2],true)]
def n49z4 : List SliceD:=[(0xf000f000f000f0,4,[0,4,1,5],true),(0xf000f000f000f000,4,[1,4,0,5],true),(0xf0f00f0ff0f00f0f,9,[0,1,3,5,2],false),(0xf0f00000f0f,6,[0,1,5,3],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xf0f0f0f000000000,6,[1,3,4,0],true),(0xff0000ffff0000ff,8,[5,2,0,1,3],true),(0xff000000ff00,4,[2,5,0,1],true)]
def n49z5 : List SliceD:=[(0xff000000ff000000,4,[1,5,0,2],true),(0xff00ff0000ff00ff,8,[4,2,0,1,3],true),(0xff00ff,4,[0,4,1,2],true),(0xffff,5,[1,3,0,2],true),(0xf0f00000000,5,[1,3,0],true),(0x1010101010101010,3,[3,4,5],true),(0x8888000088880000,3,[2,5,3],false),(0x11111111,3,[3,4,2],false)]
def n49z6 : List SliceD:=[(0x50005000500050,3,[1,4,5],true),(0x505000005050,4,[1,5,3],true),(0x50505050,4,[1,3,4],false),(0xaa000000aa000000,3,[2,5,1],true),(0x550055,3,[1,4,2],false),(0x5555,4,[1,2,3],true),(0x30003000300030,3,[0,4,5],true),(0xcc000000cc000000,3,[2,5,0],true)]
def n49z7 : List SliceD:=[(0x330033,3,[0,4,2],false),(0xf0f0,4,[3,0,1],true),(0xf0f000000000,5,[1,3,0],true),(0x909090909090909,5,[0,3,4,5],true),(0x9090909090909090,6,[0,3,4,5],false),(0x9900990099009900,4,[2,5,4,0],true),(0x999900009999,5,[2,5,0,3],true),(0x99999999,6,[0,4,3,2],true)]
def n49z8 : List SliceD:=[(0x2121212121212121,5,[0,4,3,5],true),(0xa5a5a5a5,7,[4,1,3,0],true),(0x8844884488448844,4,[2,5,4,0],true),(0xa050a050a050a05,5,[0,1,4,5],true),(0xa050a050a050a050,6,[0,1,4,5],false),(0xaa55aa55,6,[0,4,1,2],true),(0x8888444488884444,6,[2,5,0,3],true),(0xa0a05050a0a0505,6,[0,1,5,3],true)]
def n49z9 : List SliceD:=[(0xa0a05050a0a05050,8,[1,3,0,5],false),(0xaa005500aa005500,6,[2,5,0,1],true),(0x4141414141414141,5,[1,3,4,5],true),(0xc300c300c300c3,5,[1,4,0,5],true),(0xc3c3c3c3,5,[3,4,0,1],true),(0x8822882288228822,4,[2,5,4,1],true),(0xc030c030c030c03,5,[0,1,4,5],true),(0xc030c030c030c030,6,[0,4,1,5],false)]
def n49z10 : List SliceD:=[(0xcc330000cc33,6,[5,2,1,0],false),(0xcc330000cc330000,4,[1,5,0,2],true),(0xcc33cc33,4,[0,1,4,2],false),(0x4444111144441111,4,[2,1,5,3],true),(0xc0c03030c0c0303,6,[0,1,5,3],true),(0xc0c03030c0c03030,6,[5,0,3,1],true),(0xcc003300cc0033,4,[2,1,5,0],true),(0xcccc3333,4,[0,1,3,2],true)]
def n49z11 : List SliceD:=[(0x8888888822222222,4,[4,1,2,3],true),(0xc0c0c0c03030303,6,[1,3,4,0],true),(0xc0c0c0c030303030,6,[4,0,3,1],true),(0xcc00cc0033003300,4,[4,1,2,0],true),(0x5005500550055005,5,[2,1,4,5],true),(0x3003300330033003,5,[2,4,0,5],true),(0xf00ff00f,5,[1,4,0,2],true),(0xf00000f0f00000f,6,[0,1,5,3],true)]
def n49z12 : List SliceD:=[(0xf00000f0f00000f0,6,[5,0,1,3],true),(0xcc00cc0000cc00cc,4,[4,3,2,0],true),(0xf000f00000f000f,6,[1,3,4,0],true),(0xf000f00000f000f0,6,[4,0,1,3],true),(0xcccc00000000cccc,4,[2,4,0,3],true),(0xf0f000000000f0f,7,[1,3,4,0],true),(0xf0f000000000f0f0,6,[3,0,4,1],true),(0xff0000000000ff00,4,[2,4,0,1],true)]
def n49Z : List SliceD:=(((n49z0 ++ (n49z1 ++ n49z2)) ++ (n49z3 ++ (n49z4 ++ n49z5))) ++ ((n49z6 ++ (n49z7 ++ n49z8)) ++ ((n49z9 ++ n49z10) ++ (n49z11 ++ n49z12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (zAppend (zAppend (zAppend (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x752b91) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0xa68503) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x759b12) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0xb86142) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0xa60583) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x751b92) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x30957a) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x512b97) n32B n32L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n49R n49T n49z1 from zCons (mkMap (m:=0x46b38) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x164029) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x782b55) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x658200) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x479211) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x286b4b) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x846130) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x785b25) n36B n36L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z2 from zCons (mkMap (m:=0x650280) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x471291) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x608530) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x512971) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0xa4927a) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x46930) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x846103) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x842117) n14B n14L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n49R n49T n49z3 from zCons (mkMap (m:=0x785b52) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x650208) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x401217) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x3b85b6) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x409217) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x512917) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0xa295a7) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x46903) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n49R n49T n49z4 from zCons (mkMap (m:=0x840163) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x841127) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x9a6a42) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x708053) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x164129) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x3bb586) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x401297) n8B n8L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z5 from zCons (mkMap (m:=0x511927) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0xa2a597) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4936) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x104027) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x643100) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x416311) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42600) n0B n0L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n49R n49T n49z6 from zCons (mkMap (m:=0x640130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x406130) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x411271) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6530) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x640103) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x411217) n0B n0L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n49R n49T n49z7 from zCons (mkMap (m:=0x40602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2174) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x104127) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x964033) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x964122) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x471299) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x508377) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x46933) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z8 from zCons (mkMap (m:=0x846303) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x26949) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x479219) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x963043) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x962142) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x43963) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x479217) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x738053) n18B n18L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n49R n49T n49z9 from zCons (mkMap (m:=0x964126) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x471297) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x864330) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x840336) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x42996) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x479291) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x964043) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x946162) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z10 from zCons (mkMap (m:=0x307479) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x512927) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64842) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x658250) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x758053) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x396194) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x650258) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46943) n2B n2L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n49R n49T n49z11 from zCons (mkMap (m:=0x429741) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x264029) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x827185) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x421749) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x863340) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x843306) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x49926) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x788053) n18B n18L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z12 from zCons (mkMap (m:=0x399164) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x424719) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x464029) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x828175) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x449217) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x664029) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x662194) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x441297) n8B n8L (by decide +kernel)) (zNil)))))))))))))
def n49C:=(IC 256 (IC 128 (IC 64 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x1400001a00003c000001000004800004800001c000008800003000000e000004000005800000000000200001f00000b00000])) (BC (C 65536 16 67108864 19 [0x4600000780000064010528000014000001900211c00003180000c000002d00000aa0000031006812000019000005600002200000]))) (IC 16 (BC (C 65536 16 67108864 19 [0x6600000a800005e00000e800002e00000c80000904010930000006000024000003600000c0000006401141900441000000300000])) (BC (C 65536 16 67108864 19 [0x3a40101a8000062000012100616e00000d000007000001b000005a000002100613e40104b1004154000008000000240186300000])))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0xc000006800002b2008a522120208034d4401060200825100211c803426000008200c3410040908034dc00001820047400000])) (BC (C 65536 16 67108864 19 [0x6a400809100205640180910042b4401891100201240180d9008864401050000004e00000328a6814400811900200c40228390040]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1e40085190046124019191004576000024800004200001910042a60000189002258401004a4564649051592454144a14804a4160])) (BC (C 65536 16 67108864 19 [0x8a00001210041069048e1800001e8808670000014880848100420298618490062144008899004012401844900651e88480010060]))))) (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x864018029004056401042261860840218a2b16b049022c090086484008411004012401a64246429091508590042044022cc90042])) (BC (C 65536 16 33554432 20 [0x1d56207a00000620112a100890d419084a2d023480431a21402546a0d64010e450a84a2b16a3880208a9022d22008d228922]))) (IC 16 (BC (C 65536 16 67108864 19 [0x804018ad10065b0000024223420a4022c1a414628a35a81a444106910864245200690510c100220e40180c2226528a35a0790020])) (BC (C 65536 16 67108864 19 [0x4640084a2b1457e000001aab2128abe2479002290a248851002390a2c841aa1452a40104a2b16906a8d16a0000006a9105210065])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x6905981a69215840116d100451240108490045484008911002128a2628a2a7891440199610041464008c690083904010512a185])) (BC (C 65536 16 67108864 19 [0x46401884900671299d144a456744a250a1900414440108490041564011d1a866230aad944a8267304019512a642a000002000000]))) (IC 16 (BC (C 65536 16 67108864 19 [0x7c00000328e68be4019210000012a099912a64330400801aa64390a091832aa8e58989191a8663304022c1aa5434640088d9008a])) (BC (C 65536 16 67108864 19 [0x688510190023129a589f900217640105128123909188a81006a908810832688a14401944a8966909150561004212a258a310022])))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x284021519004046a1900490066069a48d610046b44011ed10067069948d110023924008a9000000690d1931008e069108cd9008c])) (BC (C 65536 16 67108864 19 [0x904008aa1002112a348a41002112400843100690cacda531008c904008049002012884824221209a0000242892012a2480a28568]))) (IC 16 (BC (C 65536 16 67108864 19 [0x4cac900dab240a8a190119006646401951a65644640192e80000ba4018a5900629600002f8000044402051a8d225800000490022])) (BC (C 65536 16 67108864 19 [0x7200001d0000006a0d1a51006206a0d165000008c9108a31004406a0d112269657440082780000aa4018ea10040a888502fa8e40])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x12914812265694cac980c26544a090c8e7245649c40190a1006806a851112a4402800000190083a64010921006646a05984a8f41])) (BC (C 65536 16 67108864 19 [0x44401104a2045be4019f01006b44a251131008f1288084c2658b46991967900455888085124544a200001610020bea39111a8b64]))) (IC 16 (BC (C 65536 16 67108864 19 [0x124010e428b2044a1512a9006b30ac196710045a440117300000caa2480a2a56812904804a8a205888480d9008336402001aad44])) (BC (C 65536 16 67108864 19 [0x12a05aaa24423c0a198eaa8663c04018f010061aa40186a100234c40222fa6861a891086a2214482a05111a8c44ca00002a10044]))))) (IC 64 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x3040118f1008f06ab910d9008f4c4020eb8000080a19813100804aa2482f90068c040182a90060b4a05a2a10046be9a18f028a63])) (BC (C 65536 16 67108864 19 [0x699512810021a04008e71006206911163100210691510a26882309122cc10044289a5a01ab244a8a19a0dab260a04010cc2468b]))) (IC 16 (BC (C 65536 16 67108864 19 [0x28401a4f0000006a1d101a4466364023ab0000056401981a694456401911900679ea3d156100232440115610022b4401a1590062])) (BC (C 65536 16 67108864 19 [0x44a851a81006306a851b20000006abd141aad4544aa61561002112a2485110045b4401a7100000289a60ad800005200002600000])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x129148ad1006b289aa081a8746069951911004628401a819004612a24881aad4612a38884a8e2344a891d1a8267b4a15aad2856b])) (BC (C 65536 16 67108864 19 [0x46a19a031004046a19ac4a874146401111a8e46284011512a38506a8d94a1006b0691d981a694644a251ad1006a289ae0ac80000]))) (IC 16 (BC (C 65536 16 67108864 19 [0xca40107290042069a5941a65694440225626a22ca91906f900650640195100000124011f2900456a40111110085589a4891a4466])) (IC 16 (BC (C 65536 16 67108864 19 [0x5240206f0000006ac195290041c20000032aa60724011512ab8506aad9738000006a91a63a6140ca909151900684a401172a4542])) (BC (C 65536 13 67108864 19 [0x2e100621240118a10082064021c19008406a9a22b100420640198d90082284011c1aa66a06a95a8d9008d]))))))))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[],[2,1,2]],[1,2,3,5,6,7,8,9,10,11,12,13,16,17,18,19,24,25,26,27,33,34,35,37,38,39,40,41,42,44,45,46,48,49,50,51,52,53,54,55,56,57,58,60,61,62],[0,4,14,15,20,21,22,23,28,29,30,31,32,36,43,47,59,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 525 46 18 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (J (V 451) (J (J (J (J (V 383) (J (V 177) (V 194))) (J (J (V 515) (V 561)) (J (J (V 231) (V 293)) (J (V 336) (V 61))))) (V 545)) (V 271))) (J (V 487) (J (J (V 520) (V 321)) (J (J (V 568) (V 478)) (J (J (J (J (V 320) (V 546)) (V 338)) (J (J (V 540) (V 570)) (V 266))) (V 528)))))) (J (J (V 552) (J (J (V 563) (J (J (J (J (V 285) (V 399)) (J (V 514) (V 549))) (V 508)) (J (J (J (J (V 179) (V 195)) (J (V 449) (V 518))) (J (J (V 525) (V 557)) (V 522))) (V 466)))) (V 402))) (J (J (J (V 565) (J (J (J (J (J (V 81) (V 197)) (J (V 202) (V 203))) (J (J (V 204) (V 267)) (J (V 276) (V 341)))) (J (J (J (V 375) (V 400)) (V 7)) (J (V 479) (J (V 523) (V 10))))) (V 566))) (V 579)) (J (V 346) (J (J (V 567) (J (V 569) (J (V 559) (J (V 532) (J (V 240) (V 152)))))) (V 564))))))
def n49h : Code:=(J (J (J (J (V 1) (J (J (V 57) (J (V 55) (J (J (V 20) (J (V 28) (V 81))) (J (J (V 195) (V 115)) (J (J (V 40) (V 124)) (V 137)))))) (V 10))) (J (J (V 58) (V 44)) (J (J (J (J (V 209) (J (V 36) (J (J (V 191) (V 24)) (V 211)))) (J (V 22) (J (J (V 308) (J (V 322) (V 353))) (J (J (J (V 39) (V 142)) (J (V 151) (V 185))) (J (J (V 194) (V 230)) (J (V 409) (V 478))))))) (J (J (J (V 178) (V 60)) (J (J (V 134) (J (J (V 479) (J (J (J (V 516) (V 517)) (J (V 518) (V 519))) (V 165))) (V 282))) (J (J (V 318) (V 379)) (J (V 248) (V 252))))) (J (V 46) (J (V 53) (J (J (V 309) (J (V 35) (V 111))) (J (J (V 146) (V 354)) (J (V 362) (J (V 222) (V 280))))))))) (V 70)))) (J (J (J (V 3) (J (V 12) (V 136))) (V 7)) (J (J (J (J (J (V 145) (J (J (J (J (J (V 286) (V 329)) (J (V 334) (V 336))) (J (J (V 339) (V 376)) (J (V 380) (V 381)))) (V 52)) (V 61))) (V 15)) (J (J (J (V 120) (J (J (J (J (V 405) (V 420)) (J (V 422) (J (J (V 520) (V 521)) (V 95)))) (V 321)) (V 310))) (V 33)) (J (V 105) (J (J (J (V 481) (V 38)) (V 335)) (J (J (V 86) (V 110)) (J (V 119) (V 277))))))) (V 42)) (J (V 6) (J (V 45) (V 130)))))) (J (J (J (V 2) (J (V 17) (J (V 9) (J (V 43) (J (V 216) (J (J (J (J (V 63) (V 82)) (V 54)) (V 27)) (J (V 87) (J (V 147) (V 285))))))))) (J (J (V 8) (J (J (J (V 56) (J (J (J (J (V 83) (V 157)) (J (V 203) (V 240))) (J (J (V 352) (V 357)) (J (V 391) (V 401)))) (J (J (J (V 445) (V 463)) (J (V 476) (J (V 75) (V 76)))) (J (J (J (V 88) (V 89)) (J (V 93) (V 175))) (J (J (V 179) (V 184)) (J (V 196) (V 212))))))) (J (J (J (J (J (J (V 223) (V 241)) (J (V 251) (V 253))) (J (J (V 254) (V 266)) (J (V 268) (V 270)))) (J (J (J (V 281) (V 358)) (J (V 367) (V 413))) (J (J (V 440) (V 477)) (J (J (V 99) (V 103)) (J (V 121) (V 125)))))) (J (J (J (J (J (V 126) (V 173)) (J (V 181) (V 183))) (J (J (V 193) (V 220)) (J (V 226) (V 233)))) (J (J (J (V 247) (V 255)) (J (V 262) (V 294))) (J (J (V 305) (V 316)) (J (V 325) (V 330))))) (J (J (J (J (V 340) (V 370)) (J (V 398) (V 399))) (J (J (V 400) (V 406)) (J (V 407) (V 408)))) (J (J (J (V 414) (V 417)) (J (V 435) (V 457))) (J (J (V 458) (V 486)) (J (V 498) (V 501))))))) (V 51))) (V 11))) (V 525))) (J (J (J (J (J (J (J (V 139) (J (V 300) (V 122))) (J (J (J (V 65) (V 68)) (J (V 108) (V 227))) (J (J (V 279) (V 283)) (V 141)))) (J (V 49) (J (J (J (J (J (J (V 503) (V 506)) (J (V 509) (J (V 524) (V 73)))) (V 30)) (V 118)) (J (V 355) (V 475))) (J (J (J (V 34) (V 41)) (J (V 72) (V 80))) (J (J (V 106) (V 213)) (J (V 299) (V 341))))))) (J (V 18) (J (J (V 13) (V 171)) (J (V 202) (J (V 71) (V 278)))))) (J (V 19) (J (V 50) (V 128)))) (V 4)) (J (J (J (V 0) (V 64)) (J (J (J (V 47) (J (V 297) (J (V 78) (J (J (V 416) (V 98)) (V 14))))) (J (V 273) (V 289))) (J (J (J (J (J (V 16) (V 69)) (J (V 92) (V 368))) (J (J (J (V 239) (V 246)) (J (V 260) (V 295))) (J (J (V 331) (J (V 26) (V 160))) (J (J (V 332) (V 369)) (J (V 421) (V 432)))))) (V 21)) (J (J (J (V 189) (V 37)) (V 107)) (V 25))))) (J (J (J (J (V 116) (J (V 338) (J (V 133) (V 418)))) (J (V 66) (V 62))) (J (J (J (J (J (V 135) (J (V 256) (V 284))) (V 48)) (V 176)) (J (J (V 307) (J (V 23) (V 32))) (J (J (V 114) (V 242)) (J (V 319) (J (J (V 439) (V 235)) (V 79)))))) (V 5))) (J (J (J (V 163) (J (V 59) (J (V 67) (J (V 288) (J (V 298) (V 320)))))) (J (V 129) (V 85))) (J (J (V 112) (J (J (J (J (V 356) (V 388)) (J (J (V 274) (V 292)) (J (V 296) (V 301)))) (J (J (J (V 342) (V 343)) (J (V 344) (V 456))) (J (J (J (V 77) (V 91)) (J (V 102) (V 104))) (J (J (V 150) (V 154)) (J (V 158) (V 205)))))) (J (J (J (J (J (V 229) (V 232)) (J (V 244) (V 258))) (J (J (V 269) (V 306)) (J (V 314) (V 328)))) (J (J (J (V 347) (V 351)) (J (V 360) (V 390))) (J (J (V 392) (V 394)) (J (V 427) (V 431))))) (J (J (J (J (V 455) (V 484)) (J (V 485) (V 494))) (J (J (V 495) (V 497)) (J (V 502) (J (V 74) (V 84))))) (J (J (J (J (V 90) (V 94)) (J (V 96) (V 100))) (J (J (V 101) (V 109)) (J (V 113) (V 123)))) (J (J (J (V 127) (V 131)) (J (V 138) (V 140))) (J (J (V 144) (V 148)) (J (V 149) (V 153))))))))) (J (J (J (J (J (J (J (J (V 159) (V 166)) (J (V 167) (V 168))) (J (J (V 170) (V 177)) (J (V 182) (V 186)))) (J (J (J (V 188) (V 190)) (J (V 197) (V 200))) (J (J (V 208) (V 210)) (J (V 214) (V 215))))) (J (J (J (J (V 218) (V 231)) (J (V 236) (V 245))) (J (J (V 249) (V 257)) (J (V 259) (V 261)))) (J (J (J (V 275) (V 290)) (J (V 293) (V 312))) (J (J (V 313) (V 327)) (J (V 333) (V 345)))))) (J (J (J (J (J (V 348) (V 359)) (J (V 371) (V 377))) (J (J (V 378) (V 382)) (J (V 384) (V 386)))) (J (J (J (V 393) (V 410)) (J (V 411) (V 412))) (J (J (V 419) (V 423)) (J (V 424) (V 426))))) (J (J (J (J (V 430) (V 433)) (J (V 434) (V 438))) (J (J (V 447) (V 448)) (J (V 452) (V 453)))) (J (J (J (V 461) (V 462)) (J (V 474) (V 480))) (J (J (V 482) (V 483)) (J (V 487) (V 490))))))) (J (J (J (J (J (J (V 493) (V 496)) (J (V 499) (V 505))) (J (J (V 522) (V 523)) (J (J (V 29) (V 97)) (J (V 117) (V 132))))) (J (J (J (J (V 143) (V 152)) (J (V 155) (V 156))) (J (J (V 161) (V 162)) (J (V 164) (V 169)))) (J (J (J (V 172) (V 174)) (J (V 180) (V 187))) (J (J (V 192) (V 198)) (J (V 199) (V 201)))))) (J (J (J (J (J (V 204) (V 206)) (J (V 207) (V 217))) (J (J (V 219) (V 221)) (J (V 224) (V 225)))) (J (J (J (V 228) (V 234)) (J (V 237) (V 238))) (J (J (V 243) (V 250)) (J (V 263) (V 264))))) (J (J (J (J (V 265) (V 267)) (J (V 271) (V 272))) (J (J (V 276) (V 287)) (J (V 291) (V 302)))) (J (J (J (V 303) (V 304)) (J (V 311) (V 315))) (J (J (V 317) (V 323)) (J (V 324) (V 326))))))) (J (J (J (J (J (J (V 337) (V 346)) (J (V 349) (V 350))) (J (J (V 361) (V 363)) (J (V 364) (V 365)))) (J (J (J (V 366) (V 372)) (J (V 373) (V 374))) (J (J (V 375) (V 383)) (J (V 385) (V 387))))) (J (J (J (J (V 389) (V 395)) (J (V 396) (V 397))) (J (J (V 402) (V 403)) (J (V 404) (V 415)))) (J (J (J (V 425) (V 428)) (J (V 429) (V 436))) (J (J (V 437) (V 441)) (J (V 442) (V 443)))))) (J (J (J (J (J (V 444) (V 446)) (J (V 449) (V 450))) (J (J (V 451) (V 454)) (J (V 459) (V 460)))) (J (J (J (V 464) (V 465)) (J (V 466) (V 467))) (J (J (V 468) (V 469)) (J (V 470) (V 471))))) (J (J (J (J (V 472) (V 473)) (J (V 488) (V 489))) (J (J (V 491) (V 492)) (J (V 500) (V 504)))) (J (J (J (V 507) (V 508)) (J (V 510) (V 511))) (J (J (V 512) (V 513)) (J (V 514) (V 515))))))))) (V 31)))))))))
def n49j : Code:=(J (J (J (J (J (V 1) (J (V 19) (V 45))) (J (J (V 12) (J (J (J (V 71) (V 278)) (V 297)) (V 1521))) (J (V 5) (J (V 47) (J (J (V 1567) (V 1600)) (J (J (J (V 341) (V 416)) (V 14)) (V 78))))))) (J (J (V 17) (J (J (V 1523) (J (J (V 1569) (V 1591)) (V 1540))) (V 1516))) (J (J (J (J (J (V 1593) (V 1581)) (J (V 1584) (V 1595))) (V 289)) (V 3)) (J (J (J (J (J (V 16) (V 69)) (J (V 92) (V 368))) (J (J (V 1573) (V 1604)) (J (J (V 98) (V 239)) (J (V 246) (V 260))))) (J (V 112) (V 1539))) (J (V 21) (J (J (J (J (V 295) (V 331)) (J (J (V 26) (V 160)) (J (V 332) (V 369)))) (V 189)) (V 163))))))) (J (J (J (J (V 11) (J (V 1519) (J (J (V 1553) (V 37)) (V 107)))) (J (V 10) (J (J (V 338) (V 1541)) (J (J (V 1545) (V 1580)) (J (J (V 135) (V 1594)) (V 133)))))) (J (J (J (V 25) (V 116)) (J (V 66) (V 62))) (J (V 42) (J (J (J (V 418) (V 1606)) (J (J (J (J (V 421) (V 432)) (V 256)) (J (V 284) (J (V 439) (V 235)))) (V 48))) (J (V 176) (J (V 1562) (V 1608))))))) (J (J (J (J (V 43) (J (V 1537) (J (V 1590) (V 1597)))) (J (J (V 55) (J (V 307) (V 1566))) (J (J (V 1574) (V 1578)) (J (J (V 23) (V 32)) (J (V 114) (V 242)))))) (J (J (V 130) (J (V 59) (J (V 67) (J (V 319) (V 288))))) (J (V 129) (V 85)))) (J (J (V 1514) (J (J (J (V 1571) (J (J (V 79) (V 298)) (J (V 320) (V 356)))) (J (J (J (V 388) (J (V 274) (V 292))) (J (J (V 296) (V 301)) (J (V 342) (V 343)))) (J (J (J (V 344) (V 456)) (J (J (V 77) (V 91)) (J (V 102) (V 104)))) (J (J (J (V 150) (V 154)) (J (V 158) (V 205))) (J (J (V 229) (V 232)) (J (V 244) (V 258))))))) (J (J (J (J (J (J (V 269) (V 306)) (J (V 314) (V 328))) (J (J (V 347) (V 351)) (J (V 360) (V 390)))) (J (J (J (V 392) (V 394)) (J (V 427) (V 431))) (J (J (V 455) (V 484)) (J (V 485) (V 494))))) (J (J (J (J (V 495) (V 497)) (J (V 502) (J (V 74) (V 84)))) (J (J (J (V 90) (V 94)) (J (V 96) (V 100))) (J (J (V 101) (V 109)) (J (V 113) (V 123))))) (J (J (J (J (V 127) (V 131)) (J (V 138) (V 140))) (J (J (V 144) (V 148)) (J (V 149) (V 153)))) (J (J (J (V 159) (V 166)) (J (V 167) (V 168))) (J (J (V 170) (V 177)) (J (V 182) (V 186))))))) (J (J (J (J (J (J (V 188) (V 190)) (J (V 197) (V 200))) (J (J (V 208) (V 210)) (J (V 214) (V 215)))) (J (J (J (V 218) (V 231)) (J (V 236) (V 245))) (J (J (V 249) (V 257)) (J (V 259) (V 261))))) (J (J (J (J (V 275) (V 290)) (J (V 293) (V 312))) (J (J (V 313) (V 327)) (J (V 333) (V 345)))) (J (J (J (V 348) (V 359)) (J (V 371) (V 377))) (J (J (V 378) (V 382)) (J (V 384) (V 386)))))) (J (J (J (J (J (V 393) (V 410)) (J (V 411) (V 412))) (J (J (V 419) (V 423)) (J (V 424) (V 426)))) (J (J (J (V 430) (V 433)) (J (V 434) (V 438))) (J (J (V 447) (V 448)) (J (V 452) (V 453))))) (J (J (J (J (V 461) (V 462)) (J (V 474) (V 480))) (J (J (V 482) (V 483)) (J (V 487) (V 490)))) (J (J (J (V 493) (V 496)) (J (V 499) (V 505))) (J (J (V 522) (V 523)) (J (J (V 29) (V 97)) (J (V 117) (V 132))))))))))) (J (J (J (J (J (J (J (J (J (J (V 143) (V 152)) (J (V 155) (V 156))) (J (J (V 161) (V 162)) (J (V 164) (V 169)))) (J (J (J (V 172) (V 174)) (J (V 180) (V 187))) (J (J (V 192) (V 198)) (J (V 199) (V 201))))) (J (J (J (J (V 204) (V 206)) (J (V 207) (V 217))) (J (J (V 219) (V 221)) (J (V 224) (V 225)))) (J (J (J (V 228) (V 234)) (J (V 237) (V 238))) (J (J (V 243) (V 250)) (J (V 263) (V 264)))))) (J (J (J (J (J (V 265) (V 267)) (J (V 271) (V 272))) (J (J (V 276) (V 287)) (J (V 291) (V 302)))) (J (J (J (V 303) (V 304)) (J (V 311) (V 315))) (J (J (V 317) (V 323)) (J (V 324) (V 326))))) (J (J (J (J (V 337) (V 346)) (J (V 349) (V 350))) (J (J (V 361) (V 363)) (J (V 364) (V 365)))) (J (J (J (V 366) (V 372)) (J (V 373) (V 374))) (J (J (V 375) (V 383)) (J (V 385) (V 387))))))) (V 1550)) (V 273)) (V 1517)) (J (J (J (J (J (J (J (J (J (V 389) (V 395)) (J (V 396) (V 397))) (J (J (V 402) (V 403)) (J (V 404) (V 415)))) (J (J (J (V 425) (V 428)) (J (V 429) (V 436))) (J (J (V 437) (V 441)) (J (V 442) (V 443))))) (J (J (J (J (V 444) (V 446)) (J (V 449) (V 450))) (J (J (V 451) (V 454)) (J (V 459) (V 460)))) (J (J (J (V 464) (V 465)) (J (V 466) (V 467))) (J (J (V 468) (V 469)) (J (V 470) (V 471)))))) (V 28)) (V 20)) (J (V 1554) (V 1586))) (V 31))))))) (J (J (J (J (J (V 64) (V 9)) (J (V 1515) (J (J (J (J (V 81) (V 195)) (J (J (J (J (J (J (V 472) (V 473)) (J (V 488) (V 489))) (J (J (V 491) (V 492)) (J (V 500) (V 504)))) (J (J (J (V 507) (V 508)) (J (V 510) (V 511))) (J (J (V 512) (V 513)) (J (V 514) (V 515))))) (V 40)) (V 115))) (V 209)) (V 15)))) (J (J (J (J (J (J (V 1564) (J (V 124) (V 191))) (V 1551)) (J (V 1559) (V 1575))) (J (J (V 36) (V 1576)) (J (J (V 137) (V 1592)) (V 1570)))) (V 8)) (J (V 2) (J (J (V 22) (J (V 1583) (V 1579))) (J (J (J (V 211) (V 308)) (J (V 1587) (J (V 24) (V 322)))) (J (J (J (V 353) (J (V 39) (V 142))) (J (J (V 151) (V 185)) (J (V 194) (V 230)))) (V 178))))))) (J (J (J (J (J (J (V 1560) (V 1568)) (J (J (J (J (V 409) (V 478)) (J (V 479) (J (J (J (V 516) (V 517)) (J (V 518) (V 519))) (V 165)))) (V 134)) (V 60))) (J (J (V 1552) (V 1577)) (J (J (V 1601) (J (V 282) (V 318))) (V 1534)))) (J (J (V 46) (V 1526)) (J (V 1533) (V 128)))) (J (V 70) (J (J (J (V 1547) (J (J (V 379) (V 248)) (V 1609))) (V 1522)) (J (J (V 53) (J (J (V 252) (V 309)) (J (V 1535) (J (V 35) (V 111))))) (J (J (J (J (V 146) (V 354)) (J (V 362) (J (V 222) (V 280)))) (J (J (J (V 286) (V 329)) (J (V 334) (V 336))) (J (J (V 339) (V 376)) (J (V 380) (V 381))))) (J (V 52) (V 1536))))))) (J (J (V 6) (V 4)) (J (J (J (V 145) (V 1532)) (V 1518)) (V 7))))) (J (J (J (J (J (J (J (V 61) (V 120)) (J (V 1558) (J (J (J (J (V 405) (V 420)) (J (V 422) (J (J (V 520) (V 521)) (V 95)))) (V 321)) (V 1557)))) (J (J (J (J (V 481) (V 1605)) (V 310)) (V 1549)) (V 105))) (J (J (J (J (V 1561) (V 335)) (J (J (V 38) (V 86)) (J (V 110) (V 119)))) (V 1525)) (J (V 136) (J (V 1544) (J (V 1599) (V 1607)))))) (J (J (V 50) (J (J (V 1543) (J (V 1565) (V 1598))) (V 1528))) (V 58))) (J (J (J (V 0) (J (J (V 1542) (V 49)) (J (J (J (V 277) (J (V 63) (V 82))) (V 27)) (V 1546)))) (V 44)) (J (J (J (V 216) (V 1530)) (J (V 56) (J (J (V 87) (V 1572)) (J (V 1582) (V 1585))))) (J (J (J (J (V 1596) (J (V 54) (V 147))) (J (J (V 285) (J (V 83) (V 157))) (J (J (V 203) (V 240)) (J (V 352) (V 357))))) (J (J (J (J (V 391) (V 401)) (J (V 445) (V 463))) (J (J (V 476) (V 1603)) (J (J (V 75) (V 76)) (J (V 88) (V 89))))) (J (J (J (J (V 93) (V 175)) (J (V 179) (V 184))) (J (J (V 196) (V 212)) (J (V 223) (V 241)))) (J (J (J (V 251) (V 253)) (J (V 254) (V 266))) (J (J (V 268) (V 270)) (J (V 281) (V 358))))))) (V 57))))) (J (V 525) (J (J (J (J (J (J (J (J (J (V 367) (V 413)) (J (V 440) (V 477))) (J (J (J (V 99) (V 103)) (J (V 121) (V 125))) (J (J (V 126) (V 173)) (J (V 181) (V 183))))) (J (J (J (J (V 193) (V 220)) (J (V 226) (V 233))) (J (J (V 247) (V 255)) (J (V 262) (V 294)))) (J (J (J (V 305) (V 316)) (J (V 325) (V 330))) (J (J (V 340) (V 370)) (J (V 398) (V 399)))))) (V 139)) (V 51)) (J (V 1524) (V 1520))) (J (J (J (J (J (J (J (J (V 400) (V 406)) (J (V 407) (V 408))) (J (J (V 414) (V 417)) (J (V 435) (V 457)))) (J (J (J (V 458) (V 486)) (J (V 498) (V 501))) (J (J (V 503) (V 506)) (J (V 509) (J (V 524) (V 73)))))) (V 300)) (J (V 1563) (V 1588))) (V 1529)) (J (V 1531) (J (J (V 122) (V 1548)) (J (V 1556) (J (V 65) (V 68))))))) (J (J (J (J (J (J (V 108) (V 227)) (J (V 279) (V 283))) (V 1555)) (V 1527)) (J (J (J (V 141) (V 1602)) (V 33)) (J (V 1538) (J (J (V 1589) (V 118)) (J (V 355) (V 475)))))) (J (V 18) (J (J (J (J (J (V 30) (V 34)) (J (V 41) (V 72))) (J (J (V 80) (V 106)) (J (V 213) (V 299)))) (V 13)) (J (V 171) (V 202))))))))))
def n49g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(4,4),(2,2),(7,7),(1,1),(6,6),(8,8)]) (IL [(2,4),(3,3),(4,2),(17,17),(0x82,0x82),(0x88,0x88)])) (IB 6 (IL [(10,10),(2,0),(4,7),(2,1),(70,70),(44,44)]) (IL [(19,19),(42,42),(7,4),(0,2),(1,2),(7,12)]))) (IB 12 (IB 6 (IL [(2,42),(0,1),(0x80,0x80),(64,64),(42,7),(4,58)]) (IL [(4,8),(8,4),(58,58),(45,45),(58,4),(2,7)])) (IB 6 (IL [(7,42),(4,70),(4,9),(4,11),(0,0),(1,10)]) (IL [(70,4),(7,2),(3,8),(4,3),(4,55),(9,4)])))) (IB 24 (IB 12 (IB 6 (IL [(12,4),(3,4),(42,2),(7,3),(1,58),(3,7)]) (IL [(11,4),(49,49),(0x70,0x70),(2,5),(7,11),(19,10)])) (IB 6 (IL [(10,19),(0xa3,0xa3),(4,1),(57,57),(4,50),(55,45)]) (IL [(11,11),(4,42),(11,7),(42,9),(7,8),(12,7)]))) (IB 12 (IB 6 (IL [(10,33),(0x88,0x82),(7,64),(1,0),(8,15),(1,45)]) (IL [(8,7),(3,70),(8,3),(64,6),(0x88,0x80),(42,1)])) (IB 6 (IL [(2,3),(17,10),(2,17),(0x82,0x88),(10,17),(1,4)]) (IL [(42,4),(6,70),(42,8),(0x111,0x111),(43,43),(7,70)])))))
def n49d4:=F Wd 563 (Y n49w 579 1024 [0x7ebad874b619b7f779f543e27faaac635fe3cac1afe96c29eff4749ac7472674b60a57f56de0baff4b6023753299dabb0cd707b3eef0e335d6a4fe1e93c4c06b,0x1240e86d94c481fe60e895d265240f989943e62664d961fb0f9fa6d909bfd2d809d8236584ecf84ac38f353c92eb67a654d3b2277f35ca258f2a60f67d5b0d1b,0x98902af7f3120e4fe624b83d853120743aca6])
def n49x4:=(B n49d4)
def n49d5_0:=F Wd 563 (Y n49w 579 1024 [0x17c44fd3a9949aeccc153bb0cc1c3d9f3071983d8660f949fdde1f335d6c187c44fd301aca6240f802594c481f003b298903e003657787ccd75b061f113f4c00b,0x289d88b7fa2747ac74f8fa3d96f9d13933a2b60837f5d5d13b1d3e9ec1a7c33ec7553c6be4f956c1a0fbc175fd078d4686f7de12dfe8ad8085fdde1f335d6c18,0x1c31afe6aab427f5d4396d7f8f20e35d73aa8587456c0d7e63cac89faa8395f7f42d853dfcabb081bfa0e9358e87d3e3e81f342d8295fe9f4f60d3e46a09fd07,0x39556cdefd541c7f21877dfd07c346fe55b0d0bfaea1c740f9a16c336fe575b127f31c8e0f989feaa0e356])
def n49d5_1:=F Wd 563 (Y n49w 579 1024 [0x9f95560f0d07492c683a4363575913bcf9838d5d643afe60e357590dbfabac865fcc1e93fbbcc79aa9ef6da0e34d3ceaabb3a2099c793d8683d9074fad9bd53,0x6aa0e8ddfca69d993fa69871aeaf644efe6816c38cc157b1987263a7c9ab9064d728b63307512c74fb6b99a3ef79a76ef3a7d3d9ab944bb0cc7995d9d0cf9d3e,0x135da1ecfbbc6b8cd76da93fbbc6bef7c6be1c77f1af831af49e27f6f0f98d54ef0635e9344fd328d749ac52b026cbb541c7f219a0f3d64fa0f6448efe83a397f,0xb7bbcf31d9a9e6389038dde3553b1b79aeccced5ee79a9c481ec3])
def n49d5_2:=F Wd 563 (Y n49w 579 1024 [0xbe02656f2ad9f2b6dbc17594bc83a737fa17beb6027656f3a26ba0ce8e15eb8e85edb67e835d09b046cb456c1a1850d82760859681f011b03acb4d73fec0cb,0x12ef3cd51aff222af989962eb279cd43e22653556d8c6b2b79aaad099487cc4cbeb298f2db06a56f31e564429a6db0a7b29a6ba4d7f34d720cd36d829594d20cb,0x70a5de22aff31207cde29832d0c7bca7e0c8d9d5652669e9cd6534db61c965222af871d94adb1c5652b6d868d95bcab61a1652baedbe69b6c336cade575b1265,0x1244a87f98903cf7cc3d7f0727cd3e832c669f3a636fa1f486afeda8dbcd1f7b1c5d6745364d99366b99312667353c922b8669065e6699abdbe4d745466240e1e,0xc5d65df9984acd9c5d67453663cd9a9e6])
def n49d5_3:=F Wd 563 (Y n49w 579 1024 [0x4c1967974cf6f3a1abdaa0f6429832cf2e9a0e15])
def n49d5:=((n49d5_0 ++ n49d5_1) ++ (n49d5_2 ++ n49d5_3))
def n49x5:=(I 128 (I 64 (B n49d5_0) (B n49d5_1)) (I 64 (B n49d5_2) (B n49d5_3)))
def n49d6_0:=F Wd 563 (Y n49w 579 1024 [0x4047c4a980b6541d36b1a0e151a0b75e660f9abad9a0e9b5e0d0c7bea602594c1f3575b2a601d95070ad4c02b2a0e151983e6aeb654c01b2983e660f6cf4c00b,0xbe7de1cdfca0f8175fcab605b7f41f786507c419433ef096fe50c26ec6861336105fe883e0217f307ccc1ed9e9fd5d6c022ea65260f6cf983e660f6cf4c06b2a,0x17cc404fe50764c683ef08b7f41f042bfa0e8f58e88fa2ff97bd9683e685b041bf95d5d931fc81f44f3d835d4faa83e744f9bc329f0ceb1a7c8d466aa7c4f27ca,0x12bae66aa1995d76c33456c44fa0f857dfcdd6c29afe507c206fff2f41f052bf9a7c7ed507cfe40f41e7b0683e6f0ca])
def n49d6_1:=F Wd 563 (Y n49w 579 1024 [0x3ff97a0f866dfcaea1c650b6127f2638a0f889fd07c31afe6aa0e328f2b6d909fd07c2d6fe80472d2ff551eba8cd008e3a2ff97bf1683e685b035f98f20e8953,0x11a0e8dd8cabacc9e7e15b47a699f555c33a2011c6ba9f5507b0e9f1c63b2abccbdebb41f3571f44f6cdef9aa838cfc863dff41f0efbf941f0eebf941f0d0b,0x931e4c71aaaecd5cecde6534cf26bb7334413334f8f3431e63c750bc717e6d3e687279ab8ff903e89e7b32ae516ec331c641f3571f44f60f0ca0f641941d22b,0x2534f3])
def n49d6_2:=F Wd 563 (Y n49w 579 1024 [0x68fbd9e5de7192a717f6ce2f6da19a0be5b8d750fc98d750eaa58e9f0ce9f1c638cbdf4b5ef5da0f3c334f867449abb9067e414ab19307516c669f6672aad953,0x3889fcc1f072bf4ca86ba3d620d81365271f907b27cfc717f6ce3550cca0addb8ca0e8fd857e534c665014dc65757b0ca0e1564ff4fb6a797798f3254f26aa79,0x4e32f4a8dccc22ae330dccc35d53b1986bcf0caf31caedcdbcc0fa6be661aa9dd8661ae1ecf986b8cc35ec330d7ca4fe61af9bdf32f435f0e6bf95e35f31af6,0x4c35c661af645efede61995eef])
def n49d6_3:=F Wd 563 (Y n49w 579 1024 [0x208594c35f00db2a1af64fa1ae15fbf360fa3817ae343549b1d3edce9af6cfa1ae80dfd0d73feff4d7c3fafe86e3dffa6be027fa6be06f6065950d526f00bb,0x129434dfbfb794309bb082ca56db019b2992a7992a83e02b65a17be0e3a1793db3e5e41f0a1b04eca57d0ea1786be02365343a85e5b6cf9790dc286ff441f013b,0x119a2db6083652e9a0f9f2b5cdfbf95af867dfcd55af1af90a55d6c0ceca56db3e50d7de0bacade5664db6c0b6ca72bb6c09eca50d78d7e56db13e50ddefbc25b,0x13cd06b8ca1b6c14acade69f665d339bd7c357b54333494dc669f6cf67cad7c8d7ede53e6202652aeb608f652b5cdeb116ca68b5d1ebf9a7c79a3d97ae3345ae4,0x126115b60c965286ba4d7f343cd3e])
def n49d6_4:=F Wd 563 (Y n49w 579 1024 [0x25286db0a7b2b79bb32d3db67cedb213f9ebb64429aca55d6c246ca4c373e5684195ae32b6d88415949aedcf95b684c80b29a7d6c1ceca57992a1c64d75b072b,0x94d16bfca1b62eaca575db173652ba8d72daca63c86bfcaeb99aa86dbe68b6d81a95bcaea331e599375db7cadb2357f6f3456c4429aa86b95f6526bb70a8b,0x119436d866d94aebb6f974d07c24ca4e2638a1af98995bc98664455c64455ed88994d5435fe56db0c6b29aab46568a76fb7959936db21329575b0c0b29435cbbb,0x49baebfca69edbe4d768c98455c669f1e72ab6d873594a1b6c392ca4e261af871d94a1b636aca50d7362ca534f6c69594a1af868d94adb61a1652ba8d7f9a0d7])
def n49d6_5:=F Wd 563 (Y n49w 579 1024 [0x129a799aaaed19a2d08331e5af6f9435ec9f26115719a7c79caadb66f15bcfc80c986e3de53550d7f9f90dc3beca69f0df94191b73aaca50d602ce9b2930d0864,0x626ba17967175931e4c487974ce248838cd3ed9eb7c98f265768cd0db99308ab8cd3e3ce556d83df2aeb2757f286ba497f286ba437852ef31e4d54f2f6da1aff,0xb7932b874872b995f4fb6b99a3ef799334f3311d9e4b53cc0f67992a797dacf2f459e955768cd3e94c64d7664d76c546de68820dbcd3ecdbcd0d99a43b67b7af,0x4fc3551bfb79a7c0669f26ba330eda0ee4fb79f9052afede69f0dbce550dbca698dbc9b3])
def n49d6_6:=F Wd 563 (Y n49w 579 1024 [0x46bfcabb6c88594d3e74f36fa1d486afedae717593664c499b79d0cd992b993121edebe19b32550193391799340963465de795e64a88abfc986f27f2611579ec,0x5bcfc80e909e57ed50d1942537f9f90d19435e7ac85286bd9123b2b79f9070a94d5435d1bb2930d7f930d7b22f652aedb22d65261aff2aedb2236526])
def n49d6:=((n49d6_0 ++ (n49d6_1 ++ n49d6_2)) ++ ((n49d6_3 ++ n49d6_4) ++ (n49d6_5 ++ n49d6_6)))
def n49x6:=(I 192 (I 64 (B n49d6_0) (I 64 (B n49d6_1) (B n49d6_2))) (I 128 (I 64 (B n49d6_3) (B n49d6_4)) (I 64 (B n49d6_5) (B n49d6_6))))
def n49d7_0:=F Wd 563 (Y n49w 579 1024 [0x4a1ab758c986b8cabb6c3286ba6d79f286e3dff571cba83d008f9a0f6c1a0f988341f110683e7de341f3c953012ca4c35c655db6cfa0f6ca980765286b85402b,0xe62793e507c0e6fe507c0b6fe507c096fe57507a09abe681e83cf6650b60d07cde19433ef082feae0f8045d4ca50d08f89f4023e54c05b29435d36bf9435c2bf,0x15e7e41f3285b113e43db0a6bf95e7e41f013f941f045bfa0f820dfca0f8205fca0f81fdfcd11e5753cfcbcd540f41353ca0addbe683cf6650764f0683e6f0ca7,0x140238fe472b83e683db37be507c7bfe507c3a2fe579f907c24fe507c84fe83e06bf3551e5750e334])
def n49d7_1:=F Wd 563 (Y n49w 579 1024 [0x507532c650752ac650750ac655d99a23cab8f2ba9e4c71f97932f35503ca0addbe683cf66507516ec341ec1e1941c2a3283a33632ae0f9941ecc9e7eaa0fbd53,0x4f263ce54e30ad9df6d4e2638bef6717aed1e534cf3555c794eed9eae766c6668804cca029e6505baf3282bf6e341f931fc86745ff2395c1e786579a20ee419,0x286e686be193e86be127f435f313e86be227d0d7c04fe86be793e86be06f606594af31c6435c66bc65e86bdb3d329576db008b2941c2bf2804764fe69f1e60eb,0x1435ed9f435f108bfa1af87f5ffe])
def n49d7_2:=F Wd 563 (Y n49w 579 1024 [0x50dc41fec20b2943549bc07eca55db6c07aca50d7c066ca4c35f017b2d0bc83e02765345f42f21af808594c41635f00fb2d0ea7c72ea0f41c0bd71fc86db00cb,0x5c650d52ac650d526c650d51ac650d50ec655c795d76d9f286ba037f286e3dff2868ca1ae76dfcaea34650d0864f94370debf95b6cc4f943709bbf9437099bf9,0x1f94373ef096ca50d7c092ca50d7c08eca50d7c08aca50d586f021b29435d36bf9435c2bf286add6328f286adb63286acd63286ac36329c8b3cc4163732b56db,0x15ae3286d913e50d44fbc37b295707c0ceca4c35c655db6c0c2ca50d7c0baca51e55db995af6c0b6ca50d7c0b2ca50db67ca1afbdf286b9fd7f286b993e50d7c4,0x134f8f261af9f286b927f34])
def n49d7_3:=F Wd 563 (Y n49w 579 1024 [0x10e9e5e7caea79aa86b8cd16be6f7caebae64f95af8675fcad7c8d7e6aadccad08f89f283e1817f2baeba27ca0f846dfca0f823df90a50d7c0eaca50d7446c38b,0x1286be08765286be08565286ba3d7f34479a2f3f2f2f65a1ae3286db041b29435f03eb29435d15bf9435d11bfd21a1e620b3896a76d50d719f90dccd16bcf0ca,0x1c14aca69f1f484e35edaa1b994253719f90dcca1af3d9f286be6f7ca1af864f95af9880994a1ae8828594ab838ca0f6c11eca50d7def9435cc9f2b423e208b65,0xfc8d7c2baca6b2941ed848d94a1a10650d719436d841594986b8cabb6d9f286d91080b29435f058b29f86be0af652b5f31056b29a7c7930d7c156ca579f90d7,0x91b6c44])
def n49d7_4:=F Wd 563 (Y n49w 579 1024 [0xeb906688f2ae3caea7930db67cadb6622214a1ae8ad96165286be15f65261ae32aedb615d65286be15365261ae32aedb61516523453719bb73371c7aebdb0a6b,0x129aa8f2ba8d1943423fcd179f9797e2d0d719436d81a94a1af85959690d53cc790d7f95d733551e5751a32baebdbe50d746afe50d7456fe4c35c650d562c650,0x46bfca3cabb732b5ed90994ab838ca0f6c302ca50d1943423975653551e5751a3286847f9a2d719436d85cd94a1af85c594a1af85bd94a1af85ad94a1a11cb4b,0x4fc86be19b652ba8d7fd213b6a86e65094dc650dcca1af6c24ca4c71435c64cbca1af6c44ca50d7c31aca6aa])
def n49d7_5:=F Wd 563 (Y n49w 579 1024 [0x4655c79f90db6190a50d14dfe575d7b7c98e26435c655db99a2d7b61cd65286be1af65286be1ad65286847f9435ed86a594aea35cd3b29435f0d0b29435f0cdb,0x4a50d7c3beca7e437e6886b9db65286be1d76534435ceab29435d15b3a6ca7e5d46fcc790d7f943420caebaf6f9435d36bf9435d1abf9a7c3467e42531930d7,0xab868cd10d08ff2ba9e6aa1af6f9a7c7131c72abc99797aed0d719576e668b5ed9bc5284a6f884594986be20f652aedb6207653550d7fd6a4e3f21a3286db1ef,0x24c74596bc990d719576e668b5ec1ef941ec9e5fca0f64eafe50d74a2fe50d749efe50d7b27ca1ae915fca1ae8ddfca1b6466fe50d7462f0a615b4794d33cd5])
def n49d7_6:=F Wd 563 (Y n49w 579 1024 [0x4f3431e63c71af50bc717e6d1e4d71e4dd4f29d1b3ca722cf25a9c607b38c9538bed6717a2cedaaf4aa1b99a2646f3261157194379319571e7e4373345af3d6c,0x11aa55fcd1667e38c136868cd16ba937f3f21a3345aea1dfcd3ecce5566534f3263e917c596be2ab27131c6aabb32ae766f46688f2bae84195768a63a4343cd3e,0x157adfe50d083307d8d7562fe5751afc9fcaea35d54bf9a7c34669f1c4c7132f2fa5af2f5da1af3df286baa37f34f868ca1a1065e40f3449aee650646ddc9f3f2,0x930d14c650d5dac650d5bec650d])
def n49d7_7:=F Wd 563 (Y n49w 579 1024 [0x4fa4271a3ef679f9f0b3e90bd7679779c6bc64a9c5fdb38bdb68f311d9c4b5389ae1a334f84a63263c9908a8c98684194357eb194357cb194357bb194357ab7c,0x8d7f9435ec88d94a1af6442ca4e3f3a680ca72ef3a43953e90c2b679892ce342d4fa45e6bd4f8ef8b5da9f195afa45f5aaf8b2d7c5564e2ef31e57992a79355,0x24e3f21af642d22fad57c576be2ab271f8e2fed9c6aa1ae1529570d745aca55c794e9d9e575])
def n49d7:=(((n49d7_0 ++ n49d7_1) ++ (n49d7_2 ++ n49d7_3)) ++ ((n49d7_4 ++ n49d7_5) ++ (n49d7_6 ++ n49d7_7)))
def n49x7:=(I 256 (I 128 (I 64 (B n49d7_0) (B n49d7_1)) (I 64 (B n49d7_2) (B n49d7_3))) (I 128 (I 64 (B n49d7_4) (B n49d7_5)) (I 64 (B n49d7_6) (B n49d7_7))))
def n49d8_0:=F Wd 563 (Y n49w 579 1024 [0x7e83e6f7ca0f889f283e793e507c082ea65286847c016ca55c715d46e650d08e3286bdb3e50d7cc4f9435f113e50d7cfbfe50d7cf27d07ca980965286bdb003b,0x455bf9435f3c9f286be06f610594a1af6c07aca6aa1af80c597e5e86be019652ae1af804594fc71aa8f2ae199402665056edc650755ac683cf0ca0f61941d93c,0x11a11c650dcca1af3c3286e650d7b67ca1af9bdf286be1fd7f286e650d7c327ca1af989f286be227ca1b99435f0a3bf94373286be7dff286e650d7c1fefe50d7c,0x9a23cfc86b8ca1af6cf9435d13e50d7cfbc37b29570d719435ed9f286be79030b29471570d7c0b6ca50dcca1a11f025b29571c5750794135dcca])
def n49d8_1:=F Wd 563 (Y n49w 579 1024 [0x129435f041b29a23caea7d257ab5af4556579f979aa81e504d77328684719435e7b3e50d7cdef9435f0febf9435f0c9f28e286be627ca1af889f286be1477e4,0x4aeb29435ed8545948d7b614d65286bdb080b29435f057b29435f056b29a23cfc86b8ca1af6c156ca579f90d7c04ca50d7c142ca507c11eca50dcca1a11f045b,0x17c24ca51c55c35f2132941f0c0b29435f0b9b29435f03529aa8f2ba8d7fd257a30baf56a579a2f3f2f3551c55c715d46b8ca1b99435ed9f286be622214a1af6c,0x13551e5751a3286847f9f90d19a2f3f238ab86b8ca1af6c3214a1af6c39aca50d7c352ca50d7c34eca579f90d])
def n49d8_2:=F Wd 563 (Y n49w 579 1024 [0x1286bcf5be50d7b07be5074f2fe50d70afca1ae8cdfca1ae88de14d5434650d08ff3f238ab86b8ca1af6cde29f90d7c422ca55c35f103b29435f1ef29435cedb,0x2ea75fca1aea65fca38aea35d4abf9434650d7526fe50d750efe55da334479571e5753c98ea4af56b5e8b2ebd15595e7e5e4cbcd5471570dcca1a1332868a6e3,0x4650d5e2c650d14c650d5bac650d59ac650d586c650d57ec650d572dfe50d7566fe50d7562fe50d7e4fe7e43475aaf345e7e471570d79ef95e6886bb93e50d,0x26aab8f29dcb3cab9d9b1a33f21298e92bd18595e68bcd54715d4684194357db])
def n49d8_3:=F Wd 563 (Y n49w 579 1024 [0x4a1ae1529435d11b294e45e7484e34f8f25a9e4c7d21aa79ca9c615b3896a71af7cbf6a7131c615baa717dece2f859c5ebb4794d33e92bd1559570d7c])
def n49d8:=((n49d8_0 ++ n49d8_1) ++ (n49d8_2 ++ n49d8_3))
def n49x8:=(I 128 (I 64 (B n49d8_0) (B n49d8_1)) (I 64 (B n49d8_2) (B n49d8_3)))
def n49d9:=F Wd 563 (Y n49w 579 1024 [0x13f1c6aa3cab868ca1a11fe50d79ef9435ed85286be6f14a1af86429435f110a50d7c156ca50d7cf214a1af81bd94a1af818594a1af810594a0f95329435f004b,0xd22fad57c5564e])
def n49x9:=(B n49d9)
def n49d10:=F Wd 563 (Y n49w 579 1024 [0x250d7c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 11:=by
  have f4:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 3) rfl rfl
  have q4 : L n49T 4 n49d4:=(f4 n49d4 (U 512 56 [0x55713a53bd2e954ab1df6f989]) (by decide +kernel))
  have e4 : 37 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5 : L n49T 5 n49d5:=(A (A (f5 n49d5_0 (U 1024 51 [0x14f596105917d3297c3620d83e2c44511445114462b4454f5960e5920f4b5765d60f895638461083a225ed336057e4b65594968956308ba568c57358e235ed33,0x1362453f77d4b8508b22ddc8514b4d8627808220895258114d89173d360f9cf1dc9023d4b4d862528912461384c8220a2458c80220828897b4cc825aa1053d64,0x1302092d20a1b8a52d864912088220a1920882208801e21822478860771dc781dc771de188609185d938588252e151886222d7b538110fa164fddf4d9364fddf,0x89879268788287478870912088b5021c8761b22c8820a2a4b61a208821e08220878]) (by decide +kernel)) (f5 n49d5_1 (U 1024 51 [0x1112009222c8b2008b2088220089208822008220882208828b1112088286d318688584c89208822248220882224821dc7720a212261922642226182464187136,0x2154d888882374d88220a394da202208087d552208022082208822222f840888808087d4987d4e5455053e3c85e1f52c888862e4448058c88220802208220a2d,0x111445114457488d6328e110ea23889638420f58e0e4c4400b12d1197d5f20d1197b4cd805fd7e5f57c7e42f0b5e12308c2083588480202211dd118c5118c111,0x5cd115ed114cd11445856122c44511]) (by decide +kernel))) (A (f5 n49d5_2 (U 1024 51 [0x21c1561b8692d1002c5e97905c15864da3ed2d8621785a158503d84e264d9ee695ee6953632a2669536156277d02d69628140500bc5014050199ea18c3f1702f,0x1a25496a4d9a569563002235595588a2f559555595c58e108bd524c62a11c473ede311c47108471d07427c9f0d4341d0740d4311d0311d0310d4340c43187a1d,0x2244cd1160952]) (by decide +kernel)) (f5 n49d5_3 (U 2 512 []) (by decide +kernel))))
  have e5 : 198 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6 : L n49T 6 n49d6:=(A (A (f6 n49d6_0 (G 1514 n49g (Y n49j 525 2048 [0x187a6d7634f3153de3df7be9f8f727a78cb4ccfca9ebc98a9e32c9a9355329906ba0f715df19359e537c6a29d45ba994ca6532994ca69e53447e76839f972847,0x5993c3d8d363d1a5b72d4746f395efd1f298a9f47d7751a05e1dd1a5a72d474632f1ee4f277cabc98a9e4ee069e972af262a793b420f3c5a7937396666f0f4f,0x1a3a32765b51287c3f5351093cf31fe1ec718d993c3d8e8e8d8fb96a3a379cada8c3b4f0ee8d8f396a3a36d036381c0cb1eb8b07746943d8e8e8d08bcf126ee63,0x19ef8d0c3a1679ef8d443a8979ef8fe3f8d4ca688fced0a3f2e5c0e869d0cbcf2177506e9ec0df91f23e5487d0f87ea339781ea40c336e53168edee0ee8df96,0x544bcf7c6a616f27a23f3b43afcba1f4662a837e56dcba9a8db528d2bb96d42dcad85b688fced0dbcf2197e5c4d7fea61b426e855f1c9ee3771ba7be3c731c,0x1442e593c5f4f0f52c9e9fdb70d5103fb027d18e96d42c4d4ef3cbde63e31a1f7ffb1ffc7520f84d7fea61b438e879ef71ba1ff1c3f1c63f8d8d2b396f8cb2887,0x791f231d81a7a7a7a7a2770f5448e3a5d70a9c9c3d512b9075ac3a59123964fe587c3c753d3f953d21d41288dd113ea5147c7b6defce516ced6d6d3d103964f,0x29f731ffc7520f88adc8f43a97ac8a9deb525eb43d143d1c3d8e1e9f474747469163a96dc825133b1bd0d9b65d65ea899e3e11ac07d73387ac0cb27a787a96,0xbfe1f0f87c3e8c74b6a1616972a2c70ed790ee8c74b519e4c6796a47c452e4456e07c0fa7ddaf5222a76b3587477522c71d7592172ec8d66b61b5b963e31a287,0x11b2609ddd17bc7c6323d603cdb4ecf9f747c231e03cb27570f545ce42c939cb25e7c0b60836ddec3d606593d3f953d3d3d29bfb2c9e3a9e9e9cdcb27a2d7e5,0x1a5dee9703abb0a5cbe46afb9ca8c9e1ef43aeb24294466e4462fa91f11839b66df2921f0f637a2318e96d48d1cb15d91e9e9d6c349214748bdc951aa2f8f90f,0xc0e07f8470fc8f919d4ebf83a9d4ea753a9d4eafabea8e1df5470eff4cee3a591bbc3e1f47470f63a3392d474696a51fb027e154])) (by decide +kernel)) (A (f6 n49d6_1 (Y n49h 525 1024 [0x14cfb2cb2c817e40bef4dca39dfa3cd06c8f72c4341b1a6ff7d0997836261fdf44bc1b130c4d1cee5909b2fa3adfbe8ef44df65f6596596596596588e346bf5f,0x3f4035d5b1d68303037d00d88ec6fb2c96615532c964b25973ec79bf7c26e7cc4c267cd1de899f3673a26e7cc4c03018984dcc155e60aafdf47dcf9e5f65cf2,0x1c47db2c4fdf3cf7df3d1f6bcf3c41192aa6ef3c42850a04c26b5f6bf9f3e7cc0603cb2b19f73e6031f1f7d1f7d1f47df7dcfefbecb2f817fc0bfef81a3cd0606,0x1fa01be480c0794bd39037c0df47df3e997cbdd7e304dfc89babab226d8c1a1cd057d555e16f48604c129137d1fe89be38ff206f3e7cf980c079640df73e7f73,0x18e759f06fe597af97ddf292b40797d25efdcf2c80796597d96596aab96586cff77b19f6ac91a09fc0df4037d2f0675e4dfa646dfbebaf645d4a41a47d0606,0x1fbead369bffa9bf9337efa249dfb16aafdeb3e953642dfb09fdeb089337ef94dfefa51dfbe94b48fbefbefa3fde7f7df6597df7d2e6c99b26ea64fd94341b0bd,0xfdf7c26fbefbef84df477af9bef9f33e67cdf4dfb27ee2bb28e837ac4ca9b806c75b1becb3e9374181b0cd91b5297971fd2aefc26fbe907643dfbef80603cb2,0xfd1c1dd7f75fae6707c1ffbf88b7e8fbe130984df4a5a26f8823e8239f3e7cc89c341be8947640d967df41f67d1f4a1b86efdc182fba04d27efd8b6fdf4a5a26,0x1fb28436594c9b2fecc1a99876fcd8a35301cd276a6163137c0301e597d396fc47df7df7df7d8fcdf46ba1f9a71dfbe3ecfa018ebffa315dfa383e0f83c0b783,0x7f365f9a6ad01cc3b964fb96531e80f2d747e403cb2c807f65f7d956db0cee534eb3e0398765f964fb316e21b1f1f397f72ca63d98b72e7965916abcf2cb2fbe,0xa1bfa6e65f93f638db1c3fb976b3e95fcb74068fcb2cb29b351f900f2cb201fd086cb9afe5973cb2cb9e5965f7df659395f9976eed4e3797afccbb7b6a59f,0xc37a1356fe605375f2157f316cafebadc0ff3010bf28ec7dbcd7f9f3e7cf9f3e7cf2cb9bdf7ce5cb95167e38e245f94370adb991f32ea503b9ae655fa5e61d,0x57de88f57fef9e797de767d296bb3e21e763b1cb97a71d877439f32157e194c7a194afc080fbe79e78071ebcd]) (by decide +kernel)) (f6 n49d6_2 (Y n49h 525 1024 [0x36f923f2ed47cd1b9323d3934c1a926d2aa07a5547c9ba0c0c8f4bf13a97b0f52f9364cbebef3eb0c823f0e5fd5fd2acafd57eb0e4cd92357dcb95f5f7ec7ec,0x29d87965136ccbb7bede64e9bb8f2c6f97352af27fcb2c807965965f7d958db8df2c6f2fcb1ba9572c2792fcbf247cd7a94ba5ec735ec53a9d6ff10ccfcbe6ad,0x80c4df65973fbe01d8cfbefbef9cfd7409b2f84d97c261365f09b213658dd298bf731dbe76f8d4a53799378ee4c94e4d72f72e0c975fa6ef3b0de5d7ec3c9b26,0x19c77e7627fe7ebb80067bfb8d299a35e761ab843db2aed97aae0865700180f2cbefac7dc6e18dd8f570095358f82a867ccfb774c3d662ee9e23554c3d64a7a03,0x19da568d2bc572be930e6b1d8c734ebb63b18e69d35999a935261cd3becedb68ed26ff21eb2cddbbff90f59fe42581fe72acfffe7ebb87f94e71d2082084fe0,0x1e278ba790849fb53c5d3d3e4211d0e6cf7bcb5857d21ae7e539ce5ac9f9ce15f4e39da068bc1bb09ecf5a9f3cef393eea79084e109c24eea3b8e715ee695695,0x92e6a95a0b42fd5caf867790ce3695576433ccf9b40eabb4abcf2babababc31aaeaeaeafce5cd52b40685fc2fb3ced03b3eeb95caf85b793fecfbae572be9bf,0x341fbc31fa12942431281e1e44f0a7e6a7e6fcdf1fc9f993e84db9aa5686d0bfa5283f7863f4a1293a7d03c3c89f4d5b9ae6b9a986fe4b993ee69e70bf9e1ad,0x38dd5d5e945757b6fde4af72b95f8de8f257b95cafc6f405870eed0da4a0b6d41e1bd125a7d07ef0c7e94a509424327d03c3c89f40a1769076c29b4169280d4f,0x687da503bc69557572bf5678bfc6e147b81380529ce39daaaeaeae0aef2bcee715f4771ce57579caf5757a2bf193fb8da555e6bf79576959eb687d0057575757,0x22eaeaeae9fc574f174f0bf2bcafa2b4afa2f6d65ac2bcaf9ef68cd2bcaf2bd5c015ed62b95eaeae10f6d19bc9ff410d73b9cea39dce4fca39ed376783f615d,0x22fce713f9ce739c5757]) (by decide +kernel)))) (A (A (f6 n49d6_3 (Y n49h 525 1024 [0x6f5f52fa739cee71cea4f4a51bbc9f9c73b8fe3f8fa71fc9f8fe739ce139cbc324f3cfc9f9ca556955395488df93d2bfce1f7861f39270f0ffcafe55f9223717,0x1bc30f99c93d4fd9ffb3fbf2446e2f3ee1d1bbb873927a9d6bffcfefc911b8bf39b87b861f3ce0ba7a7f27e733dfe7bf39553d1bf11b8b8bf39520eaaaf5f7af,0xa3d1e8fa23f9387de187cf55f95fcacbc88dc5c7c7c7c7c7c7c7d91f2078f87878f8f8fa3d1e8f4911e1f4a0f8fb2cd270f0f227d29735cd735124b993e70f9,0x12d1fa1486e34ddc60e3cf739ce579d5d5d5e8afc9f9c25554f5555c20e61cc39ab3ea7e54f55fe7fcff9aff34cbaaaa91bf46fd1bfa46fe9ccb9d4a738e7267,0x41c697a97d9d305fe95d4de1bb7b8e8e9dce73a94bc39e9ce738e7527b3d1da85fd34a47793a73bf82ff4a6a692d0d571d090fe8f8f94a4a4347c7ca5a3f5e,0x47c7dc8f8f9221db7945dd879f9fddd87c41a40aa1c83aa2056c3e3e7e7f63f3f570d5000782c7dc6e117e9e235579042fe94d2dafaab8ec7486d2dacfa68fd,0x23e1f4c69f9f8790fcfc7d93f3f88b698d152054545455cb9537151594fe3e3e40a8f8f92c3f60f0f1f1f1f1f1f1fb7b0f8f878f8fbf6391f1f1f4f878f8fac3,0x6d63dfbedbd9b301de513e6eae2cd3afe6562bd9954e4daccac55b32b9367c53a48a347c7cb84c4766ebb2864343a438977589375b2fdad6b59e01e23da6759,0x7a569bd76fdeb1fe84a6f630d1fa2d35bc7a3f0d8793974768eb97ad0d72f59fae7207c7b9d4e3dcee7172b3b9d49e94de3793f39c7c5fbc7f4ae4d72f176da8,0x6e6637f9e79e78da77634dae0f0bf8e6abe3d319ea4ab12975fc7e4d9374ad39b72f72fc7cfbed63afe3d10c9cfa7778f4c65aebf8fc9b55959e31d595]) (by decide +kernel)) (f6 n49d6_4 (Y n49h 525 1024 [0x1b5dd88bca2eec3cfcfeaedb58f8f8f8f93261f647c81e1e8f47b2fc7cf60f8f8fa5da562fec9d1c58e695745fc5fd8fb4a0f8f907a0f41c3c3c838f5f6d071c7,0x2cc8861e864b3cf88d86ec07211987bca0840b25cf9bb9f37636f283f9f27f6f289f27f56eeff861cf99f361e7e7f576cf9b2103c3de50420592ed776164b0c,0x36237f200108f10448cdac01764a7b636d2b7f1f28e038e2a3a8502ab0c7fc350b0de50cdbb2ed68686cb361f6cbca2eeeeed61f6eb2ceb1d943334343434343,0x10f3f671c6d3fa7e7e1e43f2103cfcfcfcfcfcfc3c3d987bb2860f0f762187a1b3434343434365febd9b3667eccfcfcfcfc7cfcfcfcfe9fd66b0359a37dd4816,0xdb32bb2864343668686871eeb38f36a0d2b19d41b1debb286a1a86434366868687506c75b1ced41a3e3e5a19d9f5f4fed0d4350d437d7d0d4350d4350c7e7e4,0x43de501e1ef587dd87dddd8f8fdd86587d8790f3f76a6f77603905f85cfc30b90a5294a5270bccfc314bc214a1f3c294a59f25777fc30e7ccf99f33e67cdcf9,0x12481b51eeb1fe82800bbba8f6ec7c7eeecfcfeceb03cfee3eda8b43dd610fd3e1e7e7e7e7ef28b3fbb3fb3f3f3f3f50f2850a1428a8b54281594fea6ea1cb90f,0x11d7f5150edf6bfdd51b3ee8487aa2a6daa35dbe71d5c697216d4fae1b28f77aba9367bd3ccabc7b7a4354bb3f290dca739c55f3f396fce5bd38e7279084e109c,0x5d6078f9f90fcfc7cfc87e7f23ed57acfe7e46df9faab7575ef71d2aad9176abd2ef903c7cfe44daa743c840f3f21f9f9f9fe1e4e5e41d05001776ceee7dde33,0x45d3ec8426f1b9f2f5f80e233e467cd927dc3dc3cfc34e4294a53f3f0f3f763b1d81e7eecb3f3f3f3f3f79550cfcfcfe49dab75d63ddedd607c91b56687bac,0xd0c86ec434343abb48867e7e9e01e1e038e9f61f37758edac053c6c3629e2e9e4212afd207eedb5868791d6323f5868b907c07dfbc477a788bd927ed04f1eafd,0x48ec661f2eca1a8622187a1a1d63acd0dd88644366868686423b286437621a1d63a1e86443]) (by decide +kernel))) (A (f6 n49d6_5 (Y n49h 525 1024 [0xbc6f1bc6f1bc6f1c83b9778d978de3cfc33c6f1d65af1a155e378d3de39069f77bcff478eb2d78e84a168cbfd7f05629f33e455ce00fce3c6f1db301e0cf91b1,0x64fd2b2a0d93b77f94999a9bfad76a6d72b92fe4ddd770d1faab47d2e7b0993499a5655ba3ec8fbcfb9acf6f5fce00fce5f37ef1192f6f5f256ac7fd4f73de3,0x47de7dcf3e6426590029b800ef125ed14bba2579ff655dad76a8d63e54d63ea7d94f698d2b252d7628763b2ecacb3f3fbb2b2eed0d0cac94759a8f650d2b371d,0x1c9a82d0b1cde63d01c71c7adf407f0c6c2237763f982c73798b7f333734c3b731cdd10cf1fde3fdcd0ced4ad6fa17eaf6f3069364da7b52e7b092fe9cdfa559,0x1dbf6b9db9b8fae36e615fa3c13fa51f63e2759f1b7f66e2352cdc3ea6e6a95aff42fe83daf3611dadb52f3aaafa660e5c595d6a3f097165cd32eec3a3e973d84,0xd86eec428141f1f000a5003c3c7c7c7c7c7c7d2e8f1f1f1f4b9172a3ec8f903c7c3c3e94a0fd1bf8fd21bdaff471c57f4256fb425090c9f40f0f227bf60f6a39,0x43ec3ec3ed0eeb1d43b6696a0f8f805ad6b0787b341f1f01c46c3774a0f8f80e2361bba00f8f8529400a0005003c3c803e3e0388d09f9fd8d283e3e038f40111,0x8fcd1b616a5cf61326dfc9af0c7f58d1f1f1f478f8f8f8feb9b60e8fb23e4264c1e1e3e3f33ed81a3e3e3e9fdf1f3f3f2943c3c7c7de501e1e4b0fba97f0fb,0x2e542872a1cb9763b1ca8a1a861c07af7686d01515f8e380ff8638a8ea14281c7aef7f3029bb91515ffe18fb23e3e3e3e3efd8b0d618f8f907c7d3e1e3e8fbc3,0x69cd9af72671e297e974ba3f8ad47f11a8fb1351f616a3d1f9364d1261d578f1d54d3f9a7f72bee5cb972e5cac3586e455cb9723aafe18afeacd72e5ea675cb9,0xd2844432534a5294a52962ea3d1e8f]) (by decide +kernel)) (f6 n49d6_6 (Y n49h 525 1024 [0x12be94794528ecba5b3b43435707427f1d5dce9dc086b335ca28ee56baee727e515f1bd95aaf6ee579dce8bfc6f646d1dc72b84d9a038e38eaf8dde54aae57b7,0x55d5c7b757b2b493fb8f13fbcd4bb666d11aaf44eabd8fa3c5fdbd8faaeaf6c6f19b096d8db086d69b17f646c5f815e117f646c5f815e08fc5df17372bf1737,0x89bd583e8815b5aac7e7f55ce00fce0087d00e23427e7f63ce00fce07d00e23427e7f62f3ae2c4f7f71baf75f61e977f1df86b7ae3b0b4bbf08eff5adaefec1d,0x33ceddfeff277db4369333377fcd776cfde12a72727e5261cdc250e6aaa9eaaa8734eda39b7c93aeeff293334e9bbfca4ccc3d9dbfe4272de715d5f9ce739c4f,0x59ad2d1cd686f37f9498730e6]) (by decide +kernel)))))
  have e6 : 418 = n49d6.length:=by decide +kernel
  have f7:=S n49cfg (nx:=n49x6) q6 e6 rfl
  have q7 : L n49T 7 n49d7:=(A (A (A (f7 n49d7_0 (G 1514 n49g (Y n49j 525 2048 [0x58cca8d09bc3d8e66bd68d0a39951c3d8e8e1ebcaf29f46732863a3842f0f634fef46951e05e5a8e8e50849f724c4d10faaeec44e8ed6c2618e3028bb6d73ce,0xd7e8e8fd69e0214702f97d3d5e4724ecd307174fcfb8e747f776a2e7ded473e33df426fb8beaf4516f9d9f5f630a2de1eb4602f6fcfcfa2183b5173cf6a30f32,0xea21b742cfca5b9561f7287c4b961f0fd4987d03d481bdd7d40cdb94741dd1a7af24631d31877464a5a8d0d3af3471f7319ca4c681787747461f716a3a339a3,0x3a82a07a903e5390edfc3f2877caff94c5f98b7298b46463b3b630ef968cc5a3f83cc6729318774628b51d19cd1d7e8e8dff2b60ec3be56c4e58c1f2d1ea1296,0x132a3e5a3315795e53e8e82f6339498e10bc3d8e8e8d2a3a339a3c0bcb51d1ca13f777bbbe52dca5b509cbbbbe54f42aec7a8865f943b79b5010f7299b961f0f,0x5e63981b1c0e07f8fc0a81bccf340f0df90b362dca59b166c593f94b5198a4ac69f1bb493e40f16cc61e3967e9e9e28b27a7b6e5326332a342ee1db23251a187,0x52449cadb968f503b42ee1df2966c59b6a07c4b50c1f683ed4d4d460bf1df2ea066c4dd76eb889ed98db31a7f2ea16e52da8946ec9c7e1079e679a1ebc0de663,0x5a467e7d1fddda8ba17b51857242177dc5f228b7cea1c2cd6cb7e7e7d1443076a2e81ed450b393b35327a09f5d010abee2fad3d75380451e0d15586ea8e846c,0x93d321a7dc5f57a2dfcfa1f665565bf4b33f3e8bfcfb21cb11861432fed6d6d6f8d4e6936c30b6cacb663fd8d4f010c3817cbe9eaf46b647cb26b34c1d84479,0x50e3da97cca76c59b166c59b166c593d0e3a7a7a7a7b66c9f98c3b72c927a7c38593d3db430a1b7f6b6b6b71fe92ca9a4336d308985bfd34ca9b7136acc7fb1a,0xa7df13d3d3d3fbc96bdd963316d48c1fb2028a0249baf6ac28b836f7e728b677455b5bf7de5b72b6e5d4d4d4440fcba8d9b72a5a9a9a8c17e3bd4d46cdb94336,0x262d199df79a3fbec66663d4f7500632018c80bdec09e35aa5402f41ff60bc405ec059dfef36878b27fb4f216f63a9e9e9fca58c5218a9e42d032decb278e96,0xf296d4bc8ea7918c98e103be5a3231928d795e7bc93bc93943e779e527dfef25a377de57933bef2c726e63c709461d877461dd198abcaf24630ef968e8e8cc5,0xa5819d835225706145fc01fe0e526a6a2c85e5d4d40ec81da7e1ca4e587ea43e1fa90fd481f2e103e550bf97bcf299b949ca4e528c6518d123877ca463216216,0xd168a8a5e8a80ff60a281b7b8f07b8f047fb061eecef05b5bf7c497b2dde09e3544ce352c8a1f02c3544ee351ad530aa36c23f07fc7830aa5530dc93618270e2,0x1c1163e035a2f9dde706bec6b1f1e8246a35f7b9266f2936edfecf54915bbfde17a482504c7e95bca482404412dbb97e3fc4d811fc4df3861e1d2e11f4ba945d4,0x2c7eb1679ae0f591a3939011c11f7ea95fda2f781a7a7a3074f462fecb27a7a2d7e52c9f469e42c9a1cb7b2c9e3a593ef8593d22c9e9d1d3d3cd0f1633164f4f,0x17f03d4be61cb03e5c3e5e83d2e5f598e3ee48e650fd553f2a32763466e1dd1d1805e1dd1d1a7af2463526ec61dd1a4c746831d1bf2d477c2d472f5a3e87cc666,0x11a8d46b878782347f581e71b0d7233720dd45ea8d4ab5d7bb9dfeb03dbfd183a2c727c8740a75c03aaadf95ffa9a90fd487d1f2e09e4e586cfcba830fb521f0f,0x5b367fc5e35c3a45ee8b9dfe46b3fdfed628ff6c51feff2543ff50ebfdfe3b8786ff7fa7aa7ab59acffc1e43bfd3ff180d4ea5918b9d4b7bc0ea751abffc6035,0x411e0f60bcff0bd7cc2f2f923bc11f4a3ede528bdfe1f123bcef7e93f7fc7e95bca47780877c5f2fc7f89b030e27f861e1a51f8fa57fbff2ef2ee8a3a464eff,0x2bcbf4f7ec646346cec68077ca72c74ac628749579474e58758d2f59e3e50f8972a4c7eb5298b1bb48b24c7eb52b1ea7b8bc0c71f638f027d523f79005e2022f,0x11a8d4b23c7c0b7bc06a358f8d50c2a84c14e3e0daa8357f85523ea97cc06b8787823d7c3892c08f19f951cba387e5231a3776300bc3be546aec642da8b729625,0x5ff1f7fbfe75fe08f045e46cd80ff2147f81fe0ff7faaf74eceffc30f0caecaed2e24b8874909db36486e905db106e3c04a826a55cec15e2f7fe0f1ddfe9ff8,0xc1ffc02f3fbd545f43e1f477923bc7de980630100c71e0bc9f1f54aa0d6f5447d402a3f20a8c2a059dfe5d5002bb2bb7fbfe2f7f8e9203bfdb367f8e91fba3e7,0x7f0b6b7ecc0fbbe0d4f81c0925f049afa89ff82ee07f808a81e033bfdff15df06ac1b106c7475ff140e07f8492f477bf004fc125b8d5263fe2a954bd7a113de,0x11d79ce92dc985d5f3614a462d8a463676480ee5d4747407188eec77785c2bbe7f6f25d26bea0d753f145fc7e0ea931ff07535dc7d163c36efc5163e3e8b1ff8,0x961d63231a4f76380ae1df2a48763a563407452f2949cb1cb1a577de3e50f8972a4c777e94c58dda459263bbf4ac63a3b3bb9dd8d7e6d5a926bfcda875b36,0xe3bf7676965e8b458fd150a2809eecefdc783dc7823fd81b7b5b5bf7c497b272a517e5231a5076379ee1df2a4e76320a2c951c74b728a2c94dc52f22874b2527,0xbd074bae3a3b18c63a92f3b61d6c3b1fd484efcc0aa46248f7fbfe3c03a4291881b3601c62cb99725c49717cdab5366cd883780e919d3c63a9a9f8c12c3fe30,0xb1823ec6407e411e0f60bd85ebe61797dc57b8a3fa9460ccb07b4fc332f0f77af80aa1c818c11f6320332c11e0f60bd85e6f9aa6e1df8fa51f65ccbbe6d5f36a,0x53e069e9e9b5d3d373c0cb27c1072c9e3a9f7c2c9e9efc1e1e9f0f49ce62af2921cc54f498d3d3ccc9ea87b510ab818c0c604c8f1e04fc132be1ec17aa8720,0x93da6a7f69f0381c0cb267781962bb9383fb1df65938bfbc765a8b45a2a5a7e5f65bda5ca5b53530fd1660f4a8ba87a06999cb40874f4cef032c513d35ba697,0x6069a9e0644d8e42858859e8bc0871d1d1d2c9c9cc91d2c507608b8e8e8e9923a97dd30390b11e32c51f9b91283bd147a1d97dd64a60f272f7680d91e9e897bb,0x12c2f96324b3d37f65bdc1072c3a3a5a1c17cb4382f967eafecb7b870b2557870b25272c9f0e163cb313c85ff7989e5ecb4eb8f24f9d71e45a1c403c7927a3f7,0x22ffb4defec5f450e593939925bda3c72c9c5cc9])) (by decide +kernel)) (f7 n49d7_1 (G 1514 n49g (Y n49j 525 2048 [0x8e8e8ec1471d1d28507474753938e8e9428f49d183a7074dae3a50a614a615fb3930a530a951c9852985c28ee14770bf22614a617e585f9617e585f912f7785,0x16d847e0ff8f06035202a85af802d8609f754aa6178989b0e2486b824cc9cdf0fd17892f6fff6dbde1fe2550e9cdccdfbf3282c048cf1f942a67890efd53b8e94,0x2c0f9dc3e09ff8aa21816c23e589829d7c23f06d1e01ade422f816c2f802d60f0556f87bc1ff54c2a978989b0e2486bc4a95f02dde09f677544302d847cb130,0xb198abca7d1a7d1a83e633331a7b79431ca12a851efc57a1e9ddd8e0cbd1a78787b194a34f4e9e5e8e1ec74746f5de1ec68d5e8ce68e1ebcaf29e62d1ca12a3,0x31ea09c1091d44bfc883a053ee022a174daefb5d25b9751d9431d05ed8e52fdf93bf953e3b1a7d7a34fce1dd1bd7787b1d1d194a352cea55e8f968e8ce58e8d2,0x2063254023c1793e3ea954c2a8be6d8e87dc13ca3dc128047b6508e649f5c0d9b0d922f27e5b5bca25008fa88f506e0a804257514e649e5c95179b53ca2500,0x16c081c0ff0a09d3f084ee35518ff8c13c6bf8c06a752c9b9cea5a3e3d2639d46a753ae075dc9360a99d10b821f0f8f506f46084af7945bc7de428e063027a7,0x2d64eee98380794a8506e47fbfcc9333bff7504e925d42b8e8e99543707a888e236b35b53db602177031813f3818db01b023c14778eff60bc9f85506bb877cef,0x414bb0512f82587f7828c76d54c2a93ccf232e971df4b8eff677b6f603bd3db8303bd39be064a05e2388e3e3cc93e3b67fa8d77fb6a8a851cf50a11dac644,0x20f6039031823ec64054023c1ec1793c1541aee1df8fd2de19632ef2207a2a887036452fed46bb6f60426f793c38123bf570145ba8a701de77fb020f71aa677,0x5b132b8950e25ea3528c117c782f5e2022f04783d82f27806bb877f8a3f0381d18148383f0039031823ec6407e411e0fc02f2782a835dc3bfc51fd4f751460a8,0xf2b6d40ed3f3877a8f75f97535350b362d8ef522e92e56dcbfad4a3bd517bd80e40c608fb192f7e6a2f4783d82f2782a835dc3bfc51f320291703fd493bfffe4,0x24e7df43fe46b3589f7e8d203f2b6e522977214c708c64636c8cddb27d7646d8851ed391b135166c5b5366c6d8ecbed928ba271b203647a6cf437fa272b6e5a3,0x1fbe36f43647a28f436f4364fbef4f46dbd1b7a8429ca4e56cc6d98ca298722977464e9f1df33be7723191e36328f65dac51adff26a2da8b01f03e3b2fbac907c,0x23ac73b3bca1f1bc8773a7272c6931998e4c58dda05b1c28905db36866e428a61ca3232851e8a3d3db723d147ad4d9b1b650a6a36f51b6f43a428f4eb3d367a,0x1f7a9edb47fb83f1fee3e3d01f45c1b61faf7c497bc07f2cce5c07cc6399318d02f0ef953fbb1e03d8e631d7c3be5498ce4e58f01e5a616e52ca69d794fa31d4f,0x290d553bea010f7cbee3fca4f6dbdc7830f6fe3fda197f7cbef97db68fc20fc7e11f1f8ee8b83607b6dfaf7c497b413ef528a043df2fb8ff293db6047828a48f,0xf2ea60db971dea45d25cbfacc70d5ff236c1b60ff864edb050ae9bde003e1a9fe630381810c0b611f2c4c14fbe11f87e23d3ea985e2d7c0168f8fbd78989b0e2,0xe1ff7f220efb6ded44ba7074b2e3a039f7cbee3fca4f6dbdea023fdc7c7f2a51fcb1f1f1f1efe8b836c3f1f8fd7b4a3fede3e56dcba886a6a6a6a6a6a2887,0x120080bc77c03c749a1fceec14ebe0f1e25c49711de778275b368fb6222a76c47fbfc6ad9b7e3f1f8c1463fe30f78ed38bfbc7745a2d17f497125c4e07aa87,0x33d513c09d076efb777be6d4ff8f7fc7c62a81ecef5100405eb3b844e3a3b18e0db08c75710ebc7897125c5c5c409d019b8cdd78750d9dff1eda3dfeff1d2937,0x16c945d25f7db0dfe86c8f4f409d32423ea79c1f182f194377247923ce68fcae8f3252ae40100f01f901926974b6f829f7c2a30542f83c78939674b889ca8e2a8,0x2da1238be3a9c9c5f1d6d18bef7d4d875b0efe926c97124df2db88be4be704e0941b12f14484f1eda3de2b94548e51e9b11e8a00806d08df560db01d23636d2,0x33df9aa4eb66d1f6cd74d75457fbfdb3fdb366cd9b3651aeff6c80f4d4e985f06d87e926c971138db89ae9ae813ad9b47db17c97c8d4b77a9ff1eda3db361d1d,0xfc6a89ef3ba78f8f870e039a3f2ba3c0861ef296703c07e411e0f7790838d535b812e3e0a8df08fc3f11e0c2a8f1e3c732ff99efcfe67a3e7bf31e09efc830,0x23637f86dcebffffffbfffbf7efc01b4a96f0dd163eeb7b75bd806ef47de006c1ec1eef3f1ac7dfe0ff0f783faa61544a9696946d2f74bec0947f0a5aa2227,0x381e4351b1b9837119fffff99ff548f1e0fce577e49321d3921cb94486f1f0d1e3c9314c3914bbbe57029270141ae1ae51cf099d423cc4d8fab56ad533f53f7,0x49dd83e2b07c5ef89ffec1c4aa9c18712a97c3313c903cb313c8f2c138251ebaa87cc4f27acf121f8bc0f00f287007951407937ce07900f2be00f23c8f2c0f2,0x48d1735b4cab6be68096f860ed8f3a2725d5d93b27779debd16f807ffb7ffb021a7bd7c058302ad701dfec1ee0fde424e35be02c1e0ab1f0f783fea98552ff7f,0x73ad5ebd7cb062fb839d60abf706b99cb363d4de5b7e6a6cd0b2cd59566e33573555ab815a519ca25128ce51cbad74a2510c20d1948440fed6d6d6da656565,0x1e5cc662d0fbb39b3cbb5746f9d6af5ebe5f2c18bee0e7582b01c1ae672dbf353673d64ac9f3559b8cd5cd556cf7a2f3e6835d0ebabc7cd5dbf2e795cbacb7,0x561bd71eb5cf2ba7570eaacc75678dc65db237191f1aa6ba81a867773aeeb7ddad5bb3775548d32ceee66409919195664a8223442eaf9fced60be73d9abb7,0x4137ff8c562ea6bab15e794d653ca6acd1b35bc1af3ad4d5cf2b37886b21cd9b05570aa9959e56b5550f958ceb1de333c6570601f03f1a0e7532990f3cf2c47,0x24d7fea6444ff1aca79e534f05dcf573d5ac27530dab3caab77568eb25eede137313c09cc0cf313cf05cf0bfcfc63e599eade573ccfeeed9e55d23ab3d6935,0x10730569bb8cbd6cbfb65eb03eb7adeb67eb38050f5ac9559cead9680f2e1bb0e887e815acf9e5e8d64e0167ab3d4dbcd1c700a0cf5041756338163b833c0c647,0x1d11cbbfe826acf736cb3073074074cdc438c35cdd083750fd039e5e8d64b49dc65eb69fd06cb31d023a1d0eb31d380501d5956cff5d9680e99b886ec3a21fa,0x1f9b4473e6f5c2ba66b97e9a323cd4d5b0e6e8e3d43d0dead07f7446d343dd9eecf77e9eef440f77eb8cd5c66b9fba68addf5c7b97a1e86f74d2efddfbbfeddf,0x26b7239e93d471566ae3dafdcfdd11b4bb0fb97a39e86f51cd34f5dfaecdbf51cf49a56b9c4db2ef7471772fd3456efae3dcbd0f4369a236975565df37cdabd,0xb85568baae01cbc1cbf96c8e1706ee8d710e8e3f48e38d11cb2b5bad6e36d1c471c238e1c239eaae3d70ae8aa39e8a08147a28147efd34cd5c7ba1b6aa38dae,0x1ceb5a8f5e60e5e09197b23873363d4dce1d33fd2165a38cfdcfd472519ca25128cc9cbad74a250e221e334d2ee6b97b8f437a8e69a5d6d71adc6dfa8e7a4d11c])) (by decide +kernel))) (A (f7 n49d7_2 (Y n49h 525 2048 [0x166775f63a765ce733b94eaaa7a25554f42e8f9d33ce9a3d1e8f223c5e79e71f487e79c7d6ae8fcf3cf392725e66493b3542f3d5105e747ce447ce8f47a488f17,0x2eaefdce71b9c6e73a8ea528b5767a71cee739ce39cf2e7976bebcfafafaf4d7e539dc9f953b9aa4eaaaaaaaaaa7aaa35f5499af35e6be8d7d4ee5afae9d3bf,0x78b3b67e2d1d17e38f8e3e5389e6dfb8dce71b8dc6e39dc73b8dc6e371b8dc6e371b8e8e3a38dc6e3e38f8e3739cebec739ccacfd74ee72d7d74ee73cb9e6bbf,0x86fbb7dfcb9e57380296759ceb5b9cc039ce30739cedeeb6f1571e6759c8d9b9c3bf1cebcc9dfcf5dfb8dce71b8dc73cee3a39d4a5e1cf45a9a4a38e8e3e39dc,0xd8c16e6a52b976c6b9373deb1bd9e9b1a83c58f0beff87d56c6e3666671a59f67f8f02223d1d97fd2a2b7f5ce3170efb9c65d4bc79319dfadcd5bba0b7b75dce,0x111c446c6c4815aa5d1a5a0110270b788a21510e211508420739c00e76cc0739dbdd3ef162bb9d6e3b9c2ea0dbb8e4ec69d5d54a52967ec6967d29d54eaae3d0,0x120545456ec2ccd8475bb5aed64dad620543977622eade12a89c0f0f01c077c446c37762020338b31288e23888d8d88f8f80e02c888d86eec404078ca0865847,0x240ac839076bb58599b08eb76b5d55aaad6b3ca2eec3eeeec7c7eef5b0fb0fabbbb3f985a7f776181f6897574ef08e5819e706d9b0db975452884cf0840b224d,0x377bd6ede50cdb36cda4cdddaed6cdb377776cdb3757beedbd9b737777776f1bc77640aa7daa9756f2d643b21d57382a01de378ef8022361b116685988e36221,0x1b101ef97c01e088d86c4444287788e222108892234668cc83b483b336a59467ed7f8650f334a33690720ec9f69f6cdd2ed720ed45a8b66d9bd5266d76b66d9bb,0x6711288e0446c7c7c0711b0ddb22c8d0d84711c44446c6c47c7de51761f61f61f68768775767f18feeecfcfec1f20380ef888d86eec4040671662511c47111b1,0xddb7dddddd80e03c111b0d8d0894449111083c3c070164446c37762020338b31288e238888a4446c6c42d6a102a02cdad6b12ec96b5ad6b4e0380b222361b101,0x2876cdb3756cecb6cdb9bbbbbbb73802967539d6b7380e738c1cec39ce73b7ef75b78ab8f33ace66ee39e50cdb36cda41f76cdb361f76bbbbb66d9bab66dcdef,0xd8815b10960b336bb0fb0fbb125ad76bb58a500b032cd86ed9a5514acb354f2866d9bb0a7ddaeef5bb66d9bab6765b66dcdddddddbca19b66eed9b765dad0ef5,0x3adad63c66ab7ef6796e0841ec87b2a33f6bfc3287990f0f649625990f0fb12c4b07d87d87d87d87d87d87d87db36cdea907b36cddaed7777bd6ec9625990f0f,0x6e7bbbd6ed9b66ead9d96d9b73777777640ab36e5572c8619643e719e33caade52ef678e796e33109980e03c111b0d88080d0d84a2388e2236210902acdb9cbb,0x884ceeec1c47085bdccf791c3b85d6362138815a75ac196b32e65ce76f12ef65c3b845436210b2e006429cc8b2e73b7b8a2cb8770ba86c4273ca19b66eed9b4f,0x1bb2ddddbca2d9b78d278ed9b66d3eeec9777576cdbc76f1dda27df17faa9ed766cf6f72eef9cb108a5aae711368cbfa7aebdaa9e7bbb659baa296a9965e51cb,0x77b2e1dc3be86c4270f8fbca2ed9b7aeed766cf77777765bbb8c5bbb1b451af2850a2ed75edf2eed76eddddddbdc1ddce65dddee1ee1bca2ee7b7aeef9777765,0x8fd58815b32cdad6b583d90fb33666d556b3238f61b586eaac81566ccd99a1f487eaccd99b5ad6b07b21f6aab6f1f4aac3f6b5500336a75adce322cb9cede25,0x195faf0d152191f1f64962583191f5dfa3f6258960ffc30f203c7c7c3c3c543e57e1e40fb323ec8fa490fb23ec8fdb031f42fb0f87ae8d1f8bc3c7d9b3366692,0xd191f1f000a5003c3d96694b5558355c0e839983d283401baab2b9156e2ab4e6595e5bbecf178e885cdfe32cb997085bdc5decb8770ba86c4270fb23ec8aa29d,0x1b655b76cbfd7dd959b3a55498d2b396dacd98588b26cbf6b5ad6b5979edad6797ec439b0a8ad81ce70039c0eb7739ce70ef74fbc58aee75b8ee70ba836ee3819,0x1a6bb763bf7927e173f0d390a5d52efdf652db9c211692a2b42d294a5270bccfc314bc214a4e787f294a5290a5114a52b2bd295995e5176ceeeeeec9d9567777b,0x6955e738cf99f86e739c257fe047f25cbf39cdfe6bce739ce6a4e267e7393f39c61279e7e4f3cecf8f289e7bbd5b9ef7ddefbb0b7ae773ad9da8b1ef8c1bb,0x3ce2ced]) (by decide +kernel)) (f7 n49d7_3 (G 1514 n49g (Y n49j 525 2048 [0xc5ed32b0c3f26cb7cc1a26b6d5236a6f7245229170b61871882308c23bb6b16ea645179e718b3d8d0f7d3b939c683449d49c2d716c2740145daa76c9d7fb73ce,0x138c475f2d380a05afd3abebed2ca875a59dfed2ca854e2f69654503ca8542a3517b7d13b723e8a0046f117b2df45fda8df33dbab75025fec32b0d61b9c6e311a,0x8564e9a5928b5c04c0a4af47b69cace3a9ca4b0c0471d0ca6a09c8b1ccee069afba68edd93a59364ee78a77178a824ef5b8ed3f717d98e3b72934925b17dbeed,0x39f28c1fb2f4708bae15d2ba2f7cf95eaf4f6ae2fc3204d6a6bf4eafad2fda5e94b2a7b4bf696bd9fda5952dba5950a8542a535548b9ccee554d6bd34af4d2c9,0xbd32f4366d975cd193b3e45dd3dab8bf0dac46b5207dbe8e3f406e697af42df0e97b8bf407f54f6f9ede91af9f28c5cea4c753ad98ed33b3e6d38a81598e38e,0x1e30375a655b6a91b4c30fc9b4adf1568983c6af71be89d5f5e0b26b2df9f9f45fda8df2d46f5e6fbc0e80d2f5e86ec3a0dfe8179fd53dbe7b7bd667c466feb76,0x141fbade44daa77296513b3ebebdc32ab3439f9f441ccfb21cb11afb34dede9eb977976dedededeaab2560b7b5812560d6de0ea540d976e371abbcc32b0d03c6,0x3b8beaf45117307220a240b91491454ef3c1e357b95e2ecfaf8598593591750e7e7d10b3ecbfd88d2cb4fb5b634634264e3e9f74b8a55a745ba691d2c300e13,0xcc990917d3c2d66b5cb52fc70bd6066d23871655d176caf8798c9acf637ff4854fac0cd7dba37717eb1117ab6fd60585ebe9d1b38bf5a145eb52ba6617c3a357,0x15b5f37d8a1854e59eeb6431583f197e3a3a7dc5f57b7f3ebe862fb2ab2dfa1cfcfa21678e8a664cd951cb91214a3ac3acbb22bdcd68bb5f2e45f6e07c0fb5a9,0x129e16afd768e38eafd3a0a71d7f3b7297a2746844fadd69c97d394ee0b8ecfafaf859359171e27e7d10b3f423dbb533ae28edfdadadadb0c71a870dd698e0d8,0x5aa86185fcec340600c14618fcd430c30c34c304c9936099363718a4748d8f79f28f1f724c4c4ce391d4e1c71c7616b5d7f67414e3ab6eb69caf00294ff7d98e,0x28f9d7fbab4d735d2ee9a314e9a093969d939b8569d403719a2e3ba9448b371832f2f6ec944cb1d171bdb4469fed32b0c30d2fe761949bfc9fb0cd2dd23698a8,0x1cbd1aca78bb8cbdd53fb643a602e905c75da2ed923d4c36dd4be6901fb031774c5f8778a665aba8747ef9f3d81600f4c5f864b5ac39c9b0bdba69c5e0e874d55,0x20dd90aec0dc1cc1d01d000cc043761ba37fa0419793d040ff0cbdd5bfb659d91ac09f19178e81cff598e81cc1d01d33701bb050061c61ae6e841bbc5fa073,0xb01736ed736406ee327d582df3c9d5066fb7604aecaecaec16f066ecaf1b8cac95d92aeb5d5052ddd818bba5213b0478bf0c008d818a46e9260eb1d2dc0c7f7,0x1369058024d4a123149ac71242dd6168710e997af49ede0c5aac83bac616f68e899b4c25d22bbac3a345d0861b7af6dbbab3dc746ddba90dd833ddbac09cd8beb,0x1b2b2b21e7306c9c595e600c595eb2bd1e0b0c03740083f33db8f0efd7b7b2f7c26c2f2664cec8a30a723087488e44852857647a7a658bb60ee6d9b602083a,0x308b3bfc1d0d2f44d91012965993b76b2cdc424681ba360cba66c991a83a6987b5e9a3169d64901b2ff901b2b2296565ff07ff9c8765dbb66e0808d83650d2e7,0x36a767a3cbdcdde731272994ca749622f0c3ad73e9385a45aedb168e46380a2ed39126baedc449b28a3779d6bbb35ab437b565861bd0821845d0821bb4b0899,0x36daa5f9e8d9c6c389e7b9bbce62ce53b314e92c4dd1d9c8ed93ad41b5f566391e2772c9e7b9e5dde73127b3524a6c1cc5ae7d270bbeeda3cb075998028bb479,0x22eafaf288fe6a111722c5b6b6b9fb8dd67e553b9391c89f26d71b8d8abd3c93a0b665cb4e38e6fdcddf77d98e29d258a3c30eb5cfa4e011dd82b072258028b,0xee1364e630f66b5451b126ca21239e4dce32e2d738cf2ddb8c308d7d78ba7e7d1cf61532e2db38d15d9b38c5433508b177])) (by decide +kernel)))) (A (A (f7 n49d7_4 (Y n49h 525 2048 [0x106561b219664319b3cf8e3b3c6061032d90c0cb01d91647788e2388658446ec6ec6cc8b2c88b36cbca2ed8d6b3b67776ecbdfbd8c6a1dda1a1da1db32592c964,0x38180e660e00017556f280b25efb67bc963dd8d885efde2222cc96c92ec96466ccd8748faf3ec6f4701d91ec0202181961c4710b7ad8cedad8d6b36a2c7b1bb1,0x35beee38e0354362159037efd520010822040063bbaa1aa4020891ce0de13ef162b80f6e3800d2837ce5dac420000808031dd2029b8101e208b34a336aab362d,0x1108f3803f397cdfbc4404075e0cf5dde2388e2d4f446c43e80711a1ba3fbecad1f8d888080c5ec88b79da08f2ab42388e223634a0008812aaa8440197399de5,0x13fbd167edefcfcfcfcfc419f9f902b4cf82b150842d51102e0b826caef10b7b0a210a88f30a8421248d01c71ed8f6efde2202024b2236ee11de2388e22299622,0xea867e7e1e7e7e91f9f9f9feb67e7e7e2e0cc3c071c5c045c598d92ed90eb3b1b1119c478c66223c608d8bca2eecfecfcfcfcfc3cfcfeef67fd953f3f3f0f3f,0x129f8795ebf294a51f8c3e528fb7fd1f294ba90a5287d00e2343747f6951f888080b2341a11c4711111b1667ef28bb3fb3fb3fb3fb3fb3f3f3fb3fb3fb3f3f,0x3bc478cb088e23888d880e234365b28d88880ce2318a2229823620388d0d96ca362222e1118c5111b711b12964dc3d9b3493ac7f4a50f9372bac9370f3f2b22d,0x1ae0ac42150842d5109dbc4215095788421102b4cf82b150842d51102e0b82de216f614421511e6150ac608421085ce00fce00f0598df2f836220203c170cf5d,0x4aceed97faf6652b366ce5b6b36754ccaccfca7eccb4a7650d4874874874874867e91fa1a1d21d21a1a1d21a1a1bb10d2a4343434343434343432056a9906b3,0x1674321d0c86ec3f761f879f879f8833f3f48fcfe863fa18ff5433ff7433f93717bb29fb22d3f2879525e8aaa2f26e5214a9f17aa294a5294a56652b32b32b3,0x1a10aa99169686bf1242108421144215083c81eec3f667eccfe476b3645a7ece86499a92b591ed0ceca183c3c8ccfcfd9bb10dd886c634886c8743d0e5becb5d,0x4447022236240ad33e08a2a100881704e16f11442a21c422a1085cd6f9ce0bf38855c2ae15794e7282fce7392ce279ce705f94e0844e0b822a4dd9f7e217082,0x8ecbf945a2c936d93eeb40b45c3bee9e7a5d6618250d1e61d95891197eb30c127e8f30ecac64465fab3649a93b4071c701116636c976ed936b3b1b1119c46333,0x6582d75d4acd59667a6b1ed964b247eb27dbb4a7a40a8a8aead99daccd9a1b26d6687aa25f7eced667bf7b36694b4071c7b2b2ec0361b10158532c446618251d,0x1b5f6bed6b582c5132e75b788bbc5471ec3be86c65d842b6f4abaf2850a02ecacb2b0acbbb015aeec4529bbd593ea54d4937e94e15530aacb35d4acd64b6b25d,0x67114b7888e04446c4a520559d8319db9c0e6ff38e70b788bbf7f83f077d0d885bc815aa106ceb8228a8402205c1385bc4510a887108a8421256d205454559b3,0x12959ef43121efdf6280f65b2946c404a2d6c444a5d53cb6cfc314a9fa94a9e9f452d07c943e4a52b3e52959294a9e5d4a52977940711de365dfbd94eefb1b111,0x179416cb65b2d96cb65b2d96eec2ca2bb1bb1d45eecb5450f92e7e185f5290a5296585d4a5295929449f290b62d8b7640a96d27f59d8acf7a1b29dde87aa531b3,0x297bb677777777777603da8516f105c85b16c5919b6657a5b286c47eea1e20ba8258a5b12c964b25c98db595956d92c96f5bd64b17b2d96d45a8bd6efdeef85,0xd0d586a9e515757575757577777747f76959fdddd52f79fa5747f777404100921f0c8bb66cd9db2dd67645bf9b21ca8bba8219a5ed2f76cb759d8585a53762c,0xd9fc5f6cc74fecfecfecfd88edb30d3fb78fc83f0f5d1a7f17879f8a9fa83fbc0cfc32c7e9247f56ab507d58815b555ad6ab52aad2a3fbb505114cd52aec5687,0x11df43add842b5895782e1449677155e09568554cc74b52c1244210b82108a2a107bac0f794258d4afacbf543ca03c3dd63d6f5b19d7596cbb43ed45a8b3fb3f,0x44249442bb887108849a10842565acd353c4dc84273790483c20d09bf28a410ef2090444125ad205454559db32d677b1fd99edad6b05a84cb9d6de25de2a38f6,0x482567aad379ce25cd66dbce335de5219d6eb9f94e0715f97666ffbf9c55f3f37abf07e0e5479cb7a705ce137e25bd137fe09bb84211454201262b10addc216f,0x45dce9e9cd55552e5693ae39d42f53d5de9cd55525554e749b8b87952ee8aaa2f26f26e2f55394fcacef4a7e4294a3394b18a52975214a5aad794520b7908222,0x8a8421735e7cffcffcfa78bcfca739ce7039c9f9c4d38e767f33f3f99f42f9f4e74f55554159f5c73ab56a7a79a7355549aaa73be7f82fc3a2d7f3e7eb926aaa,0x1b5e9b4c1b86b5fa959abac5972f32fad49c708454bdb3eff841508554cef4b5aa255e21085bc42]) (by decide +kernel)) (f7 n49d7_5 (Y n49h 525 2048 [0x4a2bb887108a8421252967ba97f524dfa53f3e997cbeee4beb3cdaa4a7567dbaea566a0926d7b855636ec329de52efbbe07c30e9dded78cbe93491d6f5108acb,0x3c1f062708a2a28aac4515b8842118c44215279454f884441102e0845208a15533158c10842de210a84255e261dc5578255aa67fa5a708a2a100931589c2de2,0x38617d4a59cb452d10a5281532ef1717795c2bb947289693451d6ca2116ec5b148152db7d883df73968a5ab140a4159738bbc6e8542a51ca22a1d6ca2114783,0x11ff5fc5c45d3ec969f2104dc82e1b347d01c4045a56a78d8471b4fddb4bdb5888d808086322317d04441d84711c446c5a3eb48dd53c842127469285d45f85cf,0x4886cd0e864343437621a1a1ce5d6686ca750d0d0d0d5b686f4f01c7693a22e22d2b778d937ef699bbec467768d8080b45d689a3bc4711c446c55ae827ef4f,0x111b1b500e2343757695588d0d0d0d0883a1a1a11111b1a4fd784a257bbfaaa17de401ec9bf789044044778de56c445991d94321910d0da5eb343437621a1b4cd,0x1e713d3d3f5174fe52aa3dff2b82f42fc8f9e49a9f9e47bfa78d278e9e378e41d39aa5cad557285ea93c0071d3c782cee96cc45a6e8d8080a78b8778b311c471,0x59d33a674cf7b3adf4ce9988554cbfd7f2aa99d5d555553373b7d6fa10aaa39ea7bfe739ce0f05ee5f82fce67e1b9cb17fe27bfe71e378de378f5907ce713d3c,0x167401ec976933b101169bbc1a11c6c40665ecf9111b11108b3a7650c87486869521a1a1d21a1a1d21cccda43ecaa1a1a1a1a1a1b2ff5fca6687486ceae85542a,0x1a1533a674ce99ef675be99d3310aaaa89cae3c6f1bc6f1d5483e5483cfc355709435fd54cddaaaa9075544a533a267e1aaa84aa78de3aaa1afe726d55512842,0x6a93bea99d3316fa1b10ae91d373e9446f509466cc8a0d965966cb3cfc323a39a3969fb4bbd095757478da86bc74a52aeac94227968cbfd7f299d33aba1534ed,0xb3520eb5a735ad23aeb67fa511ead094dfbc8a0d9659decefcfc323a39a39277fa5de84ababa538ca5294abab25089e5a3366cbfd7f2aa99d55533a674e70ef1,0x5c3bc684711c446c4518423492549254d59cfa3296acc83cf906fcc83aa907ab34e328cb9cf7e70ce5f949cd524e5ce1a8e7565cc83738eff5ad6bad56b5554a,0xf2f305542e5483aa97d550f0685eaaab7a780e2022d4f783bc471b4fefdfb37df621110ce2296f110e04446358a63d01c71c405a8eef11c6da96dd846840591,0x46eef313eec94997623fa7de6037f5421572a93f42aff52caaaaa6693e2108f2b7efa0001093e923fd5550552d0dbd7d555e670477ef17e264d6a9b552aff577,0x18f9e499ce9e9cd555337f4b95a73b953d0bd39abbd55539dce3ca39cb73aed9ddf2f97cbdf6cf7f2f963762e75a9e5177577576955ddd5d5d5d5883ababab1bb,0x5aaea67d0500176a6f776176d6f6edae6917775618cddc5f4bb665b6bb4aaed96ea8bb3307bb1bb1bb4cdad575ab6a5aceb5add66f6d0944b9ec649b4233e2fc,0x2ce36dc4bf75defb67bc58a2eedc7bb1bb1bb4c1356a866fdaaed958d035ceb65cf86e5304d3aa13bf596d7b59beb9d6473ad2f6e9a36fd66fb9d7bee40edc8,0x28776868686d67536ecfbd6b7bafac4b5ed24c7d64bac7b658f2e3b4d9af2e36adbaeb37f5ccf75d3a7fcd6512adf4135e8280050d5f6ec2edafedb3bbe5b39d,0xdb5cd6762110415845ac4116b6a56270d6b7acb33d965d009bf545d16564e61596d6b6706df06cdacea6ed7628763b2e7e6ddb5cd67776ceeeeaeed9dddb26d,0x376cdd8ac569f0656707c1f07c1ddce61589cb783897fe0f832b0ac5cce0f53afcac9f7a21159c1f07c1cc9de0f83e0cace0c82178e959769c7487f2410cd9b3,0x8842d973af7dd6f5163d8dd8d85ba5db22ec5771ac561e57945dd5d94fee314feeeecb765985a53f3fb1b1b110066eed9b10b37866dcebbdf65decd8f6377691,0x8804e1704516f10e2bb8a84221cc26b1a2e0b82288a2661526150a842bcce275ddcce5e650bd274021773795dbe87abb8aa87953d550a9d1a8569d34140033b,0x800b0801aa0000381081aa40201080f3c2b1009c2e08a2de21c4f0a84220e08a2a10840021a0a7399de5adf43d00aa853e923fd550ac5619c4edbb99c0ca2893,0x8888dd8dd8913beb63d6c9a44b66d97da4a25cf62f8da532c8094096ad00002590a0b280cd50000ee48e42a80944a00180f54996404006c5baa009864180c924,0x471d3550111de22223f181019fded9b53ce8ff1cbc6846b67dd720b852f6e40b363d4f1a038e3888088b68d6cfa3611c404319116f7b411cd56c2c5f47113307,0x2aef437b66d4f5a038e38ed974684688b68dde203ae8f1de22c1c46dc71111df636376240]) (by decide +kernel))) (A (f7 n49d7_6 (Y n49h 525 2048 [0x1b1b659b249fb4071c7a10c6445be6d046c328347113307111111b08888dd8dd8fc6449b4ea7dd24f26b674b9ec227664f2f227cd49b4eca9da128973d844959f,0x11c795da424fc6ff39293b75d9e8c33484572365dff2129425b915e79d9a6913c82e4e138d27481bd1e9ff4071c719c452de2220222e3b51e3bc47111c08ef,0x1a0377d9e800009203b66380294201000354804e13814a1294a25d1f44bd0941f8c3f4a0fd18d1fa3350969fe84ffa12942953e852913c842505bfa110feb6dd,0x1b158853e1be8038e9f19c45bc6ef101014a7c46ddc23bc4711c4477d8d8dd88000528000013d0253d0000259076cc703354472e4002a80944a00000a50000027,0x20294f88dbb847788e23888efb1b1bb12052800420004e01406f5b3d12400000a50804000d5201384e06fa00e3388b79dde2020294f88dbb847788e23888efb1,0x2cec964bd59bb727b4bbab25b9bbb765b3df768776877743bbbd50ec816a00e203388b7cdb08080a53e236ee11b08e23888dd8d8dd89037d00719c45bdeef101,0x111c405910cb088dd8dd8d8908ce8f28212c3eedbf6b3b2592e5c6b3bbb76592f7ef643a877686876d3350ed9d002e7bb499d85ddb3bbbdf77776ce8f28b9eed2,0x630fd16f6d283f48b47e942119f4d094a14a9f429489faaff4dfbd406c07fa2abfd0fa43f543f48747e99a27e949eaaa83c3d3d3e94b50071e941a0d0683bc47,0x21e44faa25299a82d80ff554251fa47f43e3f442528b4d676a9916d1f9fd551291e4a128a075b7ea5cf6465bfb4a47a467d967d3447d284a528b935b76d0941f,0x6e6a23e8da7683e3f4a5287b28972259643284a4e1f40f4f227d28af76e6a529bf7a83d6e3b4a5282dfd2e6a0ff183f4a0f9a07e846cdb06ff422684a4e9f40f,0x6d2a3fbababbbabbbab661b47e7f6223637426fa5294b9ae6b9a94a5283ee0b47e89a12944fb3f44fd274fa0787a7a7d28b536e6a529be8a135b96d294a0b7f4,0x5b9e94a1e43f1f487cfc7c7cac903ca42b5ad9bba53f3f294a5290accfde5167e7e7e91f9fdd9fd9fd9fdb7bf3f3feca9f9f9f9fd9f87d3ca2aeaeaeaf03a3f,0x1aac0e81841a14fd2863fd35bdaaab66d98ed1f9fd527d966ac1564aa8319b59beed2d6b5944680a800ebcf6c2a66587b5ad6b5ad61b0d9eabab29481ecd9a85d,0x47ec90fd5a8bbf47edc60fd2ca2b5c1e99941e8386ab4c0c7a0e42367d6590c6482c8d090d57564ba58787913ebf3500652ee97469fd247f543e3ea274b5fc7,0x6aead3e81e1e234668cd5aad6b1083907000000101002055d5bc4205dd2a99aaaa0fa1ea9e79e20d0bc9f431feaaac2cfcfe8aff7f3528ddf4294250046b03,0x5ba68f41ecc774041b4688606103032c388e2169f69f74b65db6b6fdb4b5163d8b12dbb695a2cb34a519066ad56a0fb82d1fa0f41f03fcdf9883414fd28486,0x1b635acdb7ed0fb49a5fc84b736d074fecfdae6d9fd9fda420cfcfecfede553fb3f697b74581ab0768deb4296a5a8196e32961d45ea86d709a3830dd1e83b75d,0x520c206323fc60fb2472e657f4b0e9aaeb3fda1f487ea87c7c3e9cd3cfd129a3e87b21ec9fa47ef1faf2d0f48fc3dca8cd50fae175cbce43c3d9727e7ee4964,0x2970f4787b56d0f1f1f0f0f1f1f0f0f3d81e970fd481fab48d1f4921f4921f0c65c168fb29060fb951baf3ee1b5cbcfa4e47c7d272e57768f8f86324fc32363d,0x1294a526a3f1df51e3f48b691e8fad5d478fb80d703a3e3e3e3e8f51da9770fa8f4bcb2d3d83e3f46352ec434f60f8fb76d4ba488f225b268606103030843d84,0x16670fe467d922592119296a8a42a7913c27c04e49c44a59e7e3279d299e79c8497efefb22c8d4e52905c84227ed64a4844f908cf94a49f8c9c8467d922592119,0x19e74613927112b32b39c3f8c0f9f3f0c8e71e71ec3fcf7a27211f9dfdfdf1df1a4e5b2d9270f0f20b90844fb5b3f0c42279099e450642949be40fe303c9be466,0x1666670fe5d4baea52ea52943ca1e5662ea5217505adbf959e74613927112b32b39c3f8c0f9f3f0c8e71e71ec3fcf7a272125fbfbecb35396cb754417059bbf95,0x29f544e0896a7e290d711b55c254beaab9538855458d18b1a307ebbf9e1fbf1b50f66cf50786665071998a58ccccd860f0fd77c99e450642949aef87f181fbe4,0x173a852d02814a38dbf7529429428140738a52d0a08f2291d8ce2b57cea4dbfd767d2e8fa3858ea14acd4a32fe969fd4ab4a3858ea52852928cd4bbb9c529685,0x35bdccef2977d303d074eef41aa1158ae3cea3dce739c2e9dc56ba7739496b8bd73858e4bb9d44ba8ea528689e9ce738f2873acb7757765b2d888d8d85000294,0x222c1c46dc711111b1bb14c080a57474e5e3b314aa2e120b852f6ecb2ca94d1499170b2e4932af201149ecbc77c5c3bee40edc8cfa534a528e33694a464d1c34,0xd292b3655ea529d74c9ddc9929c9929b97b97d52f2e3152facbf71d04e6eda76556bb5e74ff9ac585a0a5b4071c71dc6e88808ecc1b5054ab7d8236ee11de36,0x11019c6d41014906c3611c471111b1bb1535acc6d9884376266a67598db310844cde53ae94b8d3ae948eccc9b264a580ed2cd531a9d8694baf65fbcebbcbafd7,0x975df4a0e3dde9ce529410d0913c56212977ed6b6aead6fdfb619b39d61de362a77db7c71ed6dfb5b78d0efd8562b794596cb65bbabbb2d96c446c6c80038e4,0xf38f28e7397cbe39d7bed9efe5f2ec6c797cbdfbc4444004216966dc4bf75defb67bc963dd8d88ac564a1141b2ce7e1a84a2740bdee677959]) (by decide +kernel)) (f7 n49d7_7 (Y n49h 525 2048 [0xbca142815bd6cb9d7bec5bd458f6ceec6c5ebb5d8b78ac65dddbca0b65b16f758acbbcb65bbbb1b113856f28e5f2c4e75efb16fe5f2d9dd8d8f2f962de2bbb,0x674ba3f0eb7239c4a39d4a39d4e39dce39dce71e51ce72f97c73af7df37f2f974be5b3bbbe5f2f962236d3746f57545bcb6573ac565de5b2dd8d88ac564229bd,0x19d5c58aee6b55d5edededd57cf3abd15e8e376de8e7975293d094b7a2bf15f8d5f59aef1ce475dce4fc17e0b38afca713dc9a6e75cdd1ee711c473a773a79dce,0x1739ce71b8dce8eff5dce739c2c73a7d7732c0b5d3b9d4bf74fffaee73cb9e5dff4d7739d4752946edb3d38e7739ce71cb1755dce3f5c86ceaf3d2fd55f3b9c6e,0xdac40ada94b5ad6b37ddb5b94e599a52d4b51ceb08902a3d07b5ad616f9b61e5f2e94a5a96a39d60b336112056941e83da96a5b7efde3c66f1e5f2eed9b37979,0x7824c4018e138a216f53bbb983885777021a8421a28bd60842708a2a76fb837dce71778b795ca737730773b7ddbf42e1a6ff1aee8b78af9bfca334a5a96a39d6,0x8bcb8aeee2508422f5821084228a9c8f726e238048e053dae57708f4bdba6e47b9ce2382773a79dce9f0ec39d737746aab9b5ca691ce251cea51cea71cee71ce,0x25a0845294ae7039970bb0e715d3b929739c4a4bdd470b869395dce3b7dc38739ce0715d3b9d81877e1df88d1d49f8e126988580111c271442dea7f497f810e2,0x78d7b5ce75bb9c9f9476ae161ce7381c574ee75de0ab05511a3a93885c77391eb60aae739c6ede2b7738b9ee2bb7bb7aa0d357f73858ebbb9c6e170d1c52b7fd,0xe3705cfb8ddcbec5f86acf3ead1cea5028140a050281c73b9c7b81c9f9abc7b8f729c063d8f739ce57700b9ceb773a7deedea87497ee731ee63c77395e82e1,0xb9d7c9f9472c6d058fa0e7395c0356700df3ef0545a18ddcc6845f830fd721a38b015edc070a05028341e3dc0e5f2efb1636ac7d9dce9c3567061db17ee738fd,0xd068223cbe5ddbb8ee7393efe6f1f9c79e7b9ca0f079ce585b96deabb9d255072c8d593ae739ce9f7bb7aa3d25fdbb8773858e57739c8eb810d4170f1afebb8e,0x170d1dc73af8e711ce1761ce7381d3ef76f9dc3b9caeaeaee7505c34771cebe3845d4752940df4de3d07000a5294a080f2f9622e2380801be7dfbf78e41c00084,0x1739d475289a51c06cf4e739c739e5c97333b9d3ceec3b0e75cddcf2e4a52ea39cea525f49f8e7739cbec72bb9ce703a7deedf3baddc3b9c2c72bababb9d41,0x2e7252e73a8ea525f49f9c7976b8484d738e74ce9549ae735e75ffcd651344b81d73b6639d20f5d20b5ce71bb5dccb9ce9e74b9c5dfb9e5ce8efddb0e43eb9bd,0x19dce75929c387739e5cf2e4d05c347529c73af9c73ca5ce076fb9cedee1761ce9d9f74eedeede94e1c3b9cf2e7972682e1a3a94e39d7ce39d8739ccb933b9c9,0x754aaab5a732e761ce7381ce9dc7af3d79ebdce75294705b3d38e732e761ce7381d3b9cb98b98b98e73a949dcee706ee727e729c73ca5cec03b7dce739d3b3ee,0x15f3975f5fa25baeebd9d6afafa35f7e69ab39f464b18b18b42b2e73e63fe19ccc7f7386a39d597252b3525495334cd16894e69ce7d6b5aeb54a663516b52d39a,0x16d7b8478c6318c63072e8d19cba3468d1a35f5f478d7795f5fc617dcb95f5f4d7de5e5e57ffde5d7ebbaf60babebf4af7fdceecbd7dd7cbd7ce5ce5e5f2f397,0x88b88b9edde20203ae26e22e7f7823bc4711c4477d8d8ac438c6318c6318c6318c6318c6318d7c6318c6318397ffff397c266318c6318c1cbffaf9cbafaf7d5f,0x1108429e1a510a8498805c170566bcd78e215de8421bb133108424c1084206fbc42ab2780e0222e22e834a20203afc188ba1de08d08e23888dd8d8ac43bd3c07,0x221084910842e08451555aad5cab514815b555aaaa9d16968542aaaaaab55ab9561120547aab5550ba0d288ac57775424c402e0b82b35e6bc710aef4210dd888,0x1abbf095eb2aa8783538ac5777542ff2200ce0aca2115566ee60e215df8194210d145eb04210b82114542ff2200ce0aca211555eee60e215df8194210d1452c,0x1a0158aea857c10b85108a3884f3cf508434510842010af82170a21147109e79ea10868a210858108420152d9dff3543b85138225aab4fc55bae9b4c743d5167f,0xd70b553cfc55daebb773299aa9d56d526e129d4ed55572aa7150aaaaab9bfce7381c2f0b69f83f3977ff3fe686853f93ce2b15f3823caa02d5587aa000aaa101,0xef9631631785df6655fb49b7319a93336e673819becc52b350e6a751b5cadf8d45a8c4a66aa4c21cc274fa2e0b82288a2661526150aa96d68e6aa757aeb3689c,0x3c0cdf75bbc]) (by decide +kernel)))))
  have e7 : 503 = n49d7.length:=by decide +kernel
  have f8:=S n49cfg (nx:=n49x7) q7 e7 rfl
  have q8 : L n49T 8 n49d8:=(A (A (f8 n49d8_0 (G 1514 n49g (Y n49j 525 2048 [0x19d394274e674e674e74cc1920e702fa7cc9141ee2e783ebce408cc988a10732445d3f3e8b16dadae7d7cfb345cabab2361dc5d3f3ee41d1491c375a8bf57b51,0x14913946be89ca2c8e64c646c8e64c646849d08ba18742aec8e64c646851c950bb92a1372542ce4a84ecececece9c9c9ca13b3a7281cc5e740e674e6bf3a7f70a,0xb0b7fa6995e1f138f4da725939c4ecb9f1874845f717d5e8b7d13b3ebe044e408de074cb7e7e7d125b5143cf6a35fd9905980bda458c8cfcfa3c17da8ae27b51,0x19f473e86132ab2dfa599f9f44567d97fb114b533946be89cea70c2849fdadadadc7e8ca43404812471bdb446a306d22b6be699496d6543ee869e19a2e6b69865,0x2d219765950ebb4df79a3cedcdb4c22616daa46d328a26d5945dec68983963472dfa50eca73a9ddf0213702f8efa204dafcd4e5aa35f02272046f1ba65bedf9f,0x13245bf3f3e89d6b6b9f5f9b2accd87761124b48cfcfa2922728d7d139470dd6a2fd9ed44f77ed0a3fb5b5b5b8ff49676eef7770c8632f1bdb446b776d1cb6be,0x935270b48faa71f568145db6079cfab4ea4c311b525b5d322c26debdae30286b5f9c70ab52fb2d1377f18c90ab817c77d144c91436edfaf811390233088a1c7,0x90e42eef33ccf33cc2c8ee168581fa7e0864864ea2b2c3218cba769bed719c9bcc73a9f1b1e63926c93444de6c3c379bf1f8144de6b1fbbd8f31386142cfb926,0x30e5a97d968908e1e37b688d10d22861fdadadad8b5b16d2bdde92d95be86dda025f4fa6b45cd6d4bdcd32d33a5bfd34cba6ec771e7f2feb2e7a69d01375dbae,0x1f6677fbdfe019dfefc0c0ceff611f40ced2fc802185103ee498988c2c230b1f4fa7d3ead02931cfab4e703d85889442f69c71da08b09b78f6b8c0a1ad48e38e,0x48899c04784fcfe20111bfb07b44af7a60d512380987ec3de08a5ea9a86ba811f4008023ffbf3fa2bbfbfc822fbfbfc80a01fe1f902507c1f81e3c78433bfc4,0x103bac1ff70ff07c04afe0fe17c027a74a2f07f07e09e679f5a2f3be2f3bfd9defff603bd18b8303bd17be11f40ef48ef42f14bd328a8a1c04f7fbd90132f2277,0x81ff069fda3677ffb02117bc8c1c117811a380ef3bfdc1ff707ef07dc3545ce08bf0466f822d7f7823577fd530aa6fa0f81004ec1f047c917fe409c1e01e4,0xbf06f894080276f808f9231fc8138bdf08087efeef808c0feef807efc04b7cc2ff7f7eff89ff17be27fec1c4fc18713fc23e87125c4df37bd6f5af4097a2a327,0x1334be6633198ccfd21dafba1e8fddfbbf7a05bd1494118fb480fec084def128231023f704247f60f68f9ef0a1a8a04624b82427d587b25c120b92e1c5c585f30,0xd2d2d2d2d2d2d2bf49e3836f109ca2247496e484ae8b9d253a49720a1d49ae3a414287621b8a1d1428752638a1dafcbf5f97e1d3efabfbe486fbeafefa74752,0x7f426745ee93dd273d299a96977d4b4bf92a597e95163a54b0f9d2a5846e952a477a5333f4a9695fbf7ff9fbf7efdfc7077efdfbf7e9e5dfbf49be52a5a5a5a5,0x18fc12d3fe23d1f38308a2f54be01fe09a9f07e043e87e515128a89447ca2263c78250955c11f42509253740184a1273e14b4a4e52d2fefdfbf1394b4bfbf7e,0x82a112b8229ba587041f8f83e04baf149d2dbfb8fcea0e70200df252707e223d7a8fc813b3a7274b2e95dc8083f07e3e0fc1fbd8178d524b82a304acf84357,0xd7e5f860fbeafd7c9c9d23fd44257e4afc95f92bf4853f7fbe271e32709c2709cafd983a57e93f04a2517a063c7c7c4b705441c78f4b8f13de3c0855ef2547,0x18c8fee3e66bcfc6b1f7f83fc3de0fea985523eff07f847d2a5a5a5337ba5f71754b4b1f4a970a5c0907dd32b9444ee899d333a64724297460e98dd2a3d7e5f,0xbf4a9695fa4fdb367f4b4b4b4b4b4b4b4b4a72952d2c7e96f21458ffef7fbd81027011f8ffefc0fdf81ec1ec11f3347e3fbe8ffe252c7d3bbfea58fc2f7f71f,0x16d812e0fd3cbbfc296949ca5a5fdfbf7ea53352d2efa9697f254b2fd2a3774a962abd29ca472952d2b6fdfbf36fcd918bb64aae4e52bfa5a57efdfbf7efdfbf,0x8d49706d836c2163b6c1b4517c1fbfc21cc050d5263c382b0c1386ac21c392e04a4b85f0970be60ff0257f80a14fdfe62ff317f98bfcc52c1be5b24d901ab6,0x149b21457fbfe8ad9b7b703f0fa4f7c3f8663988d6073e639892e1826103a6b7c129613a881f0430df12e046c8a9f04e8ed89806dcd91d3e09bddb45671aa167,0x298dfdb6f6dbdc1f83fee0ffb83fed2ebc5274b6f4560bf0fe1f494fef9feced373f3fa447f6fdb26f76cfe8aff7fd15b36f6ae95d61fe7fc3fcff87d2f6836,0x293f40749f2f93ff911ffc9ffc9ffc9ffcbf0ebffcfc77de1fc3fed2f73a889fda1ef7c9b1fd91b22b7f69d5db128b03de8b169fdbffdbffdc1f83f45430f45,0x756a1d27efc5267cbe5a89a877f3a93a3ead43a4fdf890a9d19ba6e74ace507475fa4d720e942851f8e91f921cbea1dd5a875213ea1dd5a87407f9fa43adf3f2,0x5b36d5aa67e1b7e8efcdd2fc83649b21f901b20d8dfe1b27e1bfc37fbf36fcd86ff0dfe1b78e7474750f96f874a7c89f228fdf8e9267cbe5a89a8772bb546b7,0x14eaeda2cbc587fc4fc9e1ff10a4c1b6c999c8991ca1429f9fc4fc485aed91a3b68a6e961c9306c6d25b91233a4577ed93a3b67fa89fbf121bbea8c4fa91fbea,0xadadadb4b6b6d68caca9edda652086b45cd6d24d32d33a5bfd351e25e9bb1dc79fd3facaf1cecc1b41b6f939b941b20d94fcfefc4983637171c88f1d1dbe5736,0x33b3b3a447a90c8c8506e428c7210210647ba98c8d433a82751eea29e767542b90428879d9d9d9d9d9d9d9d2102109d9d9d86123dfb7ec964344348995113fb,0x122146cbd46be7e86f432877f6cd20d516fa5dcd72f71e86f46fdbd144bfb5f2261108ddd1b866590d8dccfd4c1b9847b7edcc99eccf46e632398a45e63239d,0x1d06d9796808f04b3e5611a3746d88341fcac7f61e375a088f5354238241a41aa39c19909aa41cd863e223e0c41a41a81087e86ee8dc21810c36411edfb66b23,0x139e67b15827c1454c38babebd01f66cbc351174fcfa2c5b6b6b9f5f5ee779b3622e9f9fb14488e7e7d8158008db0d41de5a8062f4711b72b0f0f2ce0d06168,0x6bebc166c5a458c8cfcfa39f9e445e23f91788cdee4a7dad381b70a70e3a0a7527008eedb09028bb554bb272ae7b73ce2994c1b6cce329e19c71d0539e67ace7,0x99dee3c177953bfeb0aaf786bdef84debc0801440d36182f668809530bcaf606e0852a409af72bfb328b7d13b3ebebff428bc3516fcfcfcba45523da8ab37b51,0x1683d6ee6108c237d2a71148a4522d26196b05b5a4e011ddb555bb472ad704e028bb4e448a45d3b31148a1ad38e3b4ecee371acaf5eec0bc0834ccb0dd84107e,0xe10cdc24dabb5c0326c219b849b97d07b52af798a1309534eabde6284c24985b812d242f792d562eac1c2ce0b99880a05b904611c14856108c2308cee2b4c505,0xae6153735ba5cd8a9b9af6b6b95cc3edc3eb281362df5cc2cb0ae78deda86eb48adaf9a65542f4e2aad1d5862e573a30cac43fa69949e84d62b2ab0ab0e7ab3,0x4169735b4b688dd30770f96fdc2deb9b2695460d57b85bd7364d2a5b5498327b6bd91a22e612352eac5a5b696da544e158aa6ac5504d2e572410b93bdae2cab9,0x186b86b86b86b86b20c8586f57c24af87db87d86104208410de8610230dd5cc20b5f8cee116f05c30c2459b08eb86bd21ae1ae1fd570c30e95cc861ae1ae105a,0xa3f9179a9d70d7083de9a16f8404ef24ef2085be1f7cbf60c150216f85572f05582ac0a0090c30921550f9c399212779849de6109542a890c24ac90d6422186b,0xb0b6ad2355a54513065187b1527bab1578ab34a9e6de6a7b95eab28b7def7bed51afaffcaa2f0d45bedf9f9f091cfafafa1b7e9667e7d1b399f66eac449a9bc,0x33e8e7d7d7d0c9b2df9f9f44c48eead4488bc47f22f11f6b6a9a5745618a75e19370c84a9a76959b02bee6eeaa72daa2d5546eccdab27695666e3d5f6ae8c22,0x6f0a79da0242667e7c23157d784ebb55bedf9f9f0a0ac84ebbcfbc04cfe0bf23b95f5f207b2ebb559024096eadd6d6bb5be15aa9f7b5afaffd0a2f0d45bedf9f,0x1b5c5ac1c9802d23b4e311d559ce82b16bccfabce73c172a12a0e33869c4db42f576b8062f726c216e05b4abdef7850555ef312a0784c2612407eb78204a99095,0x106dfc4c73c176e792d3896a7526924b6cdeed02814e311d7cb4e48e799edfdce4b3e6f7385b2079d4e1c0db4e414e3a93804776d848145e7847416d4e8fb70,0x5bf3f3f5f5ffa145e1a8b7e7e7d13ad73ed73ebebf366c584492d233f3e8911788fe45e239f9e891c04d7a93207da77b3aaece25bec238e84fe229a8fe69d0c,0x6c5a9f9fa4e1694c1b54ebc3152b8368145e798a0acd7d7cfa5d032e9ae2c9278cba6fcfcfde38b3fa7df99b5974cb807b409af72bebf9ee665d028d8b48aa67,0x45a2f05a28dae7dae7c7d14008de1bedf9f9f45245e228229336b6bfae60838c0b40cf9a9f02d0b44af5120f85ee022f31608b6880fd6f049f66ccba06f0a6e,0x493e49fa4e1692d25b0cd568145e78475e080bc107cd7907c91bedf9f9fbc5e1027e473f3e185133ee2f88046be4dcc8f9222df6fcfcfc2cfe851786a2df6ffe,0x17bdef7bc237bce08e0a7426128daa9f7b5229174c8ae32286b4c471da2aeca14071bdb44688d0b44ee4fbfde482c9b8416416b62da28029782978536ed01378,0x15c9aab1cd6565450e05b06e7e696de342dae373dcd32b2919409237e1309c1a8fb2a0065234c32b0930d3c6fdc0765485cb6d52369949b5813dcaaf7bdf75ef,0xa297483c2e6ccef3d4ae8aa9c7561655554eab20daa95c17bfdcdc261936a81da573573574b88e4d579a9f1b15784d926889e6ae1abd9527a09e99940ca4e37e,0xc250ee38e388a45d0457191435a438e392f44ae5730dd691f6b62e116d2e61f496a6e656faa676fc2612b95cae74a62d32d33a87f4d32c3e92d533b540add54e,0x55e3db0984a1dd05395db989285035085234820da630f1378c2731a84291a94281a4829a45af0d25af0ddd414ddcaaf7be81841b63def7bdef79c11c14e84e8,0xd33a87f4d478970fa4b36136104b760e10dd8499153e0947f26c21bb0935960984237d426906daae5e108d5f3da4522d81e55ef57af6eea21a3f9b6aba755ef,0xc281a84291a410691a786f168e6350852352850348d1cc690d3c342554bb9bba5423572b9221f6cd25a2b165f6b6d42b9d2c5959560bb2ab0aad2e573a11a65,0x332f24cdd84d87b35d9ae309bc4d696d15bf3ff83e5bf70dd5cf6ecd2e5724426906b562d58b2ac2796eeb01da5cae55407abed5bb37d956955b579fd5855692,0x58a374a3710f8bbdfad7ccfd63e6ccbc9326d5de1577daf37de05bc0a81bd781ba06f4011fbcfea8adf15bd781e3533a10bcefdc9e45defd6bce4e3e3fac7cd,0xd6aaa8616f98d5697a6a3569346b54ceb5eec3f58657419be3c4b55a560cef3782f03581623835debc45601ab15cdbcdeac05605e8f540c15c1505e5603008f,0x127813fc13ec4c126712e27864e92662264c1c27668f27f827093ac9e84b89862762d13f5189936189fee4c9843e86b86bf7582bbade0f7456ff6dedeb11c1ad5,0x94ca6ff0b707f694dc5a0e527241368149a0a62c2dc2efdd5a8fe53c7f1548140a2ade2b6fe40a399d3e6ec55a4f3279fe097664ecacd668f26c68c2c7768993,0xb0b21ce3904b074158b69385a5329f216cc0517692593ac8bdb9f659cc31866e339d4ea9922ed2c979d1312bf144d866e09b36a99d14ca65329ac7768e4b21ed,0x6c9c04b29c1a4e4103683a03cb0b3704046c1b82f6411afac6040847761d06ff40bb67cf2f46b270093cf002827712777ddf05ec72cb704eb314f0ed3a3ed60e,0xfee21220a925240bb5212a4a70e9c3a5dbbbb470b3a42cc2a6e5482a09d9eb64ff007306d3913a4982aacc7541d4037e0e18387907814120f2cdbeddbb5bdad,0x3db52bdb884ae1ea03e03c303fc70d171c3c301cd85db3d5981fcd16617655663abdb3c3c36ddeaa42a6e5c4244152122569569c3a42592f4e7484a881521129,0x1a78b1b8f1542])) (by decide +kernel)) (f8 n49d8_1 (Y n49h 525 2048 [0x44711c425447dec446310898c43a88fb88c610d2800020204d5aa0205508ef84e16296cb6f70301ccc1c0002ca5b0000669466a9372e40011bc143bd00313d00,0x12ce5bb1528e512d84a5d52905172f0b542a53cc5dfbc1bb328b7b04566d4b4a5b14072888d96ed68e96c6c4404077c671e554a2318a22388e2236202022e3c1a,0xd27e37f47869f42b4a2af03a4aae346a7adeb17b4fb516a2f66e20ec1bea20eec41dde8be0fe20ca5b16c5b16c40ad8a5b6faa107bee7296e316aec502905df,0x888d88080ea29e342388e223ad88df3623a88c611be4475114f7589ef2845bad1fda3fa879427a8759575757575757575747876b536aeaeaee5f6dad3dbb7a88,0xc62ddd96cb65b2d8832d96cb6376377ab6f58bd8bd96d459e6bdfbf5bbbaafb7777cddd93c07101176622238da7eed6bedac446c04077c6711076118c5111c47,0xdd85dad9dbb5b5a45dd96c337eecf0e7bb5abb6bb8c5bb5a5aa2eccc1eec6ec6ec2c2d36dd36c8b516a2eef5bbb1deeef1771ac5c0edde2c6c57946fbbdf65bb,0x456eed844471010cdf115bfb388e6ab6118c5115a1a38899838888dd8dd8e0045301148bbfd1b08e23888e0453045311c08a3b111dec4485b1a8bb4140033bbb,0x77a3676b0eef599d0af282d96cb65bc0cb76916ecb65b2ddddd96d69e96eec446c6deb7ad9be5d5a8b7371877681feefdeec57c8aec8165b9a8c34071c71101,0x4b54c7951953e5d4a513fbd114bbe05b016d18a50cdfb59706cf6b5ac8cb405400759fb615332c3db7dadbec361b3c5b2d8582c9b5b7db5ac19fed615b1e6b6f,0x26824f57f45e7a7fbb53ce573e500c9eecb8dfd163514b42a33dad7f1ca5c0e70c20944b5452ad9d294b7bf6b534b5452a7d2563cba94b6e217b3a22ea519dce,0x5cfcf3aded09c93889703ab2545b4f4e3293a34d677f33271e71cf559f039c845bbbbfbfbe3be33d54e5b2dd5105d33bcce7a279d9b770bbfd91aa7972e67,0x80334a33549b972000d8f05400da00bb9ca5df294a54f28e52bcf3c412896a8a5296c2ea9194a98214c458c5178af145cbc2d5265c15e2a32944ffb44528283d,0x1a5272d96c5e74f9d33cf6ee14dd3a671c4e9ce99e773ddd74f3d289cf89d3f3e78bcfc803bc9e7110df9c0b62da941c8380000008092a80b65baa20467f0000,0x374b6b6eaeae3083aabab5a3b776b5f6deb7af7ef7efde3462da55adb35b35e07f8d7ac6bb8d7adefef8006f86f96c5b4f45c3b49c79c7c0dcfb9f20ce29f9e7,0x129522a4a98dbe58d449598acc534462560dd6314b18ba967df9f7ea353d52c377e356fb3235d20fe41fd99e669d9b7d9aa99aaeaeaeae325569546bababe97fa,0xb3236d40cddfd99038ccc52c66666d77fa50337e9c7d16e6c64a8548b1a8194a7194a519a881978f2ad8d5ada52c6294b42ef9598a8196854f4c62c6497fe346,0x885bd69bcfbb5b65a8b1ec51dda31c0260a41814a6dc6775cda914ed1852b260a63e0703a638c0fbead96631be5b1756dea258d18b1a350337d70ed37e3637f4,0x1e5884a2dcda32ed03fddda5777ef762be45761061a534c01622c9925b65d3aba36c3a39da6d5598a61e980773e3a47151ed8010c0a4573e8e6ab61b2e5d11c47,0xda77e35bd8ddf4da4915366c5e19a359a235eb7ee946b8d7ac6b8d68c4646bd6f8579416cb65b2da4512451596cb6916eeeecb6bb74a215de56eeeeedeb7ad9b,0x2578b24f77e3177d991d6887f10feccf334ecdbecc52b312c97bf73dc648969163592d9af65fcb655dfb65b2dc6e0fe5b8c58d65b2dde56eed776de1e8d69bd8,0x3aea5497ff5d4ba97094e309a784ffffa709a784ffffa663eacfd5e3abc3708d1e128ffd2d88db11b6236c4784f09e3184f09c2784f09e13c23c239f7e7df2c6,0x933f7e79f7c852908cccc055cf2ea5d752ce5df8da94ba97529598baaf2d290baeb8d752a7ae0a9dfd4baefa4b1b52a6cd82e19b52a3119a9352de9d4b526a5,0x6882e99de673d13cecdbba777fb33b9cf2e5cce6824f4954f3d5dd179ea016d4f3cfaefe7cfbe58c58c5d77f52efb36781570ccc05566c34ecdaefb314acc4cf,0xc62fbeb18b18b00f5c1ec62ea59d426f1f3cebe757d6ce49e79d274e938b3cee5f9ae9d1de8186061cecd3b32f8d9d039c845efbbfbfbf3ef9129eaa72ce517a,0x122f6ddf9e7df8c910a9163108cccc81978f2af5d2ce5df5e7a52c6294acc540ca42af4dc468c54e360a9dfb72cefbe92a4915366c170cd18a688c4497fd28c4,0x833014baa4294a4286fde40206a857edf8c073063800800867f00b07ae70cdf5f7b3ef963163171bfdf8c5df66479a818186cc81b377bfcecc19becc52b3138f,0x10df09e72ce57882e99edaecf3e1c549d3e272ffb33b9ef6ba76679ffde67726b1ccf3bb3d24f4954f38bd54e1bc37ea90002702c6280000277c017fece01aa04,0x121541a52cfa719252a4a92a53be54efa4a9662a598aecb485224ba94a5494134cf3e02724e003eff3cf39672cf3cec03679d29c4ecd3b3273a739092fdfdfdf,0x258c570ba5d4a54c64a4a967e74efa67df8c9df664b3e96667e33314b199999c73b3277c89233e429489df9d806cfbe4666671952567ca5294b3977cacc55065,0x29a6cc0cd3b36fb314acc0001be1382442a4502033015e281672efb01d296314a5662bc52143009854c3054efc62ebefa4a92454d9b05c334629a03054823175,0xef90a5211999932a4a92ce5df294a52b3153290b9f84a4a94e0a9dfc153be92c6495366c170cc92a30892a4449752a4b9e549437e702a644628175f7e3177c13,0x1bdec1346ec6f2a377a8d85bd64b25a337ddeab19def5163da306ee555bb1be6ec467df9f7ca94a4a92a77d25df664a52cc9669d9b7d98a566224894efcec0b67,0x58668dd04db1617a3adb10dbd44088f0346f21a09bd2e38e434090d0419dca54d0434590d068b664794592ed82eb3b2592f525db06d25db3b2592eec2e7deefb,0x80800a60160f586fd5de3a3dd4be5bf8e1bcf30fbc0404337860b0fda0bac3b6c388e290d71d704886066fff1f0c3861ffc4303042deba07bbed86eb3dea2c7b,0x809a0822e5b53e2358b7788e238b6bd11d446c77efd5200088100188eea826aa021801490018969003540804000d5201008401120103786aef70dbf180e60c70,0x20df7885bd85108544798542dec109210a3084795108c6216f4f01c45c458a6ef10101617a26e22c577823bc4711c446d3fbf7ecdf7d8884a8dde546cc622101,0x2366311080809053e358b7788a32c22388e223a88c6117b8898c456240ad5b18d677c1144215084201102e0b82b10a887118c4425c3a10970c42d51102e0b82,0x442559c614646095288e238ea3187dd19ee232aa84add93c0701019371171106cc458de944711c4040768d4458fef04684711c446d3f76c8b6d63612a3622f7,0x6a3f8e038b8f26ecca5660202c3364dc58ce8b8883106cc711c4b65b28aab6c934b6c6359ac8db64bac8f58d6b3b2d96c5826eb612b7a880808ba178d95d17,0x7dc440b82e0842f728bdca210a8bde842f7a132e235e2e0b82460851842484231885186cc428c5108d7899854210824dc5c0accaccb25359b1cd2b31d1f6d47f,0x8aad56ae558448151eaac20eaa858de946942bbd5a542b2d5555114453354a8c3aa2d168569cd55550a618805c17056d9ee388577717f150846310d5b1ad6762,0x35542d441af0565108b9f861c42bbf35d454216a21a28b516a210a2fe0b821144516a2d6842d6849131e2d442b710921092216bc10a2f708451144c78918a842,0x4a52b8cacc54f294b4a17661d536056d1c112d5585f88ff5d5fcc743d52aab577e6d159f5543c1a1715dead2a15f289555549a79ad6ab8e750bd4f4f34e6b5a,0xc6bf98ca394aaaa96efcda2756968698ee9453f852b1cd2a78a2f2db26d28af85593a5294b4294a92b8cb5e74a5b770a338a6328bff8573dfd714b58f4a52c6,0x19cb5934a52c6294a99598acb94a511e55016aac3d5000555080d00ac574a25555523aa0a0a66a94451293a735555458fbb30ca56c02ed1c2f0b9e5294bc2a40d,0x17713c16389f13ce39f06bb9c17e4fc4f98e27f39c2db8528b94a52814729482089f1a5a1a63da51294562b17294af5f94a5af7a52a614518a531945aa520bbe5,0xb6545c17048c8c35c3109210371461ae1944b86506e21510a8bdfdeb9af39ce070bc2d85f83f397798730e86853f89e2e2b15f38c9f79c17e539ce279cb77093,0x1831a22052c778c9b45c2d8b62f0b6f7f728aa41df957e5515209ce105442f956c52daad56ae55a726a542484b87532b6968e96992eb23d645b6ab559b2a4088,0xeb6affce6d1ae18a53a2ad7d67ea9509216b55caa4cbda2d324d4fd61a8e84e78ad7a45ffaed0212424893b470517f122acba511723f88e816185aeb5c27082,0x317b2ad48d61db4618d662da298f81c0e98e3029ebef66314996eda608b516bcda3564fbcd62f8bf85b5e5cf5e5a51326d114bc28be192169d1387863a3510b5,0xa6ccb36c3a43da6f7c530f4c03cc31d238a8f6c00860522caf46666d86cca744711c42deb4fbdb2fdd6edef6cbb7ded458f63efadb2ddbd47009829060529b71,0x88e25b2d97ded9c696fdcbef6cdf7dcb65b2d8fbeb6cdb6f51c0260a618148bdb8c5e2e91be4b1852298c531f0381d31d751f7d7decc629336dbd4412900b116,0xb3bdc6a8f09d754fbebefafbebefae13c278c613c2709e13c2784f07998d4351702d8b62c95db335d2d876c47ee380e2e3ea394b60101d445c441d84acd3447,0x1a3189248556ab572ac20e8a40adaaac20eaaa99f696a949552542a2d55114453354ad6a8b45a15a73555555584a7184d3c27fffd384d3c27fffd33275696b3cd,0x1ab083a1065a67fb4d359eedaad5613f911028bf8d0345c1462c611442a27f224a92156084c499181278a5f4517f122d4b18518a0dc5e5c5702c0af9716b49092,0x68e8e6d159f5555caa1749d493854e74f495555269e6b5aae39d42f53d3cd39ad6aa92aaa73b8255e105b16c5e16c2a9134f2a7951520579c12ad8a5b55aad5c,0x1ac67a624ed7e049e5b8a2fe24518658c28c506e2f2e746058c379716bad245fe96d146312490a943edafaa693b9f5b472b85aa1717e245df77f9c3ac355348d,0x79a96d7973cbc28be192369d1387863a350f7fe7368d70c529d156beb3eb949f33768b4d1f5a36d61a8e816a2d4517f3681704b2b4ad2f44516a2d4496b490b5,0x794145a0a0a0126f2620145fcd71704d8569fa2289e13c24a9215601304986049e6b8a2fe24518658c28c506e2f2e9e05847e5c5ad6049518c49242e6d1ab4ad,0x1e0b3cb52344516a2d459f4d4745584a4494e049e6049e245186548a31522f2e9c0b0948af9a4892a489348b89f00a4140bc28b8268d34608f9c4c82948a0a0a,0x88d4fd1b1d46dace8d80809a082260d3e234af7788e238b34d113188d8f13c4952549785174a5294a53ce25194a9d26935ca4fa2d350da47498929489224f122,0x2363a8ddf23620202414f8d2bdde228c6622388e212a226311d4451823a88d8ef6a9a038d4bd116abbbc404075d445abeb56d11de2388e22369fdfbdac6efb,0x1ab5aad55542d6f598d5a955ad5a55576aaaaaab55aad56a93b5545ab539ab5555334f01c5ad688b5bd6620203aea22d7353c4684711c446d3f76d8759d88b62d,0x59ea9f9f864743d507bfa9caa7eb59f4fcd550e57829e342f4d6b69f9a8f9ad6ad2aaba512ab5aa4aaab5a4ed1554e73353d6b4e6b5aaaaab55aad561120547a,0xf13d3d3eb5a5b63da55d29a913c89e5a50a9faa7a6a56a7d5bb8633ab54f1ffdf4f71e1b93f7d3f52a7975d53d3d999b529694a511b395aa4615aa788af4daa,0xd0bd6b5aa6b5a4ebb46b49ae5253e966d0bd6bad6b5aebad0481d9caa7a7a304fd53d9b3506a0d3f54f669ecf3f0c8d3c74f1c3dfa7ce553f5a1a14fe35ed,0x1cfacf7e79aeb9fcd472baf05f3c5df917aa17d45f8d7b782efce7bf3867e5f9c33f354d7763e75c3739aeafc8b8bc7cd6b5aeb5ad25ad556bcd6b95a8bb64d,0x2d88fdc701e83b23907b55d5d2bbdb4aae9776da55757574d82950d29fd14a852a1a6c5a2950d7b8ebadc37a1a86e343434bb686bdc68684c6918ed2318d289d,0x14f4f233aa66cc846756ab52a0db364dab255495552d7db5361d6756ab365699d36559d33a674c76986fbd52ddad59d7beace99d335c3f7aa334642c4b336a587,0xd6b5aa5555ad35aa527e93f48ea3e535ad275d75a4d52929f4bf693f5aeb5ad6bb46b49e44f2533a6752cf59b63da66466466466467aeacfebdb11fbfd7b2e4,0x35ad6b4d75cfa6baeb44fe7a7d1ea9fa6c7b49f4fd289f479e8f0c8d1eb55aeb86a535d51a7d3f1f359f48f5]) (by decide +kernel))) (A (f8 n49d8_2 (Y n49h 525 2048 [0x37a8a3d73f546d8d88f5937ada37546d88fdd1a3d70c8f547ee8fdd26c491eaa8b550eb69d4b54831246248d2f747aa3d75d75d7df5f7d51ea8f53198f5f74b5,0x23caad0d36bd186fe86a1bf1ababa88ff6dbb6ae81bdc61d5d5d598c4c777cdf3638a4c14eb029ab719de923ef51852ad453ac0e29313198c7531dc6146232f9,0x6ad5556dbf59dd2ab5ab4aa8b55556ab55aac795aaa2d169cd5aaaaaa82f313c02c45af32c9f61d246c37f0df8e03a78f79838a8f6a433a2db7686951e8b6cda,0xe7d5237ab5e5d8bd53317e67e191d28aa6e3b51f3cd69f9aaabe5d0bd6aeb49d4e74f5ad55556b49da2aa9cee54f42f4e6b5a4d556b54e755aad56ab5d902b6a,0x59da8b5177776176de76edbd6b3bbbae3b777add8ef776166825d9834fddd20ddf76e6f59def677aa2ecc18f76ca746eec96dd8b16d1bc5dbcbdbbc0dddd28bd,0x122dbee90fe6c820822ab56324522fa10cb41db118ab4a88c5aec52d99e6d8321ce17b9208b555ac190cdb96a49d0500175a76edb9eb3b0b0b4a6edbbeb75dbb,0x29c3ad272709bff652e8bdc96691ecf3a7fde52e4d6394a595ea6a5f494cbf54810402486eda45da4ad21fc9042866fd410cd9b3b6e7acee8822b63fb7cd235,0xc37b04d3ae9c02529bb5ebacdbb6b34b78d497a9e2aa538c32866fd427ae9bca65f2f4a5369b99fb5a76929ad75d6dbf6959ada53ad72dd75d4acd6a9a6eb4cd,0x369bd7c1abddb6fda56590bbf6dbee9596a2d458585f076565cd1d22c8ae3b6a2d45ebadc3786e10df83b86fc1dd25d22c886f70dd45c37516cc361bdb2ddbbb,0x163e592c63d29966a94ffa52996252996526d4cb1299626592c4cb258cbf532c4a6581c1f06004101c190def480499b0dfdc17c37510dc145d0a3835174282013,0x294cb25894a532cd529962532cd75d6baeebaa5294cb126ea78ab2c4cb132c966b2cd658c7a65894cb18f9631f2c4a659aebab7edd754a5299a1ab675be6b79d,0x1b4858b48b5ef5c49b06e28d71851877e5c58bc0bcbde05ada42a6b4c49da624ef5c5af7ae2d7ba2fa26cb7efa26cb4c49969824ecc6231ddf226cb4c4c14b129,0x148b5d6d217fffc5f63b8ac43bd8a2fb8bc574634562aadb62b15c5e2d6c517eb76f6e2e27c78a995e2f0a2ea13469a87947389a82953ababababababababc093,0x37c8af9b8d185c678c95f2a578bc2b2a128698c255543ccf38ca8294c655d5d5d5c5f574e036eaeaf024ed3162d22895b4849b8bc51ae30a30efcb8b1781797b,0xa7698b16911e1dbd9d126c1b8a35a42d6fcb8b1781797b318b5b4857cd8ee2bf7f6ffb443bd9e188f0edfde8832f7b051ae30aabed8ca88c766310cad98c463b,0x384f09e3184f09c2784f09613c234784a3ff4b6236c46d89248d1e308f819c78b0474af17851750947465465543ca39c0c50528cad5d5d5d58655d232eaeaf02,0x2029488b8cd715a23bc4711c44404d0411731a9f119b9bbc58568e2260c7115cba229823bec6c6ec46ec7094e309a784ffffa709898953613fe92525b7a9387d,0x88cdcdde228cb08ce7d1c44c18e222380114c0452911785af07446c2388e2238114c114c4702376363762376240dee23529680e38e35ff445c4eef1c008b8bd,0x1bb74baceee358caab7624b25b10d25dbccde5dd592c97adddd85ecdf7ddef110951bb13188adace8d902ce3752a680e38e22022e3b445c7ed8404d0411733a9f,0xd92c964b25a4ceed22d92c97764b25c4ab376f477977564b736c236eeec2e8d6daeec442546edb168d98c4562f71b6647940592c964b4b7ddeab19def258f764,0x8902a3907b0e41edab625b7ed3db7ef4b7d462892c79ac4b12dab19b59eaed2d60cb5aa88e5cd8a5b592eaeacaccace8956a51e50164b2592d2df76912f792c7,0x29f4ea9f25b885ee6889aa7c754fa7dcf875c9f4fd527d1a7d8f29735fdbce9084b25d1bd4fd527d926a7ca54fe47f4f893e2d53fa85896258960b12ccda961,0x125bb84d041a5096e44bcf3b42db2592d3f69e4172709c6ada1f1a7c0d09fbb27fb2b7ba1da26fa512b69831d3e3fc69f34110bca36634a419e7a2ba9d2d27d8f,0xfc642393d020113e02244a9bcd1426f27fb29bdd16d09bd2be94a98320e41e5bf27c63a7c721234e2689c82442f9c6ccece41a4eeab67a111e4715a9210d04,0x342258deb7f30641c83cb7e4f8d3e4223c8e3b4842217ce24148953a53d10f6112e4792243084ff648e9ddc466a88e5cbccf3b46db25d50b908d6b6895a827cd,0x987f1de79e20905e17a2babd2d2378898214c4446f0bcf3cf67a5ee3e5de3cf5526f61e294002c2ea8a513c2781466fc642394d02113e2244ab7a544de4a3a3d,0x402c975404a25008810801bf577efdfaa41c8380000808881001d66ea8600013005c5e80eb9001f3690035408040000b25ea900804205dbc44f909bc9bd3d3c7,0x29fc253e9f73e8d727d3f4a27f09f4e79da86da7ed1e9f4f4f1717e27f9a88810801bc9be941c8380000008081281225313d000000d76428f9f680cd511cb900,0xb9cd67bd458f6c6746ec9ed8b15d160db6f336dabe8908000402137937a7e8e93689f1d3e3fc7f1fc64120a7e7b37b3a7e93badd9e894f92ddc29b8894f8a7d3,0x47723a52bbcf30fbc0404885e3667483c66fe305d76d94d73bb61c471625a084345f36838cd1ff341a09c6719bc583db8db8e2c1e338c10b7ada1ed92e886efb,0x4964b8d1aca5feae9bd6dd5d5ecdf66f55756c975916b1adbb74db6d876f66f7addb58dd6c13eea7ed2397d00dfabbc9fecdee8b49bc74b3a52a52a3814a8e4,0x2295a56d6f446ec53c89e4a674cea5aeb3743b4cd425add566ab143c44f5046754ceaeae952edd9edab4aa35bafd8c955d5d592c96c37496e7349740367f6b3,0x1ab0e96f5f31f30701e83b23d5394a90de8a54e3f452a54da295060a495254660a54f9820202c3b59173bb410c4832c388e29461abababab67bb56955d5d5b1bd,0x14ba488f225c46860613fd268251d16d12421ec225e346227a3d3db96d3ed4fa3a1da2792942279ec4f4bb1cd4fa3a7da27a7ea426ad5368cd19ab55a9606d92,0x34909a8fa39fd741b43411d26d09fecff6511e97352ee9fd1e9774fe7b294725a9720b7f4a1a09447d1c6ea548d4761b192a50d143451d8e9a1d1ed2943d94,0x2924f98c47507ebacd713ac3f4314c6baed755a18181818a9fccc33153f849824ceaf5b9ec5f17ba9d0c67facfb5275fa936fd7cc330cc7cc629ac175d2eb55d,0xc6b1a0531f0381d31c6042deb25a7eed64b5163db60db65898c75b6cbd45626863add0c493dea4ea352585ab075d86a4186625dd7cc7cc331f303035533030cc,0x1b1efdc75bf7bd44c63ada57a88113e016258927f6cecb4961e9b14c380e9f1c83907b6004302454fa2ecf48368c31ac2388e3804c148302925b8cee448a564c1,0x90720f6460d82d808c7522a9d176da4d4432d186359183ee3a31463fb8e0130530c0a496e317912295a30c6b1a0531f0381d31d7510b7ac969fb06f6bf725a8,0x1468f5c323d51c68dee8db1b11eaa675daeea191a3233dd1a3f747aa3d75d75d41b837d7de36a8f547afbebefa8113e016258929f6ced34961db11fb8e03a7c7,0x3f5ecea99f2aa308630aa333baba674ce99d334aaab5677581fd9dd33a6621533aaab676b874215037a150bdea91eb9fac66c8c8f5951b28b5dbec6d51b623f7,0xb3a1a1a555a2ee3686a30c6a1a1a1c5260a75814d5b8cef4914ab518d46814eb038a4c63461abababababababab318ddf362631d6ef9bd4699d33a674ceed97,0x689829d3029a5b8cef448ffda30a5648a63e0703a636f6e2169f7bf74bb5efda8b1ec6ec4f0c75bbe6f51022780332332332331d2fed07fa0fe380e9e3919907,0xd6a31ab514eb038ad46dedc6aeaeaeaeaeaeaeaf51bd6c523adeb7a8d37e8016dfb6fda961d306a06fefe380f41f7c7df1ed41a0d2dc677a086586c182388e38,0x171e8752944968534129466a38dce4fba5913ca52d0a9f4d680164fd93f6a587cf8f9c30e03d07d47151ed434356e3ad0d0d0d0d0e293053ac0a6adc75a48ce3d,0x5458f6c7746dde6d898c75bbe6f51a485d47d28eef4284a5ac4775b4252d4b261dfd57f55a0f41ddced12f4252ddc319d4a39deeba918b42d28e3a252a53fe94,0xd2c3a62d4bfeaa380f41c83907b506836f4b719de77a0da30c6b08e238e289829d3029b7a5b8cef3bcef448a5648c6b1a0531f0381d31b7b710b4fb25d2ed64b,0xd6b496590b1164d92b08a63d205454547151ed5622ac95ad6171fb6115b556ac66d67adb4b5a716dad6296d3a3456ce70bdcdad6b5ad2ba7f356a12801625896,0xd92f0f5326a761a538487f9b8e9a49bca532fa4a69294ecc48a4525bba938ed4a5f2f79aad7493feca5d3bb92ccdfd9e74ffbca5c9ac7294a49cfb4af3d249f9,0xa5e1eadcd71bb4a4f5d9e9a9c3863393848ffefa5cfbb5c9df9bda92b3e54a59fff71a598d633252e34e7de7da835065d4a904d2927009fcc4b2964457b6d92,0x16469a8361b0a638ad038a6260d5d5d5d5d5d5d5d58dd88dd88269d74e013f98922496b33ecfa529b26c99753b0d29c3af1d97e3a7ae9b8d344a6890a4294bc4d,0x32f4a65e997cbd32f97cbd2997e7a493f294a539efce7bf2fccbe5efccbf54a532f653549642aaccda961d2aa4dc8f41d91c83db18aa1a1a1a1a1a14c4c4c0a6,0x2997cbd294a52997ecc4a65e94cbd7bea495b1d4a52f1352997a66d4ec397a65e997baf97a52fd77997bca65e94cbde65ef294cbf5d29ff4a532f4a532f9c1a9,0x75c75f5c6b55b0d9c868a6388e98e0130530c0a75edc677d748d35a30a56c0a63e0703a629898216f5ebdebddade36da8b1ec6ec4c63addf37a8cbd34eba529,0x8a56c0c6b1a0531f0381d314c4c10b7ac969fbb592d458f6c7b46de46d898c75bbe6f5104d34f5c02c45b5edaf61d33ea69a698e980e98e98e2a3d81305301d7,0x1b4fba5dad3ed458f6376291d6f3ed22044f805b56c4b12c3a69a6380e9f1c83907b0260a6024d71d720da30c6b08e238e0130530c0ffa75c96e33bceef1f489,0xd6b5555544a68900b27ec9fb52c3a5291c07a0e91c547b51229a0a68914cef41b0d84711c71448a69814a6981a64a68919b7b648c6b24531f0381d236e910b4f,0x14d372439a3965c91cdb149d92ac5935af64a936c546b2554d64ab0e7149b9a4ec955ab5ec95592ab5232c9539a4dcd8cb19549d1154a668956a7349b28dad692,0x1b26a32564abfffd2b2558738a4dcd5aad47eff64aac95256a462312b539a72abd57d5195688aa5335bf56a734f86ccb6b5a4ab5aaaaaa33464962599b52ce53,0x1abaf7babab06f575ef75756918ef5b4afdd2d6cc6918ef5b4afdd2d6e8cd19dfb6fd957b363d14b394d1af877efee4873472cb9df736c52764ab164d6acb2549,0x2d84799a51972d88fddcbce68e5972473ef8a4ed2ac5a6a70ed2a4da551ad2a345a558bc527695365a548ef5a55db6956b69546b4aac8eda548ed2af7bd75b6c,0x17247246293012ac02695b6b2952594aa302546804ab0e7149b9c505602957eb2953351812a0a734e718aa7a82a94cd129ea734f3656b4956b4d954955519a324,0x1c526e690eed92ab52b2db25564a92b5231189592a734caab9492aa7f34455299a255a9cd3f93cad6b4956b4b8754955519a32041019a519734d8a6720e68e59,0xd8877b158ac1b8ac518762b1598cc62318ac57cdd19a324b12ccda96729a759556555c90e68e59724736c52764ab164d2b7db2549b6b5192b255efee9592ac39,0x6f5be13842b32b32b32b3509ab6e3fdc7f50f139c2332959e049da62c5a44ae36dee6893690b5b8c2465f97162f02f2f75757575757575757adc612424658ee2,0x4b62d8b62d9cb623f772f39a3965c94b6c52769562d3538769526d2a8d695232d2ac5e293babababab4aae91975757aeb7575757575757575663bd6d2bd6ef5b,0x714ce41cd1cb2e48e48c5265a558b4d4e1da549b4aa35a548cb4ab178a4ef15758babab4aaeac96dd5d5e317575757575757575663bd6d2bd6ef5bbd6e8cd19,0x1b6cf772215d0235e265c5c171210a308490857c88428c510a30d9884cc235e90a842be45756e9b59d8a85efbd821084512e18842150a8cd1902080cd28cb9a6,0x128b513daf0565108b9f8672216bcd44c7892910adc424842d44214e1b842d78211445123131fa8a842d45745150b510842e0845da04210b5a10ae813c2e0b82,0x1f72b929743f96e8e10ae32a5228a33ad2709e7696cae770b18a52dafd294acc571a45aba779a5ba70a574fa5a16856f7b50b4a2b145e5b296ade94a5294b4,0x6e8ba1228a316d2289e8696ca99754b3977ca5294acc54d22d5d3c8d2d94a52546d28ac5ee5b2905294a5290a590db7414ad8f149c2f0b9e5294bc2a6bd857f,0x11717e39e72e8ba2e84f049bad27093cbe27cc279c73f0d7739c9f82fcc713ababa7282fca351de0ac517f2f9c1f39c17e739ca70b7470a564a5295e2b9296e8,0x172f2b425fee5cbcb9cf2cb99dcbca54956ba492549524eff4994aa7ab13a4a734e69e6b5da46d24e49cdc76a9cee54f42f4e69e692aa6bbb5c679ce71ee1785,0xd85456ce5636d8570bece6d556b55aad6b3a8db5acf256a7f35649c9a692493ae6fae924e7965e5cca5fee9de67d75f1b3a4e49d6c367ff65cf535ccb9ff79d7,0x1239b62ad58b55aad8c52556a465a9cd39a7a82a94cb656b4956b544ab539a7a92aa474cb380ab244526c95aab56336b3d7da5ac9dac52dac5b16c9b348151515,0x51d531f55555554ea74b54df36aaa99a681b42a16b5545aaa33467149964ab164d2bfdb2549b0589666d4b46b58ca4a93b39a6c5339073472ce1ca558a4dcb9,0xd583a235652a94c7d275aa52fa2a4855ad5539d42d5168a9bb70bdcd5583a6ac]) (by decide +kernel)) (f8 n49d8_3 (Y n49h 525 2048 [0x6c1d83c5289d5aad4a5294a3add9e954a4f4fa729c4fab074aa652aa4c5490a91d55274f57293cb545a2b9aab0760ec1e2a93aaaaaaaa757a5aaaaa228542a,0x969d7ec64894e69cacbf89fc89beebf91705c48f2a28c228a3144e44fe5215092a659a528c90ca6949bac93a934b513a6134a39f8eba942d8b69e949dcd1cd83,0x79cdfe0bf2df881f29c4fe33c67024d248584922587bc4849e16316317856528c5729bf583fb07f728aab9e719c39f2e2c0bcbb97252b35254957299492a4a92,0xc676fdba70d40e9dfedd03c6fa6ec393dfdf1639c2cdfb7dfdf40e9c7d1dfea696ee49d3bd296ee74ef40ca6fd03094b7a207ce3f8dd34f0f9ab9ecebb5e71ce,0x5c9a268e7bdaea537e84a62945ff89e613cd5d9ee4f13c767bb9cdfe0bf31c47ca713f0e4f7d37637dc19bef775dbf6f6eedfe3f7edbec6df55ee49c9df8dbee,0xba2f77393f05f96fcd79ad39aa7e1c9df4bb1bf876fbb1bf8c3b7d3bf84efaaf7467277d3bee8cedfc2709c631be9bb0e4efefb9dbf8dfdfa2ff44d309a5bb92,0xcee7bfae9edd38e9d04aadb9d18b74dd872626f6e2c73859adbcf39d148be99e9a5bb92745f4a5bb9d17d22fa4f4b2ba9fa5bd0e8e6bcd768e6ae49c9e45fc,0x1108a5108b9f86c3091885fe263dc885abb5156a2a16a2aa28b5da042108427084510b5a161c989ba6ec09bbb68d5f06bb5b7b774f6be7cf8d3aaf74671e89f68,0x5c93a77a5bd2ddd3bba77a527a1296f44bf11fc6ebad1379ab9ee6bb5e1a384bf73e1d71a39c9f82fcb7e25f94e278b5d8f10b3d2216a2d6dc42d5d3862709c5,0x48fa35c6825bdbba747cf6e3533aaf74671e89d57ceabdc7a1c7a27b74e5a97295b74bad052b8b74dd8726f4b534bdb9058eb770b096f3ce97a23e8f07534b7,0x1c27f33f3138a6c536318d8784e361e361e1312c2766249496f6a4e5352c6361e11a3c251e7a5b11b623478c236c4924787269a7fd47a6ea6c3dad7b7ab175c68,0xc8cdd86861b94b92efdcefcc65ccee761a5349a4a9294d24e4a4ca553d596d2539a72d27692724e47559f49a73b953d0bd39ad87495567d615bf4d32718a6a6,0x14a65f495265e9482412b2fb59f49cf7927ab5a4a4fca696ba496cc73bf3197d5ae657cece939275b2d9e7915b3a7f31973ebd732861a587293b0eb9ba5b0dcb9,0x2e7393492efcc4b2fb752e6401cf2966774b999f5e74afadd54b567917b3a52fb35ca73d4ec3430d2e5384b1f37c6ba4f2e7fd2f26b12e52f294cbe92a4cbd29,0xe138c6309bb0e4a71879761c94e279de689a6134b7724e4d134b774eee4d293d13f4c51e789e613cd5d9ee4f13c46ecf7279c9f82fcc711f29c4fc03b5d29249,0xd39a7321fc5a89bf6ea96d021385ca3ba228aad6944e45aa42d68496b58725294ba9b09c61cadfa5294bb09c630e9d33e133aaf74672674cf28f5cfbb5c99f09,0xba25597e1ae652895715f2a5cf8c555e24847a0a57399729d34c612aae4c62d0961cf971605e5d2f2ee5c9cbfb9d12acb9294c6525496bad539cca545ab31a4,0x14b0e52761c9a49b97376fee76ac65c94acd4952492554e73295245a761b1922539a734655a6edad3b6b5724ed6a9cee5168b4e69f0eaaab024d34924854d8492,0x1a23a31e9e6ae7275e279af1294a7947b793f33c5f9af3564fbca733d3f0e4d349249d4d849276ac65f8eb994b5638b18b1928c52b9ccb94ebaf86f6fee5f0d68,0x163fb30b5e8eb5cdd754e1dab9d4c9d5d876babb1aa6773a79d8f9d39f3baf3eba74b1ee731e94b1e8d8f469d5ced51cf3b1f473a9463e89cfa39f86ba949e89f,0x252b6e2c295b7165bbd3d165b8b2dc593db50e6be7d785b6f6f3bcefc6718f574a54596f6e2c92ac955f2eb77d68ba4bf7c9adc368b6acbdb91b54f4596f6e2c,0x1c3ce1e5e709b79dd335f56febd6d733af38c3ce11a3c251e7a5b11b623478c236c46d88d4b6a80d503afa75f16be3d5ffb04f6ef6db9d55eabcf41e8b74eda2c,0x34e329c64f4763b66b5d1e9286b29ffcd7e378de39dce39dce2ccd9f955745f86b39ffc987b4e35ed4fc2b7e94d3630f2f384c89d7dfa9c53629b18c3ce13879,0x1ff9d7e6ceabdceb69a7a27d74f1bfe05ff5ffc0bf9ac79738f3fdcbd79ffaf7f358e3738bdfdea6b8ffcd64f3ffcf7da6bd1e26bc3d9e7b4b7739deecef4ffff,0x5cee71e789695bc73f0d77393f05f8f3c79e67d399e9ee911af321f75de5d78b6f1eb948eb8d486ebb8dcfaf5f66aaf75bb9d3b9e89ddcc0367d79eddedbadff,0xb9e5e5d87dba9605b3b9e5d3cef33a57decee7e3ae9d2f2e73ca52f2f2f2f299f7f79739e5e5e679de534b773933bd13479a25294d26c6d27a59bd4fd1e68f3c,0x636a8db11fba347ae191ea8e346f749b1247aaadd4b54a324e6b524697bb623d51fbebaebaea0dc1beb1bdf547aa3d4c663d52f7d5e5e53875bb9d4c99ddd8,0x2989a69a626989a626989a62698989a7afafafaf36b5716bf9d7eda9a626269a69a7afafafaf43b566ebf8dab9a9a626270dcc77cdf28f5cfd63364647acacd,0x63461951dd0f6c00d1dc3159ebfdd0c0c0c8d19188c1953198c6547741bafff4773c33c37f9a19bd91a3557d1953198c654c663be6f94d34d34d34d3d7d7d7d7,0x11dc3200e8ef1a0b6c61de34abd8c18634f5a32a32a631dcc659fcc61863]) (by decide +kernel))))
  have e8 : 214 = n49d8.length:=by decide +kernel
  have f9:=S n49cfg (nx:=n49x8) q8 e8 rfl
  have q9 : L n49T 9 n49d9:=(f9 n49d9 (Y n49h 525 1024 [0x53134d34d3d7d7d7d784b5b215d6c4d313138475b214d6c4d34ffd34d335d34d338fd4d34ce4b534d3134c4d3134c4d329934dd55f74d34d32e1da5b534d34c,0x1ff4ffd3bd753bdb5387f53883536c4e1cd4d34d34f5d34d34d3d7d7d7d74c83b534d34d3134d3134c4d3134c4d31313134d34f5f5f5f5e10d83f616d84f534c,0xdbd3269ffd35c9a9a77a6d37fdddb7d6ffd341da9a70f6d37fc31b126ffddfb0cec45b0eed3117f4d386f69bfdb223dffbc35b2f7d6c86b5b221d6c9cd3993,0x31a6c55b1fec6fbff6f6fff19ec5db16ec7bb1b6c6bb4d3ba76e9cef4d6fabe779df86d9de77b7e4f6779dedd3b75a2dd68b74edfffffffde779dede97d9de77,0x31f6ffeafd5fff6f0c6ffcaacb7ffb7ffb7ffb7ffb7ff8cb631dd7d78f363bdb7b7b79de77ffff8c362fd8af640d8eb639dffb7b7ffff7fd7d78e37ff57eafff,0x384f08d1e128f3d2d88db11a3c611b6236c47ffff84d34ebd353635e9a9b17aaa74d85a3139968a6c278d7a6a6c6bd353635d1d3635d1d3635fff5ffe2cdd7d7,0x3ef19347e5f55a11a7ad5bb566fbfbfbebdb6d7dbefefefafbfbea9ffa534ffe309a784ebeba714d8a6c6309e1384f09e134f09d7d74e37b22ec8fb236a78,0x75471a37ba36c6c47ac55b25eeb246c68d256fba347eed88f547efaebaeba83706e0dfde37bea8f547ac93befafbfbeb4c8d3d53474daffebeface6d7ff5317f,0x34d1bfc32778d686867fc65ec46464ccc5a232d066271870d188cd8f7dd188c4646b8b698d46233de323d73f58cd9191eb826e07b266c6d51b623f7468f5c323,0x307ecb5b2a686457b2c686060606232323119abf330ccd5feeabbaacb3b29e9e19e1cafa19286c9fb1a5cd8d296eafccc33357f276e3db2aeca3b4c8c4e3268c,0x385a3139968a6c278aaf69a9b15fed35363dd1d361b11d36245d0c96f43235cdb1a56d8d836e0bb2eec60c33219dd5feafcccd5f861eaa66061991a36afe4dd,0x707d99f632714d8a6c6309e1388d84f09a784c59b336a723d8d1a65d4f184f08d1e128f3d2d91a323478c236c46d88e9a9b1fe9a6c5a3a9ffc269c6dbf53a6,0x26331df37cfbfbd33626634c77a631ffed13b98ed2dbe7fcc7b26df28c31f2db7cdf2634cc6b418d6831f9731fbfbfbacdef9be7094e2c658cb189c6a6c2708d,0x555531ed06322a98c8aad908ecedad9b4467b3a6ed1936e4bb276ce5b386cdfa4553198c8aad9eed9efb44e1fbcf5b39efbcddb24efbcf3b38efbfb98cc7ee63,0x3ef4c8d3d53474daffeb3beb39b5ffd752df7f7d798df7f7d5347e5f55a11a7adf3efefefefab66d13c6b6365d1b3beb66d1856cebbb418e1ad22a9154c6d863,0x688dd51b623f7468f5c323d51fba3f746d8d88f58db635da27687dd728d947686da177dd1a3f747aa3d75f7d68cdd75f7f7d68bdf7d51ea8f5f7f7f7d68adf7,0x38c6befefad29befad3536357ffd3269b139a735327ff1a8ed3536399da6a6c4fba9d363cbe2732d14d84f13ded35362c3da6a6c269ea8f5cfd51b63623d70dd,0x69cdf7a137094e309a784e1dbb4ea710ded37be29b14d8c2784e13c2784d3c2638da4f5394eca7b496d23a9e309d3613d53f7469f7d695dd53efefaed5befaa3,0x28c4623131c35a0c1ad060d31c34623119cdff37f516d23a683074fe9a346dd1764ada9f773dd6f470cc19831c39c366fdc8377dda77685dbe66ddf79ab6c1d,0x8e1e77b09ed49b4de9a23ad8e777fda874d08c4623119556efdb546d3da38660cc18e1d34d9a9c1ba9d47b4d4d6eafff9af4d13bc53b6e6da9b536d41bfe68,0x28d1e128f3d2d88db11a3c611b6236c474d8f746d88e9b12369a2a5d344cbb74eef5bb8e9a310dc3f6a9dddf4d060e1dd1c31c33063866896fcc19a0c18e1983,0x1c274d84d34eb7d4d31e6c77b5c6d6ba9cb3654dad369bd4f184e9a9b1abffe9934d8b776d8da64ffe334da6a6c743b4d4d8cdf53a6c2d189ccb453613c269a78,0xe4bfb67bb6529bef17c5f62efbe9fba3efbd89bb0efbfbfbfbfbdf37cdf37cdf3ee9515befef8fcc4a69b184d3c2714dadb53887b698c93629b14d8c2784e13,0x1a649385f534a99b3fd290b641db6752ff8954625306cbfb67ea5c2ef09be5d25a3dd6849359ba50a6a4d8947ba944ae65a94aba96fbb4eea5ee92cdfdfdd2,0x1d593fecfdbee959fa97bd1fba46c68dae6af6617e17af64e5a925436b644ad91ad8d975ed8fad912b8aed8db12bef10eacdd66feed9efa1ffde257dd66feeb37,0x2bd985ebd9ab333fe17eac5a30bd349684935ecc2f8d197b1285b52ad35290352d588c46248c49191aaaddfb6a8da7b52c2f497b3dbff6fecdda4b62f8beccd,0x1d43749dd79bdd8b75ffd70dacf5b39eeb62ed19bac8fbab2cedd594c92712ea6953595bfe9489b21edb5a97feac8d766c6e2b6362db1b56231191b0be22d5ec,0x7fd68c327aeadaffffffabf5c37fe1bff3f5f5f3f38dd6778a36d9db4f6b1dd75d5fabf5cb7657db3369fdffc361bfd35ff3f5cfa5775ffffd7ff5f7d7ffdf5,0x79cdd7b7fcd61acff9d3722d492a27687da6cf4f54f3e9b5cfd5fadb7b9fafbfbeb9fafaf9f316ea7a2fedebf7a9de1f75d757eafd70d11effce6c37fad1af97,0x1ffffd5ffe6b3fcd67fe7ba96ba55c6d6bbfffe97fa53bcefffabfff33d4a58d4b7fda875235897fc7bfebebd27b40ed01bee95b3a97bd21bff17eafffd2f64bd,0x6d7dd7d5fff6feebffcef3bcef336ebebf19b326cc7a7a12b6b52e27788dd5fffabededd5fffaf126ffbe7fd7ff9ccf9fd683589a4b4257aad93a9ffff9e7f,0x51a68d36c469a69a6d88d1a69a3cfd7d7cfcbf659db376a2d4d1a34d3a6469a34d1a7ee8f3d1e7a36c46d88d1a3468db11b623a64a26d4e27dd74d2b5769ad6d,0x7dd34d34d38be2fd7d7d375b39dd6c4d34d39db5249b134d1eba34d34d3ff468d34d1b6234d34d36c468d34d1e7ebebe7a68fcba34d1a68d1a68d3468d1a68d3,0x14d2ff4d34d34e68d4d34934b90d4d34d34f5f5f5f5d34d34934934d34d34d34d34d34d34d34d3a64934934d3adf534b5d2d74a5ad4aa4d493493a0b534d24d2,0x14d34f3fd4a69a69d77a94a69a75d3af6feeba731d96f6ceda97534d34e83d4a69a69fba529a69d74e7db7b9e9d3b73f9edcf4d34d39e373ec8dcf4d34f5d34d2,0x29a694e9929a534a7fe99a7529a69a7c8ea529a69d74ebf6bbae94d29a69a69a529a69a694a69a53]) (by decide +kernel))
  have e9 : 19 = n49d9.length:=by decide +kernel
  have f10:=S n49cfg (nx:=n49x9) q9 e9 rfl
  have q10 : L n49T 10 n49d10:=(f10 n49d10 (U 1024 51 [0x2009a0e09c2709827081e609820098270982789a0d87a180820f870208961286a1709c260982751545876160802686c2089e118b22809c26098278522486615,0x2100821f08213882318ac2088a2f]) (by decide +kernel))
  exact hh4 n49B q10 (by decide +kernel)

def raw : Nat:=9799982399796330513
def wit : Circuit:=⟨[⟨.or,[3,1]⟩,⟨.or,[6,0]⟩,⟨.and,[3,1]⟩,⟨.and,[8,5]⟩,⟨.or,[8,4]⟩,⟨.and,[10,2]⟩,⟨.not,[5]⟩,⟨.and,[12,11]⟩,⟨.and,[9,0]⟩,⟨.or,[14,13]⟩,⟨.or,[10,7]⟩,⟨.not,[16]⟩,⟨.or,[17,15]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n49T) (V:=13) (p0:=0) (p1:=1) (p2:=21) (p3:=53)
    (by decide +kernel) (by decide +kernel) n49B n49L h hlt
end PEqualNP.Outside.V_meta_128288__k13

theorem PEqualNP.Outside.V_meta_128288__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982399796330513 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982399796330513 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128288__k13.upper, PEqualNP.Outside.V_meta_128288__k13.lower⟩
