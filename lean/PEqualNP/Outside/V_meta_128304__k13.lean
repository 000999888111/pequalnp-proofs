import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128304__k13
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
def Wd : Index Nat:=(IB 274 (IB 137 (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xaaaa,0xaaaa0000,0xaaaaaaaa,0xf0f0f0f0,0xff00ff00,0xffff0000,0xffffcc00,0xaa0000aaaa]) (IB 4 (IL [0x22aa000022aa,0x30f0000030f0,0x88880000cccc,0xa0a00000a0a0]) (IL [0xa0a00000aaaa,0xa0a0aaaaaaaa,0xa0aa0000a0aa,0xaa000000aa00,0xaa00aaaaaaaa]))) (IB 8 (IL [0xaaaa0000a0a0,0xaaaa0000aaaa,0xaaaa0a0aaaaa,0xaaaaa0a0aaaa,0xaaaaaa00aaaa,0xaaaaaaaaaaaa,0xaaaaf0f0fafa,0xaaaaff00ffaa]) (IB 4 (IL [0xaaaaffffaaaa,0xcc000000cc00,0xcc00ffffcc00,0xcccc0000cccc]) (IL [0xcccc0c0ccccc,0xcccc4444cccc,0xcccc8888cccc,0xccccc0c0cccc,0xcccccc00cccc])))) (IB 17 (IB 8 (IL [0xcccccccccccc,0xf0000000f000,0xf000ff00ff00,0xf0f000000000,0xf0f00000f0f0,0xf0f0f0f0f0f0,0xfafa0000fafa,0xff000000ff00]) (IB 4 (IL [0xff00aaaaffaa,0xff00f0f0fff0,0xff00ff00ff00,0xfff00000fff0]) (IL [0xffff00000000,0xffff0000f0f0,0xfffff0f0f0f0,0xffffffff0000,0xffffffffcc00]))) (IB 8 (IL [0x55000000550000,0xaa0000aaaa0000,0xaa00aa00aa00aa,0xaa00aaaaaaaaaa,0xaaaaaa00aaaaaa,0xcc00cc00cc00cc,0xcccccc00cccccc,0xf000f000f000f0]) (IB 4 (IL [0xf000f0f0f0f0f0,0xf0f0f000f0f0f0,0xfc00fc00fc00fc,0xff000000ff0000]) (IL [0xff00000fff0000,0xff0000aaff0000,0xff0000f0ff0000,0xff0000ffff0000,0xffaaff00f0a0f0]))))) (IB 34 (IB 17 (IB 8 (IL [0xffffff00000000,0xffffff00f0f0f0,0x202020202020202,0x20a020a020a020a,0x300030003000300,0x808080808080808,0xa0a0a0a0a0a0a0a,0xa0aaaaa0a0aaaaa]) (IB 4 (IL [0xa0aaaaaaaaaaaaa,0xa0afafa0a0afafa,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace]) (IL [0xc0c0c0c0c0c0c0c,0xc0e0c0e0c0e0c0e,0xcae0cae0cae0cae,0xe0c0e0c0e0c0e0c,0xe0e0e0e0e0e0e0e]))) (IB 8 (IL [0xf000f000f000f00,0xf00ff000f00ff00,0xf020f020f020f02,0xf080f080f080f08,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000,0xf0fcc00ffffcc00,0xf0ff0f00f0ff0f0]) (IB 4 (IL [0xf0fffff00000000,0xf0fffff0000f0f0,0xfcc0fcc0fcc0fcc,0xfff0000ffff0000]) (IL [0x1010101010101010,0x2020202020202020,0x20a022aa20a022aa,0x2222222222222222,0x22aa22aa22aa22aa])))) (IB 17 (IB 8 (IL [0x22f222f222f222f2,0x2a2a2a2a2a2a2a2a,0x2f222f222f222f22,0x3030303030303030,0x30ba30ba30ba30ba,0x30f030f030f030f0,0x30fc30fc30fc30fc,0x3232323232323232]) (IB 4 (IL [0x3300330033003300,0x3300ff003300ff00,0x3302330233023302,0x3330333033303330]) (IL [0x33cc33cc33cc33cc,0x33f033f033f033f0,0x3434343434343434,0x3b0a3b0a3b0a3b0a,0x3c3c3c3c3c3c3c3c]))) (IB 9 (IB 4 (IL [0x3f003f003f003f00,0x3f0c3f0c3f0c3f0c,0x3f3c3f3c3f3c3f3c,0x4040cccc4040cccc]) (IL [0x4400cc004400cc00,0x4400cccc4400cccc,0x4444444444444444,0x4444cccc4444cccc,0x4c4c4c4c4c4c4c4c])) (IB 4 (IL [0x50500000f0f0f0f0,0x50500000ffff0000,0x5050505050505050,0x50505050f0f0f0f0]) (IL [0x505070f0505070f0,0x5050dcdc5050dcdc,0x5050f0f05050f0f0,0x5050ffff50505050,0x5050fffff0f0f0f0])))))) (IB 68 (IB 34 (IB 17 (IB 8 (IL [0x54fc54fc54fc54fc,0x55000000ffff0000,0x5500440055004400,0x5500550055005500,0x5500550055007700,0x55005500f5f0f5f0,0x55005500ff00ff00,0x55005500ffff5500]) (IB 4 (IL [0x5500750055007500,0x550075f0550075f0,0x5500770055007700,0x55007700ff00ff00]) (IL [0x5500f5005500f500,0x5500f5f055005500,0x5500f5f05500f5f0,0x5500fcf05500fcf0,0x5500ff005500f500]))) (IB 8 (IL [0x5500ff005500ff00,0x5500ff00ff00ff00,0x5500ff00ffaaff00,0x5500ffff5000f0f0,0x5500ffff5500f5f0,0x5550555055505550,0x5555000055550000,0x555500005f5f0000]) (IB 4 (IL [0x55550000f5f50000,0x55550000f5f5f0f0,0x55550000ffff0000,0x5555050500000000]) (IL [0x5555440055554400,0x55554400ffffcc00,0x5555555500000000,0x55555555f0f0f0f0,0x55555555ffff0000])))) (IB 17 (IB 8 (IL [0x555574f0555574f0,0x555577ff00000000,0x555577ffffffcc00,0x5555aaaa5555aaaa,0x5555cc00ffffcc00,0x5555f0f05555f0f0,0x5555f5f500000000,0x5555f5f50000f0f0]) (IB 4 (IL [0x5555fcf05555fcf0,0x5555ffff00000000,0x5555ffff5050f0f0,0x5555ffffaaaa0000]) (IL [0x5555fffff0f0f0f0,0x5555ffffffff0000,0x5555ffffffffcc00,0x55ff0000ffff0000,0x55ffffff50f0f0f0]))) (IB 8 (IL [0x5a5a5a5a5a5a5a5a,0x5f005f005f005f00,0x5f0f55005f0f5500,0x5f4c5f4c5f4c5f4c,0x5f5f00005f5f0000,0x5f5f0000ffff0000,0x5f5f0000fffff0f0,0x5f5f4c005f5f4c00]) (IB 4 (IL [0x5f5f5f5f00000000,0x6666666666666666,0x6e6e6e6e6e6e6e6e,0x7070707070707070]) (IL [0x7474747474747474,0x7700770077007700,0x7770777077707770,0x8080808080808080,0x8080cccc8080cccc]))))) (IB 34 (IB 17 (IB 8 (IL [0x80aa80aa80aa80aa,0x80f080f080f080f0,0x88008800aa008800,0x8822882288228822,0x8888888888888888,0x8888cccc0000cccc,0x888a888a888a888a,0x88a888a888a888a8]) (IB 4 (IL [0x88aa88aa88aa88aa,0x88f888f888f888f8,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c]) (IL [0x8f888f888f888f88,0xa000a000a000a000,0xa000a000aaaaaaaa,0xa000aaaaa000aaaa,0xa0a00000a0a00000]))) (IB 8 (IL [0xa0a00000a0a0b0f0,0xa0a00000aaaa0000,0xa0a00000aaaaaaaa,0xa0a00000f0f0f0f0,0xa0a00000ffff0000,0xa0a08000a0a08000,0xa0a08000f0f0f0f0,0xa0a0a0a000000000]) (IB 4 (IL [0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaaaaaaa,0xa0a0a0a0f0f0f0f0,0xa0a0a2aaa0a0a2aa]) (IL [0xa0a0aaa0a0a0aaa0,0xa0a0aaaaa0a0aaaa,0xa0a0b0f0a0a0b0f0,0xa0a0f0f00000f0f0,0xa0a0f0f0a0a0f0f0])))) (IB 17 (IB 8 (IL [0xa0a0f0f0aaaaf0f0,0xa0a0f0f0fffff0f0,0xa0a0ffa0a0a0ffa0,0xa0a0ffff00000000,0xa0a0ffff0000f0f0,0xa0a0ffffa0a0a0a0,0xa0a0ffffa0a0f0f0,0xa0aa0000a0aa0000]) (IB 4 (IL [0xa0aaa0aaa0aaa0aa,0xa0eca0eca0eca0ec,0xa0f000f0a0f000f0,0xa0f0a0f0a0f0a0f0]) (IL [0xa0ff0000a0ff0000,0xa222a222a222a222,0xa2a2a2a2a2a2a2a2,0xa8a0a8a0a8a0a8a0,0xa8a8a8a8a8a8a8a8]))) (IB 9 (IB 4 (IL [0xaa000000aa000000,0xaa000000aaaaaaaa,0xaa008800aa008800,0xaa00aa00aa00aa00]) (IL [0xaa02aa02aa02aa02,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0])) (IB 4 (IL [0xaaaa00000000aaaa,0xaaaa0000a0a00000,0xaaaa0000aaaa0000,0xaaaa0000aaaa0a0a]) (IL [0xaaaa0000aaaaa0a0,0xaaaa0000aaaaaa00,0xaaaa0000aaaaaaaa,0xaaaa0000fafaf0f0,0xaaaa0000ffaaff00]))))))) (IB 137 (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xaaaa0000ffff0000,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa0a0aaaaaaaaa,0xaaaa8800aaaa8800,0xaaaa8800aaaaaaaa,0xaaaa8a0aaaaa8a0a,0xaaaaa000aaaaa000]) (IB 4 (IL [0xaaaaa0a0aaaaa0a0,0xaaaaa8a0aaaaa8a0,0xaaaaaaaa00000000,0xaaaaaaaaa0a0a0a0]) (IL [0xaaaaaaaaaaaa8800,0xaaaaaaaaaaaaaaaa,0xaaaaf0f0aaaaf0f0,0xaaaafafaaaaafafa,0xaaaaffff00000000]))) (IB 8 (IL [0xaaaaffffa0a0f0f0,0xaaaaffffaaaaaaaa,0xaaaaffffaaaafafa,0xaaaaffffffffaaaa,0xaaff0000aaff0000,0xaaff8800aaff8800,0xaaffa0f0aaffa0f0,0xaaffa8f0aaffa8f0]) (IB 4 (IL [0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffaaffa0f0a0f0,0xae0cae0cae0cae0c]) (IL [0xaeaeaeaeaeaeaeae,0xafaaafaaafaaafaa,0xafaf0000afaf0000,0xafafafaf00000000,0xb0b0b0b0b0b0b0b0])))) (IB 17 (IB 8 (IL [0xb3a0b3a0b3a0b3a0,0xba30ba30ba30ba30,0xbabababababababa,0xbb003300bb003300,0xbb22bb22bb22bb22,0xbb88bb88bb88bb88,0xbbaabbaabbaabbaa,0xbbeebbeebbeebbee]) (IB 4 (IL [0xc0c0c0c0c0c0c0c0,0xc0ccc0ccc0ccc0cc,0xc0eac0eac0eac0ea,0xc0f0c0f0c0f0c0f0]) (IL [0xc4c4c4c4c4c4c4c4,0xcc00cc00cc00cc00,0xcc00cc00ffffcc00,0xcc00cccc0000cccc,0xcc0ccc0ccc0ccc0c]))) (IB 8 (IL [0xccc0ccc0ccc0ccc0,0xcccccccccccccccc,0xcceecceecceeccee,0xccf0ccf0ccf0ccf0,0xccfcccfcccfcccfc,0xce00ce00ce00ce00,0xce0ace0ace0ace0a,0xcececececececece]) (IB 4 (IL [0xcf00cf00cf00cf00,0xcf0fcc00cf0fcc00,0xcfc0cfc0cfc0cfc0,0xcfcccfcccfcccfcc]) (IL [0xdcdcdcdcdcdcdcdc,0xdd00cc00ff00cc00,0xdd00dd00dd00dd00,0xdd55cc00ffffcc00,0xddccddccddccddcc]))))) (IB 34 (IB 17 (IB 8 (IL [0xddd0ddd0ddd0ddd0,0xdddcdddcdddcdddc,0xddddccccffffcccc,0xe0e0e0e0e0e0e0e0,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea,0xec00ec00ec00ec00,0xeca0cc00eca0cc00]) (IB 4 (IL [0xeca0eca0eca0eca0,0xecececececececec,0xeeaacc00eeaacc00,0xeecceecceecceecc]) (IL [0xeeeecccceeeecccc,0xeeeeeeeeeeeeeeee,0xeeffcc00eeffcc00,0xf0000000f0000000,0xf0000000ffff0000]))) (IB 8 (IL [0xf000f00000000000,0xf000f000f000f000,0xf000f000ff00ff00,0xf000faaaf000faaa,0xf000ff00f000ff00,0xf000ffff00000000,0xf000fffff000f000,0xf030f030f030f030]) (IB 4 (IL [0xf0c0f0c0f0c0f0c0,0xf0ccf0ccf0ccf0cc,0xf0f0000000000000,0xf0f000000000f0f0]) (IL [0xf0f00000f0f00000,0xf0f00000f0f0f0f0,0xf0f00000ffff0000,0xf0f000f0f0f000f0,0xf0f000f0f0f0f0f0])))) (IB 17 (IB 8 (IL [0xf0f00f0f00000000,0xf0f05050f0f05050,0xf0f05050f0f0f0f0,0xf0f05a5af0f05a5a,0xf0f0a0a0f0f0a0a0,0xf0f0a0a0ffffaaaa,0xf0f0aaaaf0f0aaaa,0xf0f0c000f0f0c000]) (IB 4 (IL [0xf0f0c000f0f0f0f0,0xf0f0f0f000000000,0xf0f0f0f0000030f0,0xf0f0f0f00000f0f0]) (IL [0xf0f0f0f05050f0f0,0xf0f0f0f0f0f0f0f0,0xf0f0f3ff00000000,0xf0f0fafaf0f0fafa,0xf0f0fff0f0f0fff0]))) (IB 9 (IB 4 (IL [0xf0f0ffff00000000,0xf0f0fffff0f0f0f0,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc]) (IL [0xf0ff0000f0ff0000,0xf200f200f200f200,0xf222f222f222f222,0xf2f2f2f2f2f2f2f2,0xf3003300f3003300])) (IB 4 (IL [0xf300f300f300f300,0xf3f0f3f0f3f0f3f0,0xf5005500f5005500,0xf5005500f500f500]) (IL [0xf500f500f500f500,0xf500ff00f500ff00,0xf5a0f5a0f5a0f5a0,0xf5a0ff00f5a0ff00,0xf5c4f5c4f5c4f5c4])))))) (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xf5f0550055005500,0xf5f05500f5f05500,0xf5f0fff0f5f0fff0,0xf5f50000f5f50000,0xf5f55555f0f00000,0xf5f5f0f0fffff0f0,0xf5f5ffff00000000,0xf7f0f7f0f7f0f7f0]) (IB 4 (IL [0xf800f800f800f800,0xf888f888f888f888,0xf8f8f8f8f8f8f8f8,0xfaaaf000faaaf000]) (IL [0xfaaafaaaf000f000,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafaaaaaf0f00000,0xfafaaaaafafaaaaa]))) (IB 8 (IL [0xfafaaaaafafafafa,0xfafaf0f0fafaf0f0,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfc0cfc0cfc0cfc0c,0xfc54fc54fc54fc54,0xfcccfcccfcccfccc,0xfcf0cc00cc00cc00]) (IB 4 (IL [0xfcf0cc00fcf0cc00,0xfcf0cc00ffffcc00,0xfcf0dc50fcf0dc50,0xfcf0fcf0fcf0fcf0]) (IL [0xfcfcfcfcfcfcfcfc,0xfdf0fdf0fdf0fdf0,0xfdf5cc00fdf5cc00,0xfefefefefefefefe,0xff000000ff000000])))) (IB 17 (IB 8 (IL [0xff000000ff000f00,0xff000000ff00aa00,0xff000000ff00ff00,0xff000000ffaaaaaa,0xff000000fff0f0f0,0xff000f0000000000,0xff000f00ff000f00,0xff00330033003300]) (IB 4 (IL [0xff003300ff003300,0xff00550055005500,0xff005500ff005500,0xff00cc00ff00cc00]) (IL [0xff00f000ff00f000,0xff00ff0000000000,0xff00ff00f000f000,0xff00ff00ff00ff00,0xff00fff00000f0f0]))) (IB 8 (IL [0xff00ffffff00ff00,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0fff00ff0fff00,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff330000ff330000,0xff88ff88ff88ff88]) (IB 4 (IL [0xffa0a0a0ffa0a0a0,0xffa0eca0ffa0eca0,0xffa0ffa0ffa0ffa0,0xffaa0f0affaa0f0a]) (IL [0xffaa5500ffaa5500,0xffaa8800ffaa8800,0xffaacc00ffaacc00,0xffaadd00ffaadd00,0xffaaeeaaffaaeeaa]))))) (IB 34 (IB 17 (IB 8 (IL [0xffaafca0ffaafca0,0xffaaff00ffaaff00,0xffaaffa0ffaaffa0,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffccffccffccffcc,0xfff00000fff00000,0xfff0f0f0fff0f0f0]) (IB 4 (IL [0xfff0ff00f0f00000,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xfffafffafffafffa]) (IL [0xfffcfffcfffcfffc,0xffff000000000000,0xffff000000ff0000,0xffff00000f0f0000,0xffff000055550000]))) (IB 8 (IL [0xffff0000aaaa0000,0xffff0000f0f00000,0xffff0000ffff0000,0xffff0000ffffaaaa,0xffff0000fffff0f0,0xffff0000ffffff00,0xffff00f0fffff0f0,0xffff00fff0f000f0]) (IB 4 (IL [0xffff0f0f00000000,0xffff5050ffff5050,0xffff5050fffff0f0,0xffff5500ffff5500]) (IL [0xffff5500ffffff00,0xffff555500000000,0xffff5555f0f05050,0xffff5555ffff0000,0xffffa000ffffa000])))) (IB 17 (IB 8 (IL [0xffffa0a0ffff0000,0xffffa0a0ffffa0a0,0xffffa0a0ffffaaaa,0xffffa0a0fffff0f0,0xffffa0f0ffffa0f0,0xffffaaaaf0f0a0a0,0xffffaaaaffff0000,0xffffaaaaffffa0a0]) (IB 4 (IL [0xffffaaaaffffaaaa,0xffffcc00fcf0cc00,0xffffcc00ffffcc00,0xffffccccffffcccc]) (IL [0xfffff000ffff0000,0xfffff000fffff000,0xfffff000ffffff00,0xfffff0f0fffff0f0,0xfffff500fffff500]))) (IB 9 (IB 4 (IL [0xfffffcf0fffffcf0,0xffffff00ffff0000,0xffffff00fffff000,0xffffff00ffffff00]) (IL [0xffffffff00000000,0xffffffff000030f0,0xffffffff0000a0a0,0xffffffff0000f0f0,0xffffffff0a0a0000])) (IB 4 (IL [0xffffffff0f0f0000,0xffffffff0f0f0c00,0xffffffff50505050,0xffffffff5050f0f0]) (IL [0xffffffff55550000,0xffffffff5f5f0000,0xffffffffa0a0f0f0,0xfffffffff0f0f0f0,0xffffffffffff0000]))))))))
def n0T:=0xacacacacacacacac
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d2:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n0B q2 (by decide +kernel)
def n1T:=0xaafcaafcaafcaafc
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n1Z : List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n1C:=(BC (C 65536 1 2 512 [0x0]))
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 1 10 6 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f3:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 2) rfl rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0x2e2e2e2e2e2e2e2e
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d2:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n2B q2 (by decide +kernel)
def n3T:=0x2c2c2c2c2c2c2c2c
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 3 5 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (J (J (V 337) (V 345)) (J (V 355) (V 564))) (V 326)) (J (V 389) (J (V 548) (J (J (V 100) (V 130)) (J (V 230) (V 287))))))
def n3d1:=F Wd 548 ((U 1024 51 [0x1855462456546]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 548 (Y n3w 564 1024 [0x1526cf6d76c7])
def n3x2:=(B n3d2)
def n3d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh4 n3B q3 (by decide +kernel)
def n4T:=0x8f808f808f808f8
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zNil))
def n4C:=(BC (C 65536 1 2 512 [0x0]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 1 6 10 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n4B q3 (by decide +kernel)
def n5T:=0x8e8e8e8e8e8e8e8e
def n5R : List Nat:=[0,1,2]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 4 4 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n5B q3 (by decide +kernel)
def n6T:=0x8282828282828282
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 2 6 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d1:=F Wd 548 ((U 256 64 [0xd14a]).take 2)
def n6x1:=(B n6d1)
def n6d2:=F Wd 548 ((U 1024 51 [0x18547cd18914647c4a]).take 7)
def n6x2:=(B n6d2)
def n6d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1 : L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n6B q3 (by decide +kernel)
def n7T:=0x808e808e808e808e
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0xaaaa,3,[3,2,1],true),(0xcccc,3,[3,2,0],true),(0xff,4,[0,1,2],false),(0xf00f,4,[0,1,2],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x2461) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))))
def n7C:=(BC (C 65536 4 2097152 24 [0xc00002000000000100000]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2,3,7,15],[0,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 4 5 11 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 326) (J (J (V 253) (J (V 209) (V 564))) (V 460))) (J (J (V 548) (V 389)) (J (V 287) (J (V 489) (J (V 74) (V 230))))))
def n7d2:=F Wd 548 ((U 512 56 [0x7a68cfd]).take 3)
def n7x2:=(B n7d2)
def n7d3:=F Wd 548 (Y n7w 564 1024 [0x7508b8fe5c6f])
def n7x3:=(B n7d3)
def n7d4:=F Wd 548 (Y n7w 564 1024 [0x2f46751fcea351d46f])
def n7x4:=(B n7d4)
def n7d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6:=by
  have f2:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 1) rfl rfl
  have q2 : L n7T 2 n7d2:=(f2 n7d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 8 170 [0x25]) (by decide +kernel))
  have e3 : 3 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 16 128 [0x78455031492]) (by decide +kernel))
  have e4 : 4 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 16 128 [0x7002020282a101014161215]) (by decide +kernel))
  exact hh4 n7B q5 (by decide +kernel)
def n8T:=0x808e8e8e808e8e8e
def n8R : List Nat:=[0,1,2,3,4]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,17,25),(4,9,25)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xaaaaaaaa,4,[3,4,2,1],true),(0xcccccccc,4,[3,4,2,0],true),(0xff,4,[0,1,2],false),(0xff00ff00,6,[0,1,2,4],false),(0xaa00aa00,3,[4,2,1],true),(0xaaaa0000,3,[3,2,1],true),(0xcc00cc00,3,[4,2,0],true),(0xcccc0000,3,[3,2,0],true)]
def n8z1 : List SliceD:=[(0xff00,4,[0,1,2],false),(0xff0000,4,[0,1,2],false)]
def n8Z : List SliceD:=(n8z0 ++ n8z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (zAppend (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x42681) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x42618) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x21461) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x12461) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x21416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x12416) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n8R n8T n8z1 from zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n5B n5L (by decide +kernel)) (zNil))))
def n8C:=(BC (C 65536 15 8388608 22 [0x60000240000400000700000c00000c802319004432008464010040000000000320040a0000080000200000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,7,9,10,11,15,17,18,19,23,31],[0,4,5,6,8,12,13,14,16,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 15 13 19 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d6:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 7:=by
  have f6:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 5) rfl rfl
  have q6 : L n8T 6 n8d6:=(f6 n8d6 (U 16 128 [0x10120e111112d21110c01525b505a59584242404047464543]) (by decide +kernel))
  exact hh4 n8B q6 (by decide +kernel)
def n9T:=0xaca0aca0aca0aca
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 1 2 512 [0x0]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 1 6 10 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n9B q3 (by decide +kernel)
def n10T:=0x28a028a028a028a
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 4 12 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n10B q3 (by decide +kernel)
def n11T:=0x80ee80ee80ee80ee
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6142) n5B n5L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 1 2 512 [0x0]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,5,6,7,15],[0,4,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 1 7 9 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d4:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n11B q4 (by decide +kernel)
def n12T:=0xbebebebebebebebe
def n12R : List Nat:=[0,1,2]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 6 2 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d1:=F Wd 548 ((U 512 56 [0x35c7d]).take 2)
def n12x1:=(B n12d1)
def n12d2:=F Wd 548 ((U 1024 51 [0x1ae5191f8918547c7d]).take 7)
def n12x2:=(B n12d2)
def n12d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 4:=by
  have f1:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 0) rfl rfl
  have q1 : L n12T 1 n12d1:=(f1 n12d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n12d1.length:=by decide +kernel
  have f2:=S n12cfg (nx:=n12x1) q1 e1 rfl
  have q2 : L n12T 2 n12d2:=(f2 n12d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 2 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n12B q3 (by decide +kernel)
def n13T:=0x8efe8efe8efe8efe
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff00,4,[0,1,2],false),(0xf00f,4,[0,1,2],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))))
def n13C:=(BC (C 65536 4 2097152 24 [0xc00002000000000100000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0]],[1,2,3,4,5,6,7,9,10,11,15],[0,8,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 4 11 5 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (J (V 360) (J (V 337) (V 430))) (J (J (V 548) (V 550)) (V 326))) (J (J (V 460) (J (J (V 355) (V 549)) (J (V 564) (V 105)))) (J (V 287) (V 389))))
def n13d2:=F Wd 548 ((U 512 56 [0x5a2a31f]).take 3)
def n13x2:=(B n13d2)
def n13d3:=F Wd 548 (Y n13w 564 1024 [0x4f4ae0cc867d])
def n13x3:=(B n13d3)
def n13d4:=F Wd 548 (Y n13w 564 1024 [0x4e7ae28f2e647e7d])
def n13x4:=(B n13d4)
def n13d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 6:=by
  have f2:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 1) rfl rfl
  have q2 : L n13T 2 n13d2:=(f2 n13d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3:=(f3 n13d3 (U 8 170 [0x25]) (by decide +kernel))
  have e3 : 3 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 16 128 [0x350048751419]) (by decide +kernel))
  have e4 : 4 = n13d4.length:=by decide +kernel
  have f5:=S n13cfg (nx:=n13x4) q4 e4 rfl
  have q5 : L n13T 5 n13d5:=(f5 n13d5 (U 16 128 [0x60020242b2010181712151]) (by decide +kernel))
  exact hh4 n13B q5 (by decide +kernel)
def n14T:=0x88f088f088f088f0
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zNil))
def n14C:=(BC (C 65536 1 2 512 [0x0]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 6 10 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n14B q3 (by decide +kernel)
def n15T:=0xacfaacfaacfaacfa
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,1,9)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[1,0,3],false),(0xff00,3,[0,1,2],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n0B n0L (by decide +kernel)) (zNil))))))
def n15C:=(BC (C 65536 5 4194304 23 [0x1000000000008000080000180000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,3,4,5,6,7,10,11,13,15],[0,2,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 5 10 6 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d3:=F Wd 548 ((U 512 56 [0xe66168d30]).take 4)
def n15x3:=(B n15d3)
def n15d4:=F Wd 548 ((U 512 56 [0x1ccc2d1a3e55]).take 5)
def n15x4:=(B n15d4)
def n15d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x89d]) (by decide +kernel))
  have e4 : 1 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0xa0888948251064b0d8492]) (by decide +kernel))
  exact hh4 n15B q5 (by decide +kernel)
def n16T:=0x88eef0ee88eef0ee
def n16R : List Nat:=[0,1,2,3,4]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,11,27)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[3,4,2,0],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[2,0,1,3],false)]
def n16z1 : List SliceD:=[(0xf0f0000,4,[0,1,3],false),(0x50505050,3,[1,3,4],false),(0xaa00aa00,3,[1,2,4],false),(0xaaaa5555,6,[1,2,0,3],false),(0x5555,3,[2,1,3],false),(0xcc00cc00,3,[0,2,4],false),(0xcccc3333,6,[0,2,1,3],false),(0x3333,3,[2,0,3],false)]
def n16z2 : List SliceD:=[(0xf0f00000,4,[0,1,3],false)]
def n16Z : List SliceD:=(n16z0 ++ (n16z1 ++ n16z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (zAppend (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x86420) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x42681) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x42618) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x8264) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n16R n16T n16z1 from zCons (mkMap (m:=0x16042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x61421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68426) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68462) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n16R n16T n16z2 from zCons (mkMap (m:=0x16142) n5B n5L (by decide +kernel)) (zNil))))
def n16C:=(IC 16 (BC (C 65536 16 16777216 21 [0x680000310020390045600000500000290068400000800000480000200000180000100000080000000000380000300000])) (BC (C 65536 13 8388608 22 [0x21006b5000008401a3800002100402200cc04019948023aa8543b00000a4010548010f80000])))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0]],[1,2,3,5,6,7,12,13,14,15,17,18,19,21,22,23,27,31],[0,4,8,9,10,11,16,20,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 29 18 14 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=(J (J (J (V 548) (J (J (J (V 41) (V 110)) (J (V 111) (V 209))) (J (J (V 341) (V 355)) (J (V 360) (V 551))))) (J (V 287) (J (J (V 451) (V 549)) (J (J (V 444) (J (V 201) (J (V 53) (V 60)))) (J (J (J (V 62) (V 100)) (J (V 213) (V 259))) (J (J (V 262) (V 327)) (J (V 468) (V 473)))))))) (J (J (V 326) (V 498)) (J (V 460) (J (V 389) (J (J (V 550) (J (J (V 553) (V 564)) (V 38))) (J (V 267) (V 482)))))))
def n16h : Code:=(J (J (J (J (V 12) (J (V 16) (V 4))) (V 9)) (J (V 29) (J (J (J (V 26) (V 10)) (J (V 22) (J (V 23) (J (J (V 21) (V 25)) (J (V 14) (V 19)))))) (V 3)))) (J (J (J (V 6) (V 11)) (V 2)) (J (J (J (V 5) (J (J (V 28) (J (J (V 24) (V 27)) (J (J (V 13) (V 17)) (J (V 18) (V 20))))) (V 8))) (V 1)) (J (J (V 15) (V 7)) (V 0)))))
def n16d3:=F Wd 548 ((U 1024 51 [0x7c9c35551f891e270d4642e2470d4647c6f]).take 14)
def n16x3:=(B n16d3)
def n16d4:=F Wd 548 (Y n16w 564 1024 [0x1bfccfbf98a0cc53e298a90394b841598adfb2fd994a6f])
def n16x4:=(B n16d4)
def n16d5:=F Wd 548 (Y n16w 564 1024 [0x1adccb56f7d6acc7bf373d9ce142fedcbe2b727c2b72bc2b7b2d5b85682b72970adca50338aee0dcad0417f7e33bcaec2acca7ed59526f])
def n16x5:=(B n16d5)
def n16d6:=F Wd 548 (Y n16w 564 1024 [0xdfdf94bd9ce7d6e1f5bd850adca7c56e56f0adcad056e5482b72a7856e50f0adca6e0dca105656f])
def n16x6:=(B n16d6)
def n16d7:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 8:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3 : 3 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 64 85 [0x25e7a088b7de5d759d]) (by decide +kernel))
  have e4 : 8 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 64 85 [0x50822cb3071cb3833422c20c22e01cb0c205d1001c61020dc05004c04a68168b8002417a41a37015d759629a05a2413103167964255975965a261660124c9e1,0x2cb7d42cb0003070002c2002142249249287249286189aa1ac98a98c000104000024069a28978000c1c000f30c1c73ce]) (by decide +kernel))
  have e5 : 19 = n16d5.length:=by decide +kernel
  have f6:=S n16cfg (nx:=n16x5) q5 e5 rfl
  have q6 : L n16T 6 n16d6:=(f6 n16d6 (Y n16h 29 128 [0x73bdaf162d5c876db9cff84cffe73c3939ff99924e4f2894d2139242721e1e493265c9102bb88431567521a245c003cad8204281007d04115a84444502280110,0x9d47639ff03c48ec7078c08ee318d42a3e84b874e017b9e4614f716dba14f7ededef5b6fffeeffe6bfff11ffcefff818f17baff85ffe6fdb66bf576c0b7a8ded,0x33d7e1180e6de474f7754eb1659e577bbbcb6ed54aa3ab757e8dedcef6e28edb3217bcdbf6cdd9bd6f6f71476d44802f74cb134f6a758b742a557ededef5b4e7,0x13d8f03c584df5eb249b3ff5686b46869b3b3ff9ed07b3a0e89ff9b09b90909090f93d5a82230473113c3c3ff9ce27199327fe646464f2994c9f569ccf4ebefe,0x7a4eefb5f7fda853a79f5fb8787fc7dd8e54bbbafde3fcb97fff2ed02b1a6b979cb1b1ceef768]) (by decide +kernel))
  have e6 : 14 = n16d6.length:=by decide +kernel
  have f7:=S n16cfg (nx:=n16x6) q6 e6 rfl
  have q7 : L n16T 7 n16d7:=(f7 n16d7 (U 64 85 [0x81e249a2925d19b2466c81889c66492738ade321882064c9265c1faa4188206be19a3]) (by decide +kernel))
  exact hh4 n16B q7 (by decide +kernel)
def n17T:=0x1a1a1a1a1a1a1a1a
def n17R : List Nat:=[0,1,2]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 3 5 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=(J (J (V 287) (J (J (V 355) (V 549)) (V 548))) (J (V 389) (J (J (V 564) (J (V 105) (V 125))) (J (J (V 307) (V 316)) (J (V 326) (V 347))))))
def n17d1:=F Wd 548 ((U 1024 51 [0x18556e244cd1f]).take 5)
def n17x1:=(B n17d1)
def n17d2:=F Wd 548 (Y n17w 564 1024 [0xa54dcc9bc8b])
def n17x2:=(B n17d2)
def n17d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f1:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 0) rfl rfl
  have q1 : L n17T 1 n17d1:=(f1 n17d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n17d1.length:=by decide +kernel
  have f2:=S n17cfg (nx:=n17x1) q1 e1 rfl
  have q2 : L n17T 2 n17d2:=(f2 n17d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh4 n17B q3 (by decide +kernel)
def n18T:=0x2ce02ce02ce02ce
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xaaaa,3,[3,2,1],true)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x2461) n0B n0L (by decide +kernel)) (zNil))
def n18C:=(BC (C 65536 1 2 512 [0x0]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 6 10 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n18B q3 (by decide +kernel)
def n19T:=0x1818181818181818
def n19R : List Nat:=[0,1,2]
def n19E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 0 2 6 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (V 389) (J (J (J (V 430) (V 550)) (J (V 564) (V 74))) (J (J (V 209) (V 355)) (J (V 549) (J (V 100) (V 103)))))) (J (J (J (J (J (V 105) (V 109)) (J (V 130) (V 230))) (J (J (V 255) (V 307)) (J (V 351) (V 400)))) (V 287)) (J (V 548) (V 326))))
def n19d2:=F Wd 548 (Y n19w 564 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n19x2:=(B n19d2)
def n19d3:=F Wd 548 (Y n19w 564 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n19x3:=(B n19d3)
def n19d4:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f2:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 1) rfl rfl
  have q2 : L n19T 2 n19d2:=(f2 n19d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n19d2.length:=by decide +kernel
  have f3:=S n19cfg (nx:=n19x2) q2 e2 rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n19B q4 (by decide +kernel)
def n20T:=0x6e6e6e6e6e6e6e6e
def n20R : List Nat:=[0,1,2]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  zNil
def n20C:=(BC [])
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 0 5 3 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20d1:=F Wd 548 ((U 512 56 [0x28cfd]).take 2)
def n20x1:=(B n20d1)
def n20d2:=F Wd 548 ((U 1024 51 [0x14647ce68914647c4a]).take 7)
def n20x2:=(B n20d2)
def n20d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 4:=by
  have f1:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 0) rfl rfl
  have q1 : L n20T 1 n20d1:=(f1 n20d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n20d1.length:=by decide +kernel
  have f2:=S n20cfg (nx:=n20x1) q1 e1 rfl
  have q2 : L n20T 2 n20d2:=(f2 n20d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n20d2.length:=by decide +kernel
  have f3:=S n20cfg (nx:=n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n20B q3 (by decide +kernel)
def n21T:=0x18b818b818b818b8
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,5,[0,1,2],false),(0x9999,4,[0,2,3],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x462) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n20B n20L (by decide +kernel)) (zNil))))))
def n21C:=(BC (C 65536 9 4194304 23 [0x19004764011180000400001900408000019002020000000000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 9 6 10 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 16 128 [0x1661655665811706606501040302]) (by decide +kernel))
  exact hh4 n21B q5 (by decide +kernel)
def n22T:=0x3e3e3e3e3e3e3e3e
def n22R : List Nat:=[0,1,2]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 0 5 3 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d1:=F Wd 548 ((U 512 56 [0x32146]).take 2)
def n22x1:=(B n22d1)
def n22d2:=F Wd 548 ((U 1024 51 [0x18558d46891855184a]).take 7)
def n22x2:=(B n22d2)
def n22d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 4:=by
  have f1:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 0) rfl rfl
  have q1 : L n22T 1 n22d1:=(f1 n22d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n22d1.length:=by decide +kernel
  have f2:=S n22cfg (nx:=n22x1) q1 e1 rfl
  have q2 : L n22T 2 n22d2:=(f2 n22d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n22d2.length:=by decide +kernel
  have f3:=S n22cfg (nx:=n22x2) q2 e2 rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n22B q3 (by decide +kernel)
def n23T:=0xefe0efe0efe0efe
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,3,[1,2,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 1 2 512 [0x0]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 1 10 6 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 4:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n23B q3 (by decide +kernel)
def n24T:=0xbcbcbcbcbcbcbcbc
def n24R : List Nat:=[0,1,2]
def n24E : List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 5 3 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d1:=F Wd 548 ((U 512 56 [0x30a7f]).take 2)
def n24x1:=(B n24d1)
def n24d2:=F Wd 548 ((U 1024 51 [0x185518d1891855187d]).take 7)
def n24x2:=(B n24d2)
def n24d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4:=by
  have f1:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 0) rfl rfl
  have q1 : L n24T 1 n24d1:=(f1 n24d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n24d1.length:=by decide +kernel
  have f2:=S n24cfg (nx:=n24x1) q1 e1 rfl
  have q2 : L n24T 2 n24d2:=(f2 n24d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n24d2.length:=by decide +kernel
  have f3:=S n24cfg (nx:=n24x2) q2 e2 rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n24B q3 (by decide +kernel)
def n25T:=0x8af28af28af28af2
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaa,5,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xaa55,4,[1,0,2],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x4261) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4624) n24B n24L (by decide +kernel)) (zNil)))))
def n25C:=(BC (C 65536 8 2097152 24 [0x80118400882004210020c00000000020000080000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,4,5,6,7,9,11,15],[0,2,3,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 8 8 8 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 8 170 [0x3eb0820821b492482250]) (by decide +kernel))
  exact hh4 n25B q5 (by decide +kernel)
def n26T:=0x82ce82ce82ce82ce
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0xaaaa,4,[3,2,1],true),(0xf0f,3,[0,1,3],false),(0xff00,4,[0,1,2],false),(0xf00f,4,[0,1,2],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x2461) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))))
def n26C:=(BC (C 65536 6 2097152 24 [0x20000180000080218401000000080000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,6,7,9,15],[0,4,5,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 6 7 9 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (V 326) (V 389)) (J (J (V 287) (J (V 564) (J (V 80) (V 253)))) (J (V 460) (J (J (V 321) (V 440)) (J (V 548) (V 549))))))
def n26d3:=F Wd 548 ((U 512 56 [0xe66168cfd]).take 4)
def n26x3:=(B n26d3)
def n26d4:=F Wd 548 (Y n26w 564 1024 [0x2ef1f8397b82d])
def n26x4:=(B n26d4)
def n26d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 6:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0xb1d4b1]) (by decide +kernel))
  have e4 : 3 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(f5 n26d5 (U 16 128 [0x4050555575068011110111101111]) (by decide +kernel))
  exact hh4 n26B q5 (by decide +kernel)
def n27T:=0x8bf28bf28bf28bf2
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,5,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xff00,3,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xaa55,4,[1,0,2],false)]
def n27z1 : List SliceD:=[(0xc3c3,4,[0,1,3],false),(0xf00f,4,[0,1,2],false)]
def n27Z : List SliceD:=(n27z0 ++ n27z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (zAppend (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6240) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x4624) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n27R n27T n27z1 from zCons (mkMap (m:=0x6442) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n6B n6L (by decide +kernel)) (zNil))))
def n27C:=(IC 16 (BC (C 65536 16 8388608 22 [0x120086440084080238a692314c8820400844802089004670000120000040000280000000000800000c0000100000])) (IC 16 (BC (C 65536 16 4194304 23 [0x2400809004524011d1002249a48890022240108a6144098513100232401101004409a88c10023e4008d10041])) (BC (C 65536 16 8388608 22 [0x14d44429a488510900a464714c68a298910533a0c0000014cc802995004802012654212004644010a48020090021]))))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[1,4,5,6,7,8,9,11,15],[0,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 48 9 7 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (V 460) (J (J (V 564) (V 550)) (J (J (J (J (J (J (V 327) (V 469)) (V 80)) (V 209)) (V 552)) (J (J (V 259) (J (V 230) (V 262))) (J (J (V 336) (V 400)) (V 213)))) (J (V 440) (V 489))))) (J (J (J (J (J (J (J (V 402) (V 314)) (J (V 329) (V 339))) (J (J (J (V 53) (V 56)) (J (V 113) (V 114))) (J (J (V 189) (V 261)) (J (V 319) (V 332))))) (J (J (V 321) (V 484)) (J (J (J (V 395) (V 464)) (V 431)) (V 439)))) (V 548)) (V 389)) (J (J (J (V 551) (J (J (J (J (V 466) (V 58)) (V 85)) (V 360)) (J (J (V 100) (V 403)) (J (V 553) (J (V 74) (V 105)))))) (V 287)) (J (J (J (J (J (J (V 107) (V 201)) (J (V 316) (V 353))) (J (J (V 406) (V 421)) (J (V 424) (V 434)))) (J (J (J (V 463) (J (V 61) (V 72))) (J (J (V 102) (V 115)) (J (V 120) (V 211)))) (V 110))) (V 549)) (V 326)))))
def n27h : Code:=(J (J (V 48) (J (V 3) (V 4))) (J (J (J (J (J (J (J (J (J (J (V 17) (V 22)) (J (V 36) (V 38))) (J (J (V 41) (V 44)) (J (V 45) (V 47)))) (V 20)) (V 8)) (J (J (V 28) (J (V 15) (V 30))) (V 34))) (J (J (V 13) (J (V 18) (V 35))) (J (J (J (V 26) (J (V 16) (V 25))) (V 10)) (J (J (J (V 27) (V 46)) (V 21)) (V 7))))) (J (V 5) (J (V 6) (J (J (J (V 9) (V 24)) (J (V 31) (V 32))) (J (J (J (V 11) (V 23)) (J (V 29) (V 40))) (J (J (J (V 12) (V 14)) (J (V 19) (V 33))) (J (J (V 37) (V 39)) (J (V 42) (V 43))))))))) (V 0)) (J (V 2) (V 1))))
def n27d3:=F Wd 548 (Y n27w 564 1024 [0x89f8fdcf87769f0ee9e7d6371a7ceb83c9605a791d753c953b2b9606e5ed729a05a192a7057b4f5b3c987b03c8eb29e7d636672ec1bb8eed13])
def n27x3:=(B n27d3)
def n27d4_0:=F Wd 548 (Y n27w 564 1024 [0xc9c7ede725b8d93c9c7ec4729f3beef6f3defdc9a4f251c7707e8711bb97fb5c75c6b8ebcf71d6671392f8688f7eee581ab4ee8bdb3c864e2301bf773ec0e21,0x25fb160a4bf62b9496c3834d31984f7eee5fd6b97fb5efdc1e4e4bf6299497ec52292fd8a2525c1a29b517c345035031fbb97b5cb6a1b96068bdb3c3497ec4f2,0x975ae5fb0defd986e5b69ee5bd0e791d6c6c293ecb01e4bf635148c7fbf9c97ec68292fd94f3e1d471a388cb119663006d99c97ec5f292fd148ddcb79c5929])
def n27d4_1:=F Wd 548 (Y n27w 564 1024 [0x6e3497ecca291d6bd7ee0f23ad990525fb2fca68dfb30c97ec89292fd8ea525fba9e4b7a19f0ebb96e32864b63814f87504c651c65b0c630ad3b057e8a9c95e7,0x1f410a4a834711cc6601bf45510acb49c7ecfe292fd9f05271fb5692fd9b2525fb358a475bf8196768b4fee5f70f692a0d9a853e2ff4f3e1d471c6588cb3b4541,0x954a2a2a905f7f0e514afe1d471c65b5a2e1e8aaf9514da8a83427988f47ea7e46e5f4f8ae5c3d031f43dcbe9a95cbe9a15cbe9715c969feb497c8d86475])
def n27d4_2:=F Wd 548 (Y n27w 564 1024 [0x96231a4218d190c6888633443f11c6598fc02318f218c715a2ae0547118c7196632d8613b4e8aaf15155c2a2ab4545558aad3c1af06d5e14f2af0a695154b2fb,0x259dfb97dc30323ae0dfc3abc71af1c7a1cd815787e07e70ce3634398f5e28f4372431b121fa6])
def n27d4:=(n27d4_0 ++ (n27d4_1 ++ n27d4_2))
def n27x4:=(I 64 (B n27d4_0) (I 64 (B n27d4_1) (B n27d4_2)))
def n27d5_0:=F Wd 548 (Y n27w 564 1024 [0xa4f23be8be46ee5fb2d72fdc6b97ef3dcbf6671392d3fbb97ecb5cbf6ad72de7b97ee4ee5fb79c864751969fd17c8d17d0f772fde7b97efe772fdc9dcbf70c21,0x345f4f4aee5fb2d72fd9ee572fdc6b97ef3dcbf667273e2fddcbf65ae5bcf72d99dcbf7270d3e73a24c3afd17c8ddcbf79ee5fb93b97ee19e725fbc9e49875fb,0x97dc3772fd96b97ed5ae5fa2fdf6b96e36793ec0f3e3eee5fb2df391d6bc51969fd148ddcb79cce68b997ec5929f03f39d173261d46536fa2f91])
def n27d5_1:=F Wd 548 (Y n27w 564 1024 [0x8cb4fe8be468be87b2d23afd9fe5344bf45f236ad25f35ca4bfda475af1465a7f71a4bf70792fd9864bf63b94f9ccbf6a192fc0de8831d6bce64c59d1969fde7,0xd512ade55e0744b4e8b87a2abe545c1a29b5154d2a2f868a8345037dfc5f514ae5510af4418eb5e28cb4fc8dcf8bf68414d12fda0e525fd692fd867ce7449875,0x2139a63309c1f9cc70ce2338e3261d62318e328e308e32cc6008cb618c610c18d])
def n27d5_2:=F Wd 548 ((U 1024 51 [0x73185526257a5cc6e226731b7899eb8a1e98a1e48a1e38a1d88a1d58a1d3731855191f]).take 28)
def n27d5:=(n27d5_0 ++ (n27d5_1 ++ n27d5_2))
def n27x5:=(I 64 (B n27d5_0) (I 64 (B n27d5_1) (B n27d5_2)))
def n27d6:=F Wd 548 (Y n27w 564 1024 [0x3e9a8831d68b4fee5f2372fa1ee4bf65a4bf6ad25fb8d25fbcf25fbf9c97ecce4bf72725fb8692fdbce4bf71392fdc864bf621])
def n27x6:=(B n27d6)
def n27d7:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 8:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 32 102 [0x1b]) (by decide +kernel))
  have e3 : 18 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4:=(A (f4 n27d4_0 (U 128 73 [0x408019182e60b800059900164498102080824490092240409244f021c0d0400518703410c04084080420006c408350c1101062183b62cca0306d9cb51ae1122,0x11a8d081000d6c0c3827835c390428034020c0b3]) (by decide +kernel)) (A (f4 n27d4_1 (U 128 73 [0x104d41062e4c017080008461000a280880a202051017e01f3d7c0058502f40bd000408a021068102ec1040615bba7e14204020408151002040804081080418d,0x202014017609a020c09401826cd810c18901]) (by decide +kernel)) (f4 n27d4_2 (U 64 85 [0x71080186182186cbe186000046000180001082102]) (by decide +kernel))))
  have e4 : 169 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5 : L n27T 5 n27d5:=(A (f5 n27d5_0 (Y n27h 48 256 [0x74292f499b1a14076a661a9fe721bc23b67a1acca868af06c6a6e24ac8a64ab1ca3fd7e89806461c387682e807a88c4578fd7149f9a0f97384c4cd28a965ca06,0x1f90577cd039659390f06ce03a3547a43b5b6d9e0d9b4c571365c77ce9526449dc9d0cf8b0824dd206c7232cec18dedc417b0e03d35e93f329f1a17c4e0b949,0xe4ac43f57a558dfeded10212121a429481b558148a4fbd3e1da4b2aa78e4a2149a985e9acb3d0cc83e11ff4bf4a7f3f3201bfc4077ef5d777f64b64a76fd04,0x1a9359912b654cd1bfd7dac1ef6598ed20b846f704daa28a8d9625c495674b6b69228a308e28edf91ad8550a8a70a2ddabe5fea8a8da9a32ac7cba54a4ecb0c,0x7f23ff7537ee65ffa7ffd6c7b2d8b87ffe7fcbd9feff69295b3cf366cc79bbe33cdbdaff578a51f8cdfeea97d997b2d9b4e3eeb37ef96ca4bf16b4525485710c,0x5b6db6db6db76d90ec47aa36db397a4af3e7ec21c0c87a39b14fb1ff58efffdffeff5904ab53ef7da1723ba1fc03ff6b18c45b8c0db037681aa2c0db048dfd80,0x1f7ff84459ae11bd26fbdb4712f497e78e667fd18fc8e1f1678d3fe983f91f7c1e923048c1daba1fda86428448a48c1ae05b6bf9301fcb496dadb]) (by decide +kernel)) (A (f5 n27d5_1 (Y n27h 48 256 [0x3f9a9ff473f8298fd73ec1ff507fcb67e45ffbfe806ff9c8ec7bc8defffdffe3cb1ffeeec570cb8e373bff7fb7bf847fd2fd29fefeff8d360342f7763f7c60b9,0x1b026798587125dc71a91025b6084a0a506db5b38a3bfd492d07b6da3f0936db79dfea59376b77e6fcb6def7fabc52b7792b2e24dcee907ef05fbbf847fd2fd29,0x5fcfdbf19c916a0aee06db7c8790f6df6924db643f90a9876471187c3f0f4930c79f0a4b0a4961ff0a190c1d1105b6239b1fec6c473045802b7fbc1620498336,0xdab1de9ee40f6491fd2a86d3837976b6db56c924adb5ecdb8da6c6db5b26db492d863b2f29362fa7e9e69eae525de0d25b493040a4da92f4d49b42356c3ffa7d,0x1fbd31df7fa7f538ff087def4f3bdd2cfff8af7f5d7fd6d5a77a83d9ddab6eb7c076951b6edb765c33d1aff6e81d8f0ac2dfda8addae0606c6d19b560f63d428c,0x7db9df7ea0effbfae8f4b43f6ce58ff4e358fbd495d59b33eefae9dfa7134ffa7f43e7b7623fdb6f588ff6fef7c5257debce9ecdce987ff315efefbffafbdefb,0x1494be5676bf160ba3f732a8efbfd429d7529f33e5eef6d9c8befb6a5253d9edb7bea514078a69a4b457eba6cce79ea31e98c072f1f74f513bf527a13fbfaebe,0xa61218ff678eff7c764b37825eface668f34933b6307c6616ba17df6d7da492670cf1c966c521efa9279ddab3767fdf7fa5253010a5ace09f610edefb31258f1,0xa18afbdd923f5fdf207aa77efffbe9fd7bf6c8196750bd2dfbdb6d4a4a9ca213992188bf7c81e98ff7eacffb4febc39fb2ce89a064959d738afffbd1e479f149,0x7f59367ae44efbeaea6ff65b5d76c9314c765d376ac6df779edada9d9697364ecd54cee6fbdd752996cf3d96]) (by decide +kernel)) (f5 n27d5_2 (Y n27h 48 256 [0xa1139942b196dbf75d3ff93fadb3db3fbd7aa2765f2e9fbfffdd3fad9fcf3fbdd5d4ecb00ed9ecf3fbd7132d965b2d1b35736fbdd76d57cb2fdecf3fbdfd3b2,0xbd9fde98efb9c76991b6e71fe286d9b750aca09a26819e3c96b4aec560db211032cea19c5b6db6ce4c89ccc139]) (by decide +kernel))))
  have e5 : 138 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6 : L n27T 6 n27d6:=(f6 n27d6 (Y n27h 48 256 [0x5bc94b6f1c9b1e8745b75b6dabcec782f2702f2765b6da173b75015eb6c58adb929b6e3136360ccd8d4320c0370d0f149649249292492b34b4f89ea969415c92,0x6d4db52069a3490e04c12868e258d29249a6936949254824ab449252a9296154db65b79b3f36421b6863631d9046db189f031402d479b72456deb92546de8a13,0x56469c2d8f44c4d1571a41a2f454cd1551b76a2f8bc55811866605a2b29584e8a745329c3521a816db5d76b6a130142a2347142ea796db445b6b8b6d596b6d5,0x1aeb7dbcc4c8cc59c6dbbfd971bf6037db7563f0026df4a5b7d4c3e19464188f7b197a79598f52924924aaabdb3225ebc4bb4bd089f4af6d65b5f1786d5039174,0x55b6d55ecb6d896d76da52bb6d56aa07e398e01d16ba9edea05743d8266416e20a4905b4ac47ed45b6b6f118f46388fda0ea77f1360d627a52ec415db6d037ef,0x167144872104924a4924a4924a4949a4a984d5494d8aa4936db68764110236da4936db4d249e86dd90db6dd6dcd0db4daa8803e8f83516db6dafc5a924a4924a,0x6db640b5c8b5a476db6e5516bb6db89a971852e2945c604ac65b6daaa6dadb76dadb6eb791b76636db75b3f2681f9841b6edb5b4d2db57104892186e0f088214,0xfbe40adf7ed758e4dc1cc3891cae9ea0c6960e5d663f7e2b6dce8dae0db6dc03d2708e1b6dbaea46dae4d85cc30db6da696dae5905cbe0b22111e4716db225,0x1ca34dced1234d372f72ca6e5f4b7300c23f6c773c2e9b4e0ea391dd4f74896fbea742ba7a8c343b441a14c343045fea31d14442d8f50538b6218ee0ac1db5d0,0x5bcbe2e0bc2f8bc3d3a36ee3c175b1ac98e66d1e340d48b82b069dcac9]) (by decide +kernel))
  have e6 : 18 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7 : L n27T 7 n27d7:=(f7 n27d7 (U 128 73 [0x6aca0be70c603d6ed1fbc0ac02bb0acc2ba0ad82b9]) (by decide +kernel))
  exact hh4 n27B q7 (by decide +kernel)
def n28T:=0x88fe88fe88fe88fe
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6042) n5B n5L (by decide +kernel)) (zNil))
def n28C:=(BC (C 65536 1 2 512 [0x0]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,4,5,6,7,11,15],[0,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 1 9 7 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d4:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n28B q4 (by decide +kernel)
def n29T:=0x800e800e800e800e
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xcccc,4,[2,3,0],true),(0xa5a5,4,[1,0,3],false),(0xaa55,4,[1,0,2],false),(0xc3c3,4,[0,1,3],false),(0xf00f,4,[0,1,2],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x4261) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x4216) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4624) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))))))
def n29C:=(BC (C 65536 11 4194304 23 [0x2000002401001004460000010042098919000000401028000020000000000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[2],[0],[0,2]],[1,2,3,15],[0,4,5,6,7,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 11 4 12 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (J (J (J (J (J (V 324) (V 366)) (J (V 395) (V 421))) (V 550)) (V 489)) (J (J (J (J (V 424) (V 552)) (V 53)) (V 230)) (J (J (V 58) (V 209)) (J (V 253) (J (V 564) (V 56)))))) (J (V 548) (V 287))) (J (J (V 389) (J (J (V 549) (J (V 551) (J (V 78) (V 218)))) (J (J (J (V 252) (V 360)) (J (J (V 85) (V 101)) (J (V 107) (V 199)))) (J (J (J (V 203) (V 205)) (J (V 206) (V 247))) (J (J (V 264) (V 316)) (J (V 317) (V 321))))))) (J (V 460) (V 326))))
def n29d2:=F Wd 548 ((U 512 56 [0x7a68cfc]).take 3)
def n29x2:=(B n29d2)
def n29d3:=F Wd 548 (Y n29w 564 1024 [0x61f7133c6a6035147dd53f97533e7547cd53ee188bee2c7a14d9f24])
def n29x3:=(B n29d3)
def n29d4:=F Wd 548 (Y n29w 564 1024 [0x2f02ad018330210ac44666fc99f8f533cacfce267959fb7543f07ef75133f754cfc3a99fbb533f36a67ead4cfcd53fa86283e07fee2b3e8567d853f1694fdf24,0x30d56115])
def n29x4:=(B n29d4)
def n29d5:=F Wd 548 (Y n29w 564 1024 [0x30cc199bf267ea267eb133f1899fa4])
def n29x5:=(B n29d5)
def n29d6:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7:=by
  have f2:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 1) rfl rfl
  have q2 : L n29T 2 n29d2:=(f2 n29d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 16 128 [0xb5d0]) (by decide +kernel))
  have e3 : 11 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 64 85 [0x820820829683d20823950828f43120c048319c08004109b0083ea05300c082d8804c2422c104d02f2c0]) (by decide +kernel))
  have e4 : 28 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (U 128 73 [0x200000621e0322a1121600000010408102c1254114c08f82dfb810202041026ed81020000102184058f0000007003800d0002d04460b8f00e040810e1c007,0x2040810242f10011406b48db928800800f106ab0c820485e20040810203280cf004801722671981c000040000480d00a097000338102580048a070811a01480,0x2]) (by decide +kernel))
  have e5 : 6 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (U 64 85 [0x48c40f05706005d05a00b01401100e00100d]) (by decide +kernel))
  exact hh4 n29B q6 (by decide +kernel)
def n30T:=0x808eff0e808eff0e
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,7,23)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,6,[4,3,2,1],true),(0x33333333,4,[0,3,2,4],false),(0xcccccccc,6,[4,3,2,0],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,5,[0,1,4,2],false),(0xffff0000,6,[0,1,2,3],false)]
def n30z1 : List SliceD:=[(0x22222222,3,[4,2,3],true),(0x44444444,3,[4,2,3],true),(0x88888888,5,[3,4,2],true),(0xa5a5a5a5,6,[1,0,3,4],false),(0x5050505,3,[1,3,4],false),(0xa0a0a0a0,3,[1,3,4],false),(0xaa55aa55,6,[1,0,2,4],false),(0xaaaa5555,8,[1,2,3,0],false)]
def n30z2 : List SliceD:=[(0xaaaa0000,3,[3,2,1],true),(0xc3c3c3c3,6,[0,1,3,4],false),(0x3030303,3,[0,3,4],false),(0xc0c0c0c0,3,[0,3,4],false),(0xcccc3333,8,[0,2,3,1],false),(0xf00ff00f,6,[0,1,2,4],false),(0xf0f00f0f,5,[0,1,3,2],false),(0xff0000ff,7,[0,1,2,3],false)]
def n30z3 : List SliceD:=[(0xff0000,4,[0,1,2],false)]
def n30Z : List SliceD:=((n30z0 ++ n30z1) ++ (n30z2 ++ n30z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (zAppend (zAppend (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x84620) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x24681) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x24618) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n7B n7L (by decide +kernel)) (zNil))))))))) (show hh0 n30R n30T n30z1 from zCons (mkMap (m:=0x26401) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x26410) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42611) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64121) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n27B n27L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n30R n30T n30z2 from zCons (mkMap (m:=0x12461) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64112) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86842) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x88642) n29B n29L (by decide +kernel)) (zNil))))))))) (show hh0 n30R n30T n30z3 from zCons (mkMap (m:=0x10642) n5B n5L (by decide +kernel)) (zNil))))
def n30C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0x580000500000380000a80000790045180000c00000080000800000300000480000200000280000100000400000000000])) (IC 16 (BC (C 65536 16 16777216 21 [0x7a64680900477a67463a69409800007a64459000007a676b600000190068790067790064b800003a8d40510041680000])) (BC (C 65536 16 16777216 21 [0xb900427a68677a8e461900207a64463a69427a4567390042ba8d427100647a8967510043ba82463a8246b90040390040])))) (IC 16 (BC (C 65536 16 16777216 21 [0x310068a26745a264457a6745b90068390069a10045880000090044a000007800007a8e44b9006279006b700000b9006b])) (IC 16 (BC (C 65536 16 16777216 21 [0xb00000510046a26768a264687a67680a8640190040a10067a10064090040510042190047b9006331006ba90068b90069])) (BC (C 65536 5 16777216 21 [0xa10068a1006b790068090020510020])))))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[0]],[1,2,3,8,9,10,11,12,13,14,15,17,18,19,23,31],[0,4,5,6,7,16,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 85 16 16 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (J (J (J (V 550) (J (J (V 564) (V 360)) (V 90))) (V 489)) (J (J (J (J (V 463) (V 485)) (J (V 488) (J (V 41) (V 45)))) (J (J (J (V 60) (V 78)) (J (V 85) (V 86))) (J (J (V 107) (V 247)) (J (V 259) (V 261))))) (J (J (J (J (V 264) (V 366)) (J (V 395) (V 424))) (J (J (V 465) (V 472)) (J (V 486) (V 533)))) (V 551)))) (J (V 326) (V 389))) (J (J (J (J (J (V 230) (V 253)) (J (J (J (V 553) (V 554)) (V 53)) (V 371))) (J (J (V 444) (V 549)) (J (V 552) (J (V 58) (V 74))))) (V 460)) (J (J (V 548) (V 287)) (V 498))))
def n30h : Code:=(J (J (J (V 4) (V 0)) (J (J (J (J (J (J (J (J (V 82) (V 83)) (V 11)) (V 59)) (J (J (V 17) (V 21)) (J (V 26) (V 31)))) (J (J (J (V 36) (V 70)) (J (V 79) (J (V 84) (V 18)))) (V 7))) (V 8)) (V 85)) (V 6))) (J (J (V 3) (J (J (V 25) (J (V 10) (V 1))) (V 23))) (J (J (J (J (J (V 15) (V 58)) (J (J (J (V 20) (V 40)) (J (V 44) (V 81))) (J (J (J (V 28) (V 32)) (J (V 34) (V 42))) (J (J (V 49) (V 50)) (J (V 56) (V 66)))))) (J (J (J (J (J (V 68) (V 71)) (J (V 73) (J (V 22) (V 24)))) (J (J (J (V 29) (V 33)) (J (V 35) (V 37))) (J (J (V 38) (V 39)) (J (V 41) (V 43))))) (J (J (J (J (V 45) (V 46)) (J (V 47) (V 48))) (J (J (V 51) (V 52)) (J (V 53) (V 54)))) (J (J (J (V 55) (V 57)) (J (V 60) (V 61))) (J (J (V 62) (V 64)) (J (V 65) (V 67)))))) (J (V 13) (V 19)))) (J (J (V 2) (V 27)) (V 5))) (J (V 9) (J (J (J (J (J (J (J (V 69) (V 72)) (J (V 74) (V 75))) (J (J (V 76) (V 77)) (J (V 78) (V 80)))) (V 30)) (V 14)) (J (V 12) (V 63))) (V 16))))))
def n30d4:=F Wd 548 ((U 1024 51 [0x2157c9e9518fd891f27a5463f429]).take 11)
def n30x4:=(B n30d4)
def n30d5:=F Wd 548 (Y n30w 564 1024 [0x7842702225c559f8a0f49ca13f542e4fc540d1])
def n30x5:=(B n30d5)
def n30d6:=F Wd 548 (Y n30w 564 1024 [0x379e9395827ee56687e2f3965dcbb15781fdcfb157a87ee57287e2f3d272bf27ee56287ee2ae9f55834facfb95e14faafcb93f172ba7dc81a7dcaf0a27172be4,0x7b633e462233eb19e12f3dcce7a9981e2f3a467c08f4959a4ec41ee8c078d4159fb95861fb95fa1fb9427ee54fb95da1f8])
def n30x6:=(B n30d6)
def n30d7:=F Wd 548 (Y n30w 564 1024 [0xf8bcf49c0f7620f750567ee56e87ee5609fb95e07ee56a87ee57e4fdcadc9fb95d1])
def n30x7:=(B n30d7)
def n30d8:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 9:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 128 73 [0x4c1df897e0c1d5ac0cb97060c183]) (by decide +kernel))
  have e5 : 6 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6 : L n30T 6 n30d6:=(f6 n30d6 (Y n30h 85 128 [0x1006c52eee2c44bb82f1fa5df27bb6e5177740275d75d775ca9ca55a943179dab5bdf139a49b373f24326e4d2491954e17249f8cd64d66bf93f3fe65dddcbd6ff,0x1d8ce9d7ee4cea4feb611c4938937aab24fce98a7c27d6ab40a72ed28dc6051a1c11810016365c1acdfbdc6001468031070060363f4a24c6001468f8d401a8030,0x1738927126b3f2e4e241000de41c0b870e57282943ebe8dd05d41fbb6d86d862ed8bb76da03870002940dd1bf787861cafafb9e6826e3cc534d60861737242763,0x7f3619b9b9bffcfcfcfcd866e6e7e7e7e6b0430b9b927fe318c606baea4eb56bf5ffec2ffffbe42247e7df85f9f8e302e2cbd0e310c082cb2c12e0d66224bb97,0x1fc10c2e6e49bdc7c91e26e7d398a6b23e086173724526b1ac75e8e9d35ab6c51dd97b2f65ecbd964bd66b359acd6185cd66db1d3a76e3bb7dbef6f6c9dfcfcfc,0xe70002940dd0f050c87d0f7c143820e21e7037efdfbcefde77efdf0477f3df05f1bd0f21f83f8417e5318810a82cb2cb0592c4d6124075e401bdcfc337f9f9ac,0x765ecb1108a3f49eb359247838f111d3a41d3a764d964b3a21921d3a748d326cb25ff488718619fd7c4f8acd437defbc025df67878e9ed35a6c2870403810e18,0xe704e25c9276cb259af5861f9738a1c3d0cd9a2ee5cbd38774c936689de6b26b35fc9f9ffdf17ffcf9ffa2e8a42080365ecbf90b59ac939e2c5cec9daa908209,0x48279b9]) (by decide +kernel))
  have e6 : 40 = n30d6.length:=by decide +kernel
  have f7:=S n30cfg (nx:=n30x6) q6 e6 rfl
  have q7 : L n30T 7 n30d7:=(f7 n30d7 (Y n30h 85 256 [0x15fb095a2aa152af0db5b212d5e1f3e56ad7ddab15bb7dcfdcfdedcfdeca51ee39a5a52d25b355ea4b7373e7338de3b9c725294c56838ed5abe4fdab15dcf9b4,0x5e3c8c1cc0c1c78a07a4a4652a783dab15541ec1c9038f9f2dd2d5075da197e5ebf004cae5c504ca2068a584a11fafbb63f42cd6eae502ec7ef35ee1dd78812f,0x49ffebf80f7d8bec76d02c64ea4ab578aaaeaf16ba6aadfc652dfc529c8e46bf474e959ad60a3bb91ee7ee7ee7ee7933f65f9fa14fcfc94b6441c96e6e7c1183,0x59a8bd6f5b3adfaab7ac9afeff67f56afbfc9ffebfb0f66c94cf3f33cd96b177309d6a956b78c88ff232f833b67d8b97cbf63b56f5bd7abd5935fdfeffdfdf,0x66368af8f8fae5069af8d9765d976513ffb9e3f3f3eaf525f9200e4a5bb62725b942fbc7f88e6faf8f35fd25213f6ac5773e481c77775128944e5929995ba5aa,0xe0e572e2e2829461134554b83ebeedda37460c35b2dc0ba34f76d9f5f76eddbedf7b7b73f7af1e6da696d9b37371f68fb4db47d6e8ef5ba4fde8aef496924e63,0x59bbaed075a73a0cd9299b1d662a75e39f374a72ac1dc226572b9513282942a2079552c26245afafb22d1ba24285b2d1182ec8b76d9c38db0cdf59f60fb0db2f,0x4b4d7ff5fc85b6cfb3edb6777771a7db6d97ab3e56d9dddda27db6da02caed9470f4a390a7777009f6db6b8f4b6da35fad1b4568d47a3e1eecdddc69d9299b87,0x3ccb3755a773cf9bd53dd3c3d0df2f5ebd9a8b975a73ad8e2bd7e6fad5bd734d5ade32a996aaeb80aaf571144c8d57f7fc0a5f06645babff58afefb051]) (by decide +kernel))
  have e7 : 11 = n30d7.length:=by decide +kernel
  have f8:=S n30cfg (nx:=n30x7) q7 e7 rfl
  have q8 : L n30T 8 n30d8:=(f8 n30d8 (U 128 73 [0x26346deb2346ddb15afdc1434536158056615885651034435115445b115c45a102840e]) (by decide +kernel))
  exact hh4 n30B q8 (by decide +kernel)
def n31T:=0x2fe02fe02fe02fe
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 1 2 512 [0x0]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 1 8 8 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 4:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n31B q3 (by decide +kernel)
def n32T:=0x2aea2aea2aea2aea
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zNil))
def n32C:=(BC (C 65536 1 2 512 [0x0]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 1 8 8 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 4:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n32B q3 (by decide +kernel)
def n33T:=0x2accea002accea
def n33R : List Nat:=[0,1,2,3,4]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,6,22)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x86412) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n32B n32L (by decide +kernel)) (zNil)))))
def n33C:=(BC (C 65536 4 2097152 24 [0x400004000000000180000]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,3,5,6,7,10,11,14,15,17,19,21],[0,2,4,8,9,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 4 12 20 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33d5:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 6:=by
  have f5:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 4) rfl rfl
  have q5 : L n33T 5 n33d5:=(f5 n33d5 (U 4 256 [0xe550]) (by decide +kernel))
  exact hh4 n33B q5 (by decide +kernel)
def n34T:=0x2828282828282828
def n34R : List Nat:=[0,1,2]
def n34E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  zNil
def n34C:=(BC [])
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 0 2 6 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d1:=F Wd 548 ((U 1024 51 [0xe6346241904a]).take 5)
def n34x1:=(B n34d1)
def n34d2:=F Wd 548 ((U 1024 51 [0x18547cd18914647c4a]).take 7)
def n34x2:=(B n34d2)
def n34d3:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 4:=by
  have f1:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 0) rfl rfl
  have q1 : L n34T 1 n34d1:=(f1 n34d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n34d1.length:=by decide +kernel
  have f2:=S n34cfg (nx:=n34x1) q1 e1 rfl
  have q2 : L n34T 2 n34d2:=(f2 n34d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n34d2.length:=by decide +kernel
  have f3:=S n34cfg (nx:=n34x2) q2 e2 rfl
  have q3 : L n34T 3 n34d3:=(f3 n34d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n34B q3 (by decide +kernel)
def n35T:=0x8a808a808a808a8
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  zNil
def n35C:=(BC [])
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 0 4 12 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35d3:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 4:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n35B q3 (by decide +kernel)
def n36T:=0x380038003800380
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0xaaaa,5,[1,2,3],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x6421) n19B n19L (by decide +kernel)) (zNil))
def n36C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 13 3 13 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 16 128 [0xcba987654321000000000000000000]) (by decide +kernel))
  exact hh4 n36B q5 (by decide +kernel)
def n37T:=0x2cec2cec2cec2cec
def n37R : List Nat:=[0,1,2,3]
def n37E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x6421) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zNil)))
def n37C:=(BC (C 65536 4 1048576 25 [0x10042100408000000000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 4 8 8 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37d4:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 5:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 4 256 [0x5e50]) (by decide +kernel))
  exact hh4 n37B q4 (by decide +kernel)
def n38T:=0x9e9e9e9e9e9e9e9e
def n38R : List Nat:=[0,1,2]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  zNil
def n38C:=(BC [])
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[],[0]],[1,2,3,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 0 5 3 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (J (J (J (J (V 70) (V 84)) (J (V 197) (V 203))) (J (J (V 215) (V 255)) (J (V 320) (V 400)))) (J (J (J (V 440) (J (V 73) (V 97))) (J (J (V 98) (V 103)) (J (V 109) (V 116)))) (J (J (J (V 125) (V 127)) (J (V 188) (V 198))) (J (J (V 216) (V 307)) (J (V 310) (V 316)))))) (J (J (V 430) (V 551)) (J (J (J (J (V 345) (V 347)) (J (V 443) (V 564))) (V 105)) (J (V 230) (V 332))))) (J (V 287) (V 548))) (J (J (J (J (J (V 130) (V 421)) (J (J (V 74) (V 100)) (J (V 118) (V 253)))) (V 550)) (V 326)) (J (J (V 549) (J (J (V 209) (J (V 199) (V 303))) (V 355))) (V 389))))
def n38d1:=F Wd 548 ((U 1024 51 [0x16331e24614c6891a5316243f4768911f1d2244bc69]).take 17)
def n38x1:=(B n38d1)
def n38d2:=F Wd 548 (Y n38w 564 1024 [0x493fc3867d589686f78efe1f0ae6fb21a19fb2f7de0de767b9a8f65abdf67d1f2d06f3531de6ceb3d68d1c1ec134c6cd559f98a3959035583f26cb0048ea080])
def n38x2:=(B n38d2)
def n38d3:=F Wd 548 (Y n38w 564 1024 [0x19869ea2f7ab06f4a8ea2d5ef534611e7ee494f66fc23a81b37aaa37dcfa8fd70fd2cfd04fa18a3bd451bd591bd5037f2494f67b047eb87e966a048ef5246f500,0x3fc310498653284a434e1e7ee7c64f0ca7ebc1fb707eeb5bd5437a7eae389e7ee9929ea737a886fb3fb])
def n38x3:=(B n38d3)
def n38d4:=F Wd 548 (Y n38w 564 1024 [0x49e7eeadea737a8bdeab37aa8ef511])
def n38x4:=(B n38d4)
def n38d5:=F Wd 548 ((U 512 56 [0x6168d1f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6:=by
  have f1:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 0) rfl rfl
  have q1 : L n38T 1 n38d1:=(f1 n38d1 (U 2 512 []) (by decide +kernel))
  have e1 : 6 = n38d1.length:=by decide +kernel
  have f2:=S n38cfg (nx:=n38x1) q1 e1 rfl
  have q2 : L n38T 2 n38d2:=(f2 n38d2 (U 16 128 [0x66767553554530065540866867]) (by decide +kernel))
  have e2 : 37 = n38d2.length:=by decide +kernel
  have f3:=S n38cfg (nx:=n38x2) q2 e2 rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 128 73 [0x192a616072eecb14581d12742144a338953a7422452f2aae2213418e9f0e690802415523900d2443c090a405111814608f2166d408062c01ad08c9a22887c023,0xc59b24879145407ce9a168113532d179c2a8cb98286cc93225891b2a68aa2]) (by decide +kernel))
  have e3 : 56 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 128 73 [0x4e9b2c6673c1c2c71e8aca13874d816ac901e931c88f76f1d192a50bc63170aeb328c5ad18388451a487e400c4630247c783080840566230e00c01be31205205,0x80e69c34c45db519d444274a2c5345c62f12234134a9328922b2866854e94826]) (by decide +kernel))
  have e4 : 7 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n38B q5 (by decide +kernel)
def n39T:=0x82fe82fe82fe82fe
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xaaaa,4,[3,1,2],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff00,4,[0,1,2],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xaa55,6,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n39z1 : List SliceD:=[(0xf00f,4,[0,1,2],false)]
def n39Z : List SliceD:=(n39z0 ++ n39z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (zAppend (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x2641) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n39R n39T n39z1 from zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))
def n39C:=(BC (C 65536 9 8388608 22 [0x400000700000c40084c000028000020000080000000000080000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,3,4,5,6,7,9,15],[0,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 9 9 7 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 6:=by
  have f5:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 4) rfl rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (U 16 128 [0x835370503060555534130210]) (by decide +kernel))
  exact hh4 n39B q5 (by decide +kernel)
def n40T:=0x80fe80fe80fe80fe
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xaa55,4,[1,2,0],false),(0xc3c3,4,[0,1,3],false),(0xcc33,4,[0,2,1],false),(0xf00f,4,[0,1,2],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil)))))))
def n40C:=(BC (C 65536 6 4194304 23 [0xa00002000006000010000020000000000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[],[1],[0],[0,1],[1,0,1]],[1,2,3,4,5,6,7,15],[0,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 6 8 8 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (V 389) (V 460)) (J (J (V 287) (V 326)) (J (J (V 548) (J (V 209) (V 259))) (J (J (V 355) (V 482)) (J (V 550) (V 564))))))
def n40d4:=F Wd 548 (Y n40w 564 1024 [0xde1f07a4e29d9c52b])
def n40x4:=(B n40d4)
def n40d5:=F Wd 548 ((U 512 56 [0xe66168d1f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 4 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 32 102 [0x297372122f18e92109270858a00106]) (by decide +kernel))
  exact hh4 n40B q5 (by decide +kernel)
def n41T:=0x808efffe808efffe
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false),(0x5050505,3,[1,3,4],false)]
def n41z1 : List SliceD:=[(0xaa55aa55,6,[1,0,2,4],false),(0x550055,3,[1,2,4],false),(0xaaaa0000,3,[3,2,1],true),(0x3030303,3,[0,3,4],false),(0xcc33cc33,6,[0,1,2,4],false),(0xcccc0000,3,[3,2,0],true),(0xf00ff00f,6,[0,1,2,4],false),(0xf0f00f0f,5,[0,1,3,2],false)]
def n41z2 : List SliceD:=[(0xff0000ff,6,[0,1,2,3],false),(0xff0000,4,[0,1,2],false)]
def n41Z : List SliceD:=(n41z0 ++ (n41z1 ++ n41z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (zAppend (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x86420) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x24681) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x24618) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n41R n41T n41z1 from zCons (mkMap (m:=0x84624) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x12461) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x84642) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x12416) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86842) n28B n28L (by decide +kernel)) (zNil))))))))) (show hh0 n41R n41T n41z2 from zCons (mkMap (m:=0x88642) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n5B n5L (by decide +kernel)) (zNil)))))
def n41C:=(IC 16 (BC (C 65536 16 16777216 21 [0x400000680000290021580000210021310020380000500000480000310069880000180000100000080000000000200000])) (IC 16 (BC (C 65536 16 16777216 21 [0x8100696000003000002800007000002900473269423242693100423269402a4368324069290043110045010045310040])) (BC (C 65536 1 8388608 22 [0x790069]))))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[0]],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,18,19,23,31],[0,16,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 33 20 12 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (J (V 287) (V 389)) (J (V 548) (J (J (J (J (V 159) (V 215)) (J (V 332) (V 337))) (V 549)) (J (J (J (V 430) (V 564)) (V 74)) (J (V 355) (V 230)))))) (J (J (V 326) (V 498)) (J (J (V 460) (J (V 485) (J (V 253) (V 490)))) (J (J (J (J (V 84) (V 113)) (J (V 209) (V 343))) (J (J (V 550) (V 551)) (J (J (V 45) (V 100)) (J (V 105) (V 121))))) (V 489)))))
def n41d3:=F Wd 548 (Y n41w 564 1024 [0xae670bd65b5dacfcaf8f75e5b37])
def n41x3:=(B n41d3)
def n41d4:=F Wd 548 (Y n41w 564 1024 [0xdf99eddae10af96d5efcdbd647c97088eaf901d7ac8b5f21ae])
def n41x4:=(B n41d4)
def n41d5:=F Wd 548 (Y n41w 564 1024 [0x1a7335a9c4d6bdfd7f5c2f7e3c42a70b6af91f2a70c654e3c9d5f844754e101d5f22e])
def n41x5:=(B n41d5)
def n41d6:=F Wd 548 (Y n41w 564 1024 [0x6fd7a63a17a71e2153847ca9c213aa7087754e116ea9c22e])
def n41x6:=(B n41d6)
def n41d7:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 8:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 64 85 [0x258e19239e3545a89169327]) (by decide +kernel))
  have e4 : 9 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 64 85 [0x51601a4c6bbada229630093092499c725695199131445345245144000710010104924708908804b042064a92149ca324109989946144c458445470491451451,0x800000924e04b0440457e81e6145]) (by decide +kernel))
  have e5 : 12 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6:=(f6 n41d6 (U 64 85 [0x81051c411b6841030c41250440b808404924710910e04904304104e0480470470400490420410492611c95c10010413015c12011c11c1081cc3041ac4041041,0x20820640c10009870011c10400413100480451c104f1c10420430440410492431c32411c12410640c12812011c11c1001241081041380000304003103244384,0x518c14c8ccd8c02d30cc80189149bc9a89021249980309a0908908908908920924904110208308908208100108936808808808d0870a208010810904108808c,0x7c6145a46186005180145]) (by decide +kernel))
  have e6 : 8 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7 : L n41T 7 n41d7:=(f7 n41d7 (U 64 85 [0x14514574515d70572870574515d15e7058e9bed74515d14f705ae19e5aa29a4]) (by decide +kernel))
  exact hh4 n41B q7 (by decide +kernel)
def n42T:=0xeeefeee0eeefeee
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,12,28)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x86420) n32B n32L (by decide +kernel)) (zNil))
def n42C:=(BC (C 65536 2 131072 30 [0x200880000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25,26,27],[0,4,8,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 2 22 10 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d4:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 5:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 2 512 [0x2]) (by decide +kernel))
  exact hh4 n42B q4 (by decide +kernel)
def n43T:=0x800e80ee800e80ee
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,5,21)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0xaaaaaaaa,5,[4,3,2,1],true),(0xcccccccc,5,[4,3,2,0],true),(0xf0f0f0f0,6,[0,1,3,4],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,7,[0,1,2,3],false),(0x88888888,4,[4,3,2],true),(0xaaaa0000,4,[2,3,1],true),(0xf0f0,4,[0,1,3],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x24681) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x24618) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x24611) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x14261) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n5B n5L (by decide +kernel)) (zNil)))))))))
def n43C:=(BC (C 65536 12 4194304 23 [0x800002100668401921006284018100000a00003000006000038000020000000000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,5,6,7,15,17,18,19,31],[0,4,8,9,10,11,12,13,14,16,20,21,22,23,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 12 11 21 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43d7:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7 : L n43T 7 n43d7:=(f7 n43d7 (U 16 128 [0xb34b43362263262614131a1912160403080702060105]) (by decide +kernel))
  exact hh4 n43B q7 (by decide +kernel)
def n44T:=0x8888feee8888feee
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xf0f0f0f0,5,[0,1,3,4],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x86142) n28B n28L (by decide +kernel)) (zNil))
def n44C:=(BC (C 65536 7 131072 30 [0x401aa00d300478022c010e00820000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,19,23,27,31],[0,4,8,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 7 17 15 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44d5:=F Wd 548 ((U 512 56 [0x1f2e66168d1f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 6:=by
  have f5:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 4) rfl rfl
  have q5 : L n44T 5 n44d5:=(f5 n44d5 (U 8 170 [0x6a000008c0440]) (by decide +kernel))
  exact hh4 n44B q5 (by decide +kernel)
def n45T:=0xf5a077ff550074f0
def n45R : List Nat:=[0,1,2,3,4,5]
def n45E : List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,2,10),(4,4,20),(5,0,32)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0xaaaaaaaaaaaaaaaa,7,[2,5,4,1,3],false),(0x3333333333333333,8,[2,5,3,4,0],false),(0xcccccccccccccccc,9,[2,5,4,3,0],false),(0xf0f0f0f0f0f0f0f,6,[5,3,1,4,0],false),(0x33003300330033,5,[2,5,0,4],false),(0xff00ff00ff00ff00,8,[2,5,4,1,0],false),(0xffff0000ffff,5,[2,5,1,3,0],false),(0x3333000033330000,4,[2,5,3,0],false)]
def n45z1 : List SliceD:=[(0xffffffff,6,[2,3,1,4,0],false),(0x1111111111111111,4,[3,2,5,4],false),(0x22002200220022,4,[2,5,4],false),(0x8888888888888888,6,[2,5,4,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4,5],true),(0xaa55aa55aa55aa55,8,[2,5,0,4,1],false),(0xaa00aa00aa00aa00,6,[2,5,4,1],false),(0xaaaa5555aaaa5555,6,[2,5,1,3,0],false)]
def n45z2 : List SliceD:=[(0xaaaaaaaa00000000,4,[1,3,4,2],true),(0x303030303030303,4,[5,3,4,0],false),(0xc0c0c0c0c0c0c0c,4,[5,3,4,0],false),(0x3030303030303030,4,[4,0,3,5],true),(0xc0c0c0c0c0c0c0c0,6,[0,3,4,5],true),(0xcc00cc00cc00cc,5,[2,5,0,4],false),(0x3300330033003300,6,[2,5,4,0],false),(0xcccc0000cccc,4,[2,5,3,0],false)]
def n45z3 : List SliceD:=[(0xcccc0000cccc0000,4,[2,5,3,0],false),(0x33333333,4,[2,3,4,0],false),(0xcccccccc,4,[2,3,4,0],false),(0x3333333300000000,4,[4,0,3,2],true),(0xcccccccc00000000,6,[0,3,4,2],true),(0xf000f000f000f00,4,[5,1,4,0],false),(0xf000f000f000f000,4,[0,1,4,5],true),(0xf0f00000f0f,4,[5,1,3,0],false)]
def n45z4 : List SliceD:=[(0x3030000030300000,3,[5,3,0],false),(0xf0f0f0f000000000,6,[1,0,3,4],true),(0xff000000ff00,4,[2,5,1,0],false),(0xff00ff00,4,[2,1,4,0],false),(0xff00ff0000000000,4,[0,1,4,2],true),(0xffff,4,[2,1,3,0],false),(0x3333000000000000,3,[2,3,0],false),(0x101010101010101,3,[3,5,4],false)]
def n45z5 : List SliceD:=[(0x8080808080808080,3,[3,4,5],true),(0x88008800880088,4,[2,5,4],false),(0x2200220022002200,4,[2,5,4],false),(0x11111111,3,[3,2,4],false),(0x8888888800000000,3,[3,4,2],true),(0xa000a000a000a000,3,[1,4,5],true),(0xaa00aa0000000000,3,[1,4,2],true),(0x300030003000300,3,[5,4,0],false)]
def n45z6 : List SliceD:=[(0xc0c00000c0c,3,[5,3,0],false),(0xc0c00000c0c00000,3,[5,3,0],false),(0xc0c0c0c0,3,[0,4,3],true),(0xc0c0c0c00000000,3,[0,4,3],true),(0xc0c0c0c000000000,5,[0,3,4],true),(0x33003300,3,[2,4,0],false),(0xcccc,3,[2,3,0],false),(0xcccc000000000000,3,[2,3,0],false)]
def n45z7 : List SliceD:=[(0xf0000000f00,3,[5,1,0],false),(0xff00,3,[2,1,0],false)]
def n45Z : List SliceD:=(((n45z0 ++ n45z1) ++ (n45z2 ++ n45z3)) ++ ((n45z4 ++ n45z5) ++ (n45z6 ++ n45z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (zAppend (zAppend (zAppend (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x46a281) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x48620a) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x46821a) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x28406a) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x480206) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x46128a) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x40826a) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x416208) n14B n14L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z1 from zCons (mkMap (m:=0x8426a) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x682400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x460201) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x468211) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x864121) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4862a6) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x461281) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4a826a) n44B n44L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n45R n45T n45z2 from zCons (mkMap (m:=0x164821) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x264008) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x264018) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x826104) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x864112) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x480216) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x461208) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x406218) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z3 from zCons (mkMap (m:=0x416218) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x64208) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x64218) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x126804) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x164812) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x261048) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x861142) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x206048) n32B n32L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n45R n45T n45z4 from zCons (mkMap (m:=0x214106) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x186124) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x401268) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x61248) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x161842) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x6248) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x114206) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x462000) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z5 from zCons (mkMap (m:=0x642111) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x460211) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x461201) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x142611) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x641121) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x141621) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x241006) n2B n2L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n45R n45T n45z6 from zCons (mkMap (m:=0x204016) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x214116) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46112) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x146012) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x164112) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x41206) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4216) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x114216) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z7 from zCons (mkMap (m:=0x201046) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n2B n2L (by decide +kernel)) (zNil))))))
def n45C:=(IC 160 (IC 80 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0xc00005400001600000a00000380000000000190000080000054000008000011000006000002400000c00001200000380000])) (BC (C 65536 16 33554432 20 [0x74000014000002200890800000880210440100200000280000088042044022c2201106800000880401600001c00000400000]))) (IC 16 (BC (C 65536 16 33554432 20 [0xe400000040231020041600000348023c600001a00001980000e000005a000027000015800005c00004400001800000f80000])) (IC 16 (BC (C 65536 16 33554432 20 [0x955404a00000056489900000095920400000212008f0a40471080344a4011232008b700000bc00000c401a0c20041a80000])) (BC (C 65536 16 33554432 20 [0x980000500000300000049004518801084ac100e4d2800aae80748022b600000b4d2805a40696480332240198048118010040]))))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x8022424019e900000b90021888010b4401082555080900840954c204ac10802008402a2460959213c00000255300980000])) (BC (C 65536 16 33554432 20 [0x1080202840080251900a9004070803024401094200c4a10060d000003e4011004411801002051453000401ac2560880aae84]))) (IC 16 (BC (C 65536 16 33554432 20 [0x50803542401880564d6e1004484802000a223024d3007269422c80349c401a4120100028c422d34a100aa630150115090044])) (IC 16 (BC (C 65536 16 33554432 20 [0x2d46a06200000e200805a694601234604ac919c2008071004600802300401a640000001008b00804428401a1c514c0128042])) (BC (C 65536 16 33554432 20 [0x2c802342401901200c8a10040d8000002000021200d5090068854531284011214d0810a8d40dc000004ac911c50c80090087])))))) (IC 80 (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x710020128c42728246e1002012408c12448c11008ca9006869006a12888cb10068a2864012ae88590042710042090062])) (BC (C 65536 16 33554432 20 [0x15583482402280559166aa88d34803416909a40485180a8c8a00804484401a82200d20aae8a8546a39640080720041a10020]))) (IC 16 (BC (C 65536 16 16777216 21 [0xb10021028b6b09008c12888b09008f7100445a824602a6425900405900440a218a0a8a670a678a0a618a0a638a21006b])) (IC 16 (BC (C 65536 16 16777216 21 [0xaa562290041090061290040090060a100661269880a8c68128b880aaa8c028c8b0a8a8ca2854012ad88e1006a12a288])) (BC (C 65536 16 16777216 21 [0x900212a21200a21202900200900202900470900672aa2470aa2672aa5430aa5632900422aa2460aa266e100682aa542]))))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x95934e8981142560d2290069d08021049a62cf0000012a28b60801042401961200cd0a65621480110240088555642290021])) (BC (C 65536 16 33554432 20 [0x152234849a5085480d22a69423934a3049a500154cc5a100450557100a909a454d28032682104803184acda4e484d2724069]))) (IC 16 (BC (C 65536 16 33554432 20 [0x8803402401a014d0410a40681480220aab51c05188c2aa6421910b41ca3500555a802a21691553b484abd085542d212a069])) (IC 16 (BC (C 65536 16 33554432 20 [0x148023684011e1200d612aa6414802284aa580520086110060848023284011c14404212444609512304a990a1200c212a268])) (BC (C 65536 9 33554432 20 [0x11006b095135c2a2991c504d5a100402d43210490109c504d0a28268])))))))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[],[4,3,2,3,4]],[4,5,6,7,10,12,13,14,24,26,28,30,32,33,34,35,36,37,38,39,40,41,42,44,45,46,53,55,56,58,60,61,62,63],[0,1,2,3,8,9,11,15,16,17,18,19,20,21,22,23,25,27,29,31,43,47,48,49,50,51,52,54,57,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 313 34 30 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (V 389) (J (J (J (J (J (V 530) (J (V 221) (V 225))) (J (V 539) (J (V 235) (V 41)))) (V 553)) (J (V 546) (J (V 385) (J (J (V 160) (V 497)) (J (V 480) (V 504)))))) (V 326))) (J (V 460) (J (J (V 523) (J (J (V 267) (J (V 278) (J (V 295) (V 540)))) (J (V 140) (V 444)))) (V 287)))) (J (J (V 498) (V 534)) (J (J (J (V 550) (J (J (J (J (V 46) (V 387)) (J (V 28) (V 492))) (J (V 259) (V 537))) (J (J (J (J (V 166) (V 237)) (V 271)) (J (V 456) (J (V 18) (V 285)))) (J (J (J (V 393) (V 447)) (J (V 482) (V 500))) (V 371))))) (V 564)) (J (J (V 548) (J (J (J (V 528) (J (V 154) (V 453))) (J (V 372) (J (V 521) (J (V 38) (V 47))))) (J (J (J (J (V 231) (V 284)) (J (V 369) (V 499))) (V 230)) (J (J (V 296) (V 455)) (V 554))))) (J (J (J (V 552) (V 321)) (V 551)) (V 549))))))
def n45h : Code:=(J (J (J (J (V 5) (J (J (V 15) (V 30)) (V 8))) (J (V 32) (J (V 79) (J (J (J (V 52) (V 77)) (V 70)) (V 39))))) (J (V 0) (J (J (J (J (J (J (V 93) (J (V 91) (J (V 154) (J (V 122) (V 184))))) (J (V 13) (J (J (J (V 226) (V 235)) (J (V 241) (J (J (J (V 302) (V 309)) (V 68)) (V 73)))) (V 225)))) (J (V 114) (J (J (J (V 57) (V 100)) (V 126)) (V 60)))) (V 17)) (J (V 62) (J (J (J (J (J (V 205) (J (V 27) (V 110))) (J (J (V 227) (V 247)) (J (J (V 81) (V 94)) (J (V 99) (V 138))))) (V 71)) (J (J (J (J (J (V 151) (V 178)) (J (V 188) (V 194))) (J (J (V 261) (J (V 74) (V 101))) (J (J (V 139) (V 145)) (J (V 167) (V 187))))) (J (J (J (J (V 199) (V 202)) (J (V 208) (V 210))) (J (J (V 246) (V 262)) (J (V 265) (V 283)))) (V 92))) (J (J (V 107) (V 135)) (J (V 155) (J (J (J (V 284) (V 288)) (J (V 311) (J (V 310) (V 23)))) (V 20)))))) (V 38)))) (J (V 37) (J (J (V 80) (V 82)) (J (J (J (V 118) (J (J (V 142) (J (V 117) (V 134))) (V 127))) (V 98)) (V 14))))))) (J (J (J (V 3) (J (J (V 10) (J (J (V 16) (V 47)) (V 50))) (J (J (J (J (J (J (J (V 180) (V 239)) (J (V 112) (V 115))) (V 85)) (J (J (J (V 219) (V 220)) (J (V 222) (V 286))) (J (J (V 291) (J (V 69) (V 120))) (J (J (V 141) (V 200)) (J (V 223) (V 229)))))) (V 78)) (J (V 45) (J (V 40) (J (V 150) (J (J (J (V 230) (V 231)) (J (V 232) (V 236))) (J (J (V 237) (V 238)) (V 22))))))) (V 35)))) (J (V 313) (J (V 58) (V 4)))) (J (J (V 2) (J (J (J (J (V 33) (V 11)) (J (J (J (J (V 124) (J (V 56) (V 105))) (J (J (V 160) (V 161)) (J (V 203) (J (V 245) (V 19))))) (J (V 44) (V 55))) (V 75))) (J (J (V 177) (V 42)) (J (J (V 18) (J (J (V 137) (V 147)) (J (J (V 119) (V 165)) (J (J (V 95) (V 106)) (J (V 111) (V 113)))))) (J (J (J (J (J (V 144) (V 162)) (J (V 175) (V 207))) (J (J (V 243) (J (V 59) (V 65))) (J (J (V 140) (V 146)) (J (V 159) (V 172))))) (J (J (J (J (V 192) (V 201)) (J (V 209) (V 251))) (J (J (V 267) (V 287)) (J (V 308) (J (V 86) (V 90))))) (J (J (J (J (V 97) (V 128)) (J (V 129) (V 143))) (J (J (V 166) (V 185)) (J (V 186) (V 193)))) (J (J (J (V 206) (V 214)) (J (V 217) (V 218))) (J (J (V 248) (V 254)) (J (V 259) (V 260))))))) (V 46))))) (V 34))) (J (J (V 6) (J (V 12) (J (J (J (V 66) (J (J (J (J (J (J (V 264) (V 269)) (J (V 271) (V 273))) (J (J (V 275) (V 276)) (J (V 277) (V 282)))) (J (J (J (V 294) (V 295)) (J (V 300) (V 303))) (J (J (V 305) (V 306)) (J (V 307) (V 312))))) (J (J (J (J (J (V 43) (V 61)) (J (V 72) (V 87))) (J (J (V 88) (V 96)) (J (V 108) (V 109)))) (J (J (J (V 121) (V 169)) (J (V 170) (V 171))) (J (J (V 174) (V 176)) (J (V 179) (V 182))))) (J (J (J (J (V 195) (V 198)) (J (V 212) (V 213))) (J (J (V 215) (V 216)) (J (V 244) (V 249)))) (J (J (J (V 250) (V 255)) (J (V 256) (V 257))) (J (J (V 258) (V 263)) (J (V 266) (V 270))))))) (J (V 156) (V 24)))) (J (J (J (J (V 64) (V 67)) (J (V 252) (J (J (J (J (V 272) (V 274)) (J (V 278) (V 281))) (J (J (V 285) (V 289)) (J (V 292) (V 293)))) (V 84)))) (V 54)) (J (J (J (V 41) (V 136)) (J (V 163) (J (V 224) (V 233)))) (V 48)))) (J (V 7) (V 28))))) (J (J (J (J (J (V 76) (V 133)) (V 49)) (J (V 102) (J (J (J (J (J (V 234) (V 279)) (J (V 290) (V 304))) (V 131)) (V 132)) (J (J (V 25) (J (V 125) (V 158))) (J (J (V 164) (V 183)) (J (V 228) (J (J (J (J (V 296) (V 298)) (J (V 299) (V 301))) (V 29)) (V 104)))))))) (J (V 36) (J (V 51) (J (J (J (V 103) (V 123)) (J (J (V 21) (V 152)) (J (V 191) (J (V 148) (V 190))))) (J (J (J (J (V 221) (V 240)) (J (V 242) (J (V 53) (V 63)))) (J (J (J (V 83) (V 89)) (J (V 116) (V 149))) (J (J (V 153) (V 157)) (J (V 168) (V 173))))) (J (J (J (J (V 181) (V 189)) (J (V 196) (V 197))) (J (J (V 204) (V 211)) (J (V 253) (V 268)))) (J (V 130) (J (J (V 280) (V 297)) (V 26))))))))) (J (J (V 1) (V 9)) (V 31)))))))
def n45j : Code:=(J (J (J (J (J (V 32) (V 0)) (J (J (V 1724) (J (V 1730) (J (V 1749) (V 1755)))) (J (J (J (J (V 1774) (V 1787)) (J (V 1816) (J (J (V 56) (V 105)) (J (V 160) (V 161))))) (V 11)) (V 36)))) (J (J (J (V 15) (J (V 82) (J (V 1761) (J (V 1800) (J (J (V 203) (J (V 245) (V 19))) (V 137)))))) (V 37)) (J (J (J (J (J (V 44) (V 55)) (V 18)) (V 42)) (J (J (J (V 1790) (J (V 147) (J (V 119) (V 165)))) (J (J (J (J (V 95) (V 106)) (J (V 111) (V 113))) (J (J (V 144) (V 162)) (J (V 175) (V 207)))) (J (J (J (V 243) (J (V 59) (V 65))) (J (J (V 140) (V 146)) (J (V 159) (V 172)))) (J (J (J (V 192) (V 201)) (J (V 209) (V 251))) (J (J (V 267) (V 287)) (J (V 308) (J (V 86) (V 90)))))))) (V 1))) (J (J (J (J (J (J (J (J (J (V 97) (V 128)) (J (V 129) (V 143))) (J (J (V 166) (V 185)) (J (V 186) (V 193)))) (J (J (J (V 206) (V 214)) (J (V 217) (V 218))) (J (J (V 248) (V 254)) (J (V 259) (V 260))))) (J (J (J (J (V 264) (V 269)) (J (V 271) (V 273))) (J (J (V 275) (V 276)) (J (V 277) (V 282)))) (J (J (J (V 294) (V 295)) (J (V 300) (V 303))) (J (J (V 305) (V 306)) (J (V 307) (V 312)))))) (V 1786)) (V 46)) (J (V 66) (V 1738))) (J (J (V 1744) (V 1745)) (J (J (V 1805) (V 1809)) (J (V 1812) (J (J (J (J (J (J (V 43) (V 61)) (J (V 72) (V 87))) (J (J (V 88) (V 96)) (J (V 108) (V 109)))) (J (J (J (V 121) (V 169)) (J (V 170) (V 171))) (J (J (V 174) (V 176)) (J (V 179) (V 182))))) (J (J (J (J (V 195) (V 198)) (J (V 212) (V 213))) (J (J (V 215) (V 216)) (J (V 244) (V 249)))) (J (J (J (V 250) (V 255)) (J (V 256) (V 257))) (J (J (V 258) (V 263)) (J (V 266) (V 270)))))) (V 156))))))))) (J (J (J (J (J (V 1727) (J (V 1741) (V 1767))) (V 79)) (J (V 2) (J (J (V 1757) (J (V 1808) (J (V 24) (J (V 64) (V 67))))) (J (V 1740) (J (V 1776) (V 1789)))))) (J (V 3) (J (J (J (V 1736) (J (V 54) (J (J (V 252) (J (J (J (J (V 272) (V 274)) (J (V 278) (V 281))) (J (J (V 285) (V 289)) (J (V 292) (V 293)))) (V 84))) (J (V 41) (V 136))))) (J (V 49) (J (V 1768) (V 1780)))) (V 4)))) (J (J (J (J (V 1731) (V 7)) (J (J (J (V 1810) (J (J (V 163) (J (V 224) (V 233))) (J (J (V 234) (V 279)) (J (V 290) (V 304))))) (V 1743)) (J (V 1747) (J (V 48) (V 1801))))) (J (J (V 1732) (J (V 1751) (V 76))) (J (V 28) (J (V 133) (J (V 1758) (V 1788)))))) (J (J (V 8) (J (V 102) (V 1728))) (V 1722))))) (J (J (J (J (J (J (J (V 1739) (J (J (V 131) (V 1811)) (V 132))) (V 1729)) (J (V 51) (J (V 1746) (J (J (V 25) (V 1769)) (J (V 1802) (J (V 125) (V 158))))))) (J (V 12) (J (J (J (J (J (V 164) (V 183)) (J (V 228) (V 1814))) (V 1771)) (J (V 1773) (V 1804))) (J (J (J (V 103) (V 123)) (V 1797)) (J (J (J (J (J (J (J (V 296) (V 298)) (J (V 299) (V 301))) (V 29)) (V 104)) (V 21)) (J (V 152) (V 191))) (V 1813)))))) (J (J (V 9) (J (J (V 1748) (J (J (J (J (V 148) (V 190)) (J (V 221) (V 240))) (J (J (V 242) (J (V 53) (V 63))) (J (J (V 83) (V 89)) (J (V 116) (V 149))))) (V 1772))) (J (J (V 1784) (J (J (J (J (V 153) (V 157)) (J (V 168) (V 173))) (J (J (V 181) (V 189)) (J (V 196) (V 197)))) (J (J (J (V 204) (V 211)) (J (V 253) (V 268))) (V 130)))) (J (V 1754) (V 1792))))) (J (V 30) (J (J (J (V 93) (V 1765)) (V 52)) (J (V 77) (J (V 1791) (V 1752))))))) (J (J (J (V 34) (V 58)) (J (J (V 70) (J (J (V 1807) (J (J (J (J (V 280) (V 297)) (V 26)) (V 154)) (V 91))) (J (V 177) (V 1766)))) (V 39))) (J (J (J (J (J (J (V 1798) (J (J (V 122) (V 184)) (J (V 226) (V 235)))) (V 13)) (V 114)) (J (J (V 1777) (V 1795)) (J (J (J (J (V 241) (J (J (J (V 302) (V 309)) (V 68)) (V 73))) (V 57)) (V 225)) (V 1750)))) (V 6)) (J (J (J (V 1735) (J (V 1759) (J (V 1803) (V 1817)))) (J (J (V 1785) (J (V 126) (J (V 100) (V 205)))) (J (V 1779) (V 60)))) (V 5))))) (J (J (J (J (J (V 1726) (V 1725)) (V 31)) (J (J (J (J (J (V 1778) (V 1815)) (J (J (J (V 27) (V 110)) (J (V 227) (V 247))) (J (J (J (V 81) (V 94)) (J (V 99) (V 138))) (J (J (V 151) (V 178)) (J (V 188) (V 194)))))) (J (V 71) (V 1782))) (J (J (J (J (J (J (V 261) (J (V 74) (V 101))) (J (J (V 139) (V 145)) (J (V 167) (V 187)))) (J (J (J (V 199) (V 202)) (J (V 208) (V 210))) (J (J (V 246) (V 262)) (J (V 265) (V 283))))) (J (V 92) (V 107))) (V 1783)) (V 50))) (J (J (J (V 1775) (J (J (V 135) (V 155)) (V 1794))) (V 1734)) (V 38)))) (J (J (J (J (J (V 118) (V 1756)) (V 1737)) (V 80)) (V 1723)) (J (J (J (J (J (J (J (J (J (V 284) (V 288)) (J (V 311) (J (V 310) (V 23)))) (V 20)) (V 142)) (J (J (V 117) (V 134)) (J (V 180) (V 239)))) (V 1753)) (V 1733)) (V 14)) (J (J (J (V 1760) (V 1770)) (V 98)) (V 35))))) (J (J (J (J (J (J (J (V 127) (V 1781)) (J (V 1793) (V 33))) (V 16)) (V 62)) (J (J (V 47) (J (J (V 85) (V 1806)) (J (V 1762) (V 1799)))) (V 17))) (J (J (J (V 78) (J (J (J (J (V 112) (V 115)) (J (V 219) (V 220))) (J (J (V 222) (V 286)) (J (V 291) (J (V 69) (V 120))))) (V 40))) (V 10)) (J (J (V 45) (J (J (J (J (J (V 141) (V 200)) (J (V 223) (V 229))) (J (J (V 230) (V 231)) (J (V 232) (V 236)))) (V 150)) (V 75))) (J (J (V 1763) (V 1764)) (J (J (V 1796) (J (J (J (V 237) (V 238)) (V 22)) (V 124))) (V 1742)))))) (V 313)))))
def n45g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(0,0),(2,2),(3,3),(32,32),(4,4),(5,5)]) (IL [(34,34),(58,58),(6,6),(8,8),(79,79),(10,10)])) (IB 6 (IL [(12,12),(2,0),(2,32),(31,31),(0,5),(0,2)]) (IL [(2,62),(0,3),(32,2),(17,17),(2,34),(3,0)]))) (IB 12 (IB 6 (IL [(0,6),(37,37),(5,15),(0,79),(34,2),(3,37)]) (IL [(2,3),(0,32),(35,2),(50,50),(3,2),(3,6)])) (IB 6 (IL [(5,0),(5,1),(0,33),(3,34),(58,0),(35,35)]) (IL [(32,0),(0,58),(6,0),(1,5),(33,0),(37,3)])))) (IB 24 (IB 12 (IB 6 (IL [(5,58),(0,4),(79,0),(6,34),(34,3),(34,6)]) (IL [(6,3),(5,37),(6,2),(3,4),(58,5),(4,3)])) (IB 6 (IL [(3,36),(32,62),(2,4),(3,35),(0,34),(4,32)]) (IL [(4,8),(5,31),(2,6),(32,58),(0xb1,0xb1),(4,2)]))) (IB 12 (IB 6 (IL [(62,2),(5,6),(2,5),(0,1),(32,5),(4,0)]) (IL [(2,8),(5,32),(31,5),(34,0),(49,49),(32,4)])) (IB 6 (IL [(37,5),(82,82),(75,75),(1,0),(34,35),(6,5)]) (IL [(79,58),(12,0),(36,3),(58,32),(62,32),(8,4)])))))
def n45d2:=F Wd 548 ((U 512 56 [0x61650b9]).take 3)
def n45x2:=(B n45d2)
def n45d3:=F Wd 548 ((U 1024 51 [0x2168492837624859854a0b389216615282be24859dc5d225859744a0a68920b614b92322482df83b22585a0b3862585a0b3788b892164a0c309a24615282d006,0x21c6152745a24871854a10b8921682d2838624]).take 66)
def n45x3:=(B n45d3)
def n45d4:=F Wd 548 (Y n45w 564 1024 [0x9dc86b3d403316ecf4cae198676732e63be61cd832b3987360c2ce669c3a6b76deb9e98ef6ff330d7c3a630edb3ae7a0efc0dd9e86b2b7e83b96f981696d806b,0x10ccf4c389eb3f58c392e7a61c4c59fac42b7e989c9649d9fac42b7fac605bf4d84fd043213f4c0b5bfd302ceff4c0afbfd32b866d8f4cafdfa6570cc8bb3d30,0x9e959a057199e8213bdb9e959ab1c967a659f7e959a057843d303ba10f4aa571999f67321c5cd9ca0ac56d9e907729ecf4cb9abfcdf44765fe99613f4c8deb,0xbbd63a6772d5ff4cae95dffac40e995c7413cceffeb1835b8f4c1ac8dd9fac5731f58bd074bbf63a5d7b1fa081acac7a6077999e982557fa080ee58f4c158fbb,0x1a6])
def n45x4:=(B n45d4)
def n45d5_0:=F Wd 548 (Y n45w 564 1024 [0x7e98abe292d26744239b03567a41dc74c1addfa573be97a056f990e2d2fe50562b2ff4c392ffa42b1277fa42b0e98166df32e638661cd8260359cc39b04c03b,0x1bda7f5bfcb4ce266ff4c2f2d27f0e99f6edbe5670997eb9e8ce27afed33afb96edbd7e21cc986b1d303bf7e9967d6ffa65c61dfc8e73f874d6ed9d73a8b8c1b,0x10d886b3d2b30adfa62093b212ce8844f6c32d9e90a75b618ecf4cafc1f59cc8706567227f360c6ce643be44fe6c1859e99730332683ecd27f7cace3ceff4caf,0xd04215bf4d7d31133fa947d04302dfa67c67fa62189fa620e9bfd3101bfd4a3e82188f4ccfb7fa8679cb7fa67e13f4c109fa44f2d6ff4c414f6d8f4cb31dfa6])
def n45d5_1:=F Wd 548 (Y n45w 564 1024 [0x1bfad22249a7242f661f60ab37d35d2fa5b5b03a63131d3160ac6a18b41d31602c74c175b1d35f4c6fa64ae3528fa083e8b9bcfbf4c4767fa6211bbfd3108bdb6,0x2a51f410c392e7a6be988e25ecf4c42b12967a0842b7e98838ec93b3d311c4959e988462c91b3d310ac47d9e98847ac8db3a948582ff48576ff48552e7fe9b73,0x4f4c52b1c967a0850e95985638ecf4c874acfb087a08643a6598e421e990e2d6cf4c8716767a50562aecf4a0ac53d9e992bfe9904dff4c95f8333d227f13d67,0x34d771fa6be9883bffac6438b1e959abf7e959899a99e9871f7672b38f3b3d2b31d2a95f4667a620effa0850e959856b7])
def n45d5_2:=F Wd 548 (Y n45w 564 1024 [0x474c5e1b1d32ec11bb3d2b31fa5663917b3d042b98e8217a0e98bbb63a62edd8fac50fd3257fd35f4c40e90b25b5bfd62872b1e9966074acd5fa667a676ac16,0x15cc74ce758e9afa64b357fd0432e63d31f0bd9979fd4324dff48552d52bfa8533779fa6212abfd042074c3cceff528fa08603a142b1a20be850ae7b5b8f4c573,0x1eb18ae63eb19761fa566c05fe990e959af57fa6])
def n45d5:=(n45d5_0 ++ (n45d5_1 ++ n45d5_2))
def n45x5:=(I 64 (B n45d5_0) (I 64 (B n45d5_1) (B n45d5_2)))
def n45d6_0:=F Wd 548 (Y n45w 564 1024 [0x55bf4c8716fd311cdbe6438260359e89ed6efd311cdbe44fe6c13016cf4cbcc74a672f3be5671e97fa623874cfb76df321c3227f360980767321e565c704c02b,0x23a871d3d7f9439f0eae302dd7499ee4d0e06ecf4cafa565efa5389606531579c0b59e9aee3bf4c82b7e9902cd99e990e02ecf4cbcfbf4c4736026cf4a03a50e,0x1e242ff4a1c475fd13df4ca17d2a277a8534be94afc3a50ecc74a1331d2831074a01b8d4a55bb6fd28710f7fa50e116fe50e0c6fe50e0c2ff5761794d3874aeb7,0x694123befa214394fea52b8fabfa9ef10dd2b8eebfd2ba33fe995d6ff50ae396ff4aec27ea1c60dfe9438b5bfd2815d7f5291c97fd28712f7fa50])
def n45d6_1:=F Wd 548 (Y n45w 564 1024 [0x3c5f5fe9900cff4c3e988bca1cf3874ac620e9581b8e99f6ed9d73d321c12d9ca1c18dfca1c18584567b00da03a52f563d32bcc6a149b8e9416db1d2825b7c93,0x27a643827b3e99879be8afa670ec0e99341d325fec74cbcc652f178328739e32873c486fbf4c82b7ca1cf3914bf9439e729fe959c7a5fcace3caff4cbadff4ac,0x1be913f874acb76dfabb0e0e6fd73d233897bfa27be9992dd00fa6263d42d07d2af9c3a467663a464cc748c620e9181b8d4a72ddb7d34ce1d59d6e3a339b7afc4,0x34ace3eaff4ace3d6ff4ace3baff576cbe953f8656746e3a5629dbfcace396fe8671497f4d338e9fa46725ff48ce266fe534c])
def n45d6_2:=F Wd 548 (Y n45w 564 1024 [0x95e783284f1943124bef9433a67f286729fcaceb7f94339b06167a657d2b2e06d743ca6f6c7aecd2f2937c1dec2f29a4f194d3125bef94d3390cbf94d3394fd7,0x9e913f840b39439e707967a50e116c39b3a21433837b394af794b95e0ca13c650c49ac650c492fbe50ce99fca19c84dfca19ca7f2867360c6ce54e62f295ef,0x50e2d6ff4a0575fd4a4725c7eb3a948e4b8f767a52f57dfa52bf4cff4ae8cff4aec20dd67a5053af863b3a85670996729a60e9ec27f7e959d6e22d9e9433843b,0xfe913d09fa50c2d6ff489e525b639433888b3d295f3887b3d320329a1bbca1cf3bf489ed886b3d31415884b3d227b620ecf0f5c90d594074a612fbf4aec27e9,0x34acc27e9430e0b])
def n45d6_3:=F Wd 548 (Y n45w 564 1024 [0x1215bf4a188adfe94c55df4a57c1d227ccff4a18865fe9afa620748582c6a522796fd2b233fd227b13f489e1bfe9881e99583528fa2e67dbfd42b07489e72db6,0xd310d074c42ff63a61f4c4798ebef645fa6579dea149be0e90a158d124d392ee647d37417d313bd42d2fa42eb77d2af7a964a2e7ce7f7e913fb3fd227a357fa6,0x348c627e918755fe9cec27e919c5adfe918575a5cfa7eff42860e913f897b3d286712d67d3f7fa1433895b3d310ac49d9e988e23ecea592824945cc6fa5b4b03,0x3a725cdc8be9612efa6277a85a5f4abe0d4a44fefd30e2df])
def n45d6_4:=F Wd 548 (Y n45w 564 1024 [0x3dfa50c532d6cf4c50e29ecf4c7b0fd3141a7e990f30cce531579c5259e943389eb3d286713b67a46713967a5dab19fa6be9881d2160b1c3d7222490d5919c97,0x34a58ac74bd3074a9fdfa5629e10f4c87210f105943be50e3cacccb3d2b38c2b3a856718367a50ce2eece50ce2e2ce50ce2dece50ce2dacf4bd05e534c1d284f,0x4f4c50e3a6cf4c55f4acb81d3d84fe0dcf4b31627fd4b250431435295971e9957a94f69fdfa6282b7f4cac53b73a854fefa856299cb67a6282b1c767b065943,0xd227f1f767a5671eb67a5671e167a5671df67882e4442af2873ce3bacf60cb2874a562c711d9583a54f1958915f7e958a7199e98abe959703a7b09fcc4])
def n45d6_5:=F Wd 548 (Y n45w 564 1024 [0xa1d31ec3f4c5069fa643cff410abe98f61cac7a55dc67e987d3157d2b2e0760cb295c74f613fa667a5dabbe9bb89ff52c9410c87163d832ca57efd832ca13353,0x46a149bcffd227a537fa620effa6be9881d2164b1a22183a2e3d4a44f6b7ca69891df1e98abe959703a7b09fdd99e98a1fa628723767a6287e98a1c8bd9e821,0xb41d297bb1d2aeebd58e9577be94cadab8e94aeb6de7e9ec142bfd2eb5dfa65c3bbe9702ef44934c8fb74ec074f6898d43d9a0e94bd58e99cefa7b2b8f4caf3,0x61eb921ab2f4bd11fbb57a27be9fbc31655defa533777d2ccd81d2f4612c74abbc4c6a1577])
def n45d6_6:=F Wd 548 (Y n45w 564 1024 [0x582bfa86286a159769fa62980bfd832ca5eaff4c82f37fa64175bfd35f4c50e95971d320aff528fa083e8b9979fe9904dfea52afa7b0582ff4a0aedfe94154be,0xc9a7242f661f60ab37d35d10e98b9363a63771a249a725cdcacb8e98ce63a537563a536d63a536b63a7b36963a536763a64cf58e98b2d63f4c50e959789fe98a,0xd36e77d366f7f5a444])
def n45d6:=((n45d6_0 ++ (n45d6_1 ++ n45d6_2)) ++ ((n45d6_3 ++ n45d6_4) ++ (n45d6_5 ++ n45d6_6)))
def n45x6:=(I 192 (I 64 (B n45d6_0) (I 64 (B n45d6_1) (B n45d6_2))) (I 128 (I 64 (B n45d6_3) (B n45d6_4)) (I 64 (B n45d6_5) (B n45d6_6))))
def n45d7_0:=F Wd 548 (Y n45w 564 1024 [0x474f613fbe50ce2d2ff48ce4bfca19c225fca9ce42bb01e52be5e509fc13f9438269300acf4bd0677ca19c5a5fe919c97fd2870fd600d9dfdb287d2aee33800b,0x3f2a7303ca571e579e5e509f7943124be19433a6632867298caceb7194339b04ff48ce6dc4fd2bcf874aeb71d2873619438269300ecf4c55f4acb81bfb650c,0x293016cf4c55f4acb81d2aee3074f617d2bce78ca18915f7e953f874ac53b7fd2b38c0bf94338b4bfd23392ffa579e5f489fc3a565bb6fd2b384bbf9433844b,0x1a5671dd7f28671697fa46725ff489fcdbe50ce112ff4a19c1bdfca57cbca13ef2862497c328674cc650ce53194339b04ff48ce6dc4fd287298e9439b0ca1c13])
def n45d7_1:=F Wd 548 (Y n45w 564 1024 [0x4abb8c1d284fefd28724c0bb3d7feca1c0559e98a1c04d9e98a1c0459e9433807b3d3143806b3d3157d2b2e075fbb43e9577183a7b09e3a86358650c48af805b,0xd230b25ff4a0587ebfdf7a50ce10aff4a05874a07449b667a50ce046cf4a19c0859e9430b7e918592e07d9e943380eb3df7fa143380db3d286701967a530f77d,0xc31650fa99eb17d2a277a8534be94bd5df4a57c1d3771f4f613fbf4a188d5fe943113bfd2864cff4bd07d2aee3074a13cb7e8b959d6ffbef4a19c525fe919c3,0xd28616fd2861d3e50ce09fe943822bfd28724c16b3d286702b67a50ce052cf4a19c09d9e987d3157d2b2e0760eb92c05725cde444f7d3f7])
def n45d7_2:=F Wd 548 (Y n45w 564 1024 [0x1be95e7c3a575b8e9438a8b1d2873675ff4a1c12da4cf4a622c0e94176be06acf4a19c0cd9e9433818b3d286702f6788efdd4287d29c6b1f4aec3074a13f816b,0x37de8b942fa50697d2879f0e940b0e942ddb7e943886bfd2871077fa50e10aff4a1c1e5fe94383bbfd2877affa50e0a2ff4a1c13dff4fdfe850fa539562fa534,0xa1c3a502ca7fa50e3eaff4abe9438eebfd287313f4abe9438e8bfd28706ff52c945cae1d2829dbfe9438e5bfd287213f4a1c525fd4a50e3a7e91c3a47164bfd4,0xd282b8d4b25172bcc74a09b8e941addfa50eecff4a1c8d5fe943912bfd2874cff5ae501d2f41ea528716fa97de8b9])
def n45d7_3:=F Wd 548 (Y n45w 564 1024 [0x32580ae4afddc95f9b92beb725dce4b9b91f4dd15ea52bb5f4a6a6efa533d77d298db03a544c6a157d6b941a0e9417cb1d282f363a505dac74a0bad8e94afc93,0xfd0a19c1259e23bf750e4d0efd393439b7e943827b08acf4bdb68704367a5eeb43820b3d2f7da1c0fd9e97c2d0e07acf4dd10e076cf0fdc90edc889269c960eb,0xe46e3a50c452c74acb76dfa5670bd7fa5670bb7fa5670b97fa56709b7fa50ce112ff57603ca699c3a5675b8ea19c7409fe919cdb88eb9e9427f7e94339b04b67,0x1e302ff4a19c5a5fe94338b2bfd28671637ffa14338a8bffd0a19c52dfe919c97fd286712f7fa50ce256ff4a19c47dff4e2bbfa1407d29a0fa579e5f489fc3a50,0x34ac])
def n45d7_4:=F Wd 548 (Y n45w 564 1024 [0x2538563e95398be94bade0f4fdfe850fa5c3b1f4f617d29a5f4af39e3a50c4b2c762bb2862457dfa567313f4ace0dff4a72af2fa54fe1d2b14edff4ace312dd7,0x36ff52fbd17207d21a0fa479e70e91858748cb76dfa8677afc43d284fefd28673609ecf4c3e98abe959703a533d779439df4b9b687fd0a72ac7d2aee3ec577f4,0x46736f5cf4e4c67360b2cf4a19c15d9e943382ab3d3970344f7d3325ba217d2a277a8534be94af83a4635bbf4a19dd9fe9433a67fa50ce627e9433837fa94ace,0x34aec2f29a5f4af3c1d284f1d28624b7dfa50ce432ff4a19c5bf4a19ca7fa5675bfefbd28671d3f4a])
def n45d7_5:=F Wd 548 (Y n45w 564 1024 [0x227f7e9433844b0f2cf4bcd6af5295d877e94383cb0e6cea5f7a2e50cefd286160decf4a19c1a59cc872686706367321c9a19c1859eb5d0fa537b63eaec33bd7,0x13d2835b87cb3d238748e2c971eecf4a098df0f567a50ce182cf4a19c2659e943e95d86708b67a5050efbf50ce2c2159e9433841b3d286708167a50ce0fecf4f6,0xf7e94314ff4a18d883b3d2860ca18995f103672862457c4059e94d6d8efd6b94074bd07a94a1c5bf4a0594ff4a1c84fd238748e2c97fd28166dfa50e21ac7eb,0x1b7fd2861cb7fa50c427e9430a4bfd230b25db1e943388ab3d286710f67a5e83e94e558c1d284fefd28629fe94338b4bfd23392ffa50c6c4359e943885b3d284f,0x6943189fa50c0dfea5928b9583a44f])
def n45d7_6:=F Wd 548 (Y n45w 564 1024 [0x3ef77332537442fa544ef50a697d282eb77d287d282bdea5f7a2e579df4a09be0d4b251722fa434be91e73fbf4a19d9fe94311abfd2864cfea52860e913cb36,0x48cbe913f8b7e918594ff48ce3e6ff48ceb7fd233908973d286712f67a50ce452c95b3d286712167a44fefd227f46ffa4646ea647d9e943388eb3d310344f7d3,0x250d9d13df4cc96e885f4a89dea14d2fa52be77e943188743d233bf48ce2c4dd9d4b251723d4a50fa5adb1f4b3b62fa434be91e783a44f1d231addfad72306a5,0x2a143074a13c650c48afbf50ce2dfa50c53fd2b3a33fd2871a565259e94338a3b3d286714567a50ce])
def n45d7_7:=F Wd 548 (Y n45w 564 1024 [0xf1b967a50ce36ecf4a19c60d9e94338bab3d28677e94338b16b67a50ce2c2cf4a19fa50c2c5759ca19d1b95567286746e54d9e98a0199e94d05df11d94338a4b,0x12b14fe50ce3caedcea1583a509fdfa50c53396cf4a19c7159e959dfa56716c21e94338e0b3d28671bf6752c945cabe94d6ddf4bd060e9427f7e94314d087a50c,0x3604b2b38e8b3d2bb0c1d284fefd2862986e7a5331633f4c55f4acb81e9c977323d439357a94aed7d84efdec0f650c1a964a2e55f4f613fbea159d1bfd4b2517,0x694338fbb3a964a2e5671f567a50ce3dacf4a19c7a59e94338f1b3c477eea7bc43764a2e47d39359c7759e959d199e95d860e9427f7e9430b7e94314d887])
def n45d7_8:=F Wd 548 (Y n45w 564 1024 [0x1e2c7a50ce42ace89efa7ef77332537442fa544ef50a697d282eb77d295ef52fbd172bcf3bf4a19d9fe94311abfd2864cfea528616533d286720367529433900b,0x1a62afa565c0e94160b1a94bd07d83ae4b015c9737921ebf744f786afdf4fdee6e50fa99eb1f4b2f62fa530977d2a277a8534be94af8352943e9ec278e94137b,0x8ce446cf4a19c8859eb5ca19fa531577dcdca1f4a9cc7d2bb0be94af83a509fd333df7afad943390eb3d286721b67a50ce432cf5fbb23e976ad5f4abb8cfd30f,0x695d860e9427f7667ad72867e9427f23567a50ce466cf4c50fd3143958f4a19c8ad9d4a50ce44ecf4a])
def n45d7_9:=F Wd 548 (Y n45w 564 1024 [0x1ec1a0e94179b1d282eb63a55f4a0ae352c945cabe9ec3cc74a09bcffd28625b7fa50c4a6ff45e45294307489ed6fd2862477fd3f7b15dfd0a1890dfe943120be,0x7debfb650be9416cb5a2c74a0b35e7e94142bfa249a72580ae4bb9c973723e9ba2be9726efa6ef7d339dea5928b91f4bcd7dafa533d77d2cb581d2a26350abe9,0x46a5928b94bb58eb5e4bb9957d2a73be95dafa535977d2a730ae3d392ee647a8726afad7c9a1f4abb8fa532963cc6a157d6b941371d282db63a505aac7607b,0xd297ab1a964a2e55f5fdb287d2aee179b1d2977b])
def n45d7_10:=F Wd 548 (Y n45w 564 1024 [0xdf4bd1adbbe94d55df4a69eefa534d77d299fbbe94ce5df4abbb0f6075ae55f4aed131a8d72af50aed7d7eeca1f4abb8683a505fac74a0bed8d4b2517297cbce,0xc9601b92c017257fae4afe5c95fab92bef7257dac8fad7ba0fa5e7b1f4bad6af52fbd172aef7e994e1ddf4a706efa538177dcdca6faef44f7d3f7b9b992dd176,0x957d2b2e1a7e98a0bfdfe987d3157d2b2f7d29b4bbe94c8d8f3fd282c17fa2efdd8fb0a5c9611b92c1f725836e444f7d36bc9608b92c0d725816e4b025c9603b,0x1a092517314352c945cacb8e98f61d29b4b1fa6])
def n45d7_11:=F Wd 548 ((U 1024 51 [0x22285a0b7c9cc6151f]).take 7)
def n45d7:=(((n45d7_0 ++ (n45d7_1 ++ n45d7_2)) ++ (n45d7_3 ++ (n45d7_4 ++ n45d7_5))) ++ ((n45d7_6 ++ (n45d7_7 ++ n45d7_8)) ++ (n45d7_9 ++ (n45d7_10 ++ n45d7_11))))
def n45x7:=(I 384 (I 192 (I 64 (B n45d7_0) (I 64 (B n45d7_1) (B n45d7_2))) (I 64 (B n45d7_3) (I 64 (B n45d7_4) (B n45d7_5)))) (I 192 (I 64 (B n45d7_6) (I 64 (B n45d7_7) (B n45d7_8))) (I 64 (B n45d7_9) (I 64 (B n45d7_10) (B n45d7_11)))))
def n45d8_0:=F Wd 548 (Y n45w 564 1024 [0x13a7e94339b7ca19c13fd2867713f4a1c93fd286736601d9e95d860e9427f7e94338b7ca19c13fd2867713f4a1c93fd28673660159e94338b00367a50ce6cc00b,0xfe94339b7ca19c13fd2867713f4a1c93fd286736602d9e94338b7e943927fa50ce6cc04b3d6b943e95d85f4af3c1d284fefd286716fd286729fe959d6ffa50ce,0xf16fd28675bfe9430e9fa50cee27e94339d7fd28724db33d28677e94339b303ecf4a19dfa50ce6cc0bb3d6b943e95d860e9427f7e94338b7e943394ff4a19c74,0x4a1c415fe943b89fa50e75d267a50ee203567a64a72686702d6752fbd17287d2aee3e95d87d2987b17d2834be94179bbe943cefa505a2f074a13fbf4a183a50c,0xd28736fd])
def n45d8_1:=F Wd 548 (Y n45w 564 1024 [0x4a19c13fd2867711d73d286704b67a50ce08ecf4e4d0e08acea5928bc95ae55f4aed7d29aeb03a50683a50f31d282d17dfa50e2dfa50e53fd2875bfe9438e893,0x9929c9a1f4a72ac7d29c3b1f4aec2fa534be95e783a509e3a50c486fbf4a19d1bfe9433914bfd286716fd286729fe959d6ffa50ce2a2ff4a19c74fd286736fd,0x13d32539343382cb3a97de8b943e9ec3e94c458be941a5f4a0bb5df4a1e79dfa50ce2dfa50ceb7fd2339b710f4a19c1459e9929c9a19c13d9f4fdeb5fdec577f4,0x1a72686710567a50e2c3f59e943e94e558ce10acf4a1f4aec3383cb3d287d29cab19c1dd9e95d8707367a50ce0decf4a19c1b59e9433bd7])
def n45d8_2:=F Wd 548 (Y n45w 564 1024 [0x3c743d23e9433bf4c94a19c592e7a50cefd286746e47d9d4bef45ca17d2834be943cf07489fdfa50c2dfa50cb76c7a50cefd28671621acf4a19dfa50ce8dc83b,0x50fa539563e95d860e9427f7e9433a37fd286716fd28629db9e94338e5b3d28677e94338b210f4a19c6d59e9433bf4a19d1b9496752fbd17285f4a0d2fa50f3c,0xa17d2834be943cf3bf4a18594cf4a19dfa50ce2c8059e94338fab3d28671ef67a55f4a19c7759e94339887a55f4a19c7459e94338373a964a2e55f602b325393,0x34a19c8959e9433a667ad72867e97a0f52fbd17287d2bb0fa535b62fa50697d2879df4a0b45e0e9427f163a97de8b9])
def n45d8_3:=F Wd 548 (Y n45w 564 1024 [0xa6aec798e941371d282d763a505a6c760eb3253934168b1d282cf63a50596f3ea5928b957d3d80e941a0e943ce7fe9431adc7a50ceeccf4a19c8d59e9433913b,0x15dafa535377d299ebbe94cb5df4a636c0e95131a855f5ae50fa5760d074a0be58e94179b1d282ed63a505d6c74abe9415c6a5928b957d6b9929c9a1f4aec3e9,0x34c50e95971f87ee4876e444934e4b075c8a5f7a2ed792c057257eee4afcdc95f5b92ee725cdc8fa6e8afa539777d29c9bbe9577be9539dea5f7a2e64a5e6b])
def n45d8:=((n45d8_0 ++ n45d8_1) ++ (n45d8_2 ++ n45d8_3))
def n45x8:=(I 128 (I 64 (B n45d8_0) (B n45d8_1)) (I 64 (B n45d8_2) (B n45d8_3)))
def n45d9:=F Wd 548 (Y n45w 564 1024 [0x509fc7a50ce2c7a50ce533d28675b9e94338e87a50ce6c7a50ce20acf4a19dc43d28673ae7a50e499e94339b33d286700b67a50ce012cf4a19c01d9e9433802b,0xa964a2f256b957d2bb5f4a6bac0e941a0e943cc74a0b45e7e9])
def n45x9:=(B n45d9)
def n45d10:=F Wd 548 ((U 1024 51 [0x859f2731855191f]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 11:=by
  have f2:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 1) rfl rfl
  have q2 : L n45T 2 n45d2:=(f2 n45d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n45d2.length:=by decide +kernel
  have f3:=S n45cfg (nx:=n45x2) q2 e2 rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 512 56 [0x9d4e67539]) (by decide +kernel))
  have e3 : 14 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 512 56 [0xa2cfe87466050a87439e50e9f3ea45027b3c9dd1a8d45a24f299431290e84432190a8243214fe973b9fd1ea41e1d500482713ce85f3aa655273530f4e44b3e,0x140]) (by decide +kernel))
  have e4 : 61 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(A (f5 n45d5_0 (U 512 56 [0x2d930964b2e130964c2d96c964b2e024965c194e80daf9d99b5803d500f533912d74755c12e4a7603c807a7603c70be733a12e34061e13d12f624a18904942,0xbed000756a08c44e311c5004e31168c6604b1389d62b158ac67c2f58ac562b139cff5c0603694e64e270967a2fcd0e05e429e90a7e73211cc8442211088442,0x1d0e8743a1d5084e3a1202475421234c4eb158831622758ac562b1a089d282758ac562b158ac41866588c4629533149631758ac56263275004e4e332926d41,0x1908075f2280c8825a6de85e0313d6ce79e1210aec42a39cc8473c610c844221078840301909759f278971e1e0f00000002391ee600000000143a213c7466,0xb38decc22169085a42111085a0319094062501d0048271210a9d632109c5a2d2d908842d138c4984c2609c624c2d93098312110a9e27211084842a710c0788,0x1bda486036000c8403b42300635018969a0312892994e]) (by decide +kernel)) (A (f5 n45d5_1 (U 512 56 [0xa8d42e56f110c84a25139984a25139980632110caf625335044a25139984a660190c874a129088571a491c8e27129988f7f128944980a75c0440301db80636,0xdc7400006589e0012d1691571d0ea8c25a5568124f23d240a3aab0943c0333018e625211080c06190df4437b489406251900ccc37d100f56251280c4e66,0x190c86c2c165900201168c864321b0b45b5e008b6c73fcc57c6f6a0058aa5991baf08f61ac0969e471291c8e47b0b26c14ecd1140c25a6d301206278dc7424,0x30180e75a3bbd986e37c26703c1e0f51ebe1e0f07aa155330003d65030c8b64b2592cb85b2d96cb432]) (by decide +kernel)) (f5 n45d5_2 (U 512 56 [0x1959ee072b358ee1792257ccd54395bad232190c864d369dacee72391c8743aa9db00000000944a259de9af1691b8dce4721b9caa36d460183c720f00c6e03,0x1291c4a00000000024238008e0000526ea47c0c10003a028000a00000948e3a02800003a028000a00000948e3a02ac563041d0e80a3a028e8742523930982d,0xd3b680000000000c06470011ee95a]) (by decide +kernel))))
  have e5 : 169 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6:=(A (A (f6 n45d6_0 (Y n45h 313 1024 [0x2b237591bf8b31f1eb3e0dc6eb31f1eb3e2c8dd663fd71eb29ed6b5ad4e57c6af6b5ad6b6fdf5ec5795ac4e557c7af57558c6317af6318c6318cf197efb180b6,0x18fd3a74b9aae5ae9d3a74e98fd3bd2bd7b0cb1aac36a8c896f9aaf57d5ad9b32f8003018c74d9c0d04810c300224cafeaf4edfea72ae7789f15ab1cb0caa32f,0xb07c9eaa86a332ab2a53c550553f574bca34274a9eaa78aa2aa88abcec2ac6cb0d2a3249274a9daa492befbab58d6af62c0a989eb35bace9d3a74ace9d3a6755,0x526e17692149242343adf4925364902149341024e9b3412759589248e09273bc4f8b158a5c5b444a8c7655589318c6b5405627caa12a4c56d699a5b18d9a95ac,0xac061c8185fbf7ee2fddfb97ee5cb8c6318e65f16088df4c138888088b195ad9979797978cf665e5a4908b125426a6e1452484458916c925a5a49a8525a52111,0x2bc1222c6b959796d4cb6a3671badb5b22126e56996857968576321595e595d8c856b9595ce159595a2c0b4ca5c3ccdccaccacacaec658accaf92bdeccc01f05,0x107c172c032da07c1bc00111bc1ffcf07a90b960f07e583c1e7c1ede0f0783dbdc7c1bc001485be1b13333e44c500f1ae5238daa32b7835ce6f0b19ce11116f,0x143300033dec00c0c3906f71b6]) (by decide +kernel)) (A (f6 n45d6_1 (Y n45h 313 1024 [0x2378ff5c78dc6e3749274d9ab6be929b24861810a458cf959796d4cb6a24e375b6b649bd24de9b979796dcbcb5ad967d96b2f2db9797960fcbcb0d6c19f6582,0x70666d368a957b9ce38b9d1028b9c2e7334adbadcef1de27c52ac5ac3ea8c766554a518ce18cec0dc6ea4af837a91bee3e3c6e3757bc6eb2b6aac8de3e3c6e37,0x5649b298bb197292b3674da6d520a5a800340000000006324d625b1962760ce0cec65b24ab124905d6926a5ba6ef12b9e35760cbb065c377292a37729ab832e,0x822b2ba362b2b2bcf962bd3a4acaf92b529765656565656573bea4acacaec6c93589a92739cd74d2ac495b5a49696926a15b9e83269bafbb333e77bd9f511b15,0x104e4924d049d3668249314d92a1166c902727249a0924e9b34124a6c811595cd98d060318e9b3800000012682049d3668249249694d04093a6cd049d7562492,0x3e15959595a159595f856b9595959595f4acad4f5f267aa82bf0aa7aaa2ad6cd997c00180c63a6ce06adaf802604d8000452682493a6cd06ad98929b249d75,0xacab29e7b97aa0b32aa2f7c2bea7b8c655155557f163d5358f598f18f8f67554f59954d7cee3a882dc6a329f8e471aa0be391c822262a7af8be8d8ad505f0def,0x1f3b7fdbc4bb5a7f3d2ed739e77be799689978969dee5a362a8acaa963981cc6318c632dc6d8e34cf6ef6ef4acafb77bdf74ef7abddafa565797636eb3743cf4,0x1994ee3b32b772d375cca771d55d66515755615535f3b07699c7531dc36]) (by decide +kernel)) (f6 n45d6_2 (G 1722 n45g (Y n45j 313 2048 [0xec652affe490f7bd256bdabab575f4fa4adffa744dabcdaa553f59c75f4fa7d338ead5f48bf4d56c06acc4ffc6af4d52adfab6dbb5744ff0c89f3d40d5097,0xf40fd3e9f4fa415bb5578fa61bcb54ad7ead58ac02208ac06bc4055dbaf16aedd64b2ed3b76aa536aedd64d52a5eb26a80fb76aa69715af4d2e87c6b7d4a00f,0x6095ef82f3295dfd65e09830df3c4379e35e164f9dbf74aefea09cfbe3f18256fe29cea500ff8aaf95cf94ac7930f7987db9e42f3ca1733579b55b7a7d3a27e9,0x1d30269dba3a3a307e85a49d279f7a9f8769886f317a531d1ef702bfe2c52a5f84affcab286f32be76f2eabb7592cbb4ede2b129eabb75941594bb79572ed5755,0x143e82acbb582acba8698487df34b49d377a19cff78ef17b366cf60a2f6210458bd15a2a5fe4dade4de4dade4dacb2d68fc9b5964b2594379d57883d30d756f0,0xae2e2e166fd57171d52853fd92e2e2e0ab442e2e2e5038597cf4fd0b27a54f8817005c353737d89beab8b86eb9a9b9bce1b9bec453720dd70dcdcafab2d6d6c2,0x570dcdcdcdcdcc7f9b9b9b9b9baca1bcebaebc036fdddc49967fe3d3d5fefa5e859bd27449a4c84a3e4fa099f527e90855976b86daa7589b7570d75953e1705,0xeb1a1d635c2d7f1ae46acb9c2e0a416af6423d929694b8a20c87a88cd66a5a7e33714dcdf5372737dd386e6e6eb44173f])) (by decide +kernel)))) (A (A (f6 n45d6_3 (G 1722 n45g (Y n45j 313 2048 [0x4b7fad6c758b679beb2d71b1d89bec57355ad755ad56b622ec763af40f58d08bc7ac5b3e3d6ea3d563d6d68faf65aad1b96cf375a5cd5446a42d2990dc823053,0x545c3c85a52d29688216b8e08d4b7fea5bbca4feab9aae13ea847f5642d5ec9aea6bbe3758dd63436b1a10646b85b7e35c0daac59d19cb46e54fd68df8e16b8,0xd5a591776a29b6f8d16191bba3488d1718e310c5c37090446d0baf969fb878323e29c2c7ba35c2e7f1ae467467516a8b4a2e5e42d29694b4a23a14b46eb545a,0x152d297082262a3e09e7a1dfe38a175fa1e5fa174fa20ffe318a13f53356964b37d2e12d5f8c6191bc1b7f8d8646c6c3290c8da1b9f8d8de0527640c535149c5,0xe9a8bdfad29694b4410b4ad5694b4a5a2085a27be887f8e083cde5e3d989c9e36359235935d778c323636186ffcdf7c6c6c69c3f8dc63aa93420bbf976f57b2,0x4de86e6e553f634330ccb54309eb5b1a2d6b16cf5cd6a2d2ed8ec68b5b1305ea30feb4ad366303e603e9ecbd96b45c5c665cbb6522d037d0bf7d38411e5f3c5,0x3a7b1d35a47626e6e66198c5f9b9b9bd0dcdcb6fae1bd0dd71b9b9b9bd0dcde863bd695aae5a5c623d4627f62ad33e7e6f437a1bd0c379b9b9b8a6eb9437e8,0xd171717145abd714743dd2f4a3352693a17cfe07376ed3b863dbcb48f6e74fcdcdde46e6e6e29bea82fcdce6fe99b9be99b9b946f319eb46eb42ec4b1fad1ccf,0x4b7f9cffa17df8d2f5e5e3cba796ef3a5f69d1f39df42f9faebaeab972e7913d372e2e2e2e7445f0613d999b5d572b336baaea17efa17dfe29c0e51989e8e97,0x2cc837d1ffb2cb2a658cb14593ccb7ef18646c6c30dff9bef658cb23416cb092486664c9f909ab52dfe9aaa5553a6332abe623d13f984f2fdf1a5efd0c7975f,0x166339ecab2793654acac469b31a182030072add370f1b830c90e1b33cd35a0131589a91edcea6c598cd7999fa2e2e746ca6c59be47509f7a40fe3820f3f997f,0x6a6b287487aabcd2b875976b87589a183102ca1eb6b035579a4379])) (by decide +kernel)) (f6 n45d6_4 (G 1722 n45g (Y n45j 313 2048 [0x2cc83970dc218271788d58ac467a8aac33c62293b20629a8acc838c8cab4fdda338dd317769ac591e4c843211d0af64468608a9aca1eb6b035579a57cd13565d,0x65d576eb13db947fdba5359253d578dbeabaaac8d8fac4f6eb25971b72a3e2e677ef2e274605ce41eb87597776ee09ffa44fe38a19cfa1e8fa19bfa64f26cb2a,0x1d6f4edc0d81f868693cb4ffb2e87d3c18687cb4793a169dbace7d6e0cc1965a198d8d660dc4e56833ff2bf272d399ff9608eb3d8cdc66cb474bba5f19b2adfc,0x4d2e9261c379d75d630b13dbacb55db948fdbeb2c929eabadb7d5755363eb13dbac964b2d6db82b136e4c2ca1bcd35a6b6b6dfbb59741538d22ca1bcd01eb4d6,0x7dc2d869ff66a9349ecd9aeb85b29ad366c871c5c5ae046a3f5f53a5afe3a45d358e2e9a6697fde3d34df8cd516af49a8825487f1e493511e91f974954907149,0x185e23cf05c29ac586b98f558e2e2f5e71aed6d6d6d766b16cf8f5b5b5b9eb6abadadadadadaf3d6d63d6eb5b9eb6abadadadadac6a7cd57d0cb7a4afbc483e0b,0x3783317a170fbc198be9ad2e2d2e2d2b521694b4a2b1fc0b96ffd78f45e34d6f96ef34de8635deea9d2dbf19b9bc773eeabe829d957f175c6b3cd6fd19624af,0xecd86c3f60bb366ed9b1c95d7b361aff1761c29db361ce4ac4c70a03b7747a0854e973f8cdcde3040ab135670a03b76e8b0d17162ea2e5f783317e85a17a171f,0x1d35ae8365fa686343d1d183f42d2ca3c717e7d03e60eb13742d626e85ac4dd0b589ba16b13742d718feb12acf7])) (by decide +kernel))) (A (f6 n45d6_5 (G 1722 n45g (Y n45j 313 2048 [0x13d6288254cbc8c88f55ef90f5902edf7833375ff2659ad3214c8373ec8c90c511e371f0f108570975f349f7099cfe17331aa2e9e68fccdf9a6f369f1b367f0,0x268bccbf9c4f94d57b47b96439640172f998d385f06c1c94b5839ea4afc83e834960d20d3b3334a4331a5e3ce2fca6b7edb31b1ba71b03d61bbf2547ac5177f,0x4bdfde0cc5f4d6a0d1ef8fc61e391ed3faf11df9c9f17bc2f5e72bef0671789f78e3fc09e1e2769fd788f7c9ce37de179f27bc19b47bcb6984320d3b44e7d39,0x74d469f4469befd38d8de88dd34d69aee88dd38de8b7a23634defe9c69dce678beebacdf62bba176c57742e5db1d8e9ad1bae5a39feb2862fcfd20060f98317,0x26dbe3634d77c6e9c6ef14d144f4efe9a4d2e39feb8f6fae39deb935a69ad3b542ed35da69a8d8d4d46c6c6c69bff8d5d1b1abb4e36374d35a69ad3b7a172e,0xc2f9ea9e39dfa6c9ac9a77aafa0811d5fd5708154f1eb6b2e5dd0b96b62517d3d79f6f4f3ea0f779d1f29be743d469db1ba71b1a95fe3636363778c6c69b7f,0x1e8e85cb935169f445d19f4e2d3372b5f2fa572e5d172aeb26b2682b972e9762e4574bb1f54aef78ef7fae247bdef713211fbdeb3574174eb2c9ac9a76f6f1d7f,0x19ce9f474741bf42e5db16b4d6bd3bf7bde37379df4162c5b4d6b4fa3a25e8474e5d35a82e8469a5d64d64def78075d0373795769f4744bd08e9cba6b49ad3e8,0xbb46b28b871717adad59752285e5e85ea5f1d3f3e24aeb2ea455717597635452f877e])) (by decide +kernel)) (f6 n45d6_6 (Y n45h 313 1024 [0x1497c5db777dba409b803aab7c0197c2f4dc26c000cfab9d36117322ba74e9d3a74a36946d28cab4df4e948f888b20bf888dfbfa74a47f49f6ea288ed6567638c,0x2dbe0d06a413609b05f03c136049ad74d81ad0110049adaddb03ab5b7c1d55be078f31cd6afcb52d5ec4924935904aa6a3c924beabb0ad69958924b4a6ed6d1e,0x114c57efb3df36beb0acd927695d95be0d06a413609b05f632fb40acf2a4e02b98155fd66cee2cd9c0d68262be925c32f16155364978d4812f127300be2492536,0xbbbfc9c9c6b4fb401d96fd6dad816cdeafa493beabc49788124e60d7c49277557936494d9a0d4af81e09b024d6ba6c2223a5ac6b5b7c0f1eded6f60d6b04bb1,0x8318cdb0cbbe79e793fc8037b79595beeac2b2b600279f999e27b13fc6b0018c639855f0acad5b569595b4013cfaedf13da9fe37c6b506075550606b5ae6117c,0x3a74a47f6c3aef4e9d3a74e9d39baf4e948f83bfd2dbf7c477a77a7c6b5bb5b06b5633b116af116b74b749dad6b444fb6b4acad85657b00d27e666f4ef4edac0,0xb10bb492d3a524f464c492d275a535249b85427df3cf3c9e3c92493b66fd6dad816cdeafa496967bd6948f52dde9d291fd27db447375edadfd3d23e0efc46fdf,0x16ef4ef4edbb6b5bb63176989259f2f125e358924ebaa049398b5f1be262494cbc4978d62493aca8124e6297c6f891fde9de9db12bb57cf1ed3caeddef681ad11,0x2afa4924bc6b1248619024858e5f1be2be924923a049099d6675b5878f35abb576b5af02b5ad6b82ad6f15adaab1aaf0ab7678f69e57]) (by decide +kernel)))))
  have e6 : 426 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7 : L n45T 7 n45d7:=(A (A (A (f7 n45d7_0 (G 1722 n45g (Y n45j 313 2048 [0xd6e6bc6abaff2933dcab875975cab46de0adf1f82b32ae32ab7b5ff9481e2d7f72b5974aa558cebb62d67a7fdadca7cbaff200e7e5b5e1dc57f68f34eaf4c27,0x4b259171c152a58b4e3ccb16e3716d622492c54a96576cc16e0b139f8ab8649258ef5c3acbac8ec95716fcf1587c75c61f495db556cb155fe6b2ed70db262b,0xd98eb27f9fb918c718d0a74561cc7510cab270b46fff7b84820879063188e59e22fb0334827c43249e388978964b1d978964b222d661b16e21c32492c58b13af,0xa1f686b7add0b99cdd45d376254496288890af2520b3313b3b7aa622c58b16cecc49a20d89346e6e5b4fda76e99654becc5a6ba0aed4b426934af93e4544753a,0x25882d9e26622cc85496a451a58b111b1a59a3531e7c5685c3fa9163c7db10a0b14b6b2bf09e2273fbdcb1620e27bddccf85f0b99f0be1f7bdd6b7fb19ac7da1,0x24d4ea1f51051fddc7b6e34b82868684fa0bcc4d4ea1f4171e81a089a0aec121f51a30afbba6969ff61be4a9504b465cb09bccb09d6493c00adfbe4ee589d796,0x51972c1dc493c44727df92c638070723df3f878e0071ff8e7c1c6f86f3c6bc437c868c13ffeb886480e2ff00277fac27d32df0774e27eb40348fc0c327d05e6,0x35f740493c03bb09af1399f0e1bccaf984d184e1924f00397ef97cc38ac059a08ac79961c26f94c2eb1310c901cafa9ae5d06093cf82f3293bfd65e0a95960cb,0x4dd0af9bd0dd46eacea7d46eb538b46ea5a37375ad4ed63420c8d709efc6b9f6e7758b3a3fb73bafdabf3a1a0d0e1c387290c92618283059a1c379d7886703,0x90937fba08753870e1d21eaf340620fb8d4351dc802b6a01414f9140fd9a277e6e6fb137330cc6f427de6e6e6f4373727beb86f4375c6e6e6e6f43737d8bbbf,0x127d05afa089bc02d410226829c05c5cd358b0d3238bd638b8be22f58ba47175e2e1c379d680d7587261920a1d000e1c34a3f0e1c379a6acd0ce8c23d776b249,0x181feb88357418d713e828bd0408a0fc5840aa78c9b3bdc7b6e28982050e1832e41f6fb06b939c870d5c9c29c49c49dece07f6e778b98d77a0b54e93df8cdcde3,0xa142f284e2686b743ed0bcfb43b90fb4287da143043d0be1431774eee9cb972e5d169a5cb972e5c5972e5d16c5c8ae88dcdfd52ba55da7ee85cbb4d72e82e68,0x2355f0915cf1d6b343b049e7c52bf012ed88c5aae8976b1412c5bd283f17b116a13efd42a7582d1a98dfe2b42e2fd48baee8b58a08fc51b13cbc96d91027321,0x7839de50be66b2ff65de9333f39be935a52349ed47ed8cd27f03229d190faaeff36d253f8944d69b6d966f625ec2feec585abd28bf80203e5763603ee15b00f,0x1e1272a380f546fcb297877e01c1e259e7c386dae00757eefd1ef70285e2fbde9c65f789677f28bb99de053a7ececc4d9d7f0970747ff0b38fe3848e8784bb37f,0x1287e6e6e6e29bead6937289fa66e6fa66f9cdcdcdcdf837427f4375a783eb46e6e646e6e863c2fe1ba9d57a8dd6a7168dd4b46e6eb5589ab8759e382f1aaeb,0x8e7656e43494d69dbfaaeb136eae180e98adccf8d575fe5277b939570ebe6899cab46be0adf2782b32ae37baded7aabc0e06b3c3c37285e6e6e660ddad26ed69,0x5c95d62638501ce4acf23499f6b])) (by decide +kernel)) (A (f7 n45d7_1 (Y n45h 313 2048 [0x74e93ad3a5542b34e9826ba5c1b4a639e4a22ef9c1999999e0f6666670fd7a666efc9999ccccfa667ceccd318d99ecf6707150ce0eaf4ce8e4cc0dc99e0f07d3,0x7186e14b66369330398c76302f718c3b85e3bdc30ff8e7f8d57ac5f53bbd6fa74e9d3a74e94f4fadd9a74e9669d3369669595a74e9d3a74e9542a9fa74c4e54f,0x166ca1aed2b7bd9b426fbdef7bdacd5f37b912addee0aaed1b7dbf3cf3cf3cf37399c9c76dcf3c9f7cf3fb7cf27e79e7f73cf2b315bf9e6412ce73cc145e573f9,0x2c49972e3193326631844ddad63bbd8c292ac290ac28ea519489ba4c62137db12193367ded8b2d7c636452b58c824ac46624c4b772e69e6666f4ef4edad66d8c,0xa483de907dfe243eda4d50d961aaa43e4649893124a74dd5092a1a935232485191989892a120fbce90fb6935353778f92416afac24a1ebf40ba9248531261455,0x412490a49bd3275be94d71249bd6d0214924ae2beafa4b24b2c8f240c59648564ee969f24ed926249465baf125e3589a92452d50249c5297c6f91c95892dd562,0xb2fb997d8c44922a2fffb01ad047cfabf7d20b445f4b092475fa05d49242920b497bb124ab55a8528acaacd6f42e5492298a91f4231256fa535c4923fe97efd2,0x2284508a4169088a14b692fc2876bc762e111d88ef6222e5b08ec520b57d6125fafd02ea49214c63982c6c8df11122f88f451a4671fc407a284508b18e6318d9,0x57998e2f5e063417419999ae51acd1ada39a48ccccccd728bef346b68b6a9a4920b42afa4461248ebf40914f5249214c63982cad637c7637c7a8d2338fe203d,0x8e05604cf02bf02a59af7350599dac40cb09889a0d023b58578d9e282e111113338ec4cd63334333e44f66222731d8999999f28d1ada39a48717af1cef6fdf1c,0x1491a38a482d18a3114296d2491a38a482d18a3be9249422a48d1c519f2267b33331d888de798a47d3a5229aa9729088a1493eaed2491c52753a7d7614b1c6318,0x142920b49c95f4c492ab55fa04d492489248a7aa4921484589892fd426a6a4924faa295092491ae85a5c1969f5faeb74c497ea127a6a492d3a520b4628d2f125d,0x95b58c656b61e306b630b630abd7ffd80c7001f3e0665656d735ad693e6a77a80f07b7bd6f7aab97ffda4035beee6801f3e088905a4295f4c492ac55fa04d492,0x135b185bbd56ab7af353bd43dcf278cdac4920b4b0935cc58492b455fa2012cf9a924922482d21498b092566abf44025eed49248539ad693e1168a587a23d332b,0x47db49a9ab692492e573d73f9edc2584bedd73d73cfbd9f96f6fe5bdd9765bf9e42d2ea47492ec81220b48523a497524282d21492c23a49350aecd6b49f34fbd,0x14648a728a3230a3230b85a31c15898bd950f92474729eb421f7e3a58cad4d298a87c535453131248d6a81f2fc92a1a935248c8a6aa146466262492496ca9d2,0x13afc407a284519b18e60b2b5899df1ea348ce3f882e8a114662d27c262277c709731484ce3f880f52114669898bd8c5e3efc90e9bd0d635cd49ad735cbc5823e,0x16318c2a0b8cf6318668866c6318e65f133161515111be3711a4671d8809e13342298c732f899b04a92888df1b88d2338ec404f099a1142cad63562677c708d23,0x4cd10cf91be6666666666663b148cce62668867ceca6f99999999999ef691b18cad6c33]) (by decide +kernel)) (f7 n45d7_2 (Y n45h 313 1024 [0x58b2c66b2c668866c631cc63195ad8c62203c1ec626080630110447fdaf6306b598f636318c730444553560d6b1be3b111be3716d2139c47f7e220278508a11,0x1619dfc246919fffd81de823e7d19f458cababbf8c2348efafeac3bd04ee7eacf9d559f7a2d6b5ac67198e75fc751a47c6fff602e823e7d1f7a2c6633d8c656b,0x50a7249bd2496f67ae1ebe79203c07b6c3c91eda47dc7de2784f1ed9ed9e5ed8f1e3c793d3c1a96c2f85c03c906c0f024ed80b440096db0d8002e00935ac656b,0x10058ccda692f8ab2347346b94b9a6f72c0aaa9801b400172536c08000e030be003e0de0000dbf35f5842a538de0dc395675c316f8e96b54e467df4937ada3190,0x8384f8378000204d040934119ec4937a6f4be282727249bd24924b02049a133124de9bd02727249bd249257e6beb24545656b01801b80026b8080613001f06f0,0x1456556447926604aabaa6ab0a694d71248eb68d25cf242af924ba4e12a49248f2726bafab8923ada34791a724a84924897c000cdc08cfbe007811a46de1b0331,0x5179df34667b3460678c4ef8cf9e76ee7cac066de0e0be1700d236f03c8cc41c27c1bc000102be080de0e0be0780d236f03c00020e13e0de0000815c49256956,0x5bded73332de3f6b6f16f6f580cdbdc238d2df009ae001a46de1b033103c8f8378000204897c00101bdc237d7c00f001a46de1b011103c27c1bc000102be7b33,0x9ecfbfcf3c4491121ec5b2caadede07b181c7fdbd9b5a6e99defb7def7bdfededbf6908ef4bde97b1f06d8e9f6f4b4bc6f6f57d5bfceddbf7bdedbdbc44f1e,0x11311dd6682e1dd4ed63decd3cda09f63c8f22ee7e791e444444fc8f271333158d6333434313d8fe3d9888818c791fc75956f9635c2555f55e54f1e3e40b71765,0x3b33fdb33031331e479ef31bfd6f999a21a09ef77d7ccd1999ecf66b9a819ae78cc4d19f3cec3759f2aba9a2f0a678f1f5b8baa9e66eb1ac6b22d8a86886b0af,0x1bef3c59110ccf1e4999cf39e5cbdde378889e15e3b111d8b8447f08f82de2237d001715be008de37c56f5314bf2a136f1d880889f16f114281633d8df3b86667,0xb84f837800000204e5ee5ef8ac0a227af8dc1348ce3b1013c22332333288a1400ac2ae88bd783c1eafaaf5d7df07ae2b7c1eb2c78f2f5f333330aaf5ebd17004,0x7b76fbe9e37a5f72fbe8ebe4bebe737d0ebe06d810101bc1bc1c0e0be17c34fa89ca1bc1be80703800002f81b6040406f06f06f7039c17c0f09a46de1b00010,0x21cd01c87200000b02eaa06086de1b06f7039c17c2e01a46de1b03314e13e0de00000081397b9733585444f5f1b826919c76208f099cc8cd4a2222855f45afdf,0x223b1d881845205d9411bc01d7c2e01a46de07840041c27c1bc00010258d63dd4ed63decd675f2c6ebe3bebedee872c0ba281821b786c1c0e0e4390d3ea39a39,0x45214291adadaa8ccccd235cad3e346663b158d63333ecd0d0c4cc7911136b3145b94cf1dc45b171d67969975f0b97fe13c3e0f8890af1d888ec5c2290ec457e,0x22332348288a14978227af8dc1348fc1d8819e149067052142af99ecefb7bbe68ccf67b3033c68ef8cf9e77a7c7cdf1496251be370cd2338ec404f0a45ac6815,0x4d7297346600bdadf033be667b3d98198b8cc390acb730358f666697cee1999f6668cc0cf19df1abe3773e79e40677cbb9f2371635113d7c6e09a4671d8809e1,0x37c1a0890341a17c0f19a46d0d8240d6800b44f837802040810025979782ab56bf96bdadfcb3c798b356d6dad966bb66aeb3512358f0654666d3]) (by decide +kernel)))) (A (f7 n45d7_3 (Y n45h 313 1024 [0x412e00af9a2c6667af9a333d9ecd19ae78ccc5a67cf3b5cf948afdf632fa2497c1a0890341a17d8cbe8922c8ae6f7035a17d5f5c370cac256f4de30c81027272,0x401c0e06d8c90369ba06a57c2e01a46d0d8240d31689f06f004081a95f0b80691b4360908809e33e0de00704b80206a5b0be1700d23d81e34805a27c3600007,0xcdcd98bc8733d900000e43905655a7973c8de78f2e8d6a2f632f632022f6a0de0de0b9e3ce46b51655737b82c673971503c078175db64ab78379f643b2dc02c6,0x2af8cf18998a33e79dae7cecef9dc333d9a333c68f198b4ddcf9e76ee7ce00ab1cd70f772e2c7bd9d8cb04d700c10dbc360b5cb8b1b186b32ef6e0738390e426,0x114924ad6547711dc333d99ef66678d1e33698b4d73e573e79dab4a6aea99e3468937be770ccf67b333c68f19b4d34cf9e77a7c7cac77cee199ecf668b1999e33,0xa24888d2040891a26a23a4ee924a712b88ee248d2edd76e7920be485249dd2edd2b88ee2491245911a463281240890b5124929c492b88ee24b691cf2409a690a,0x2f194f1905630272725715f4491a4890d2040890a44924a712b8afa249124348101a428524929c4ae2bec491a47473c90355f2be491abe49249dd23a495c57d2,0x2878f2727b93cbafcdb0bc9ee7e3278f1e3c7b93dc9e571237dcb9322493342e4c163224be28341a135cb8e4491675737b82c66b57250b8ae2cfb3e56bab7a6f,0x16262585c040406f06f0beb971c8c625f39bdc17ce75f05c0b81a7d43286f06fa000001c0e058ee1eee5c58f7b33d70f21a1e33c87916b971636b4d685ded775,0x51e33698b4ccd73e5dcf9e76b1dc3ddcb8b1ef66b5cb886887e26d16b97163630efb7bbe4bebe4e6e73734fa8e68e6e7345ce6e73739b9cdc65cb88df72e508c,0x4ccccf7b34403304662c333773e79d99dc346745c33333decd110cc0f18998a333773e79d9dc4770cccf7b3303c66c34c333773e79d9dc4770ccf667bd999e3,0x8311a8888d9c6eb6d6c7fdbd9b18732bd12f80019b80a6f801e04691b786c0cc41c207dbc0001023b88ee199eccf68cc0f198b0ccddcf9773e79d99dc346735c,0x5247fd2fdfa446c092485393ae33cb78297bd5142abffff7d8cababfff4492fdf06d5823e7d55b2ad88d8054666890d86666b9492fead4b972fdfcbcbcb029cb,0xbb25686856656563bcacae8d8ad0afdd0acaccad742b2b2b32b990acacad72b2b6ca2c0c629b65b0ba31a17df1c9a62b4cba52d9e76a1524981548fa77e7f7df,0xacb13e6b16333372cb2dc32cd59ab2cbacd482d324ab2221823726feab25eec492f16d2496f4ab7b5466d693e6acb199b5adf7f76b5ae6b5a97c25df412d220b,0x1ecd7a979fb7f9f8dd825fc6f53fefbdfff77f0cff87f571ff7bff49effffe88d693e6b1c60d58cdcddd5566b78663566b77656d4b5ad6b77156ee4ad59633,0xc7c7b9ce61d586572bdeef1c377304a37739c9e9ee57bcfbbfffba55ee59859565ce8f8f7385ce1ec545d1feb8f709e3dce8a56b75ba3ea5dfd5e2af0efc3b25,0x88a387c4da3bf36c54b15af7aefc1b132c4ea7a4bea865381b578c2ab4efc1b7198697b35c61456a9df8371d92dc66e32a2a54efc3df1877e6d8697b72abaec5,0x56333333371a27daab21f7f8534406df2d7d45ad236f38bb9eb741b7f73faa19481a8fe2fae7150351fc738ab21a21a23913738ef7556448e16cb64444331e79,0x2b1ecd5553033e76e3ded8b5]) (by decide +kernel)) (A (f7 n45d7_4 (Y n45h 313 2048 [0x41a0009814703b000000038003d600ef3ffff754ffbfffffffffffffd2ea8e7fdbfffffff77fffe4fffa22cb366a5cb54d48019b965b06db0d9ef5659ceaacd9,0xe12fafef51cbaee33308ae596333373bde6c33bbd739ce7365b2e596306ae580fbd3596760db61ddeb9ce70e00e2dfa78018a5f00f81825fddfff521b0000,0x804d7018000013000069d2d0409193548fa40efda0929c562492382496582fe2fac259160bf8c5fbeb08fbd3449cf164f3c8653bdf1368677f9e6f94df4c4215,0xb1254cac492fdfa04924e4e493d7f5ba7e94f5a524925d3d27abded4f88eb5ba4a8d58924a329eb4e9492852a9c191595fe9ed0d80000001955601f077ee0,0x13449a081248cc2a47d3bf681fdec492a65fd26dbfe929c504924e4e493410249197548fa77ed099892890bfa47f7fe902492727249a081248cb2a493bf684485,0x1592eb2bf7f7f7f72b2b2b2b2b31ca566414ad453587df5943efa8a6a94555568a757942e599f7ebbe1f5df14d55584b3abc96358ccccf9d99b4d1386590d17,0x2deb1ac66667ceccda6d344f7590d093432b2b332b2b3a9ded632aca56b959afc95f26454af92be4accacaccc2aef663556f7f758af9e4ad75cafc2bd959925,0x140978938c32f8df236ab125bcac4924928febe243eda5b50b1523249249db37f2dedfcae356f8d8bdbb7b7ad75096dedf38dedfbdb7f2dedfcf3cc2b56f5cf,0x171875d8ccdbbef9b381722b5a62942372c6b532eac46615860552192474732cb36555b4d8ea09b9935085aae4e298a9313124975e77dea6c92f1ac49351935,0x207f7df003c0b6907e1f800200420e177e1c6b8cba15ef438dd4c4c9b326ddf7f7df364bf4dfbef5ccad06995505dead48ca284d826c1b19631c6217632918f5,0x1f3cf3ca9f37bf3cf1ed7e3dafffc7cfb58f9bd8f8d699c56342d31a2a99a5586699b5492fd249613b292ea5d249752fc935bfa7df000d800001995601f077ee,0x133abe2fc4caf5fd334a6954d1ad9e6855a3a99d5436a7cfbcf3fcf3c444c5b21a35f3c721ddf7bece3deea77bdf9bdef7a5ef4bdec77e0c3bbcfdec77e19d5,0x85a344be5f4c492204d4b86490c324e5e2358d0ccccccecf3b3cf7cf2033ceef3cf66854fb99115d46814fb2d6290ada33ea7dcc88f457519e53ee64457519b5,0x3bdecd22ef78c2dffe660cd804c7f67e7b21bde30c338ad2b2b6a7ffa37c419066b49f34d1af86f7f8def5bffe884020cdf7f106005cfb4f9f641aeef5abf492,0x1bc669dea1e5f9df3f193dbdf7ad4c5fa4d624905a34cbe37c62c2491100967cd4967c9278ca4e585fffbdef6695778c5ebc67deafcef9df7ac2b2bd9fff9b59b,0x47fd877a09dcfecf9d6c574572b976dcb393f28eb96b1b39ca5cf338de5db318edb94b9e4e7e671ad9cdadafc75c9d1f6b6b6b6b68ef5e3def7b34ebbde30b5e,0x99a5358b326ad5aa2f4d52b62562e9b856e3b1fa8197bd490951ddf7b33ecbcf7b6b77bdeefe3a8d233c7fb05d04ee7f67ceb63de8ef7e337bdeefe3a8d233,0xac8d6956ef566b530460db77bdeadd4eebd36ebde9af5c7667b77bdeddea5decd8ef6ef7abf7bdeae17d4930b7447acdf089d58abacca6c0ac36cad4178eb37,0xb13a8d6aac3356416e5e97519ba274d72ac32cb20b45ba6e570d9ae2f6364bd938fd978f615d96130866d4daacc95855d7995cda29b6366bde9aa5364ab21b15,0x48592452b2b89248deaa5866b4de2b1a8f2491c35482d31af2f646ad5619a6d16fa535c49239d2fdfa4092e79249215d91bb59963605ea69b6558e8a46e959ba,0xa1ac5f3c372a9efefee6c550ae8da8d8ad75cace0295f8566f953dcafdfdfdfdcacacacacacdd2959bb52b5b2d65a596cb37cab65a5925d20b482d8b2c9ab65a,0x51122cb15a576520b4bcb219c52b2b37ea9efee857ee566f953c4f1172b2b2a56baeb9595af46c5746c6f14ae8d8ae8d8acd7aa159c152b]) (by decide +kernel)) (f7 n45d7_5 (Y n45h 313 2048 [0x166124bb77a70571d5d4920b5deaef7a92e92490a492764e02bb2825a5fbb38c24b21bf5593bd7651bd55864166a5577642c25b5f5ef5d936aa812fffef5e59d9,0x2d46b511ad4388be7871951fbdad38aa8d9c9c6a35a9c667198528d7ef6a358c6f199c662223189979796888539688885fd51afde8c49c623188bd1246e5a294,0xae794691d4ef6b1d4545bdda8b9e51cf558e92ac667bd99a2199998053531f27cecd8c33be666911fbd1646b51fbd110e52a351a8856d5afded47ef9c6ce1c95,0x8f450512133e44cf6666666663b49199cc4cf91d8df3c1999f66779ff9981f4ce8cddc4cc4cd23348da9b432b8aa647372b93a6ab95ca348ce6aef673951ad4,0x17064f40766f84bee1d903d70f5f348c11e43c8666679104f09e43c8791e53878f1e352a675d4cf1a366560336f0705f0b80691b781e46620e103ede0000813a8,0x267466ee7ccc4fa778ccf9bdd8ef9e0ccef1a303e99d19bb9f3313e9fffd6e9fa74e94f4fd29e9e9e73e9f3db279d3e8a13eb74f627e94b4a7a7e9d293cea84f,0x4ef9a333d9a3033c6efc9898e1f3bdef9e6f9ecccccd799999f4ccce67f999f3fdf3c199fe68c0fa67466ee7ccc4fa67b3333e793b2bbe6f9e0cccfb3346607d,0x237c4cc7f01be3d1348ce3f880f4508a3344590eeaac8b2c5755d976561825b855764eda9e317cd233ffd47de823e7d0f7a287714ebabb2ec9f6f9ecccf9daf,0x3b11111478a23c89ec0ef9dc333d9ecc0d19df6f66af8ccf9dbb9f37cf660673033e76e3be68ccf668c0d19d19bb9f3313e9af725b9c77957b9ce4b1cbaf2eb,0x2bc578ec63ef170b87753b5e033bdecfbdf9b709cf1f7ec4ebc4ebc4fb38a3e547aa7389dc277088889ce711d8af15e3b170b84474e94d371d88fe1d8888a315,0x14960336f708b925be007ad6e001a46de1b033103c80fb780002046b1ecccd2f9dc3333eccd19819e33be357c666ee7cf3c80cef9773e57eea76bdc7915db779b,0x9a0b87753b58f7b34f36827d8f23c899c5df93e479111113f23c9c4ccc56358ccd0d0c4f63f8f66622ee63c8ef7dbef7bdeff6f6dfb48477a5ef7b1f06d8ef4b,0x9f22226d662879d4cf1dc43cab8eb3cb4caf1d888ec5c2290ec457e111dec4452058cf637cee1999f667fb666062667c8ae62b1ac6b21e554344358578988eeb,0x14c771dc6073183c218e6378bf8bf8e71dee3bdc1eb87af9a46790f21e433330478444f24e1e3c8f23c791ad9e65466666919f28d1998ec56358cccfb34343133,0x1de31fff8c6306669833e778d9383346667b3fcc80335fa667466ee7ccc4fa688a58e263184c6072fe0731fe080c77f9fdc6280c600c7f18c631dee111114b1c,0x3e1f03d8bfacacfe23ebbe0078036907e1f808a00420787c1cabfffffcfdde7ffe304d5fffffbffffc47fbde63cff1dee3cfdbd4bfc6e7b17f1bff8c609c63bd,0x1fffffffe1976dcbb6e5be86f76dcf8dfcbb6066e1c8203783783b675f3b975f737d7ce6fa1c0e70721c8737c0efc81f90e4e00001c8721e0e7e9f7c003c0000,0xefffff11fef20337be5afb866e0b219a22208b9c9b9c778e7b0ab2223b5b2d910d10ccc79e4451c3e26d3cfea7fdfedfe7e373dcbf8dff77f0cba25abfffff7d,0x187fff9ff78ffffffccc79e447fbc37e1f7c21e1fa7af0d8001f15f00f81ee5fddffe230016f804d70036907e1f808a00420792fff7fbbcffffdcffd6afffff,0x990066bf4cce8cddcf9989f4d1110af2b9d6e75cdbdb6b6d6da6dd7af34e938b6d7cd233fff9c57a29eee7823e7d0f7a96fccfffd13fffffc4600ad5fffab85,0xfe16f8de31bdf98def7b3e8bb52c9c631dde318ff08057fc6318c631bc631bdd4ef7bf37bdef63bf061dde7ef7bd88a3f5de962383334c19f3b3e0cd1999ecff,0xc7fae3fc8ff5c7c7c7c7c78c7bdac5322fae3eafcf3fee0fd2e3bff8dfe7e27e57f1ef77ffffe3023fcc6dfffd4ffbdeff13ecbf8d5ffdeffffefffffffff11,0x1df7bdbbdeaff112d7c793d51b9fc58f1bc798251b9fb58f1baf15e3e7dac4ff2fdac7ed6371fb5c78b9658f18f3f2a2e7963c63cfb28fafd71e3f6b1fb588af,0x1e9605999913febd87bff77ff7bdbfd11ef7bdee0d52f71e77a6757b15f59999993f8bda67bdef4fd2e3bda9ef57f7bdc77bff9dbc9999993f6bda67be77bd,0x99f5ec31ba6117a585666645002f61ed5f7ffc7a3de9988f7bde99e5ed8e9835]) (by decide +kernel))))) (A (A (f7 n45d7_6 (G 1722 n45g (Y n45j 313 2048 [0x682d35172793a0d168354817d027d06d06a95959cc7f18c5d07aa727053ddf4b84fb7aa835541aa789d06a03f5631864e702c32705a432715a190c527ef9c9c,0xa9ba0f9d20183d79ea2e2ea419fce0799d0b1f40fc403f03341fe68b17b6b1b58a40ffe695305e858b8b249f11e99305866a80bcfaf8baa427e0527178a202f,0x56b6522e883fd6a883bd6b83737a6c599990efa1cf6666b559107d1589e9b971727171694b47dbd714cdd145acd62d6ca459a1fe658fc5c5d4837f9c0ff6163,0x27eff63f135a535fb1d8dbb1529ebb63b1d8a3b1e0cc2d1ba12f375aa198d8998a198a1b9bd1990ffb32b2b7b2f65ad171727171694b47e7d714ccb97516b053,0x339b152d20df5a56c5d379bec5017ec4fe7ec7ad2b5b1d8ec549fec7628ad6c4dd6b85aa2d198d8ec5077ad7c4d4b4af89a21f5a33139b152d20cf5a52d6bb1,0x1b8c5d22faf94105d4bd36ef433e83fc9c9e3c51e56efe83bcf0765433f6f3a5a2fd4683ab2f4968dcd5fec50a79bbb9fd8ec50979bec507ff5a54b4aeb4a23f,0xf40f58fa060cfd7c7d03071897aa74520db3607ef5b3a076f3e908fda2fd1e4a83ca91a2fcb4964f9d64eb28843f2d3499335d63a4748b24b131bbbb376a777c,0x368ba14f0629a50795265fe71a4fb999a7166f06032884fee687061630c1a3383390e892a1de9cd8ef4ed8706359fd03347fcfa99b3350cf965f1717a212fe74,0x329a79f40c1cbebdf40c31a6fb90d3350d7967f06032885bee68706d63383063fbf19c18303c750e290c03ca1a075c436cd215feb5d637d3c6e1334bf6f317,0xa04f8d8d8d8d8d8d3fdf1b1b6c6daa67e36d8d8db54c7a97f8d8db6363636d8db636d8d8d8d34ffccb478b8b8ba17fe62fd7d8549d0307f6fb295f481ab6f,0x1799ef23d98fb30f287ef2fde3fbc6fb542e8f27de88fd0ffaf0f295e88bd0f7aedf30fe61bd10fa1df439f1b1b1b1aea3e363636363505fc6c6c6c6c6c6a05f,0x2a209c83751ba8dd46ea3751ba88208986e44e28dc8b6a379874c3940c394728e20820e23ba7032d3e0c065c9d19df634fa1674677bd73b03ae303b757a7946f,0x13ae3039a4937372493737249e86629692f23751399224f3256563751ba8dd46ea3751ba8820dcdcdcde117cc379969bcc37986ef237b6629e46f386ea24dc937,0xd71955fe4bac8ac7f9a6a3fcc032d7f5595594453fe628cd164862404750a31603f6f97181e6241053c23667e74cd38b57830197270a1ba7011dfcc677bd73b0,0x55882190821853219030182004e0870e9532707dc6a19903dc6f60200ac0161ee00a0e21a80a01005111d5938583eea20821e55a91ab2262baeb21c9cab1a32,0x30bc0a5cdaceec3626e6fe48adc9167e052ac6abdc26e68116fa40c7ee988e797c18a42118fb210c8464f26c8acac64423cf5104742bd91381822d860319364,0x1e0527178a232fa0b4d45c9e4c66648fbd1efda64acad93c9b265fcb86e12080c138bc4e6e58eed455650a1624289c64ccfef5c674b939563434655c6f695781,0x63f34f35271776bba30a5df76b26b6e045c086117fb20218a017743868d3ea70ea7f71a870cba5d029581a8a079a262bfbb939563558270b8ce9aee14b9a7826,0x49c189e4fa9831043a9d7f7fb974ba086ac0a818c3d4587cc02bceab158ea0c51978a0edee9d97e85e5d4c1883ee3553aeb865d2e814ac40351618af34149c5,0x229296efbf74503c8ee64f264aeb85904a4e558d0d19571955fe4bac809f3618a4790cd77a40c7ee988f53469f1d311cba5d2d9e0c702ac0a99b8e162b1d7527,0xfa1c98766d4c987ac580a61b60799836efb2cdd80f5dcd35ba4f10717d5d6795a269acd24a4e4483ba4fdc68bbeff2651bda45d2e92ac9c2e0fe7dd4ac4104cc,0x9dee0e79d5e73abacf2348a6b6c0ae96fed79f656e435fe7c067c594317e60060f9f40e5525fd0347a0718e7d47d14836c0062f7f41a3b018386f3ac2977d75,0xfbacd21832ca1832e6074035c86f421f3836738300eb93a338a4300e00c8b780601f61de1d749e7e50717af75b92b46b3cacd35a3ed2349d5fddc8e93c3ab385,0x1acf2348a6bafd56c35c6d8942c06b74b220e2d73abce75759e46957eab47aad86b8db128580d6e93c34a0e2f5ee0ff9d5e73abacf12249cffaad1eabc5bcbad1,0x4efc9c2d62665c8035d67878ff3fdadfefcbaff23b1bdfdcefb73b0e1832e4eb90d5c37d8d2023b7274677ae4afd0681d7181ef0eafee75626fc9c2d73ab3ab,0x272883abaeb85d75d75c2eb04eb982eed6e776e0d5e60bb888b4d9f1ee8c5ddcdc95d626721c280e4dbe7569bfceaeb3c8d27f9fed69c3f656e4722234757f7,0x9f4f14dcdc59c2452ace92a0c5b8f4e319e9a6eff45968cb17d61dcae7e8fe0b791cfcba4f1c9f739c870b59e1e26df05707bfaad9f758e7dd6e43907fb9c5d,0x9b0f38070602ca1832e4e0d721a10f860c038a4e0c18313b89e8d6e49ee771dc8])) (by decide +kernel)) (A (f7 n45d7_7 (Y n45h 313 2048 [0x519bbc7c3e1f0f90f923508c8d423230f87cd1f351b06669833e7783c6e0f2e0cf06667b3bc6421bfd53c66bf26783e9e0d3067cef078d9383334dea86666783,0x1c381e0f763a0fe83f18c7181fd27b8ef7bd4c4c664a989f72b28a17e63281f7ea12359e9bd140fbf5092465a286b1a9155a935a62152488ad6fe6d03e1f307cc,0x572b94b318b1a4746f74235a8b9e519f3b58d6333458bb338bd99a1a19e654666be4ccc4cf7b48d2cb2963981c5b0b6318ead8eff3fb8c63bdc61659ca5a96e,0x513a8b5525aacb1e7566e8b756433449cf12f3c8651229be989b097cd23f3ffd0ccc9ea023e7d0f52468f6cdac691ac8d4348da9b4e5728cb6aa35a335f2b98b,0x1313477cf6667cec4ef9a333d9a303e99d19bb9f33134688b224a5591658b72b3766e9255ceef4faaa4855ebcd30460b5df348cfffe735ba53d66e08f9f43dea4,0x881bb099df1c09a47d5f882e8a114662d9ec37c6f8f44d23e8fe203d1422846f999ecd11282ac860665bd4c4cf9d89ef6537ccd1999ecff3200cd199d19bb9f3,0x3f8d59c3cccdf52fe7f9fe13336b13313d3a41786c452a2ec4f8889f65fc446f8dc1d89ff11fdf88809d08aba511423fafff63bfc7f1ab1d888fe3f88888fe11,0x1466ee2662600b2d9796b2cd95e0f07d4af7eead95afe5917f2fbd5965966ac8b0199f3bded637f0a86666666d3458cccf91d8ac66666fd950ccc4ff58cccf91,0x173afa2d7d11172f89fa575fd10f42821f4b0a7d01c88080e5eedcf16cb646f89f751be3d3348ce3f880f4508a11458cccf91d8df3c1999f667fbf330335fa667,0x27ccc4fa77d16bf7eaffbfff9fa1f03e07cb82825953e07814f81f4aca17dcbefa3b96e87e1796fffe9555c07cf85f0e3020207e1f80000381c08938e444778e,0x43c111f0f8889f95fc446f8ed213fe23fbf1101422846afcfff4b6b57fffe0f9f8fe3563b111fdf8fe223f846f9a2c6667cef7bbe68ccf67f9819afd333a3377,0x1079f2e2a0ffe79f07ff3cf83cfa5c507f41fd07f41fd079fa5e83fa96d41e0f0783c1ffcf238c941501e8403ff07fe0f0783c1e0fc4b201f7fcfd3c012e2df0,0x6ac1e96d6ac1fd97f7bde8e76ffff3ceddbb76ef7b79dbb6f7def7a9d44995fd5fdef7a9d34e9f53a9def79edfef7a9dbe6c57f9fdfe7f53fef7b7fe7e87c1fd,0x53d89fa52d27d31e9ea9d53e3f4a7a7a4fa1353cd9af41f33320f0783fa0fe83fa0fc03c1e0fe83fa0f0783c1e0f201e0ffff364bd8717afc36ecbd7afef7b2f,0x29716f83fb2f8f8f3c7873b0027a7a7a7f9dbcf26667b763f6bda3e3fb76f3b76dee3e3cf1efff4f4bea9e9e9e9e9e9e9f41f4f5d3e84fa23e3d3d3d3dc1ab7,0x298c22224e2f0783fc5efde99797960f232c1ed436aa76d7a97d57cca077a90e3bd48400da2f61c5fd92faaf5ebd31accccaf5e0f079fc5ed1f1ebfb2fbe0f,0x38c01f2e4a06d8f81b63e07d30286318c61d843fab8ff09755d83f8036cd9c60807daa808407e1f8000067c43b1dc6318449cf3bdf3c5913bd4446a221c557ef,0xa5e6ca62a14951762f397cf363edf9e79e35b38de7dbc45bd30ab7ce37b7b7b7b7ae7f6ede12dbf96f9ce5bf7b6fe5bdbf96f6fa1bcdb6309fe3039ff9fa1f,0x476223f8fe223f847cfc7fffbff7bd6f99fc5322fe3dffbdef57af114f3eb8a9bf89fe27f9e2635f131298a5f03c01f25e5113fcbe2379e78d6a354b19e3f15,0x208933dbbdef7bdba9def7a9def5dd4caa33263d3ec9955cbddd8533acc888df13febd84444f5f1b83b484fd847f7e220278508a1172f7761c36ec37c7a23dab,0x88889ebe37076909fb08fefc4411e1422845163333e44cd182ecccccfa6666663b148cce62e5eeec386dd84cfa23dab1d888fe3f898fe11ee3b7fa1ff7a87fbd,0x718032e6a09c54f99e153e07d37286318c1bb0680571fe1362bb07f0042d823006087f87e00000ec601dd4d2a3326663d3ec9a55cbddd8535acc888ec5002f6,0x1eddef7a463bd5bbdee3a9d0ffbd43fde8224cf6ef7bdef7bdba8667d3ef7a678358cccf7f9999d0600633e7cecddd3ded10c3a6cd55634deb83ff1858f7f99f,0xe300b2ca58e771dc63181cee3a184ee0db29f4f09ff7bd8ff7a05d566667b77bdef7bdeddef7a463bd5bbdee0db29f4f09ff7bd8ff7a05d166667b77bdef7bd,0x49faafef7a6317abe66657f7bd5fde98f7a537fa691f7feafef514f7bd47fa85747ceefbbdef7ddf71dbe69198f77d5dea773fde9d745744cf0b60f07fe30b1f,0x13773e6627d3ee0dc2f709dec7fa5d966667b77bdef7bde918ef56ef71de8750ff51267b77bd4ef4fa7def4cf91fc6f9e0cccff99de7fe6607d33a33771331344,0x9fe667d33773e79e53c2ffcdf3c1999ff3346607d33a3]) (by decide +kernel)) (f7 n45d7_8 (G 1722 n45g (Y n45j 313 2048 [0x5446bcd5314c8446a8d5e6ec0fe42b6a213cff9a54c532111aa3512af1335790adaae1491f70f0914396544a8951a40474ca357aa6ede2110049fe91a418cb17,0xc7adcc1d2137c83a9c9b849d8be6a8cc90b952a27afcb4d264cd59a2e916496263777d9aa76a777cb8c5b70f66e1bc7b2489f354c532111aa320e6ec0e45b,0x21bb53bbe5c62e9cd5ac6ef244d51b77e6585ca9337fb9a3376b2e69734dc7459d171c3391648354e4dc24ec59b9fe7ce812ecd227ce9ce9ce9d45f51eb25bf,0x185b2129392b19d76e3acf734b0d71955fe4bbfc89f3e7cee777455eb9f38e19ca0a40e307c96779655b9a04bb376b2e69734b9a1d1674744bbf1d2e43523777,0x6334d9d3e820de89cd39cf26b4d35a7d16e9f44e69f42ed35da6c3d0aefd9e88699dc8f6777c3b8eee6f74cfd9dc6677b629dd0fb79f76fb3bdbf67767dd65d,0x18c1e66c0db80a76e2f7037623b3ccf986f3407a9ad3c4a609868cff5046a271c3037ccc1b77d966ec8dfa89f3d017a49f54b515a232f492f896af3f4fa3a19e8,0x9e9f5579ff30bafee34e93cacedc77733f1ebce7575a35f16b65bc759ee354b7f6bcfb2b89287fe01650de687c8c6b4d6d68292bffc8c23d43068d3f50472f7,0x4e46ffe69b498acbb5b2570b223d758275d669aff35976b85b210e4e558ceb86292b1a3499571955fe6b875976b85b210e6be3d79ceaeb46de2d6ac3e3acf71a,0x35ca9565dae16c8439392b473e2d6adfd25634693d5eaad1557f9a9aca1bcd0ef1dab303df206006471fa8235268c1e601c1b7014edd16f77d803ec07af3e401,0x242b11ea9aca1bcd0e8676b4d6d62df206006477fa823571f183ccd81b7014edcf5f81bb33ecf3440e6d626ad07dc777272568ebc5ac96e92b1a34e2de5d68fb,0xbcfb67df4100b642e90432203f64208c9e4d911e78a402d92e1b85e44100497e9244a1831491fab26d3ce80f9d3d0ede60860a1f85d50b6e90dd23df27e480ca,0x2282f4c5dda7ba9a8a0beba294df82146a04f16377138b10acb22ee47be2ee058bbb516517c773b91eceef8771ddcdee99fb3b8ccef6c53bdbecef6fd9dd0fb,0x345e3f44f7f4d7753279305c6aa37aea902f82e363551a282d4acace6ff8c62ffbd4cb2ca3efb518fb202c5323e3f4b852a7a816537f188a4e291a7ee3141c,0x488ca42f473cceb3b1cf7a33c3baeceb3bb9b5edc85bb779913f7b26e860a8fff76eddef7b74713efc73dbb76eddc147f84bfc0a4e2f00b1591541c678a27cf,0x154c57a18af12a3abf027f9863191ea9bb7885e1cc3a7b66280f2af6aaf12a34808eeaa8d5ea0e8447af3fcff14857881bd5e254e485fc61f95045b8c8f546961,0x2a2670b2669514079e2fa124f9047d20f892c4c6eeef43e2e9da9ddf2e3ef349ffc8507ea0bd5f228957903ff9a511e2545551cbc5045b8c8f552d088f5e0e59,0x1be6cf0342261ef350f36bd1ebfc3c7e1e387d63eb3827887278f209fe3f0f1e26cc45c750e4f1d7a3bd1f2af1f841f0dac1fdef00e31c9ccb663766293ffabe4,0x5ba023a651abd5376f10bd4654dd3a80c7ae258bcc98e627993264c24e72008e933128631cc99e83f6f971e9dbb53870de69ab300938d2023bdd8b01ef18100d,0x82cb408f0582e37d1a0b29df042ebbd75482fc171a0bde20b8d0582e0a5ef272c4f1b1a2b0a102d91965acb05058a0bb7583ac2f1f58fac512af20af57aaf12a,0x579fce5457c2098fff287f820b9778b97f2d013c160b0582f967baef5d44bfbc417bc417bc4f6fc14b5e523e187f1c100b656d2b696416ca85f65797a86f66,0x1f5e039abdcc849e25477e7c83fe618c647a83a111ef149f8a1a7ea59cfc1a218fc5cb39640165b78ef105ef1f2da56d3bc778ef105ef1f289fde3bc5f92a88f,0x542f0b34f351fea523e2e41541bfcc822592a2a18f3cb9916e323d54b4222f10bdce63ef0efa7ad72e56a2eaf20cfe64112fc4a8a863cf2e645b8c8f552d088,0xa8ff])) (by decide +kernel)))) (A (f7 n45d7_9 (Y n45h 313 2048 [0x1c60309257d8cbfd67456675ce4ddc9bbafb197d124b8cfffb81ae6900e47cfa6312b8cb81c0e492ea19a24cbbb8edf348fbff50ccfa4f7a8ff525d777a925d1,0x74fafd7ebd384ef5492e3bd58bc2ccccf63c77a4e3a691f7fef63ef7a4f7a8ff577bdeddea1e8e316367394b52dd8c63184931fe1d8cf9b8c101847f0b184b0e,0x53f4d6e7019adc067480c9d4c2a975019019d29e70194fadf4d6fa4e7d29fa53f480c9fd4df487dea5940674d6febf5d6febd3ebf5faf4a7fafd69e7f5facfeb,0x291f7f43d3ef51feaeae8e3bd4ea19f3d9999528bda67a889d3e9a277bde9f709d99526a9054fa7843cfeac7a66b7288ba61f2d6fa6b74f526a9ebb974a7a945,0x74b5ba6fef4e900536b7c0377c361f87e0000000af57607c0000e0968280277e02e12f2b3333dbb8ee0d23effd1ef7bd47faba3d144449999534bda67b8edf3,0xd4b57b124969d2ddb7d55b4792495f2a5ca5b41cbb6eeb7d3a74a7d6fa74e94fd3a6b7d35be9d3a74e9d3a569d3a74b74e95f4b53dba4fa52d15d2dd3a74eb,0x835a09ce5fa7df0683520fc3f0be0780f241f87e09002c15681f0040810277e0d6800b4401241906adeb76e6ad6df0536b7c0f1e6b5ad580ad693e6b5ac720f5,0x3b6f3cb5bb3ed2d25db52115dec5a298afdfabfef91b7e929d5f2f8341a907e1f85f57d0c321864b11561a8c325c370cde0815f632ff8939082fbdff91b7ee,0x11ed93d0f6c93f4b64fd7bdc193ff4f06a57c2e01e483f0fc120058cad03e0000704b4d4013bf11013c37efe9d2c69edecf5fb880f1edfffed6cf2e7b61bdac55,0x15dbc0003b1e3ceecd6b9092f6fefb3fb8277b9c971401ce04f4f4f4ffff4f4f540b5ba7a7a7a7a7d6e9fa52d3a53d3f4a7a7d6e3db27a7a7965b9f4f5d3d74f,0x1059aac09a66f00001cb971db633684d473f5ecfee073801ce0378ad3cb9e6fe78f5ebecfedfd502f8bcef5e77f80d536a1f87e07d93c0b9e069f641652b417,0x2bc578b4e2b395a27389ef09cf09cf0af15e3d85a27ec3ebbc34384f2e22222ced59726b9bfee5c87af67fdfea85773bea426b81b0607e1f84f66e04d70373d9,0xa7b77a74dfb972f88eff7fa7f3ef4f8d3dbd9e3db5ebd9e0ded67aedbcf3b3ed2d45db535a23a75ef6285b3bdabef1ef2f706b79b78e73ce3ce3cd3cd3d78f5e,0xa4f49e93e7a4f57ab74fd3a74ad29e92492492e9e93d24f8f8f6a7d6e9ed4fd2969bd793d3eb74fd3a74e9d29fa53d3d3d3da9e9a93d3d74f6a7b5a9f1f1ed,0x2cbf5292f39eafd756be86b57a5ebd27a79bd56ad29512b74a7a79dc5d2dd37af56f5bd6e9ea816b74fadeb76a6a6b5ad6b57765ae0cd6a8f5640958f8f6a5f5,0x2d731311d1d2d953a473a39d35352f160d0e0c927d5139c7d67170b4508a4c57efd5d5dffd5691ea6fb1b7da935b57567beafa3a3a5aaa748fdba3d5a6a6abec,0xa7a4fbc9f793ff5e48e9e793cf279e493cf5e3d7989891d2da548e9e8f791e4797663284f493ce9f7bd7793d3cf1e4f47ec931317b18bff1d239dac6b9a935ae,0x1f1be2b8afdc497e5fa474748f2409a92492e15482d6d214265b196d72e20b97cf1ed3b544ba77feffd9e3c791e0ded6daedbb3ed2dc5db573cedbb168a145da,0x4712721651cfdb6ffb8277b5a9814139c95c57d2fcbf48ebb24792040924905ada42863e3d5c57ee24bf2fd23af126b11e488d90248124925c4a905aec90a155,0x4f1e3c7bb5cb839b6b7685d7b5e1ecdeedd8f1eec7be33d8f2b899fdcb90f6dbfe92a35f26685c98277b52538a1f87e1715c49e3296f2a59f67cde0810e5cb8e,0xecf73cb93bee0e5cb839b63368614737c4df638393bc73cb8e25472e36e5cddeb9721e3d9bdbbca91767ae1ef0f34f6cf5e3d7ae1eb87b7f193cb7d5a7975d7,0x165f0bc007c2f5fbcb1782f9df34667b3fcc0cd7e9999f3b339a7733e663d399972e4dbddcb90fe26fbded542eea6e5cf36c66fcdefcb972e5cd9ee0f9970f35c,0x7ffdd967795ce232c0f9f06b92d05a25ebd7af1e317cd23eafef05e453dbc05e946c35ebc7d1f5dbb747a37f18be691f57f781741c06bd78fa3eba7d1bc905f,0x9b4da7776b7a6d369ddfffcdf2b72dfbdb97fb7f7efcb41bfcb7ef238d9f1197fe5ff967c0f86597b507ef3f96fde7c0fa9b50cb20080cb7ef6b5d96d6e5a195,0x7f765afa56b48cb47cfa448925912eb489120b482da99796dcb394adcbcbcb41b2dba2b72f2f2f2f2c8cbcbcbcb7efcbd6d9797ad906cbcbcb6b32db96deb5bd,0x16b49f34fa3e8001a0e6855836afa1560d596b2ff67fc365a597c3372da465e7c465ff97fe59f47d6597c55c32cbe18fa3ea7156590880cbe198c765a5968697f,0x1491a97efa57eaffbffa48936ada1561dbd4d5a53cb568fa3eaad7f2deaeaddfa5fdf45affffa48080893894eaf88f8c322e190fa4772dd2fb1b7d1246fffb9ad,0xb81ad047cfa004911b52d6df022f87563e7dad27cd6b58e6af44924591219a4905a416d44c57d2fd2f7bda90249241692249c915f4497e922c891240924905a4,0x5ad11639ab2249644866905a41685a6d06df6f70d003f7c6dc1ad6f41a0d3bba457efd5ff7ff492f8341120fc3f03e8fa474ee91cfa3e740815f632fa2487fff,0x522bf7eaffbffa497c1a08907e1f81f47d22faa963aa478d4fa3ea7d502057c582890f2dc7f10168a1140092235b7c08be1d59ad27cd]) (by decide +kernel)) (A (f7 n45d7_10 (Y n45h 313 2048 [0x2e6752ee3b7cd23effd725deb5b32d3eba8cccfa38eb7bdc20348fbff7b2ef7ad6ccb4faea31e8f709613bdef48c77ab35b32def7bdef7092ea2e99a416babbd,0x106b4ff7a0d6ccb7bdef53bde9bf5765113f44fceeabb29d5fa89ffed476532f2d01011271aa817c69f3eca02e87c3aeea577a35acf7481d4dd42dbf55ca70f70,0x1c6071b8f7c600fe300c6296c333c1e16333333fdc12ac67360cccf6688608667cf2a8577c9cf64c2633e66ec1f7bde9c15e9595f7adffbdedd2adbdfbefde91d,0x9b7ffd6596596eac895ba0b2c4f9a7ceb27758fa72dd1e9dfc62f9a4627f9ca02b7ad6f7aba0d693e69f47d6f64b7a3dfcfffdceebba0eeb718c63056578c33f,0x88f4f18348f1fe1615d059652da7d6118f47b8c60d23e8e2f0e3a0e52ef5e3eb0b17ba3d1bf8c5f348fb78ef3ffbd7af5e30e8225ebc7d1f57af757444f17cd2,0x72d010112712a35f11f78ca2cf90fac3b095de90f482cccff3c19fe33d99f4cf9e5512ef9335cf93ede4bc87fde3bdfff7af219debc66897af723c8debdf8de1,0xae8f478c8c65fc74cd2343f9fa1d0a00d43152ad0c3e8fa31e8a5fa333bcb1e0ccf6669d333e79548bbe4fe3267973e4cceb2f4c25a7e97e12f184fff4964cb,0x33263d1ef6fc73b4bde9d572b7f4912f3cfebbd2ff18aeffd244abbfff3f00fc3f06ff3f4a997f47d1f5fbb1fe1d5dffdfc74cd2358fd1644430e8224e787d1f,0xdf4bf491644691d0248124920b5d485a98ef5bdeddef3d6b665a66237cf17cd233c7f0feae82cb1f47d43e1fd1e8f71dbe691a20aea1f7bd443ebaa666553af6,0xf47a7deb57ac2bf8491a556aafa9024924ee905a2575242b0afa5fa48b22348840920492482d75216a2c62fa347fefa7d5d03e7da77d9f5bdef7d1e8a1b5dac2,0x15fa5dba9757524920b4690a146afabe97e92243481024917e54920b4690a15857d2349121a408124920b4690a158c5f468ff6fe7eae81f3b53bb4fa6b49f358e,0x561612fd2edd4ba924905a34850ac7708d1ffdef6eaef4faea6b665a63d15857d2fd2434baba924905aea42b0afa5fa49d446912ba92ea492416ba90f7ab0afa,0x7a902492416ba90a357d5f48d2448690204923a4905aea4293b8ee3adbddef6ef7bde7bd3cd6ccb4ccfa7d5858584bf487318cf935221024924905a58496318,0x228db1f0b85c28b611106c38491d25dbac5d497520b4ba925deac2be91a5795eea40924905aea42bb76bcb0afa4695e57ba902492416895d490ac2be91a5795e,0x3fbf3e7ce7cf9ffc7cf9f3e7cfafb5a0fafdd4ef753b5e3edef6aed76bdcaf15db779bf37b72f15e3b388f87c2736ba047db38b85c2bc578ec518516c8b64646,0x1edf976dcf3c9f7cf3fb7cf27e79e7f73cf2dfcf2bf1573f9d3a40096db03e00d00d800341a1b0fc3f0380003bf06b40ff2007db27cff27db27db27f93e7fcf9f,0x66c4b69b381ad005faad6a54506edbb00d27d76ec96da66db9b69db1a96cc9aa057ca9addb76fbadbbdef7bded26b76d6ed0e2ef6d6ef9e4ff200deedb9e796f,0xb6a66d5336a925b4d9b367d3725b34a0a82c056834a5a82bf5684d826c0d0d5a0d57aa0fbad7f2b4f3609b1c2ab6326a152e777b9222f619ad50eae43abd86,0xb7b7ce76edfcb7ce72dfbdb7f2dedfcb7b7b782d973dbdbe00279f0cb76f89ed4ff18d6a4d328a810358df1add9d02826fb06ef7e24d6b5c8797cf1adf1aeef,0xb59fadf6b6f80279f5c09bf89fe27f8d62ca56358c32aac06035aeef4bcd98154095eaec3cdefc63122aa8857390faf9e3bbd1bc9c9c9c6f3ede00dedeb257b7,0x2a1574a5a51b4d08d4694f6b53dbb6effa9fea589bffbfd68aeda0d0d9c07cd03b43f38341a1b0687e1f8000054b9ddeedb5bb440a996ffb137fdc0d68035a0d,0x77e6e7126fe5bf949276d39cf3cb7f2df38ecae7ce3b33898ab75a56939d56fa6b7d286432190c3e1f69add3da9ed493f4a5a74a7a7e9add8cadd232d092895,0x2c5b49257ca9be25e24bc442be37c6f6f384bcbb3cce4e6cfb3b5adfcb7f2d69e3ddbf6fdbb7ac95eddbddb3b65cf76573d48284b816aeca615ede71d99c6f6f,0x58926125a490f96d20fbd1d25d2e92c26ed626a49a92bf54d1f24649472a51aa928a54a19527b5444b84dda9895313124932ab64921f2da4b6957892ebc4978d,0xa62]) (by decide +kernel)) (f7 n45d7_11 (G 1722 n45g (Y n45j 313 2048 [0xbf1a769e09c3f9cc716dfca2c18d5f14b2e58b2ac60a32a32c1a8720c1595f14b060ac0f831b0548fc5037e5829f3d11fd4392a63f])) (by decide +kernel))))))
  have e7 : 705 = n45d7.length:=by decide +kernel
  have f8:=S n45cfg (nx:=n45x7) q7 e7 rfl
  have q8 : L n45T 8 n45d8:=(A (A (f8 n45d8_0 (Y n45h 313 2048 [0x44ce61331358f09a99e125d99c5eccda82a19e16543306c2666b133bd6a265266905a42913a5629b09244e5543d35352490a62356a950bf26a6a4928c2a28a52,0xb0466c08e0681878b85c2222222c18d0ac146ad508d03f85c2d1422844a50cc2367588cc84cd10cf913331d88893d558e6c199993c5d9993e5d99a1a193b5,0x2c1be1be170b86e0dc19a661495a0680758b85c222237d7d7261ab26140cac984f47e1fdf8e36339715dd30f7b6984e33083ac4e2c63982cad62c11160889485,0x160ccc6301d62c1c6058cda5b39d9b8bdb19e35ac41616aa5874c9b629a976c3a127eacb935c62fb9717fe6328b197dc9ae3ac6631d43bf3a6be5f7d7261be1,0x2c282bef896cf7c4bf7f76318c62f2584af651156319332664ccf799934cc6318c29295f391666318c87c3d86f7b18cad6c659ec659f67b318643e1f431ccc4b,0x3b141708888889498cc23e361198c66dd8c284beec67bfbfbfbfbb09fab266326ad6cad6501595ad95ad96d98c5f6d97db65f6d97db65ec5ebd934cc286ac9b7,0x19a1e719dee5c5774c2719841d62718b985796b7384b596b1584444582488894655e23360470251568118b8788b85c20eb111984444578e1353116b0ad4d44e81,0x57dc9ae3a77b18ea21f0f703aee0cd70580eb1294ac19a6a1c2e19bd6bfd772611c160fac707d70f170b844447d7ebb99415930b97564c393d4f343ff0c5fe,0x81a861475a18a583ae819a852c5699f33d6c0e0667ccf3096f2d4cfbd9ce744d40bcf5a0259cc51d97650fcf27596280acb935c643ee5c87c5c3d90f28eb44ef,0x5ccc6198c1665fff6100c62ee6001f3e088d6b12650cfcc7310585a16386252a610cc1be5630858284a12e1ec643ca22afa3136285f0f87b195de12e87625ba8,0xb9c53542e05c05d7616756f06f4f7827bc02c6007038175ee4bb5498103aa4c076ffc1f9bce1634c12915d7c17ce980e13027bc0e0d6b1ad6318c656b626308e,0x53de0c7630c6b7696fcded9e310585aa3eacb3d874c23784d6bb61d60a5ab2e4d711bee5c9918c49975d7b93058c80853941bc1bc26b971c8c6214c5737b82c6,0x15fdda8d6b5a54d5a5515b425511264e327190a4a51a8c49fcbc64e34c89f5673accc6b53ffd18d6b18c632b5b0a7af86f7f8cc619ffe8840318bf19800b9f61f,0x1af0b8c749ee307ee08c6167ae307ee11ad4f74442aca8d46a214b56ccd49a71b385555a8d6a235a85417cf0a92a7bb5a54551b3938d9a6695856f8d2aea8bb57,0x1c6093c1505c14f51cc77b818c5754a62a96a5b8ae28e3b18c79fe318c60adaff8c63184c330ec1018c2fc6c60307f18c77b62170b2d70398ed898d852f1338,0x1c60802704924061318ef708888a58e26318c0e631861635c631363184c0e63fc1018c2e98c27bc3185cfe318c77a78431cc6f09852f1ce31dee093c118c2f15,0xf9fa1fc600f94d5036c7c0db1f03e5894318c630ec215b5c7f82c2aec1fc01490bf0460802c0a808407e1f800002e43972308461902a63fc7f80c0608c138248,0x1779d638e1c70e3b1fff8fdc5857f70e630e4631318073800f9f0fffecec06ae68cae1c776739c2e70de65173897384e2efcec7e738e382a2abf06db09fe30bff,0x149c761131e39c8c615f5e32626c226305797c4fc9d7fa202e88840227bc10fae7d0188cdd0d10fc4da220f3c88a386e729a10986dca8841e0a928e2f739c832e,0x25a1580baede00003972e38718c715c51cfc9d7fb8277b9c589401ce05d7b99295930398564c07fff07efce13be60384c09ef0385e7577ac3d6e981116444444,0x17388003e7c1721842100ea54840fc3f02008031920800000070380aaab2e4d719fdcb90f275fecfcb2af932ebaf72609dfe030b2287e1f827bee04d70189ef0,0x2f41510e78449ce794bd0a933d0ab2ac9c32c9fb3f5bf67e85242c042c402e427e1f81f03e07ca72870c7c3863e07cb22801004002cc62c8c6215d5fff7015a5,0x38c12b04ac118c312c0e63b626361602d63bdc227e89f9595e32626c227ffb116444444040449c61655f187d3de80ba1f0c3b095de8eca1a21f89b439a1098,0x58d966eeb65c632e54b18c624c5ec735ac4161685848c4d55567660dfab2aceb18c630dc619fe30398ef70be38d8c1180630fe300c6296cc63184c631dee7c5,0x6e3b9d87edee76e7b87b87b87b87b9f8f72612b0f71042b0f70e7edec6edcf717edcf728edcf72fbb73dc3dc3dc3dc3dc650c63195ad8cc619578c55e307abab,0xd4d49acb2515283cf2224d48df653ab3d4e1b7ad4d59cf0cb971931fb73dc3f6fdbb1953dbdcb9dbd4b19527edfb73f6f72e76f52c6549fb7edcf45145172e5c,0x59433f30d32b98d8d6ad63192d302cd616c42c244e02b18b6f6b54d4d4d4e18cc54d4b19578c55e307a9a9ab8baba9a96cd4eeeb6c9ee54a96eea5d4dc6337b3,0xf3739b934d72fcf98cfbfc7fb673400b634c8b9ccf55e6498e53acd7c77d34c77e7df9f372c49838c6b58cad6c3c60d6c616c60be2ef6c4667c9739e6e19a4c,0x13ad85bb85ed5205dd9fbeadb7b98b4aad35c98f772e2c7bd9d8cb5c9ae21a21f89b45ae5c58d8c32d4bbd96b54b1ac64e6e737269b92fcbcdce7b6f739b9cdc,0x1293d9ece882fbcc87324c73239b939feb31cd31a7f59cab32cc4b67bd9b5bbdef65b177bc616deccd19b4b9373be7b6f737bc61896f7bdef69957cdee94ab77b,0x38af2b8c749ee307ee26c1ad35c60fd3348cd236a6d0cb4aa991cdcae4b8aae5728d232dabbd96e546b5173ca9a6552b68b92a67cbdf3ef76a4922dea8b82a29,0x1c16c51c18d82d4aa5a96a597551c52f18c6f78c631e6318c17a53c60beab3063984c67d8b98e718c63076bc1c7318fddb18592a31b1db1cbdc60ea5e30ef338,0xa60cf9d9e0cf1bc725e57067360cccf67b32f0a867ee867db7e4ce6e4cf078333d9ecd75aa19daf5e99d1c9981b933b52b83327a66499cc672f799926782dab8,0x2383839bde37bc0e78b630b1b1878c267c389739e6e6f63838bd78e76ec38d115c39db04af61c71c47071dddc706f5288e7627b0e09c473f763fdd870e278333,0x56339b066665d976660cfd99a1a1f6df9339b93361ac667b3d9b4f5433c2ea8660d84ccd7c99deb513324933293324cc93398cd796e51c5e832385ad7ceb1c,0x11cf2e76dc72e4d35ceada6d9f7fae7ed9ee38d59df378bdccb8abcde4d710c79ae4d71ce2f6de6b87b97b1473d773d63935c58cccf68867cecccf1bdf3c9775,0x9ccf398b8ab26b936f772e43c19fbdecbdaee77d4dc9ae79b6337e6f7e76dee5c9ae5cdf6dee17f565c9a69bcb93bee0e5cb839b63365d547360cfd8e0e4ef,0x217858ef70b199999ecba2ac67360cccf6688688667cf25ed77c9f6dcf998f9332e6b8358cccfb338bd999ccff19c5999ccde0aa19e8e54333f266efc99ded5,0x149242a32ab12350ac48d62a542fc9a924a2fa8a5d2c6318c258c3378c0e3719f6309ce31718c52d866783c259f5718660731db0f094ab6c7752af718a163006,0x29d75a4ebacfa3e61950204bc582890c323f880b4508acf2a524308534c43084636211fffcbf7e74410074ee9dd1d0bde40a41690a4c4c4918755fa2012310ad,0x9d7e3a39ce434e9769d1d1d1d1d5071482d2148458989239d28ba1353524918e514c4c5f92a1353524919f515f924893f67ebff491a0d04483f0fc0fa3e91855,0x9d1fc56ae976985545de64944e97473d1d26262f63179d23b58d73526b5cd705a0b48e9dd2385a0b3a0b416978b068b3d231ca2738d9e7170b4508a2961d4cc,0x494884931317b18bff254358d73526b5cd72f1609915bebebe464946f86f85c2d16262359ad1ae5a150c969a9a992c53258a97aac994cc88caafaf91e8fcbf7e,0x133ea29124a4c4c491ce945ed26a6a492da3a5f922523a4d626a4905a4e49ae8c8ac48d4ab124a85f93524945f51489724c4c4924c55fa20125da9249222525d2,0xa35a335f2b98b5cae512b192b197de49ecf664a192864a327935931124aa285ba1226aa125425fea4f69b92a84920b4acf4acfb3d89892a13535235a4992d2,0x89acd6282224888b4578b062d2c595146b1508d03f85c284508af15e3d1a07f1200457e888888889022b8a5c448148d1ed9b58d23591a8691b5369cae519915,0x4ce2ad98e5489aadad256d68924911359ac5616092624a12476282d1422978b049244cbad02317f845c2d164b4226b114b0af12491a076282e1111172f719a5,0x130ca8e992d325a3a8b336a28d1ed9b58d23591a8691b5369cae51992545f7a32fbf95c99b55cae52c6b192499965d999d5d9a1a19955465f789ac9889253605,0x5cd73131325a64b46c14d7ab25a46b35d0d4d4bc58317ebf5fad19b51f5fac7d7eb170b4508ac96ac994cc88eabd7eb4e514e68968fca2ff45fe3a714ad5d2ed,0x15ec63a2aac5457235aa9ce6b5ce701a8705a0b48e72385c2e7d5cd977671fffdc17af01c1d1096f2742b79c70407cf82226262f6317c5fe48d0ad0d635cd49ad,0xb5b2d6b5da2fffb5fdab534804bb5a07cf82231ad49ad635cd6b5cd724d693e685b25b51ada168dcd370b4566b6566b5d32fffb41ad0778ad681f3e066d750d,0xb98c765d7975b82d05a47391c2e1bee5f7e6339deafffb81ce0201deee5eee710080f9f04463526b1ae6a4d6b9ae49ad27cd0b64b6a35b42d239a822e168bb55,0xfe4765d943f3c9ccdac6b9a935ae6b98d4926b49f342d05a6f7ad70b44478cdf76f7af0d6f5e690d6b57ea310ad479ad3ce6b5ad61a556358c6b5c9693a877e,0xf96d42a0e75fa8fced15fd2bc3530ea777773b605a0ce2d0950bd8c5ffa849ae6ba803508d0ad082d92e846ba02d1ccf99e648922b04b096b4cf99e7decffa8,0x50aea4d334ac4c44a4ba44a442493d255793b654497ea49248925ec62ffc950935cd75006a11a25a105a0b544cf99e671444912473aa9395d08b121667ccf,0x42d35a4f9a48b458e6f7ad6af7b6ad6afd4bf5a6415ab3c2b1b89b0d6f7af4d6f5e6bb756b7abf5ad3cd69e66ed4c4c4bf254764d626a49a924905a251291a05,0x161b656318c5ec62f5ec5ec6398c61b5560d9d6c60d6b65fbe66526bd852637d8cbe6c6192c66665ded88ce325fe79be66d626a6b5bf9ada1ad6b4d2ab1ad685a,0x23675d6b1ad66e545c2e1295e2c29136ea76b161b8513b589dac5c2e111112961224b0a46661224b26139bb5fc3fa2b63890e5c577102717717713894948b18c,0x14709767546cea8d9d1d88ec496e96e749a54e739da8ed47474b9ce8db2b186f558c5ec62f8ad98c374b06d57b0de2b1ce4b631ce4b7392dcc160b0da28d9d6c,0x14bae928ab7a6f24b44960892c139392e8e8e7a3a5b5bdb3752863ece8fb6b1be6d2db77bf2a58ca9da5b39f746cfe35be4825d9d4835d9d7e3ad1939f6705767,0x41a72142152ae8ba38ea0d0681c55631c8921c45737b82002b5a719425d2cb95394ac9920d598e5ab0e1aa5d7476ffcbf379d7fbce3a84b1575f2be718554c4c,0x1a9632a7696ce7dd1b3f8d6f92f1767536cebf1d1cfb3f6bb3a5f67546ceafb674c4c4ee749a54e73a3ece9a9a8e8e9739d1d1d218e7491237b187255124818ad,0x6faf82592a5f020954be03b7df050de70f25df05f5f3a7027034fa89ca1bc1be80000070382f810d7c7054cb7d401c16d6f6cdd4a18fb3a3edac6f9b4b6ddefc,0x2739ce73fbbce739ce739ce739ce739ce739cf21952c646fa1be84f1bd1705c10101bc1bc2f9d7ce475f25f5f39be872f7cebe75f04a6594ab7d7d7c083d66be,0xc2b5388a7614eb29ce73df5f5f5f4955bebebebebe3aab7c7be39ce73df5f5f5f1d45be954a739e639ce7d14e73a0a539ce739cf4a9ce75ce73df1ce739ceee7,0x190aa5a964cac97539ce739cff8e781aa5314eca9d75]) (by decide +kernel)) (f8 n45d8_1 (Y n45h 313 2048 [0x6f92faf9254aca85be5af8d082cd7cb5f1977df19f77c746ce67a14f3adf25f1cd155ef92f8efafafb976dcada7d473473be68a399ce539bebee68be2efbea39,0x113b7fe1fcde71bebe05d715e2bc575e71912b78b7a9f080808888a9f09c54f84e2b1ac7ba9dac7bd9ac877150d10fc4da2d7d7cb1915bebebebebe3bebedee8,0x2271389c4e2bd2c645f437af4f1bd1794d503c4ab821c6503c2a80de0de0bc578a0df09d45be16f3c0a37c0b8af7ce926abe619979df5193ca86154505aa1de5,0x13d8ae858ae3d6ae3b8eea178af942a345f0df1ea5139ce27be3d0e171e051fcbce3f979c7f1ce3f8e7139cff9c71fce38d0715e2bc5dce739c4e7170b84e2271,0xad27d4efaf8ceda9ced2eff1a1bf1ee5d9cce9aa2e6ba1de53fd9324a3c8f226b35f2d75791e41b0f23c88db588db589acd66b15e5ad6562af5e73af39ce75ee,0x2070a1d7ce384e04e03b9e70ede0de700000381c0e070703816358f753b58f7b3590f6aa1a21f89b458578df1992513deb7d7c7556f8767a94505c32515698e6,0x10e4175f97dabc87223200000baeb8721c848a54b191bcede74f1bd1705c10100ede703aedf2414e7098e70924a870418a87039dbff1c28750e475087737b81ce,0x41c0b1ac7ba9dac7bd9ac53940fbab417338ea07d9574686c246aad31ccb1f5535d733eff1fed9cd0d8e3a82ceb19636b4ceb2ef6e06b42f8e3aab6f9a7794f9,0xa03783782ebdfb190e1a858c87d540edff83f379c26982fb97df471fe543aeae6f7039c17c1633af9c77d42f85f05d79c7e2ade0df30c0000130c070b180e0e,0x2ebe6b5d7cebe75f5f3af9d7c797be7507a83da7d4368a0f5141ea0f1cf5f1e39e3c78f1e71e71e912b7d2c65afdfeddbefa78de8bdf980ffaccbae872142c6,0xbb9f93f27df3a32739d2dce7e799ce5393f276d8cdb1a8a28a286b68be3d33af8f58cebe3c7355b7c7901ab4e7a875f1e3b8f38f38f34f34f38f3af973d7cebe,0x1a2854509a9aa8be57d7c96358f753b58e67da18fb922ab1ce658e7f8e673ed64408a86887e26d0e6741517439ad450b1d1419f7b39ce83df1ce694509cbb6e56,0x152f95898997dfb2a86328a2f8eaf91efa84a86b1a7f9576df2be47f55ad49ada1b45f3197d7d7d7d7d7d7c8f7adf5f5f5f5f5f5f35b7cc4c5423abe475a7d42,0x9e43d6322eb9e5cf2e8fb2ae8790f258cc658d7c8babe47c9511243b0be787ad5173c78f0aa31311cf474ba3a5d74fd56714e07bd07bcf25cf29c538af94ccbe,0x71d67b1575cf1e3c4abc0c9e39e5cf1cf40cdc3d35c3cbaed7ecb8eb3d8eb8193d03278f2e78f40c9e8193cba991756322448ba1b2f18cb1bf21d7e47444917,0x502ab5b35cb92e159f9739efc78ebcd72e4d8eb6b5022aeb9e5cf2f70ffaccbaeb9e69e3eead3cb9e5ef975cf5f1e3e6abcd35cb928d663b8ad69ed53b2b8eb,0x4d10ca4d0b2a58c8527c64da5f632f9b187419b55650c29342ebbdaf45fc64e6ff37cefcfe66e4d7299b9d58bcdfe6defbfcdfe6ff37f9bebcd70e72b573cb9e,0xb18e4490fffee06b411f3eb3a2949d87534c761d28c9d1cff90703a3a3a3aa1c744b8e8a6f94994a19558a4a6fcc5277eaf77cf7b3fc67dfed9cca6fa218565f,0x1632fa24886d7ffdc0d6823e7d233ca48bfee423fff97efce8c648200e9dd3ba3a6e2ae2512e212449fb3f3fe92341a08907e1f81f47d23a7748e7d1f3a040a8,0x104976a49749125a4e5e2a48ac4933ab1248fe2517b4b6924a90aab3d1d2fc92e91d248afdfabfeffe925f0682241f87e07d1f48e1aa1de90ef3e8fa1c540815f,0xa6a490ef482d32702a1e54d43ea892492abf44024bb524927286514df4a6624950a5556964924bd5b645291092e9109262fd26b1352482d21d5f1be313124888,0x2e202196aed86411f3ebffec3ad86545ab8598b845ca86d7bd3f6ec70b7456a799993d7c5865142f49ec330c9fb0c910ca5aab0ca3153f53124910aac8881564,0x5256a9564c2ed5c2277be26d0ce739e5219ef51802a221d5a4b822a8b16172f7a8ad4e22c3ae1d6e454b496e86514af9e7eefddfc3289d7f86520ab190ca248e,0x71ef7fbda2aeae8596be36e36f7d7f7abc9ec324432ab7ac328d949ea43ca8b21f7a68939e2724f3c8651247ea901513dd88889e7ffa10088ba20125a43eb9f4,0x417213f0fc0000087120490e02009024920016596ef5638ab0eb875d25b1cc74334970cc32e72249497fff0c9010cb576c320496a193eb9f865318537d1a2e26,0x28f17ff3f43e07c0f9c6508dd67c23759f03e8ed42197365c8e865113ac33ffe8e95c07cf823956c836480470a420108407e1f800002e43886c900c854db10d9,0xba92dde39dffeefdc8e97f7525b18e4492197035a08f9f5fff80957b9cd1d471ceece39dcefdd9ce7385ce1bfaa2e712e709c5df9cbf39c71487d51b29fb67f,0x5643443449c7224ef1ce4491baa31111192f89fbe7fe880ba1a100649690fae7d12583956446a8a5ad1113c4da198f3c88a385bcaa24135742f5739ce3537a4b,0xe1c40a828ae860ae739c2f78bdee49142b81c4039246aac639124460bffee05dae6900e47cfa4b14aaf73b16aee7b9ccddd8ad5d496e7385ce121c9c40a25ce,0xa21ca702fbc12559ce596739670ef1dee7318e452ae73a19722488bd7ffdc0bb566900b23e7d318537dd89b0ebfc67515756e59611b71b711c604a45c4615f55,0x2b142bbd6bd6e30caa0aaba18af7ae743ae1d6e8658c722490cfffb8176b9a40391f3e92865c0e201c924de95bdabb0df170e777b43bb39ce739ce17bdce713d,0xa4baede081525b18ef12722a5a4bfdf3ff7040156b51da827396495c90a9195932734b32475621c54baeb2a29d22afff945fe7cffcea46521281d125a24b47,0xb8e3bab5a41a3e7d10b109d52f0c4312e42fd7e89208049272724c4cfd9fbe7be7fe92445f20b2b41a90d42192aed5d24250fc3f0626224b4496929aa52524b,0x13e042c404d310c05c84fc3f02008098820000001c0e0468ff67eb1a4689556358835c83fcff33e8fa338eaac9ba3b26e7d1f484a8c84401acc62c691a2b5fff,0xed146510ce739e53152a4cf4440ab27bac9fb3f5bf67e8b90b7b908042101f87e07c0f81f390a03bcf80ef3e07d21a800002cc62c8c6222c5fff707bb9c4001f,0x1aefffff3f23f5f9ff5fbfffffdbff6fff15aff47e88553f4bf444a8c4fff496434434040449c49117c47c92d12e87d23a194806a99b95644798a12d1113c4,0x1ab39efa4b5221eb31ac3d2729efa596be36e36f7d78e0e2f4bf67e92d7f4912832bff9ffff807e1f837f9fa48abfa3e8fafdd0cfffba022ff9bd7362fffbd15,0xb13dd0a6fa24cc4be89ee89e26d0ceff3cdf5e876b4fd8cffffd1246316596e3719668340e4a8ef1def9e7d1f50cba1977ba3c529be93561f343fdeff1b8c7ab,0x169008f9f537b90c7ef2166f5fc847f7fe422080467a213f7a2162957109bd2b8849189244627ecfd20baac8886886b9a021060883bd187c92d12e87d4e31188c,0x599b16aead8b2d7c6dc6defaf637b562449fb3f494bfa490615a0d20219a90842203f0fc0fa3e91ca548cf4919e7d1f48ca8102466ac63912445abffee0804ad,0x1542ec9a924b172c32913d4924891224fd9fa4d5fd9fa4b5830ab341a42c0bacd0690b02dc662c7d1f47d1f4c636588d158c7432c63bddb24317bb1845f53318c,0x3ee4333e213d15fc84db7fc84ea94820077a2167c8858b55c426f8ae2126262625fa5496d62e9a91081752492482d244939b0ce715624f8d7092e91291291092,0x4d10d744e326d0ceff3cdf5e9c644893f67feffa49eed06901ee4210880fc3f03e8fa472d50ef48779f47d23aa040bdd8c722488b97ffdc1eed69008f9f48cf,0xb080990805d0803fff83f7e702080383b83b81c2e7ab89025c4022312732b1113f67e8537d12f99949a21060887d0b2a00ef43e138c463117a14df447ef625f,0x92a732b13dd89fb3fe37ecfd0a48e3010c203dd01080fc3f03e07c0f9cc501de7c0779f03e9554000038cc63918c44a8bffee0f77388003e7c119e52430805c8,0x16b976a5d35ae6b82d05a473552e92e1682e2d05a0b44b18e24944a712e25ce25ad25c82c2d14b265330a5124a3d1f97efc7443574bb48474ee9dd1d12e2512e,0x367d9f67d9f67a575b3ce739ce739d3129ce739ce739ce739ce7b3ce739ce7bcf39ce739ce739cfeef39cf679ce739ce739ce75b739ce74c4cfcc651f92a1ac,0x1015cff87d4f87c1ef4481d9fa999af767153794b62d1c5a34b0414a7aa5c54b4b0b550eaa5b54b2a739ce739ddce739ce7b3ecfb3ecfa30b67d9f67d9f67a585,0x1a9dadbd99a79b4135f3be41b0ec49256cc728afdbda7ffa789757cf3cf3cf12baf967f9e78d6d9f52c679b4b67f3cdc5efcf3cf10585a6b57b65b2bfffd103bd,0xef7b0b3ed3bec2d2595dedaddedbb5bffccc1bb0bfbf7b05cfecf88c86f6ddb4f7b3def7bda567a585dd9fbda553b66f7b3ef7b8bdef7e6dbb3ad85bb85ed25b,0x1727ffa31a96f6ddb77b4b7bdef696f7bd8585859f69df6168fbdb5bbdb76dfff443b56ce097dec17b63fb3e705437b6edadd9fff9b1bb49addb77bdef7bda5b,0x5bbd9c253dbdf7ad6b53ffd1ac4c8ac6b18d6ed2df9bdf8c679e79e05a0b49697cf0defb3fcbed96cdffff440e3718080d9fc5efe6ce08173fe1f9860f1d31bc,0x27346b5173cadada8b3a24e7da2da3a3a5a3273adadaddebdbdb3753b4b7bdef6c6a5bda5bdef6efb0b4167da0b0b3eecfdee8db76dbd7b7b237bd9fa8ed4797,0xa6a492416bc4bc4b6be37c62628b48e97e48e92489d8aa24bf524ba483de978ba91a358d638b39ac8d4348cd10f95ca33a77466747e4f95ca598c58d23399ecf,0x535a4f9b67b5a9855947952e2c7bda9755ec2b767ea5fbb3b567356371361adbd79d96bb256b7abf5ad3cbb5ad8193cd6e0bdeb5313128b5b48ebc57926b16d2,0x139eead9b6337bdecfb63bed9bdef6c66d362eefd5eef9ef67fb7b33466d2fcdcef9b7befef6cdb1ac4acad5b49995bb6b76dd9db7af35ad6b5322b1ad685a0b,0x595ad956c655ed8cd9cfba367f28a3c656bad6c29d9eaff6cf5736cfbfdb3ece7d91b3b17d9d87dae73b0fb431ceca367613b3b37babdd5ef7bbf7ccca4f7b,0xa7a5fcbf2c31d109d95a52975d76908e9dd3ba3a6c6a9cd4944a745320aaaf6cd94eeaf67abeadb7bd9f756c655ed8cdf9bdf956c655ecec7766cfdbef67656b,0xa5d27656b576ae1682d2e8e72a5d75d25c2d05a75541682d4d33194c5664dea9b9527b549c9536aac32c327155d76b5382ae82c2d14d375610a69a6614a5d747,0x1170b8444468879224c3ff0d1418151a28500a27879224c3ce343971a1c409c5dc5dc4e2738a9a664ca9bab2663265864aca927954f0abb576353baccbaebaed,0x271a1cb8d0e204e2ee2ee27139c57c3e1ebe1f0f87c3e1e7879d7c3e1ee926ee926ee3c3e1ee5e30f177a040cee341c61f40b85c342f1879488e08e09c7061e7,0xafa0f41d7b941aba1a2b9412b8eea1cbc578bbd0206771a0e27a05c2e15e2bc6899e333d40a89ce333ce2e1708888d0be61a17948d141224ccffc2739224ccf,0x2673ed6450aa86887e26d0e6a1151432a1cd6a2858e8a0cfbd9ce741e839cd28a13976dcac67e5df933f27df3a32739d739f9e67394e4fc9d79735a86abd79e8,0x9eff1a1e7be07e343e1e7c0f80e43e1ee5ebefc3e1f7d687f1a1f0fabab87af0f87dfbf7c6dc6defaf878e43d6358f753b58e67da18fba8aab1cea3aac73fc7,0x61ee470e20e7ffb83ddce2000f9f02987900bc3ff065e54201ebaa1007fff07efce07381c1dc1dc0e17195c4812e203f87c3fffff4e343d21f0fbf7d65a1f0f,0x50f823a84a116409686887e26d1744339ce794a1267a71921e9fc3ff87ffe7e853c6087901ee808401ff0fce07c0f81f39ea03bcf80ef3e07c9d600000390f,0x1710007cf814b648099b24045a100ba7e03fff83f7e7039c0e0ee0ee070bf6ae24097101fa27ea1d51b29fffe22c867e21cd10e60893938a217c9c3ea115027b6,0x30f1b7771b787df5f0f1c87ce3546ca7ed9fcfff9fa41a56c83648086aa808401ff0fce07c0f81f3a0a13db1f07cf3e07df3c0000287365c8ea10fffee080aae,0xf273b8ea38499238a014efdfdc3e1fb87c3f7b3ad7e1e73bf0f87ac90f459687c3f987f2b2f59687c3d6bf0f87dfbf7e1f57570f4fcf87c3f2fac3f8d0f3df,0x79526fc9833f9df20cf3f339ca2d0f87ac66514c9a8e28c531cdec7133f3c710739e4e530f98e687fe339ccfbfc7fb673211735d083431d46af2ee6bbba937,0x139a96547f8a6a7d514d29b2599551e479132ef135f26d29791e41b0f23c88db588db58ae6b35894ac70f293dc3f70f33ef6735921e86887e26d3987f2b19d15,0x5399b94bfc6458d63dd4ed63decd64538a86887e26d1615e37c6655454f2df5f2975be1da9b514170d575589da9d6055aada9df5f1a9953a985dfe3437e53abb,0x53184b6c98c7fe7e889d0e8221fa1000c87c273cebba9e788bd10a6fa24cc4be688652684a77432a2127df1368896f7df]) (by decide +kernel))) (A (f8 n45d8_2 (Y n45h 313 2048 [0x48200e0ef87703e26c1382704638d829c3b185967296a5bb18c630e11c630ec263fc38a5c38200707f018c138c63f9f8c616c71b0398abc088e06dc471815f18,0x70407ba02101f87e07f1803e74940779f01de7c0faa5500000c6318c3b08a8d71fe1522bb1eeec10183f8024923046172304e2e92a1187b2a8460fffec7efcf8,0x445ce552a8d9444550be27eab57f447fca868401a965043e95b1f40725d055911aba96b443443f1368663cf2228e15d127d2f1b1ef84ff181cffcfd0a48e3608,0x17365c8e865153ac33ffeaa95c101d5ce2000f9f0ba2a524364809a621b240128402e8481fffc1fbf3810401c1dc1dc0e02f7b89025c402c8668938e444778e,0x7fefe4f49ef9d27b164f6e93d5fbd99eccf592293d9f0a8d94fdb3faac5ffcfd2102b641b2404385404203f0fc0f81f03e74d412b63e095b1f03eaad40000219,0x7c8bffce95b5fd5b2f7fea275fd5aaf7feffdfe65be65be64ea2b79ae65bcd7326bfff568b166b6fffbdfeb22f7feab35feb92f7feab25ffbfbffddfc927bd,0x1249dab05dfedfdb7ef2db7b54ebe6fc564bb52eba5ecd6ef7eea74b26a764e96d8949dc593a5f9a593e1af4bd2f4b274b6c2a4933a97c18de7ef6bfded7fa575,0x9fd6739e73fafd7eba9dd4ef753ba9da585dc5ef753e2ba5f37e79bf37bf2a74b77bea7675574b35bbdfb35e966bded5cac59af4bf34b77bfcad0b53ba9ae6bb,0x1580aaf97dde7f779fddfeef3ace5f779fdde7f779fd7ebf5faebaafafd7ebf5fad5cafafd7ebf5fad5a2facfeeff5fafd67f59fd676fcbeb3fafd67f59fd67,0x4eee15b4c9ea6a77bfddfbbffc9ffa16fd564bf85bacd96cac6d69b9c0d6810616e76f5e22b42dce7d03e7c3ffe75a9755b02b5fd60ea95c5582aafd61b2a2a5,0xa39c1c6e30101318f31bbefef318e1d03e7c3ffd2ca9c64aeaac45ea2b5586bda2ab8c2c25ef4e7a5abdbf7638c9e19456a75942b60ad9caf94e32e993cd85,0x7b3b546325a5475f70b2171d458a31bbd18c86d4632c253f6ec7c60ebac2da16ce57ea8eb74c9e64f5757e79fbbf77ff93ff6637559aff31afb65b37d2633be5,0xf7bdeac35eccf7b327616666665602f699e8c627bdef55e2f7bdf2f77bdef55aaf7bc6eb3ae057bd3aeaeba7ef5c02a753e955def6eb365ef7abf7bd5d0b5d,0x7bdef55eaf7bded775c77aae96f77bdef55b2f7ae097bd3f7abf7a7ef6fc2e3bd9b1deb7f5eb7bdbacdd7bdeafdef4f7667bdef71d18dd867b77bd92daf6e8c6,0x6af1578abc6318c62af157811abc55e07036e224e3189871fb18ee136af7ab29716157f77b77a7ef64b8bdbbdef5642e3bd588b33decc9d95999999582bda649,0x707c5f95ab3e1ed2d59f073d591567c2f567c1eacf83d59f1460f82707c55e318a9ababc76ea5d58ad15ab1c6318c0ad05ab1c631578ab0537ab1c1eac71578,0x1c1eaeacf53175753578c55d4a2f518d527abab3d5e3156a59fb77752fb73a967abab5a4a73f6ea5f6ea5f6f8c6318a31538a2af071cc518a30a5e14b2707c7e,0xef7bb3d582eecf1dad95d8e97a5d4eea77bdb96db38bdecfb3f37e6ce7deddddf7ba37ba9dac7bd999a79b4135f3be41b0ec49277b31ca3bfdbdd5e315653578,0x2ff54d712a2d653532a7530a2ee6b6eeeb6e27332ea65947753b58f7b34f3682b6fcf2a4d445582d9fb31aa3f6d1717bdd4ed63decfc4da6f6b6fbe4795b4bb1,0x4e739f68639cf46ce727673ac6b1ac8b6d50d10f91e44ced28adbf27c8f22b0af1b3cccb28adc5b3ecf4170adb888adb8d695589e29da355acba9d9f679aa854,0xee2f67f2a4e7a9d9ceee7dadb9ce73ecfb5bca739fc39fca9a2cfa9dd167ece7a3767ece7f28b3fc39ce729d9ea66d9ea49d9f7fb67d9cfb2367f17d9fc3ed7,0x3679975b3d6decf80cb67ad753bbbb9ecca9ed129d6ea9e2ceb614eb854e75b739d4a29e83d9e7a9dd4ee2f67a98bd9ea62f67dc5ecfba9f171af9bf3cd9fc8b,0x1333d9fe64019ae8664199266b999266232066b9f3369cf352ecb6956d02c1f52bcab955702c375464ab9156fabb9ddceee76d4eb6eee7773bb9ecf28ab67d985,0x5126592fa279ffe840222e8804021287ee88481cc3021f5cfa04c6458d16333eac78333d9ecd0ccf9d9d07c818f933719ef671e14c2dc93e9f3cdef558cfdd63,0xf7ababbdeddea57cd78ddefbb3bd6f2bdea77b76f7597af7bd5fbde87bd77ab85f52489dc2ea5c7513bd3443f13698c224e79cce7288e44f3cecc6ea4e4e14df,0xccf6ef7bdef5bdef7bdbbdeb5beaf7a4f4d7ef49e9df25c77b363bd66fdeddbdd662bdef57ef7b0327bbd5e67bdef7b8ea7513bd4ea199f4fbcf7a88933dbbd,0x385b0b6131ce16c609c63136318111cc55e2eb2bb18f7e36304a6e38c4c36f811c60714df18ee137af53729f5762f4f09bef7b77bdeaea5c77ab73decc9dc599,0x7131ccbe57049949499f7f8ff6ce6cb5485e6a8b9aebafa5420d0c75e4bcbb9aeef2f7f2739b04993898ca70b630b616594b1cc631811c0e63052b0e0a4c71b,0xe0a4f78c2c7bd9c2155b0be17086887e26d39c61633babccbdfc9cbdfcef95eeb2f7f339ca6318c19995330b85eaa6ac571bc2f451cc58db098e70a5924af65,0xf9fa2f0ec08081f87e07c4f89f38bb9f139f13e7101015e2bc507b0f61fc405c2222252bce332f38dc45438bdc54389cfffe381c4e27138d071299f2ab1af95,0x240a2c6667c89998ec4456358ccd6b2eccd84afe664019b0a543534a266a5b09989ac6b1db6533b4ebb338bd99a183613335899c795135ccd7a3653f6cfebff,0x13e26779454b63e6a5b1f13ec21440405615e26216e6ac942dc7f60ea202e1111129588399620f9ef20ed429c8fff1fdb7e23f399040218e40bb9aeee409cd4eb,0x6f8af14198c2acd6630fec494405c222225245f608a840bdd54204fffe1fdf9c48200e2ee2ee271f72056358ff6cfeb1eff35880618ad90320185aa1fe1f81f1,0x7b30751b22bffe1fd17f8924fe2222b8fe1fb6fcb8894df4f75afdfabfefffe7e845f2018a29491c604203dd03f0fc0f89f13e77d44779f11de7c4fb13510101,0x2bfff3ff179615fd8baf6ffb23a5fd8b2f6fffffffd78af1f0f028f29bb29b8c5b78ff163f8b8578af1ec3d84927b7efd715ff3844446b2aaf15ec4946daaf61,0x90228bd10527044507c11141115e2bc7a2b5d7c118bfc4480115fa22a7c222b88888ac2bc6db2988b595413f076282222222b989022b889062bfc4195ffbdaff,0x7d7eb038a9f0a9f09c575c57fbf70c6171d77b89acd6222bc4911170f45058e28d03f890022bf444444444a6f88cd811586eea8d035638111111129112045711,0x11646aa7c2baedea7c02a7c02bc578f61ec2ad162fd7d87d7fc58fac1715fd6e1111accabe61997b1351b70bd8c328b995ecc2146c9a9ec92fff862ff45fe71,0x115d0f8f9e747a288933d6409686887e26d0e7d2105ea2a74e628939cf29422ff277affe8fd7c5ffe7ec657c5e589418daf60ec8ed418d2f60fc3f05e2bc7c53e,0x15fd1e8af5fc65f7e1f0fbeb2fcc2ab1eaead79eff48878e88587f4f7c4717df1b71b7bebd7fe89faf46ca7fff888c79513a4202e9d0449c9c632be4e1f53e4,0x2ba1f19c5fd1e8f8bd111794df4499897cd10ca4fa420e8954e9063e26d112ff3cdf5e9faf5fffffa2f63aa8d95ebd7a3c5f7e90bc175fd05e06a179f13e2f6b,0x88ffdea277a4f7abf7bd213bde9f1e8a24cf6e8f4447bdbbdef7a9d4e7bfbde9084841ea753bd417d5dea22f45e889ff9fa2231f55e889d210174e8221f53e41,0x144f3b24caf32ba77a8878567179945e67b4cb1a55fbefdf727bd27bde99a5ea2b55ef6eb165edd99eccfbf53bee8bdbe5edba5ea7585aa753a9d4ea2ebf7a9d4,0xf7a4f7bd36d8eb185c757f57ab65eafeb1755fd99eccaf6f57a53d231d628a5242fb72bd5fd618abfabfabfb33d995d7ef4db22fd4f74f742084edefdbdd3bd,0x89fbf87f74e24f5715fa489c5dc5dc4e25252241184e0abf57eaebcdb630c7d57f6ef7b2fc617f64babd98f2ccf7b33338c2f993c4abd7995ebccaf99636abc9,0x2c9d7a6d9cbf5dd47aae5faeebbae991991993c6a2bcc8af32332c9945c3d129e8f4a47a3d156ebd1eb2551eae2bf444444a7a4893d206d8af4c4a8bde5eb0d5,0x7a06ed01d775dd77509effd8b713d27a4f49ef4ff40a7a402fd202b1af4807bebd200fdfc1fba70249e9faee0efd3813d27a4f49eaf6cb657af6cf65fd92f2f6,0x12492920db1158948650a451fbf5140180d4124924f191b29fb67fe37fe7e853d200db7480f7e901efd2028efe0fdda00f81f03e79140d67c0d67c0fc5801828,0x23cf7f49127a409fbf87f74e24f5715fa489c5dc5dc4e2bae2526d8db14fea3f51fa8fd401a80350063cab41ac0d41ae8a288ba09249249249249249262c9249,0x2bd7fbf65fd92faf6658bdf772fd7751f2b97ebbaeeba64664664f328af322bcc8ccb2b5170f47a3d15d0bd1eb2a51570bd1eb2951eae2bf444444a7b30cdd29,0x4d67c0d67c0fc5801828e81bb4075dd775dd427bff62dc4f49e93d27bd3fd029e90137480e7bfa402fd200fdfc1fba70249e9faee0efd3813d27a4f49eaff7f7,0x924c59249249358548660a45b752197a9147efd45006035049249340551b29fb67fa3ff3f4848bd20198af480874bd20197af480a3bf83f76803e07c0f9e750,0x1291a3a631468eb35513f49127a7127bf868e92271771771389ce34014bc2b32565cbfa8fd47ea3f5006a00d4018f42d06b03506ba28a22e8249249249249249,0x1381cfd3f5dc1dfa7027a4f49e93d5fe7baffcffafffcffceffdffbff7feffdfe6466466681034c8d1323fd03f8f47a3d1e8f44fd1e9c7ab8d1d11111a3b30d1d,0xfe9d2019baf43a403365e81fa1d381f03e07cf4a81acf81acf81f8b0770ebbf43aeebbaeea77feb89ef49ef7a7fa053d2026e9015c17a403e05e9007efe0fdd,0xa1cd7439a18e7139ae7389ce83899f226663b11158d63333ecce2f6686867133771331358d63fc66b6fb3434306c2666b133502a27f8ce812a3653f6cfe7ffc,0x1111b6b1fc263947eda2ff08ac6b1eea76b1ef66b2339543443f1369c8f2267177e4cfc8f271e47915857898ccf338ec505c2222252b1ce658e7f8e6b6e73ec8,0xefcdedcbc578ecf52896eb77bc62f4b1dc58b85c35ad578afb90a2493b5b2bbfc3fa2f62aa95c2e60ea2a6d444b7588af15e3fb6639462ff7e1249d2dc2e18b,0x9ddd9ce73b54dce32e71dc2eee70d4bb7b77ffbbffc9fdc2e60ebf8ace6cac6d6985bb81ad0fc6e3b47f35c73103e7c3ffd7eea77ba9dafdef7b5ee676aedbbc,0xb9065c832e3bbb39ce75a9ba3adce170d5d5f8e77ffbbffc9fdc2e624bf8df72fbe8e475a4c67039c1f81c770fe738e0207cf87ffb9a02b9ccfd5cbdc38eece,0x7b76ece67eae771ec27ad70dbb76ec8324f6ec3d99eaf61ede76f5eef6ecc597b76ecc671bf2763a1fcbb1d05124ef53bd441616af5e5e832e734355ee720caf,0xe1b76ec4f6ec3d99f2f61ecebb0a38eecced7b7af77b2f62ebd97feedd8fd1fddec7ec3db181cecd6b395ef7b77bd8f4ccc9ebd7978e765ee776eddbb76419,0x3ebdade53ada5dfe18bfd17b38aab572e2bb98428a18e0d841b0bea506cd7144e31666d45ce4e2bdbb34551cc02bdbb76ecbd7af734355eeecd015dc7b09ec5,0x3b5ee698aedbbcdf9bdb978af106db06c2d7d5af283606c26b35d0e170af15e3ebd99b518bf5fad5cac5fafd63ebdc58b85c3162236d635b157cc332fb92a3eb,0x50b5a54d53446b4a887e222224e3b91e45111de3905c2e756d546ca221fc4fe2ff440bd780e095056f1bc65bc87033821f773e80e45fba9deea76be2f7bdb4b5,0xae7d01c88b199a2c6b199ecf668667cecc1b189acf9333376f671e54c49371f3cac6b199adf5d99c8cfe664019ae866499ae664999066232066b9f3369a26d16,0x50d4fa9e445dc879a88888d3956444590d10fc4da22224e3b91e45111de3905c2e714df449964be88b817c4ff7b3fa210088ba201009ee87ee88401cc3021f,0x26667d99c5eccce67f8cc933399a1a19f93377e4ce835919ba1a21f89b4590cccd1271dc8f23d44ef8e417088b5bc64f74ef5712f8979e4ade44211117e9b0a5,0xb3744b8c8c4600a89deae45f12f28cde4445fa7d616a861ef4816b85a248ccf6b1ac667b3344333e79696bbe4c1b189acf9333399fbd9a8153124c93e7958d6,0x9f1a6c262e6af193bd5caab8d56dade8f7de6b6ace55b2bf56eb0c56cad032794e2ccaf32cdcf35ab23374444f3689d964333434e4791449cf10491ea5df3c,0x26d6795b1b5e56c3f8e2ccea8a22725366e689ba3742cb2c8d39564596e47913daacdd9bb4c52449173bad6f55d2b3b55ebdad604acdd80aafd35facdda4ab37,0x7938be4798b1e479158578de7999d518bbcfbcff2daf3c7716282e18b111b6b1adcab13e53d14ab5ca53bcfbcf35b78b5b7daad547fea6f255184a9a1bf29d51,0x14da72b948948d68cf7aa35a335f2b98b5cae52c6b1aff5257f2924926b7176717b3434353ca8cd7c9ac6b1eea76b1ef66b235b543443f1369c8f2267b9472b6,0x45c2e1f1b088f8d84a579224af29126db4c3336b5244f6557f0fe9b73890e5c577102717717713894948a62591a324b4dd6d9b5b64a51649a46b2351a921a46d,0xaf5e5acb5af9b74c0b36eda557b8b5bb73ddb9eedcf76e7b978af12d67c147c6c5ac7c6c5ac4b5b675170b84a578af291b6c67945b6adb61576b6d86db33c5,0x1335f3be62e8e6739458925624c92493249dee2c942494279e49295a6399629324933eff1fed9cc845cd7420d0c7aa6bcbb9aeee6be4e649249924926bcb596b,0x252b1ac527ba9dadf8f7fb66b216b43443f1369cbb6e5633e2bc9af9]) (by decide +kernel)) (f8 n45d8_3 (Y n45h 313 2048 [0x819dc6838ee8170b8578af1d99f51a2cf13d9e71b3f67170b84e22271a17cc342f291277f868d922b6e7a36489367ece343971a1c40a18f40bb8aeef409c4e71,0x3d1eb3d51eae2bf4571115c4a7b30cdd29127a4098dba489fbf87f74e24f5715fa489c5dc5dc4e2bae2bf753bdd4ed7ef7bdaf7370576dde6fcdedcbc578ee81,0xf5a4a89fbf87f74e24f4a457e9227177177138aeb8af4f745fefd97a79d93a9d4ea753a9d499199143e4a2bcc8af32332dd54507a3d1e8f4d028b765e8abc5,0x1c617afc617f64c2bd9bc2f71d775dd775dd74c8e0664f9a8af322bcc8ccb775170f47b30cdd1e8f455eaf47acf947ab8afd1111127a40cdd24577af4c828be25,0x3be5bf2c59acfcce72852b4c732c526739adb9d6eaeff1fe8bd9cc845cd7420d0c752abcbb9aeee6be4e6b124ac499249267dece849287e79392649249249af,0x5bb57ca719fe467f7035a1eb08f4adf5b58428039c0b17a53c82ab1eea76b1a6253ee2f673591bfaa43b534700a87e26d3976dcacee67d179359addf9335f26b,0x2e15576fe1f851656cc1335c1a82ebecfffe0fdf9c1f3d21285484ef0119d88c83ef57dca232d05d76f119001190011904308c9c1f9abec511903854ba77bb6d,0x6618175dbe6180277804c301c27781c2fb97dff1c8eb72bf5475ffbd9fdc0e707ac277bbd6e626a00e70376ddff53fd4c8cffbfdc22eda59141c32b417da4250,0x9e8a0f4116ff93bea6fdfabfefef67ff3f716be2f7e60718b32ebf890d4277f81f87e0baf7e77f88714277f8e0d40fffe0fdf9c2698261af84efbe1e4c303f25,0x1716b0f15222b915708a7510ae414fa327d193e8ce8ce8c9dfa2e8ce8c9d73e8c9ce7d5d673ce7d193e8c9e828eb45da5a0d0ad0d2d7d67a3d741e8810b43195,0xa3a5d1d20f7a7eea92ebae791e5d98c9dfebecbaf5a6eabdbb25e2c05ed79466f76ecb9e3cc697b20f7f654154bdae525c8ab5254f9454f1717170994b2ab925,0x18f7deedd973c798daf63d033d8f2ea662ea77b1313177cf57997a77c5affaf1d7e4e55573de519bc93915f173cc3d3bfc5d73cb9e5d38555da7af1ebcc4c41ef,0x575cf2e797b8e31665d75cf34f386569ebc7af40c9e39e5cf1cf5c3d70f36064f3f9569e5d75cf1e3c7bd7d973deb3cddd7b769ae5cbb8a39d9ad698ab057b5e,0x13e70000039a18e705ce7039ace6cac6ea0cfffee07380e7438971cc0f9f05e6b89d55ab9e5cf39656b66b97323ab3f5e39efc78f7af5cb90f8f7de6de724b1ef,0x103e700000381c0e070bee5f7d1d421fffdc0e701c28712e3801f3e0b1ac7fb67f58f7f9ac0d903043fc3f02958e732c73bfbce673fe41c0f81f03383b9f339f0,0x3a5952f1cc38c888887ce80ee87c273ce6ff37d1dd91179dad2fa2d7efd5ff7fff3f4be1c604040fc3f0293df522a8707caa87039ff20e07c0f81f383b9f039f,0xdebd7af05e000bd7af5ebc9792fefbd7af1d01d02f5ebd78f81f044bd782d05a4bd791c897af2223653dd113ff3f444bc17811368537d126625f3443293bc740,0xfebc7bcbde3deab6cb66adb27eddddb3db9db37af1fb76cdebcd93b64f78f78ed9ab6cf6abed476a9ed7af76ed7af763f6a2f1378fdbb367b76f792f2007f7bf,0x1a3b6cfdaf517bb76bd7bb1fb51789bc7edd8fd8f56d96cd594deabbc7abbd537aa6f366f55de6cde6c9ef5e5ef5e29bc7abfd78f575316f1db2f996f1db273de,0x7778fbbde5ef2f797b67bd797bd78a6f1ea66bc7a9bfbef1f7faf1f673defd78f797bc7bd5273d4ece7773ece7bd78e7f2f5ef1739ce7bc7bc8639cfda8ed53b,0x3ffe3fdf9cc8200f81f033eaa03bcf98ef3e07dc1a800003b9a188382e43b81cefb97df373a353584bffee0738093520ae25c4181f3e153ba9ddea9bd537f7de,0x16b7ad0683718777ad735ca75b5ad6b5a4f9a7c0f83686b40cd6b4cccc0093eb483714df3f758efd5ff7cf7f9917c80748a5247180c80f743fc3f02922ffb9067,0x99feb1ac667b3458ccd0c8305cd0d6358cccfb338bd999ccff19ae667334333e79708bbe4c464c1733e6673e5dcf933705b99c7b599e6b39ab1b5a6dfff739bd,0x99ac6b199eccf7f9a23a85590ccd0c8305cd0ca6f99ccb199994999066b999067b3d9a1998ef3e4c464c1733e7cecedef3e663e4cdd3a9b82dccd79dacd633,0x159124348d61aef6cfd4e3f2b5ac2d4d73ca59b2d59ae9d5adfdbf9c658d68343a975b8c3a35902ad6f7adecda123e07c1ad27cd0ba1a80cd0b4666d3775bd0b7,0x159622d4d4b4055a3eab5ac3156693e27cd5c322e911a32085b66d64490d23f758d6f73a80abd3f545d73d9ecf95ca49233eca9746bf2b970aa8e6d2a5f93598c,0x2b3a855aa5ad5d6631659ad5a9f2af4f55a52b10b2ce914a485975d66acd59ad6b566b1658fbab576acb93e693e70cad5a6cab576acbb5abadc33197815659ad,0x4e041007c0f81f3f0a03bcf80ef3e07dc3a8101ee1c30100ee07077038719cd97235a8b157ffdc407bb7dda401211315a4b48003e7c082189d95ab2ed596e196,0x5d82b4d558ca46c46cd0548896aeb148319e1b863196a353f6cffc6fdbfa14b480e19a407ba101ee8407bfe407bfe4014b4805da402e8404c8401fffc1fbf,0x129e1b862929e1b86292364c6a46ceb54a48e188f721d7a9136d4823620a786e18a7863f2a632633c318c98cf0c46dc3388531920c678620a786e18a574a9a35,0x99f7f8ff6ce64248545cd75d7420f96f2b19fa5e57e4d7e77cb8956f2de51dcd0d3554fcaebbbf27359b2d958dad358ebbdb42546b50938e6ad25ac354dbcf2d,0x41dc01dc01dc10c41c1721dc0e152e6cb91ad43fffb81ad0242282b49690007cf814ac6b149edb3b58f7b35b8645da8b9a48545d7436a6d0a5698e658832929,0x409053ada4b48003e7c1a8d4fdb3fd4ffbfd1a403b25682100ec5500ff87e70296901334805d3f045a1007fff07efce07381f03e07cfda82f6c7c2464f81f919,0xbb6540fc3f0296901334805d090250803fff83f7e7020803e07c0f9fc503dd67c0f759f03ee29400001dc10c41c1721dc0e016ee6cb91ad40b7fff7040956b48,0x1efe0fdd38124f4f81f03e7f540d67c0d67c0fc58077a0ee07ebbf4e1d775dd6f53bff5c4f7a4f7a4f49e93d27bd3fd06a353f6cff9817f6fe8d201dbab41080,0x1439a1081ee8873044449c9c716be4e1f986405d0f87339ca23a6322577ccf46a353f6cff47edfd3a403ba5e87480772bd0e8740a7a404dd2017e900636e9007,0xfb928095318898c055b24e8d68edda8c60f81f03fcb0b685b23ac2d05a444723bb31bb31913f44fca6fa24cb25fffff1111dfaac88884202e880b21a21f89b,0x9ff55d75d75d75d7718ab90bae42ebaebaea534aaf015a72ac85becdf65a1a91efefeec51485d75d7bed96cdf6b5cefe637e8ebee1e02e3bc60e30319defbcc6,0x334d338d59889a62269a69975a9a65784ad3d564aaf657b2d1148f7f72269a6993baaebaebaebaebaf7d94c8b7d977eabfbafefee47bba4523dc8f72175d75d7,0x5df939f2de7f5bde858dad33fff9c938e8ad25acd54ff6b7f6f3cb6882cd34d34d34d34cbd94caabd9782bef31134c47b91ee47b91ee44d34d34c801669a69a6,0x4fd8eb1ac7fd4feb19f7f9cca5698e658a4ce733fff8ff7e735bf6feb9feba1fffffffe323f5ff20f96f2b3b9a015e575ddf935f9ff99196bb9a1a6b29f95d7,0x6f2f797bcbde5cf7af2f7af1ef7ebc4de3de39ce739ceee739ce7bd79c729ce739cf78f78e73debc7ed476a3b51da8ed45ebc7ec7ed45e26f1fb51daf5e5fb76,0x9f95d777e4e7cb7945bdc2dd6334ead6b52530b7dece3249a9d6d25a41a35a8de796fbfbfbfbfbde3de39ef1cf1778e5378e79af1cf52d6f1cef9d6f1ce73de,0xf3cb7dd635bdcf753b58f7b3295a639962935d733eff1fed9cd6f745da8b9a50545d7436a6d0934a0a4212b92841f2de563404bcafc9afcef971ead773434d45,0x2649267dfe3fdb39ac8d45cd17436a6d1732117420f96f2b1a035e57e4d7e77cc5b5dcd0d34d4fcaebbbf273e5bca2ce25624da4b4c9dedc4992d25a49a35a8d,0xbb28b23b2868877912f279b4e327ba5ebc422351643333f10e7d439a227339ca4e35c82f8d450ca87974993c944cf4ed1d4a116358f753b58f7b3295a6399629,0x1993d33dd999ede1425ddf5ea835eb3957658f2ac8eca22279b4bc95ee32311f3d12f5e4964333434ea75399ce5112713915f10587bd12e81691d999e9d504bd4,0x5d94f0a6ecbca5764d1367d9ef35b7947abb2a394fd35faec9dd93e3631c6bd79ad596591dfaac8b2dd6cf5b3c9f93a045765d96b9258f7b66606542a9e5dd9,0x4e739156bd59cf57dbf6f57527edddcfdb9fb73d5d5b93539fb73f6e7ab3d59fb73f6e7edeae8a2aea68a2a4f455d59ce73d1564d59cf451451db9cfdba22795,0x2d81683d0739ce73d0724e73ccfa267d0739cf57535356535757567abab3d4e937aba929ab3d5feab3d5feab3d4cd567a939eaeac2584baba9492b5df527abab,0x139cf31ce7fc739c939ce739e13a96657a6aef561eaa4c57a4ae994e739ce720eb9ce739ce739ceee739ce739dca29ce739ce739ce739ce799f44cfa2899f44cf,0x6f2f78f7a70f38743ce3bce21e70f7af395539ce743de3de3a25ebc9da8ed4251d93b5ebdd8e945e26f1d12f5e4ed39d8f4354be2e935ccea739ce739e2ce729,0x4fda1f0f1ced476a0fdaf517bb1fb51789bc7eddaf5eedd8fd8fee9ee978f78f78fe28cde429bc749af1d3f5e3a28cde3a1cf7af25e4bc9790f7af2f7af1ef7e,0x19af1e1f35e87de3de3febc787cd78f0f512b78e77d0b78e739ef5e87de5ef2f7973debcbdebc7bdfaf2f78f78f0f879ce73bb9ce73debc739ce7bc7bc739ef5e,0x4845d0836a6d396f2b2e6815795d75f937734321153f2baeefc9cd7e77cb9656f2de51663165d8a6d7acad324cd8ab496b4953594bbdb45546b51bcf2d9a1f0f,0x58c989b6c52895e366d6b6d8d5aa4d615a9adb69b7b6d36f6d9adf7416169698e658ca5620e658a4d75cf6cdac699977b794a7f8cfbfdb39ac8d45cd1743293,0x282c2d14a2584a29629993264d32998c9bf4db9d7e4779cb36e93cb56b1b32ed212e886b7dd2f76b7ddbee1682d3ba3a774749032a992982d05b97541682d5b6,0x33351b327bae8425d18cbaf5213dd0849d4a908d46a05a0b4ee8e9dd1d240eaa64a60b416e61505a0b5c66338c4a44a544a6c8a88922cb5f3c68ca9eed6b2054,0x5dd1d3ba3a77482154d33ba5305a0bd26e82d05aab632ac9a226aa2536656cab529549eaeacf435bee82c2d14a5d174528a649921042e3319c6fc875f91d1124,0xa0b44b1849284a251284a225213e784a12d692882c2d14a9aaff229ab5332655673aababababfd5675f91eaeace91ea6ad8dab5da425d10d6a4d6d5d59c2d05a,0x9c924e4b5a4a0b0b452a649914a2448492bc6328fc875f91d3f22fc91a8d45d084ba2110848846a3502d05a7748688aa74b9addd1d2412a8d691ac2d05c5a0b,0x7f239ff1d239dac6bbe55da425d10d87cad4fa5535bf9a70b4169dd1d3ba3a77482951acd6ee91ac2d05c5a0b41689630924924925129b1292492492894d8949,0x1ea7502d05a77474ee8e920b5463648c6c1682dccaa0b5d5d676eea93d5d1297ef4d62a4d6553bdbbdbbdef505f514a9993229622faacd54a9873afcc61ff7e3a,0x148c6c9249764bb5e4bb758babaea4ee557525d492492482d12ba937655d5d4977bd295324c8a512242085d98ccc2bf90ebf23a2249d4ea2fd252e89ef484884,0x7a9f0af7bd9b1dee7b5c753daf5753d65eb70deb7b77bdaf77bdbbdef5e02e3abf7bdebba5ef7ad0b5d4def4f35b32def7bdef7bdef5bdef5613131309497489,0x7f25d117af1091097af5ebc1682d3ba3a774749062a8fcf494642d05a8ca0b416bb319779494884a894dd1510d6aa4d6953b5ebdd92f5e441616bb827a97ef49,0xcd9f4d9f39a5988cfb3e2269a69976a9a957c6ad515662b6ddb6ed1d48f7cfb3e642a44d9f67d314a992645289121ceaf32f1ff5e3afc8f7af1d23a5e4bc8bde,0x19a69a65dca6a95f22b56559aa3d91ecb4855d75d75d75d79a6cfa69a69a66dba6756dbbcc59b3e233e988f7cf88cf9d52919f119f119f4d9f4d9f20d59a6cfa6,0x1a28a22e8035006a092492492492492492492492492492492669a69a69a6987b29a147b2f35575d75d75d75d75d75d75d75d741cabaebaebaebaee6d575d75d7,0x68032105a26035135145117401a8035049249249249249249249249249249334d34dfa8fd47ea3f5189646259189646259147efd401a803500641eb44c06a26,0x259d5fb2bf1587ea9455faabed53fefc73fefc7a0a4ad178d6835cb435d53d141cf4507a2052d0c89669a69bf51fa8fd47ea269a69bdfdfdfde8fdfa8035006,0x15f6a3e304a3e6e6adc947c6c14d7a8f9afab5e559ca3e1f25b8f87c3e816a3e646b4494bf2eb65d5cbf8ff8ff934a9d0df8ff8ff8ff973a1bf1d0c863c285,0x8f92dd2dc7cba5b8f8e787de96e96e96e3e4b74b71f3f454b74b7852a5a15fcabf25882a60d5fc2bf05880a94d5292bf757deafb952dc7c3e4b71f14a51f5e45,0x62229805d72bac568a2d1352febae17582eaf5432190c3e4b7]) (by decide +kernel))))
  have e8 : 251 = n45d8.length:=by decide +kernel
  have f9:=S n45cfg (nx:=n45x8) q8 e8 rfl
  have q9 : L n45T 9 n45d9:=(f9 n45d9 (G 1722 n45g (Y n45j 313 2048 [0x1cf4d4c4f3e9a9a9a98a07d353534dcdd357277f5c9ffd7b15ec576d5db57cf5f3d79b62df9e9912fe7a662bf9e06f3d8cf4cdb3a39d1cf4d4c8e7473d3701ba6,0x4a4f88dacca47899ecf3a366c33e98444df4c2301fa612c5308db3894c889679c45b3f9eb895e98427df9e9a9a9a9ac13dfb0507db67a6a66cd9b366cd9b36,0x166bdb5d9cf6945fcf4d4d4d4c358513c6b0a6fe7b3b3ce23644444a67888888888e7473a250fe991a6473a252ff3896625353147f285e53bca57946f1ac1ac,0xb66d6c6b635b18a87db9e35b9ed50d95b1ad8d6b39d9cec94ff64a8fdacb36b2d996d6c68d6e7a6629f4d6a27fa6b5b2cf6b6ce8da8d35b9ed46d46dcf6adff,0x4c98c98ac7b66cd9b67a6a6a6878d3302fcf4d633d3218f6d4c8e7655e8d353555cf4c8e73851a6a65b9f9ebe7af4d4d4d4d629a9adb16d8b69a99b366cdad,0xc36bdd18c46321b5ef3c4b3f966fce557f3d3535353193154f3262b7edb3d353366cd9b366cd9b67a6a62a7f4d4d4d4c56bf3d3535353157f2a5e573cacf956f,0xd74c1e593e6e6cb3f966faf62bd8ae8dbeb965faf195e31877a66fce4e7f3a68f4b3e963ebcda21f2dff03762c582c1e57fd09f96bf451a7a25b7caf795df,0x532fd829ff61327d82c7f60b77a3df285e5c7cb67a4df2c5e5c3cb57a4afb160b4fc657bc657bc6161faf7af78caf7af78cb1185a3ebde32bde32bdeb93bf,0x30d2fbe9cbc9e7a7bf4ebe5e7cb0f982f2f9e5e3e1b0d2f7e5dfd1bf980f2f5f5561b5561a709c270a32f86c361b5561b5561b5561b5561b5561a977ca97a6bf,0xa3130de24aa994f121a226889670d11797990fae257325e57bc44e1e54fd3f7a79f86950f86a78f86976f86981f47de50fcc2797ff49de5d7cc1f97ef497f0d,0x514628993f11312cc4319ed9b191f317e58bcce798ff315e8c51898ef111cfd998df1044ecc44d85fb0af335e66ff3888bbf399df6c61fc446cd8df997fb0258,0xfc396a36d5586974fb4fcfb35edaec960fb4c4fb66c667d18b66c663d18988f46265bd207a2222657c44a1f6766653c444444445b2238a25d7c44c44d1113113,0x36a86cad8d6c6b5927beca9df64b1fb268fcd0fdacb64cdaca38f64d17db1a35ac37d507e7b73aa2f503f6d8b161b2351f6a12f34be8da89a7f30df6c36d3851,0x6c579bde49baab19373670a35e6e6e6d41f954f549ea7fec5b62d6cac58b160d47da8ffca279aaf34de93fcc479a9f349f6d8b16c6b635b18bb7dbf0e46b5b2,0x5944444444444466ddb6472c8e591c977f663072cc632cb36191cb239666e6e6e6e6e6ec57466e6e6e6e6d6dfadaf9b9b461f9e6e6d79fd79b451f5e6ec579b,0xcdab8faf37366fbebc0dd79b9bb66e6cdefd7b6346b5707cddb9e6ed3f9f376a29f9bb6c57b4f2fcdda8cddb196d7b51b6bdb5e6d43fb66c6e3edb36d9b6cdb,0x33670a35e6e6e6d42f956f57beaefeddb6edb6687edb16ed483e51bce1f9c1f4a3e62bce179c0fb6ddbb635b1ad8c5e3ed8c8d6c65b18a0dffd88cb635b1ad9b,0x8e4bcfb3183966319659b0c8e591cb33736593e6e6e6e6e6ec579b9b9b9b8caeb7bd6efcdcda31fcf37373c66ec579bb15e6cf1f9e2f9b9b659e8cdcdd558c9b,0xa2af3b7e74bc4581eaffe06c4b160e87895e6e1bbc8889670d111b350de55fd63fac5fb6cdb66db36d9485e51fce6f9cbf4a5e62fce679caf66ddb6472c8e59,0xa2222d911c512f5fbc9bc88ef26f2236113affbc8259895db573adf5cb2fd73abe6f7ebd8ae753ec4da3675e6d1af18ad7d5a7e7133b63a7e22caf593e57bc4,0xdb9edacbfb6c5b2c1f6d8b679fed9bb6c5b46d46d9d0fb6c5a8da8db0db606e06d9519ed9b1dafb0d9b1d9fb068bec1d8f44a4788777d111131be21dcf444444,0x13d9e7abd29f98ef3d7e7a7edb76ed8d6c6b6317bfb64fe46b6c5aa2c5b1ad8d6d8af62bacffb162bd8ae7a3ec57b606d9b13762bd8ae753ec5b1a35b62de7,0x138df03761b2b07d7ec1e7f3cde6f3cddfa28d7d13e3e74bce8fd55869b7f9e28c61c28cf18c86cf1af72cfe59bd44f958f5cdeb93eddb6edb76dbb5227949f,0x632c461edf9e3193c63278d727ff5d687cd967f2cde7dbe6cdf7d7b15cf47d8ae8ebeb9d5f9e35e32bcf18c56feadbf393afcebb3d66faccfaf36727ce479c7f,0x6c58477f60ebfd8aab621aa2bcacfaeef5d5f60a8fd85d3f60d1fd83e5e917ca579f4f3e1e953cc7f9f3f3dfe933ec583ddf193c63278c617cf9e33c63278cf1,0x1b0d9583ffed9246f297e807cff7a55f327e803cfefb6562c3655561b5561b556aac3519fd5586b6470c36aac36aac36c140fb0b4bec168fb07b7cdffd8b0d958,0xdb1ad8c5f7ed01e31ad6cad50d95b1ad8d6a36c36d46d86dacb6656a7b25a7d93ddf6b2cdaca2c895ed553ecd764e87a88d1ad51de56bd7dfaf8fb0d9586c9b2,0x5377a6dfae827ce97892ab672aaa4fdb36409f62d6d6d8b6c5a8888888888888db604b166ab7d567e7b73b6407f6ab1f561e61bed45be817d017db676d8b0246,0x22089994f1116c88e2897ef955955465565551c9744fefcaa89662222555501f0d955386556ce1a22b3f6cd96af9caf2d5e833cf7f9c0fc97c973d3e259895c4,0x16d5db1d3f1071b31c54a7b66c82ff25db365fff92e693f25d057a2533c441de88966653c441be8d988888a6bd4cfe7133b6411e22366a9fd537d812c64ba02f,0x22366c823c46cdac08d9b203f1298487ce8c3a25ffc711c511c471447144ff78e225988888d9b59c34487a687397e5b3d0b79f0f383fcb7e5b9eaf12cc4ae236,0x5966c328d79b9b46b8e591cb35e6e6e6e6e6e6e6e6e6d19b9b9b521f0f9db678787a687e5b9a6fe5ba15f461f38885ff3a366657c46c888888889670ed9b187f,0xb35d93cff6b28f3d93b1f6c68d6b66cd9b5b66db36d9b6ccde7af36dabcd9a0faf36873ebcdd8af3762bd9d9d9d9b36edb35d1ae396472c8e4c07b288e59459,0x1b51b4da79b3f450efa02fb635b1ad8c607edbd646b5b2b5b2507ffdb2bd65a8db554d87c36d386f588db0db635b1ad64a0fb2b4fd92ddec9f2fb5966daf69aff,0x66e6cfb7cdcdcdcdcdcdcda91f2b7ec67d82fd8b6c5b62c1a8fb5b2b16157faaefcf6e7631ebf7edb162c3646a3ed491e537d0ffa15f4ade65bd0f7a0afb6c58,0xdb66c579b9bb15edb36d9493e53bd167a16f46bcdcda14fae95fcce7a2bf419ecdbb6c8e591cb28d79b9b8cae39305ecc60e598c65966c32396472cd79b9b9b,0x367676660fececececd007a36766d9b366d5d1b3ae89faf44e67970f457e7cfce1794b94b9ebfb3b33b9e8d9d9cde7af36c3feba97f2b9ec9bd83fd7af7af6d9,0x4b8fa2cf3e9e70ff2a72a4f67d9d99ddf46cececf3a366d916cd9b364444d16cd9b36b08d9d9a22f44a5cd4f94ba1efb3b36d67676766837d1b3b3b3b3b3b3,0x34cc27f3d846cecd11fa34d4d9526abf2a50ffa367676685ff3d9d9d9a0efb3b3b3b3b3b3b3b3b3309f67676766807d1b3b3ae8d9d744fdfa34d4cb63f39cdf,0x28e744d6fa36766893d1a6])) (by decide +kernel))
  have e9 : 23 = n45d9.length:=by decide +kernel
  have f10:=S n45cfg (nx:=n45x9) q9 e9 rfl
  have q10 : L n45T 10 n45d10:=(f10 n45d10 (U 512 56 [0xc500314ca8cea9f4aa9cfe9d49a906031480c86432190ccf832190c86432190c0628e190c8643219ac4e6c55ba1cf69b46a10603145a0d4297440c8643219,0xab4f2cb600c4ec315f]) (by decide +kernel))
  exact hh4 n45B q10 (by decide +kernel)

def raw : Nat:=17699278474092508400
def wit : Circuit:=⟨[⟨.not,[0]⟩,⟨.and,[3,1]⟩,⟨.and,[4,0]⟩,⟨.and,[6,3]⟩,⟨.or,[7,4]⟩,⟨.not,[10]⟩,⟨.and,[10,9]⟩,⟨.and,[8,2]⟩,⟨.and,[13,5]⟩,⟨.or,[14,11]⟩,⟨.or,[5,2]⟩,⟨.and,[16,15]⟩,⟨.or,[17,12]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n45T) (V:=13) (p0:=4) (p1:=20) (p2:=28) (p3:=29)
    (by decide +kernel) (by decide +kernel) n45B n45L h hlt
end PEqualNP.Outside.V_meta_128304__k13

theorem PEqualNP.Outside.V_meta_128304__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17699278474092508400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17699278474092508400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128304__k13.upper, PEqualNP.Outside.V_meta_128304__k13.lower⟩
