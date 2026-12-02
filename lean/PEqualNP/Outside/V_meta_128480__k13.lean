import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128480__k13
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
theorem hh81 {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
theorem hh86 (a : Sig) : nrm false a = a:=rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem hh79 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem hh7a {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact hh79 h
  · exact h
def prime (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem hh25 (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem hh87 (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,hh25,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma hh30 {w : List Sig} {a : Sig} (h : hha w a) :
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
  rcases hh30 ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases hh30 hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem hh69 {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [hh86] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hh87 d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨hh44 a,hh44 b⟩)
theorem hh21 {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=hh7a hp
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,hh25,bit_one,Bool.and_true]; simp only [ite_true,hh25,bit_zero,Bool.or_false]]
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
          exact hh69 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact hh21 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma hh6a {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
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
    obtain ⟨l,T,hl,hu,hT⟩:=hh6a ht rep' hs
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
      rw [hh25]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [hh25]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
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
theorem hh2c {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem hh67 {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem hh18 {R} {a : Wire R} (h : Constant a) : Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a:=by
  have : Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ hh18 h,hh18⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem hh13 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh3 u bank a) : hh3 u bank (inv a):=by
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
theorem hhc {R u} {bank v} (w : Wire R) (h : hh3 u bank v) : hh3 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh75 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>hhc _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem hh52 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh3 u bank a) (hb : hh3 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh3 u bank x ∧ hh3 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh6e {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh3 u bank a) (hb : hh3 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh3 u next (comb d a b) ∧
      (∀ v,hh3 u bank v → hh3 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,← cx,← cy]
  exact hh75 roots op hp hx hy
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=hh6e roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=hh67 a (kept kb b rest) ka
    have hlen' := hh67 b rest kb
    rw [hh2c] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [hh2c,hh2c]
    omega
def observe (a : Sig) : Wire Row:=fun r=>bit r a
def table (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem hh14 (f : Wire Row) (r : Row) : bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem hh22 (v : Sig) : table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact hh14 (observe v) ⟨j,hj⟩
theorem hh58 (f : Wire Row) : observe (table f) = f:=by funext r; exact hh14 f r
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
theorem hh89 (f : Wire Row) : table (inv f) = neg (table f):=by
  rw [← hh22 (neg (table f)),obs_neg,hh58]
theorem hh72 (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [hh14,hh25,hh14,hh14]; cases d <;> rfl
theorem hh1d {u} {bank : List (Wire Row)} {a} (h : hh3 u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply hh21
    cases b
    · exact Or.inl (bit_ext fun i=>(hh14 _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(hh14 _ i).trans (bit_one i).symm)
  · have:=hh89 a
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
    rw [List.map_cons,List.map_cons,hh72] at sub
    have rep:=hh69 d (hh1d ha) (hh1d hb)
    obtain ⟨k',S',hk,run',sub'⟩:=hh6a (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w:=by
  have e : w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [plainWord,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem hh7b {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : hh3 u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=hh1d hit
  rw [hh22] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=hh4d h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,hh22,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem hh15 {u T k S} (h : Live u T k S) {r s : Row}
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
  obtain ⟨v,hv,hd⟩:=hh15 h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem hh2d {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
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
theorem hh37 {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots,hh48 T roots a)
    (noRun : hh6 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=hh7b hp nT nR h ha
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
theorem hh28 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R,hh48 (W T) (rootsW R) a) ∧ proper (W T)
theorem hh24 {T R E} (h : baseOK T R E = true) : BaseP T R:=by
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
  · have : bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : hh6 u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=hh24 hB
  exact hh37 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem hh63 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hh80 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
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
      rw [show rest = (ws.erase a).erase b by rfl,hh63 (hn.erase _) b,hh63 hn a]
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
theorem hh77 {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hh64 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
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
theorem hh7e {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd : l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,hh6 u (W T) k (s.map W).toFinset
theorem hh74 (u T k) : LevelN u T k []:=fun _ h=>by cases h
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
theorem hh31 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh5 rows (comb d a b) = comb d (hh5 rows a) (hh5 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh61 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh5 rows goal) s (ws.map (hh5 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh31] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh40 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh5 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh5 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh3 u bs (hh5 rows goal) → L ≤ q) :
    L + mass (ws.map (hh5 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh61 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh23 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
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
    have e' := hh13 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh3 u bank (RF f a)) (hb : hh3 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh3 u next (RF f (nb o a b)) ∧ ∀ v,hh3 u bank v → hh3 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh31]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh3 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hh85 {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>hhc _ (hP v hv)⟩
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
      have out:=hh13 hn.1 got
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
  | cons v l ih=>rw [List.map_cons,hh2c]; exact Nat.add_le_add (cn_ok dom v) ih
theorem hh66 {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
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
theorem hh7f {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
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
    rw [kid_map,hh2c] at bound
    have m1:=hh66 dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=hh66 dom kb b (rest.map (RF f))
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
    exact hh13 hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,hh23 u R T s)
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
  obtain ⟨bank,b1,b2⟩:=hh85 q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using hh5e dom b2,lo⟩
def rename (f : Row → Row) (a : Sig):=table fun r=>bit (f r) a
theorem hhf (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a:=hh14 _ _
theorem hh7c (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [hhf,bit_bin]
theorem hh7d (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [hhf,hhf,hr] at he
  exact he
theorem hh3b (f : Row → Row) : rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (hhf f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (hhf f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem hh6f {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=hh7d f onto
  obtain ⟨fz,fo⟩:=hh3b f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,hh7c] at fresh ih ⊢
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
def hh6d (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem hh3c : ∀ (i : Fin 5) (r : Row),hh6d i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold hh6d; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,hhf,bit_W]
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
theorem hh68 : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi : i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b):=hh68 l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [hhf,hhf,(hh3c ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem hh78 {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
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
      have r2:=hh6f run (sig i) onto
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
theorem hh2e {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false:=by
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
        · subst hiq; rw [hwq,hh2e hip]; rfl
        · rw [hh2e hip,hh2e hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x=>x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,hh1b,Bool.or_true,Bool.true_and,hh2e hpq.symm] at e
    exact Bool.noConfusion e
theorem hh65 {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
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
theorem hh26 {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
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
  obtain ⟨_,cov1,mem1_r⟩:=hh65 (hh1a q.1) (hh1a q.2.2.2.1) l 0 hr1
  have ho1:=hh26 hp hq1 pq1 l (fun w hw hc=>cov1 w hw (Or.inl hc))
  have ho2:=hh26 hp1 hn p1n l (fun w hw hc=>cov1 w hw (Or.inr hc))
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
    obtain ⟨_,cov2,mem2_r⟩:=hh65 (hh1a q.1) (hh1a q.2.2.2.2.2) l 0 hr2
    have ho3:=hh26 hp hq2 pq2 l (fun w hw hc=>cov2 w hw (Or.inl hc))
    have ho4:=hh26 hp2 hn p2n l (fun w hw hc=>cov2 w hw (Or.inr hc))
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
theorem hh29 (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y:=by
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
  have hadd:=hh29 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem hh27 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem hh16 (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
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
  rw [hh16,Nat.testBit_two_pow_sub_one]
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
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,hh28]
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
    simp only [List.map_cons,packU,tb_lor,hh28]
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
theorem hh2f (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=hh2f w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,hh28]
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
    simp only [List.map_cons,packVraw,tb_lor,hh28]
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
  · obtain ⟨v,hv,hvp,hvq⟩:=hh2d run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=hh15 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α : Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs : List α) : Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid : Nat) (left right : Index α) : Index α := .node (.inr mid) left right
def hh2b : Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (hh2b fuel mid (xs.take mid)) (hh2b fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α:=hh2b 16 l.length l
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
theorem hh4c (xs : List α) (fuel n : Nat) : Index.flatten (hh2b fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [hh2b]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
theorem hh83 {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l :=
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
def hh2a (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => hh2a u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
theorem hh76 {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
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
          apply hh78 l hsym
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
                exact hd.1 ⟨y,hy,hh68 l hlt5 he⟩
            exact hgen _ (hh64 nk)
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
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (hh83 hg)
          have hqok : kwOK T q = true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1:=by
            rw [hh54]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (hh64 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact hh7f (ht.1 q (hct ▸ hh1f hg)) ho4 nk hi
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
  have hvw : vw < 2 ^ (M * N):=hh38 N M (packVraw w (Q.map (Nat.pow 2))) (hh2f w Q)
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
    rw [hh39 N M (packVraw w (Q.map (Nat.pow 2))) (hh2f w Q) i j hi hj,hh45 w Q j hj]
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
theorem hh6c (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>hh55 u P Q
  | x :: xs,hxs=>by
    have ih:=hh6c u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem hhe (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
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
      · exact hh76 ht hct hnx hn ho4 nk sub hi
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
    rcases hh77 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (hh9 hkR hkz) (hhe (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hkb; rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) hka; rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=hh9 (hh9 hkR hkz) (hh9 hka hkb); rwa [List.append_assoc] at h) (hhe (prefWs ++ bsWs) a b z true true) h1
theorem hh70 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@hh27 ua ub _ ha.1) (@hh27 va vb _ ha.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=hh10 hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@hh27 ub ua _ hb.1) (@hh27 vb va _ hb.2.1) (fun i j hi hj=>by
              rw [hh16,hh16,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=hh6c u P Q tl htl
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
  have b:=hh24 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hh7e ha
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
    apply hh80 ndW hTm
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
      exact hh70 ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=hh81 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem hh36 {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn : ∀ sx ∈ next,hh6 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    hh2a u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold hh2a at hl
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
    (h : hh2a u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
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
theorem hh6b (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem hh88 (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he : sample r = fun i : Fin 6=>r.val.testBit i.val:=funext (hh6b r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,hh88]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates hh7).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,hh5f _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem hh62 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [hh6b]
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
theorem hh71 (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [hh62]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem hh73 {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates hh7).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates hh7).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← hh71 x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k hh7.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=hh24 hB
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
  have nd : hh7.Nodup:=(hh24 hB).2.2.1
  have steps:=list_run run hh7 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=hh41 (hh19 (hh24 hB).2.2.2.2.2) steps (hh7.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem hh82 (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem hh17 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact hh82 g (hgs g (List.mem_cons_self ..)) a b hle hj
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
        hh17 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (hh32 p0 p1 h01) C.output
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
        hh17 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (hh32 p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (hh32 p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        hh17 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (hh32 p2 p3 h23)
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
          apply hh17 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true:=hh20 g hgop hpre01 hv1
        have hstep01:=hh57 l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply hh17 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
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
def hh84 (base width : Nat) (words : List Nat) : List Nat :=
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
    (h : hh43 R T R' G d vs m fl = true) : hh23 true R T (d,k,vs,fl):=by
  have bp:=hh24 b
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
        exact hh13 rfl av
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
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh60 {R T d k vs fl} (h : hh23 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,hh3 true dst (hh5 f a)) {a}
      (ha : hh3 true src a) : hh3 true dst (hh5 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh3 true dst (inv (inv (hh5 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,hh3 true dst (hh5 f a):=by
    intro q ws run
    induction run using Reach.ind with
    | start =>
      refine ⟨_,Reach.start,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      exact hs x hx
    | @two p bank a b op hr h1 h2 ih =>
      obtain ⟨dst,hd,hv⟩:=ih
      refine ⟨_,Reach.two op hd (liftAvailable hv h1) (liftAvailable hv h2),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have eq : hh5 f (combine op a b) = combine op (hh5 f a) (hh5 f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact hhc _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

abbrev IL := @Index.leaf
abbrev IB := @Index.branch
def U (b n : Nat) (ws : List Nat) : List Nat:=hh84 b n ws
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
abbrev Z:=hh74 true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e):=hh4f hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : Index.flatten nx = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : hh2a true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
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
abbrev hh0 R T (ss : List SliceD) := ∀ s ∈ ss,hh23 true R T s
theorem zNil {R T} : hh0 R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h : hh23 true R T s) (hs : hh0 R T ss) :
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
def Wd : Index Nat:=(IB 130 (IB 65 (IB 32 (IB 16 (IB 8 (IL [0xf000f0,0xff0000,0xff00cc,0x30300000,0x30303030,0x303030f0,0x33330000,0x33333300]) (IL [0xaaaaaaaa,0xbabaaaaa,0xbababaaa,0xbabababa,0xccffcccc,0xf0f00000,0xf0f0c0c0,0xf0f0f000])) (IB 8 (IL [0xf0f0f0f0,0xfcfccccc,0xff30ff30,0xff33ff00,0xfff0ff00,0xffff0000,0xffff00f0,0xffff3030]) (IL [0xffffcccc,0xffffff00,0xffffffcc,0x303000003030,0xcccc0000cccc,0xf0f00000f0f0,0xf0f000f0f0f0,0xff000000ff00]))) (IB 16 (IB 8 (IL [0xffff0000ff00,0xffff00ffff00,0x30003000300030,0x30303000303030,0x33000000330000,0xaa00aa00aa00aa,0xcc00cc00cc00cc,0xcc00cc00ff00cc]) (IL [0xccf0fc00ccf0fc,0xec00ec00ec00ec,0xee00ee00ee00ee,0xf000f000f000f0,0xf0f0f000f0f0f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000])) (IB 8 (IL [0xff00cc00ff00cc,0xff00ff000000f0,0xff00ff00300030,0xff00ff00ff0000,0x202020202020202,0x300030003000300,0x808080808080808,0xa0a0a0a0a0a0a0a]) (IB 4 (IL [0xa2a0a2a0a2a0a2a,0xc0c0c0c0c0c0c0c,0xe0e0e0e0e0e0e0e,0xf000f000f000f00]) (IL [0xf040f040f040f04,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0x2222222222222222,0x22a222a222a222a2]))))) (IB 32 (IB 16 (IB 8 (IL [0x2a2a2a2a2a2a2a2a,0x3000300030003000,0x3030000030300000,0x3030003030300030,0x3030300030303000,0x3030303000003030,0x3030303030003000,0x3030303030300000]) (IL [0x3030303030303030,0x303030f0303030f0,0x3030ffff3000ff00,0x30f030f030f030f0,0x3232323232323232,0x32fa32fa32fa32fa,0x3300330033333300,0x3322332233223322])) (IB 8 (IL [0x3330330033303300,0x3330333033303330,0x3333000033330000,0x3333330033333300,0x3333333300003030,0x3333333300300030,0x3333333330300000,0x3333333333003300]) (IL [0x3333333333330000,0x3333333333333300,0x3c3c3c3c3c3c3c3c,0x3f3f3f003f3f3f00,0x4444444444444444,0x4c4c4c4c4c4c4c4c,0x5050505050505050,0x5454545454545454]))) (IB 16 (IB 8 (IL [0x5500550055005500,0x5550555055505550,0x5554555455545554,0x5f4c5f4c5f4c5f4c,0x8080808080808080,0x8888888888888888,0x8a8a8a8a8a8a8a8a,0xa0a0a0a0a0a0a0a0]) (IL [0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaaaaaaaaaaaaaaa,0xaaaaaaaababababa])) (IB 8 (IL [0xaaeeaaeeaaeeaaee,0xaeaeaeaeaeaeaeae,0xafaaafaaafaaafaa,0xb0b0b0b0b0b0b0b0,0xbabaaaaababaaaaa,0xbababaaabababaaa,0xbabababababababa,0xbcbcbcbcbcbcbcbc]) (IB 4 (IL [0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0c0c0,0xc0c0c0f0c0c0c0f0,0xc0c0f0f0c0c0f0f0]) (IL [0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xccc0ccc0ccc0ccc0])))))) (IB 65 (IB 32 (IB 16 (IB 8 (IL [0xcccccc00cccccc00,0xcccccccccccccccc,0xccccccccccffcccc,0xccccccccfcfccccc,0xccccccccffffcccc,0xccccccccffffffcc,0xccccfcfcccccfcfc,0xcceecceecceeccee]) (IL [0xccfcccfcccfcccfc,0xccffccccccffcccc,0xcfcf0000cfcf0000,0xcfcfcf00cfcfcf00,0xcfcfcfcf8a8a8a8a,0xcfcfcfcfcf00cf00,0xcfcfcfff8a8a8aaa,0xcfcfffff8a8aaaaa])) (IB 8 (IL [0xcfcfffffcf00ff00,0xd0d0d0d0d0d0d0d0,0xeaeaeaeaeaeaeaea,0xecececececececec,0xeeaaeeaaeeaaeeaa,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf000f0f0f000f0f0]) (IL [0xf030f030f030f030,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0f000f0f0f000f0,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f0f000,0xf0f0f0f0000000f0,0xf0f0f0f000003030]))) (IB 16 (IB 8 (IL [0xf0f0f0f00000f0f0,0xf0f0f0f030300000,0xf0f0f0f0c0c0f0f0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2]) (IL [0xf300f300f300f300,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf5c4f5c4f5c4f5c4,0xf5f0f5f0f5f0f5f0,0xf8f8f8f8f8f8f8f8,0xfafafafafafafafa,0xfc00fc00fc00fc00])) (IB 8 (IL [0xfcf0fcf0fcf0fcf0,0xfcfcccccfcfccccc,0xfcfcfcfcccccfcfc,0xfcfcfcfcfcccfccc,0xfcfcfcfcfcfcfcfc,0xfeaafeaafeaafeaa,0xfefefefefefefefe,0xff000000ff000000]) (IB 4 (IL [0xff00ff00ff00ff00,0xff00ff00ff30ff30,0xff00ff00ff33ff00,0xff00ff00ffffff00]) (IL [0xff00ff00ffffffcc,0xff00fff0ff00fff0,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0f0000ff0f0000]))))) (IB 33 (IB 16 (IB 8 (IL [0xff22ff22ff22ff22,0xff300000ff300000,0xff30ff00ff30ff00,0xff30ff30ff30ff30,0xff33ff00ff33ff00,0xff44ff44ff44ff44,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0]) (IL [0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffccffccffccffcc,0xffccffccffffffcc,0xffcf0000ffcf0000,0xffcfccccffcfcccc,0xffcfff00ffcfff00,0xfff0ff00fff0ff00])) (IB 8 (IL [0xfff0fff0fff0fff0,0xfffafffafffafffa,0xfffcfffcfffcfffc,0xffff000030300000,0xffff0000cfcf0000,0xffff0000ff000000,0xffff0000ff0f0000,0xffff0000ffff0000]) (IB 4 (IL [0xffff00ccffff00cc,0xffff00f0ffff00f0,0xffff0f0fff000f00,0xffff3030ffff3030]) (IL [0xffffccccff00cc00,0xffffccccffcccccc,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffff0030303000])))) (IB 16 (IB 8 (IL [0xffffff00cfcfcf00,0xffffff00ffcfff00,0xffffff00ffffff00,0xffffffccffffffcc,0xffffffff00000000,0xffffffff00003030,0xffffffff0000f0f0,0xffffffff0000ff00]) (IL [0xffffffff00300030,0xffffffff00f000f0,0xffffffff00ff0000,0xffffffff30300000,0xffffffff30303000,0xffffffff30303030,0xffffffff303030f0,0xffffffff33330000])) (IB 8 (IL [0xffffffffaaaaaaaa,0xffffffffaaaababa,0xffffffffbabababa,0xffffffffc0c0f0f0,0xffffffffcccccccc,0xffffffffccccfcfc,0xffffffffcfcf0000,0xfffffffff000f0f0]) (IB 4 (IL [0xfffffffff0f00000,0xffffffffff000000,0xffffffffff00ff00,0xffffffffff00fff0]) (IL [0xffffffffff0f0000,0xffffffffffccffcc,0xffffffffffff0000,0xffffffffffffcccc,0xffffffffffffff00])))))))
def n0T:=0x1a1a1a1a1a1a1a1a
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (V 111) (J (J (V 151) (V 262)) (V 261))) (J (V 167) (J (J (V 277) (J (V 73) (V 93))) (J (J (V 116) (V 121)) (J (V 131) (V 148))))))
def n0d1:=F Wd 261 (Y n0w 277 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 261 (Y n0w 277 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh4 n0B q3 (by decide +kernel)
def n1T:=0x1e1e1e1e1e1e1e1e
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (V 151) (J (V 111) (V 131))) (J (J (V 261) (J (V 63) (V 277))) (V 167)))
def n1d1:=F Wd 261 ((U 256 64 [0xa797]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 261 (Y n1w 277 512 [0x70e23e5])
def n1x2:=(B n1d2)
def n1d3:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0x1ee01ee01ee01ee
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 5 7 9 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (V 167) (V 186)) (J (V 277) (J (V 111) (V 131))))
def n2d4:=F Wd 261 (Y n2w 277 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh4 n2B q4 (by decide +kernel)
def n3T:=0x2e2e2e2e2e2e2e2e
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 4 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d2:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n3B q2 (by decide +kernel)
def n4T:=0x2fe02fe02fe02fe
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n4C:=(BC (C 65536 1 2 512 [0x0]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 1 8 8 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (V 167) (V 186)) (J (V 277) (J (V 111) (V 131))))
def n4d3:=F Wd 261 (Y n4w 277 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n4B q3 (by decide +kernel)
def n5T:=0x606060606060606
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
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 2 6 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (J (V 277) (V 55)) (J (V 111) (V 131))) (J (J (V 182) (V 261)) (J (J (V 57) (V 176)) (V 167))))
def n5d1:=F Wd 261 (Y n5w 277 512 [0x26e9c])
def n5x1:=(B n5d1)
def n5d2:=F Wd 261 (Y n5w 277 512 [0x27abf4])
def n5x2:=(B n5d2)
def n5d3:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1 : L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2 : L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n5B q3 (by decide +kernel)
def n6T:=0x1e001e001e001e
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zNil))
def n6C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 5 4 12 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=(J (J (V 167) (V 186)) (J (V 277) (J (V 111) (V 131))))
def n6d4:=F Wd 261 (Y n6w 277 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh4 n6B q4 (by decide +kernel)
def n7T:=0x1818181818181818
def n7R : List Nat:=[0,1,2]
def n7E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 2 6 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 167) (J (J (J (V 176) (V 263)) (J (V 277) (V 55))) (J (J (V 102) (V 151)) (J (V 262) (J (V 63) (V 65)))))) (J (J (J (J (J (V 73) (V 77)) (J (V 95) (V 104))) (J (J (V 105) (V 116)) (J (V 149) (V 169)))) (V 111)) (J (V 261) (V 131))))
def n7d2:=F Wd 261 (Y n7w 277 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n7x2:=(B n7d2)
def n7d3:=F Wd 261 (Y n7w 277 512 [0x11122deb3dc59e999e82cf5e67ba])
def n7x3:=(B n7d3)
def n7d4:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5:=by
  have f2:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 1) rfl rfl
  have q2 : L n7T 2 n7d2:=(f2 n7d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh4 n7B q4 (by decide +kernel)
def n8T:=0x672067206720672
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,3,0],false),(0xf0f,4,[0,3,1],false),(0xff,3,[2,0,1],false),(0xff00,4,[0,1,2],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6250) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4216) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x264) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zNil)))))))
def n8C:=(BC (C 65536 8 4194304 23 [0x44010690041600002800008000000000040000080000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[1,0,2,1]],[1,4,5,6,9,10],[0,2,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 8 6 10 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=(J (J (V 186) (J (J (J (V 57) (V 114)) (J (V 115) (V 126))) (J (J (V 150) (V 277)) (V 261)))) (J (J (V 111) (J (V 262) (J (V 59) (V 176)))) (J (V 167) (V 131))))
def n8h : Code:=(J (J (J (J (J (V 6) (V 7)) (V 5)) (V 4)) (J (V 8) (V 2))) (J (J (V 1) (V 3)) (V 0)))
def n8d4:=F Wd 261 (Y n8w 277 512 [0x119ba8fa947e478ef2d])
def n8x4:=(B n8d4)
def n8d5:=F Wd 261 (Y n8w 277 512 [0x275f51fd1e1f2de1f22])
def n8x5:=(B n8d5)
def n8d6:=F Wd 261 (Y n8w 277 256 [0x8f9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 7:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 8 170 [0x1024]) (by decide +kernel))
  have e4 : 4 = n8d4.length:=by decide +kernel
  have f5:=S n8cfg (nx:=n8x4) q4 e4 rfl
  have q5 : L n8T 5 n8d5:=(f5 n8d5 (Y n8h 8 16 [0x1b25851b1cf080011a36d8b4bf7bc7ebf3fad765b10ad97a7d695c9fcf799ff72b]) (by decide +kernel))
  have e5 : 4 = n8d5.length:=by decide +kernel
  have f6:=S n8cfg (nx:=n8x5) q5 e5 rfl
  have q6 : L n8T 6 n8d6:=(f6 n8d6 (U 16 128 [0x9445141a1815c44252b2d112]) (by decide +kernel))
  exact hh4 n8B q6 (by decide +kernel)
def n9T:=0x2ce02ce02ce02ce
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 1 2 512 [0x0]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 1 6 10 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=(J (J (V 167) (V 186)) (J (V 277) (J (V 111) (V 131))))
def n9d3:=F Wd 261 (Y n9w 277 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n9B q3 (by decide +kernel)
def n10T:=0x6000600060006
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6042) n5B n5L (by decide +kernel)) (zNil))
def n10C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 2 14 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh4 n10B q4 (by decide +kernel)
def n11T:=0x1ac01ac01ac01ac
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x4620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zNil))))))
def n11C:=(IC 16 (BC (C 65536 16 4194304 23 [0x915049002244008490043299d04900410401160000044011e10021240084800004000018000000000010041])) (BC (C 65536 5 1048576 25 [0x10046a6345900459004724145])))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 21 5 11 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (J (J (J (J (J (V 59) (V 61)) (J (V 99) (V 115))) (J (J (V 183) (V 184)) (J (V 213) (V 277)))) (V 211)) (V 261)) (J (V 167) (J (V 262) (V 131)))) (J (J (V 182) (J (J (V 176) (J (V 46) (V 177))) (J (J (V 265) (V 98)) (J (V 203) (V 264))))) (J (J (J (J (J (V 45) (V 53)) (J (V 96) (V 97))) (J (J (V 110) (V 174)) (J (V 212) (V 263)))) (V 111)) (V 186))))
def n11h : Code:=(J (J (J (J (J (J (J (V 11) (V 13)) (J (V 14) (V 16))) (J (J (V 19) (V 20)) (V 5))) (J (V 9) (V 15))) (J (V 0) (V 7))) (J (V 1) (V 2))) (J (V 21) (J (J (J (J (V 10) (V 18)) (J (J (V 6) (V 8)) (J (V 12) (V 17)))) (V 4)) (V 3))))
def n11d2:=F Wd 261 (Y n11w 277 512 [0x275b61b55])
def n11x2:=(B n11d2)
def n11d3:=F Wd 261 (Y n11w 277 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n11x3:=(B n11d3)
def n11d4:=F Wd 261 (Y n11w 277 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n11x4:=(B n11d4)
def n11d5:=F Wd 261 (Y n11w 277 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n11x5:=(B n11d5)
def n11d6:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 7:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5:=(f5 n11d5 (Y n11h 21 64 [0x14ff6df78ee3bfe87c6e2eadaa153ca423c4a4c3e17874c3b0e576cb254a83cab0bbc4a5853c2ff9df82a5eba499b4e5b62dbe81d799e5b7dbfa1b6faf73cb3ee,0x575666637ff43fdfed292a8ca9229fa4ef]) (by decide +kernel))
  have e5 : 6 = n11d5.length:=by decide +kernel
  have f6:=S n11cfg (nx:=n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6:=(f6 n11d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact hh4 n11B q6 (by decide +kernel)
def n12T:=0x25e025e025e025e
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))
def n12C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 6 6 10 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 186) (J (V 131) (V 182))) (J (J (J (V 55) (V 261)) (J (J (V 46) (V 176)) (J (V 262) (V 277)))) (J (V 111) (V 167))))
def n12d3:=F Wd 261 (Y n12w 277 512 [0x4cc67765])
def n12x3:=(B n12d3)
def n12d4:=F Wd 261 (Y n12w 277 512 [0x137695e9c9d31])
def n12x4:=(B n12d4)
def n12d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh4 n12B q5 (by decide +kernel)
def n13T:=0x1fe01fe01fe01fe
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n13C:=(BC (C 65536 4 131072 30 [0x8011c008a00420000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,4,5,6,7,8],[0,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 4 8 8 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 4 256 [0x39500000]) (by decide +kernel))
  exact hh4 n13B q4 (by decide +kernel)
def n14T:=0x2e002e002e002e
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  zNil
def n14C:=(BC [])
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 0 4 12 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d3:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n14B q3 (by decide +kernel)
def n15T:=0x6777200067772
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,2,18)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0xcccccccc,5,[2,3,4,0],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false),(0x44444444,4,[2,3,4],false),(0x5050505,4,[3,1,4],false),(0x550055,4,[2,1,4],false),(0xc0c0c0c,4,[3,4,0],false)]
def n15z1 : List SliceD:=[(0xcc00cc,4,[2,4,0],false),(0xf000f,4,[0,4,1],false),(0xf0f0000,4,[0,1,3],false),(0xff0000,4,[0,1,2],false)]
def n15Z : List SliceD:=(n15z0 ++ n15z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (zAppend (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x84270) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64218) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62050) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60250) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42016) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n15R n15T n15z1 from zCons (mkMap (m:=0x40216) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x50062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n5B n5L (by decide +kernel)) (zNil))))))
def n15C:=(BC (C 65536 14 8388608 22 [0x2c000050000020000120000088032110063300000c0000140000200000800000e0000040000000000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,4,5,6,8,9,10,12,13,14,17,18],[0,2,3,7,11,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 14 12 20 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n15d7:=F Wd 261 (Y n15w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 8:=by
  have f7:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 6) rfl rfl
  have q7 : L n15T 7 n15d7:=(f7 n15d7 (U 16 128 [0xd773c772b3b2bbba21719131312128070306020504010]) (by decide +kernel))
  exact hh4 n15B q7 (by decide +kernel)
def n16T:=0x1a001a001a001a
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6402) n5B n5L (by decide +kernel)) (zNil))
def n16C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 5 3 13 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh4 n16B q4 (by decide +kernel)
def n17T:=0x8e8e8e8e8e8e8e8e
def n17R : List Nat:=[0,1,2]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 4 4 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n17B q3 (by decide +kernel)
def n18T:=0x26e026e026e026e
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x4271) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n0B n0L (by decide +kernel)) (zNil))))))
def n18C:=(BC (C 65536 12 4194304 23 [0x440119900444401159002244010990020440106000006000010000000000080000]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 12 6 10 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=(J (J (J (V 261) (J (V 262) (J (J (J (V 43) (V 94)) (J (V 100) (V 108))) (J (J (V 155) (V 202)) (J (J (V 56) (V 62)) (J (V 64) (V 65))))))) (J (J (J (J (J (J (V 73) (V 103)) (J (V 107) (V 109))) (J (J (V 121) (V 127)) (J (V 128) (V 137)))) (V 63)) (J (V 205) (J (J (J (V 138) (V 173)) (J (V 195) (V 198))) (V 38)))) (V 111))) (J (J (V 167) (V 131)) (J (J (J (J (V 55) (J (J (V 201) (V 204)) (V 37))) (V 104)) (J (J (V 265) (J (V 149) (V 264))) (J (V 263) (J (J (V 277) (V 41)) (V 102))))) (V 186))))
def n18h : Code:=(J (J (V 1) (V 0)) (J (V 12) (J (V 2) (J (J (J (J (V 9) (V 8)) (V 4)) (J (J (V 11) (J (V 10) (V 5))) (J (V 6) (V 7)))) (V 3)))))
def n18d2:=F Wd 261 ((U 512 56 [0x2e8c83f829a07e29]).take 7)
def n18x2:=(B n18d2)
def n18d3:=F Wd 261 (Y n18w 277 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n18x3:=(B n18d3)
def n18d4:=F Wd 261 (Y n18w 277 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n18x4:=(B n18d4)
def n18d5:=F Wd 261 (Y n18w 277 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n18x5:=(B n18d5)
def n18d6:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 7:=by
  have f2:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 1) rfl rfl
  have q2 : L n18T 2 n18d2:=(f2 n18d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n18d2.length:=by decide +kernel
  have f3:=S n18cfg (nx:=n18x2) q2 e2 rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3 : 15 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4 : 38 = n18d4.length:=by decide +kernel
  have f5:=S n18cfg (nx:=n18x4) q4 e4 rfl
  have q5 : L n18T 5 n18d5:=(f5 n18d5 (Y n18h 12 64 [0x124569390195840177e7b5f9b805d8e82ab1c3500006db6db18ea3df9b9d53352d1b11efffa8f972e63e829a8a93ea3377fc884e63e079af700e409ba767a19cf,0x5acb9d6d8dffea3fe1c39392aab12d2f2ea9fd8b539d369374d896e00328037a1671a0618e74dd388613ec1a9d6a98925e405d0f9ef7e6e017673a77d73539f6,0x151f]) (by decide +kernel))
  have e5 : 11 = n18d5.length:=by decide +kernel
  have f6:=S n18cfg (nx:=n18x5) q5 e5 rfl
  have q6 : L n18T 6 n18d6:=(f6 n18d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact hh4 n18B q6 (by decide +kernel)
def n19T:=0x3ce03ce03ce03ce
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil)))
def n19C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 4 7 9 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh4 n19B q4 (by decide +kernel)
def n20T:=0x8ee08ee08ee08ee
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zNil))
def n20C:=(BC (C 65536 1 2 512 [0x0]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 1 7 9 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n20B q4 (by decide +kernel)
def n21T:=0x24e024e024e024e
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n21C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 2 5 11 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d3:=F Wd 261 ((U 256 64 [0xa7836f26]).take 4)
def n21x3:=(B n21d3)
def n21d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 5:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh4 n21B q4 (by decide +kernel)
def n22T:=0x388ce000388ce
def n22R : List Nat:=[0,1,2,3,4]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x55555555,5,[1,2,4,3],false),(0xf0f0f0f,7,[4,1,0,3],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,5,[0,3,2,1],false),(0x5050505,4,[1,4,3],false),(0x550055,4,[1,2,4],false),(0xf000f,4,[4,0,1],true),(0xf0f,4,[0,1,3],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x68420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x38057) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x5692) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n17B n17L (by decide +kernel)) (zNil)))))))))
def n22C:=(IC 16 (BC (C 65536 16 4194304 23 [0xc000009002324008490066240194900432401068000080000090046240115000002000038000060000000000])) (BC (C 65536 1 1048576 25 [0x90061])))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,6,7,11,15,16,17],[0,4,5,8,9,10,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 17 9 23 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n22h : Code:=(J (J (J (J (J (V 7) (V 8)) (J (V 10) (V 11))) (J (J (V 12) (V 13)) (J (V 14) (V 15)))) (J (V 4) (V 3))) (J (J (J (J (V 16) (V 17)) (J (V 9) (J (V 5) (V 6)))) (V 1)) (J (V 2) (V 0))))
def n22d7:=F Wd 261 (Y n22w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f7:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 6) rfl rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (Y n22h 17 32 [0x6a0dadd59ee3aca544c2cf6cea3a53d7877c1f9ecf]) (by decide +kernel))
  exact hh4 n22B q7 (by decide +kernel)
def n23T:=0x6f606f606f606f6
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x643) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zNil)))))))
def n23C:=(BC (C 65536 13 4194304 23 [0x280000a4010a10042a9190a9004584011624542a91506000004000018000000000080000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 13 8 8 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (V 167) (V 186)) (J (J (V 182) (J (V 55) (V 111))) (J (J (V 131) (V 261)) (J (J (V 57) (V 176)) (J (V 262) (V 277))))))
def n23h : Code:=(J (J (V 1) (J (V 4) (V 2))) (J (J (V 3) (V 0)) (J (V 13) (J (J (J (V 5) (V 6)) (J (V 7) (V 8))) (J (J (V 9) (V 10)) (J (V 11) (V 12)))))))
def n23d3:=F Wd 261 (Y n23w 277 512 [0x31b9711f075])
def n23x3:=(B n23d3)
def n23d4:=F Wd 261 (Y n23w 277 512 [0xc4db835])
def n23x4:=(B n23d4)
def n23d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 16 128 [0x569]) (by decide +kernel))
  have e3 : 3 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 16 128 [0x228733efbade1101]) (by decide +kernel))
  have e4 : 2 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (Y n23h 13 32 [0xafd24b1c73d973c694ad641d294]) (by decide +kernel))
  exact hh4 n23B q5 (by decide +kernel)
def n24T:=0x3ee03ee03ee03ee
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n24C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 4 8 8 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh4 n24B q4 (by decide +kernel)
def n25T:=0x1616161616161616
def n25R : List Nat:=[0,1,2]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  zNil
def n25C:=(BC [])
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 0 3 5 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (J (J (J (V 175) (J (V 54) (V 91))) (J (J (V 105) (V 149)) (J (V 264) (J (V 52) (V 58))))) (J (J (J (J (V 63) (V 95)) (J (V 101) (V 103))) (J (J (V 104) (V 114)) (J (V 120) (V 147)))) (V 263))) (J (V 111) (V 261))) (J (J (J (J (V 176) (J (J (V 184) (V 277)) (V 55))) (V 262)) (V 131)) (J (J (J (J (V 65) (V 102)) (V 182)) (J (J (V 121) (V 148)) (V 151))) (V 167))))
def n25d1:=F Wd 261 (Y n25w 277 512 [0xcebcd16c03])
def n25x1:=(B n25d1)
def n25d2:=F Wd 261 (Y n25w 277 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n25x2:=(B n25d2)
def n25d3:=F Wd 261 (Y n25w 277 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n25x3:=(B n25d3)
def n25d4:=F Wd 261 (Y n25w 277 512 [0x7eeadea8f7ab1])
def n25x4:=(B n25d4)
def n25d5:=F Wd 261 ((U 256 64 [0xa7836f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f1:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 0) rfl rfl
  have q1 : L n25T 1 n25d1:=(f1 n25d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n25d1.length:=by decide +kernel
  have f2:=S n25cfg (nx:=n25x1) q1 e1 rfl
  have q2 : L n25T 2 n25d2:=(f2 n25d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n25d2.length:=by decide +kernel
  have f3:=S n25cfg (nx:=n25x2) q2 e2 rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh4 n25B q5 (by decide +kernel)
def n26T:=0x23e023e023e023e
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,0,1],true),(0xaa55,6,[0,1,2],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n25B n25L (by decide +kernel)) (zNil)))))))
def n26C:=(BC (C 65536 6 4194304 23 [0x800002900450000008000060000100000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,4,5,9],[0,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 6 6 10 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 6:=by
  have f5:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 4) rfl rfl
  have q5 : L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0xa69a282204922d2443490]) (by decide +kernel))
  exact hh4 n26B q5 (by decide +kernel)
def n27T:=0x7f207f207f207f2
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n0B n0L (by decide +kernel)) (zNil))))))
def n27C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 10 8 8 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (V 167) (J (J (J (V 211) (V 262)) (J (V 264) (V 277))) (V 261))) (J (J (V 111) (V 186)) (J (J (J (V 55) (V 172)) (J (J (V 59) (V 106)) (J (V 176) (V 192)))) (V 131))))
def n27d3:=F Wd 261 (Y n27w 277 512 [0x6673bb54ce3])
def n27x3:=(B n27d3)
def n27d4:=F Wd 261 (Y n27w 277 512 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n27x4:=(B n27d4)
def n27d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 6:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5 : L n27T 5 n27d5:=(f5 n27d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh4 n27B q5 (by decide +kernel)
def n28T:=0x3ca03ca03ca03ca
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[3,0,1],true)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n0B n0L (by decide +kernel)) (zNil)))))))
def n28C:=(BC (C 65536 10 4194304 23 [0x401141004204010680000040086000000000018000040000080000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 10 6 10 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact hh4 n28B q5 (by decide +kernel)
def n29T:=0x2ee02ee02ee02ee
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  zNil
def n29C:=(BC [])
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 0 7 9 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29d3:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 4:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n29B q3 (by decide +kernel)
def n30T:=0x676067606760676
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n5B n5L (by decide +kernel)) (zNil))))))))
def n30C:=(BC (C 65536 8 4194304 23 [0x40000280000800003000004401148000000000180000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 8 7 9 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 167) (V 186)) (J (J (V 111) (V 131)) (J (J (V 151) (V 176)) (J (V 263) (V 277)))))
def n30d4:=F Wd 261 (Y n30w 277 512 [0x6b1e0e9])
def n30x4:=(B n30d4)
def n30d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4 : 2 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0x70020262b2010151912181]) (by decide +kernel))
  exact hh4 n30B q5 (by decide +kernel)
def n31T:=0x3e003e003e003e
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 5 5 11 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh4 n31B q4 (by decide +kernel)
def n32T:=0x3efe0e003efe0e
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,4,20)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x55555555,7,[2,1,3,4],false),(0xaaaaaaaa,5,[1,3,2,4],true),(0x33333333,6,[3,4,2,0],false),(0x50505050,4,[3,1,4],false),(0xff00ff,5,[0,1,4,2],false),(0xffff0000,5,[0,1,2,3],false),(0x11111111,4,[3,4,2],false),(0xcccc3333,6,[0,3,2,1],false)]
def n32z1 : List SliceD:=[(0xff0000,4,[2,0,1],true)]
def n32Z : List SliceD:=(n32z0 ++ n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (zAppend (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x86350) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x94721) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x42709) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x62140) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x70842) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x42700) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x84682) n28B n28L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z1 from zCons (mkMap (m:=0x10274) n0B n0L (by decide +kernel)) (zNil)))
def n32C:=(BC (C 65536 11 8388608 22 [0x1000000080300100427000006000000000010000050000080000180000080000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,9,10,11,12,13,14,15,17,18,19,20,21],[0,4,5,6,7,8,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 11 15 17 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n32d7:=F Wd 261 (Y n32w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 8:=by
  have f7:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 6) rfl rfl
  have q7 : L n32T 7 n32d7:=(f7 n32d7 (U 16 128 [0xa2326339286273312142416103312102051501041401]) (by decide +kernel))
  exact hh4 n32B q7 (by decide +kernel)
def n33T:=0x256025602560256
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n33C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 3 5 11 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh4 n33B q4 (by decide +kernel)
def n34T:=0x36c036c036c036c
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x2605) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zNil))))))
def n34C:=(BC (C 65536 8 4194304 23 [0x2401189004124008c800004000020000000000180000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[2,3,5,6,8,9],[0,1,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 8 6 10 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d6:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 7:=by
  have f6:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 5) rfl rfl
  have q6 : L n34T 6 n34d6:=(f6 n34d6 (U 8 170 [0x1c24f3a0350c864021661]) (by decide +kernel))
  exact hh4 n34B q6 (by decide +kernel)
def n35T:=0x22e022e022e022e
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x4271) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n5B n5L (by decide +kernel)) (zNil)))))
def n35C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 4 5 11 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (J (V 63) (V 111)) (J (V 261) (J (V 46) (V 182)))) (J (J (V 131) (J (J (V 211) (V 264)) (J (V 277) (V 38)))) (J (V 186) (V 167))))
def n35d2:=F Wd 261 ((U 256 64 [0xa73f2e]).take 3)
def n35x2:=(B n35d2)
def n35d3:=F Wd 261 (Y n35w 277 512 [0x5f70b98c9f1d])
def n35x3:=(B n35d3)
def n35d4:=F Wd 261 (Y n35w 277 512 [0x12babee627c84f99d])
def n35x4:=(B n35d4)
def n35d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6:=by
  have f2:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 1) rfl rfl
  have q2 : L n35T 2 n35d2:=(f2 n35d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n35d2.length:=by decide +kernel
  have f3:=S n35cfg (nx:=n35x2) q2 e2 rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh4 n35B q5 (by decide +kernel)
def n36T:=0xa3efa000a3efa
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,4,20)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,5,[2,3,1,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,4,[4,3,1,0],false),(0x330033,3,[0,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[2,1,3,0],true)]
def n36z1 : List SliceD:=[(0x99999999,7,[0,2,3,4],false),(0x44444444,4,[2,3,4],false),(0x88888888,4,[3,4,2],true),(0x55005500,4,[1,2,4],false),(0xaaaa5555,7,[1,2,3,0],false),(0x5555,4,[1,3,2],true),(0xc3c3c3c3,6,[0,1,3,4],false),(0xc0c0c0c,3,[0,3,4],false)]
def n36z2 : List SliceD:=[(0xcc00cc,3,[0,2,4],false),(0xcccc,4,[3,0,2],true),(0xf00ff00f,4,[1,2,4,0],false),(0xff00,4,[2,0,1],true)]
def n36Z : List SliceD:=(n36z0 ++ (n36z1 ++ n36z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (zAppend (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x85730) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x35079) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x7258) n33B n33L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n36R n36T n36z1 from zCons (mkMap (m:=0x86422) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x42711) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x61420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x5630) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z2 from zCons (mkMap (m:=0x60412) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2714) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x65539) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x1274) n0B n0L (by decide +kernel)) (zNil)))))))
def n36C:=(IC 16 (BC (C 65536 16 16777216 21 [0x8900453900613a6144310041010020990021090044500000380000300000080000000000780000280000100000200000])) (IC 16 (BC (C 65536 16 16777216 21 [0x31006688000039004498000042864041004070000018000068000039006331004258000048000061006509006a010062])) (BC (C 65536 6 16777216 21 [0x31006a01006a310069010069900000800000]))))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[1,3,4,5,6,7,9,10,11,12,13,17,19],[0,2,8,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 38 13 19 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (J (V 111) (J (J (J (V 76) (V 78)) (J (V 152) (V 178))) (V 176))) (J (V 261) (J (J (J (V 226) (V 263)) (V 59)) (V 126)))) (J (J (J (V 131) (J (J (V 277) (V 28)) (J (V 262) (J (V 29) (V 55))))) (V 186)) (J (V 167) (V 218))))
def n36h : Code:=(J (J (J (J (V 1) (V 6)) (J (J (V 8) (V 9)) (V 38))) (J (J (V 7) (J (J (V 30) (V 12)) (V 11))) (V 0))) (J (J (V 2) (J (V 3) (V 5))) (J (J (J (V 28) (J (J (V 14) (V 22)) (V 20))) (J (J (J (J (V 37) (V 18)) (V 10)) (V 16)) (J (V 17) (V 23)))) (J (V 4) (J (J (J (V 19) (V 21)) (J (V 24) (V 31))) (J (J (J (V 34) (V 35)) (J (J (V 13) (V 15)) (J (V 25) (V 26)))) (J (J (J (V 27) (V 32)) (J (V 33) (V 36))) (V 29))))))))
def n36d4:=F Wd 261 (Y n36w 277 512 [0x3ebe917c7d6])
def n36x4:=(B n36d4)
def n36d5:=F Wd 261 (Y n36w 277 512 [0x3ee3e5ee8f82f5f0117b8c59ef8597b8e9])
def n36x5:=(B n36d5)
def n36d6:=F Wd 261 (Y n36w 277 512 [0x1f718a1bd737ad4167d7c17ac4597ac7caf58872bd629])
def n36x6:=(B n36d6)
def n36d7:=F Wd 261 ((U 256 64 [0xdabaa7836f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 8:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 64 85 [0xc34926630b2ca2830e724218204b2426c218b26609c0825260827421820822c24514100c33ca]) (by decide +kernel))
  have e5 : 6 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (Y n36h 38 64 [0xaf63c7ad31eb3d731f9573bbbbbbbebbbbabab8c8b6d82c9547dedfec58e8db065077db776de77922223bf796eb6eb35b65beeb9b1bac884510230280a0ac1b0,0x90db3e7ddba20c7f3fc63ff3e18883fc60318410d3815605354d1d6a9a34cf55e53419ebbf4030bfc719f933e139d18446768204839d33f39f4e9f7bbef67a7e,0x1aa5d44f777777749e8bd466ab3bbacd84229322d4b5e1175772aeda0c1222c5a7e7d414088a1ebebf7d8fc58fec7161e3b62a4e0]) (by decide +kernel))
  have e6 : 8 = n36d6.length:=by decide +kernel
  have f7:=S n36cfg (nx:=n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7:=(f7 n36d7 (U 64 85 [0x19c1871e7b07a461ab1e6798207608186a9821921814414414414416812d144144144]) (by decide +kernel))
  exact hh4 n36B q7 (by decide +kernel)
def n37T:=0xa333a000a333a
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x33333333,4,[0,2,3,4],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zNil))
def n37C:=(BC (C 65536 2 131072 30 [0x2008a0000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,3,4,5,8,9,12,13,17,19],[0,2,6,7,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 2 10 22 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n37d4:=F Wd 261 (Y n37w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 5:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 2 512 [0x2]) (by decide +kernel))
  exact hh4 n37B q4 (by decide +kernel)
def n38T:=0xafbfa000afbfa
def n38R : List Nat:=[0,1,2,3,4]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[4,3,1,0],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x35069) n29B n29L (by decide +kernel)) (zNil))))
def n38C:=(BC (C 65536 3 2097152 24 [0x4000000000080000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,3,4,5,6,7,8,9,11,12,13,14,15,17,19],[0,2,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 3 15 17 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n38d5:=F Wd 261 (Y n38w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6:=by
  have f5:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 4) rfl rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 4 256 [0xa414a4]) (by decide +kernel))
  exact hh4 n38B q5 (by decide +kernel)
def n39T:=0xe333e000e333e
def n39R : List Nat:=[0,1,2,3,4]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0x3030303,3,[0,3,4],false),(0x330033,3,[0,2,4],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x86420) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n3B n3L (by decide +kernel)) (zNil)))))
def n39C:=(BC (C 65536 4 2097152 24 [0x8022e000020000080000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,3,4,5,8,9,12,13,17,18,19],[0,6,7,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 4 12 20 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n39d5:=F Wd 261 (Y n39w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 6:=by
  have f5:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 4) rfl rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (U 4 256 [0x1790a50]) (by decide +kernel))
  exact hh4 n39B q5 (by decide +kernel)
def n40T:=0x2de02de02de02de
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x463) n5B n5L (by decide +kernel)) (zNil)))))
def n40C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 4 7 9 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (V 167) (V 186)) (J (J (V 55) (V 277)) (J (V 111) (V 131))))
def n40d4:=F Wd 261 (Y n40w 277 256 [0x31d9])
def n40x4:=(B n40d4)
def n40d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6:=by
  have f4:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 3) rfl rfl
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh4 n40B q5 (by decide +kernel)
def n41T:=0x6f7f60006f7f6
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,5,[1,3,0,2],true),(0xffff0000,5,[0,1,2,3],false)]
def n41z1 : List SliceD:=[(0x5050505,3,[1,3,4],false),(0xaa55aa55,6,[1,2,0,4],false),(0x550055,3,[1,2,4],false),(0xaa00aa,3,[1,2,4],false),(0xf0f0000,4,[0,1,3],false),(0xff,4,[0,1,2],true)]
def n41Z : List SliceD:=(n41z0 ++ n41z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (zAppend (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x86420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86413) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x4827) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n41R n41T n41z1 from zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x643) n5B n5L (by decide +kernel)) (zNil))))))))
def n41C:=(BC (C 65536 15 8388608 22 [0xa0000100000580000420042e00003400004800006000014000030000040000020000060000000000080000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[0]],[1,2,4,5,6,7,8,9,10,12,13,14,15,17,18],[0,3,11,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 15 15 17 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (V 218) (J (V 111) (V 131))) (J (J (J (V 102) (V 151)) (J (V 261) (J (V 63) (V 277)))) (J (V 167) (V 186))))
def n41h : Code:=(J (J (J (V 0) (J (J (V 2) (J (V 8) (V 12))) (V 6))) (J (V 4) (J (V 13) (J (V 11) (V 3))))) (J (V 1) (J (J (V 7) (V 10)) (J (J (V 5) (V 9)) (J (V 14) (V 15))))))
def n41d5:=F Wd 261 ((U 256 64 [0xdabaa79766]).take 5)
def n41x5:=(B n41d5)
def n41d6:=F Wd 261 (Y n41w 277 512 [0x9dce4a7790a9de4d])
def n41x6:=(B n41d6)
def n41d7:=F Wd 261 (Y n41w 277 256 [0x4ef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 8:=by
  have f5:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 4) rfl rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 8 170 [0x930809301]) (by decide +kernel))
  have e5 : 1 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6:=(f6 n41d6 (Y n41h 15 16 [0x7470b0634181c1388ae0007ffe52f67938a5fff936dbe2a98a948552c2222bca9b6e38a5215]) (by decide +kernel))
  have e6 : 3 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7 : L n41T 7 n41d7:=(f7 n41d7 (U 32 102 [0xea51cea51dc92b5c53a9474b9c92b5ad694ea51d2e724ad6b5a593e30]) (by decide +kernel))
  exact hh4 n41B q7 (by decide +kernel)
def n42T:=0x3ea03ea03ea03ea
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x6420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zNil))))))
def n42C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 10 7 9 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d5:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 6:=by
  have f5:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 4) rfl rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh4 n42B q5 (by decide +kernel)
def n43T:=0x3e3f2e003e3f2e
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[2,3,0,4],true),(0xf0f0f0f0,5,[0,3,4,1],false),(0xff00ff,5,[4,1,0,2],true),(0xffff0000,5,[0,1,2,3],false),(0x11111111,4,[3,2,4],false),(0x50505050,4,[3,4,1],false),(0x550055,4,[1,4,2],false)]
def n43z1 : List SliceD:=[(0x55550000,4,[1,2,3],false),(0x30303030,4,[4,0,3],true),(0xcc33cc33,6,[0,2,4,1],false),(0xff0000,4,[2,0,1],true)]
def n43Z : List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (zAppend (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x86420) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x94306) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x64182) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x30946) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x62500) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x50620) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z1 from zCons (mkMap (m:=0x16420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x27104) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68482) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x10274) n0B n0L (by decide +kernel)) (zNil))))))
def n43C:=(BC (C 65536 16 8388608 22 [0xb00000040190080230100630200832000020000038000060000000000140000100000400001400000c0000080000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,5,8,9,10,11,12,13,17,18,19,20,21],[0,4,6,7,14,15,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 16 15 17 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n43d7:=F Wd 261 (Y n43w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7 : L n43T 7 n43d7:=(f7 n43d7 (U 16 128 [0xf331434e4d41c33022b0a44093371676817447067650]) (by decide +kernel))
  exact hh4 n43B q7 (by decide +kernel)
def n44T:=0x7ea07ea07ea07ea
def n44R : List Nat:=[0,1,2,3]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0x5555,4,[3,1,2],false),(0x3333,3,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xaa55,5,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x2650) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil)))))))
def n44C:=(BC (C 65536 13 4194304 23 [0x19004704008d900446400801004404011d10021800002800004000018000000000080000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,3,5,6,7,8,9,10],[0,2,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 13 8 8 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=(J (J (J (J (J (V 203) (V 211)) (J (V 265) (J (V 45) (V 57)))) (J (J (J (V 93) (V 129)) (J (J (V 38) (V 60)) (J (V 61) (V 77)))) (J (J (J (V 82) (V 98)) (J (V 113) (V 114))) (J (J (V 126) (V 168)) (J (V 170) (V 171)))))) (J (V 111) (V 131))) (J (J (J (J (J (J (V 178) (V 193)) (J (V 200) (V 212))) (V 59)) (J (V 176) (V 262))) (V 167)) (J (J (J (J (J (V 263) (V 277)) (V 125)) (V 264)) (V 261)) (V 186))))
def n44h : Code:=(J (J (J (V 3) (J (V 5) (J (J (J (V 9) (V 11)) (J (V 12) (V 6))) (J (V 4) (J (V 10) (J (V 7) (V 8))))))) (V 13)) (J (V 0) (J (V 2) (V 1))))
def n44d3:=F Wd 261 (Y n44w 277 512 [0x83d8efe552fc80fc6a379458])
def n44x3:=(B n44d3)
def n44d4:=F Wd 261 (Y n44w 277 512 [0x83a6ebc2842883e7c0cffc9f793f72ecc11ec99f3e9b1e7ddb33ee58afdca6583dc25c3d432fa6ae97ee4d2e1e7d3946fe51e2fdc98])
def n44x4:=(B n44d4)
def n44d5:=F Wd 261 (Y n44w 277 512 [0x30403cfa6ecfb8e2bf7212fdca37ee5c5fb914])
def n44x5:=(B n44d5)
def n44d6:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 7:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3 : L n44T 3 n44d3:=(f3 n44d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 32 102 [0x4588c1010060004af63d4e480088800701000781ae08da1]) (by decide +kernel))
  have e4 : 23 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5 : L n44T 5 n44d5:=(f5 n44d5 (Y n44h 13 64 [0xfffc72974368a43e7f84a0866625ecf1cfbfffd8a178b8b5f9543d10a3a93d51865af4af5b42674d9f36d09703d139d343550ecc12d5eaf2e2a89885ae4af569,0x5b42684db09c10d4dcab78affa338a610a74]) (by decide +kernel))
  have e5 : 8 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6 : L n44T 6 n44d6:=(f6 n44d6 (U 32 102 [0x78a821b47113862286611064180461]) (by decide +kernel))
  exact hh4 n44B q6 (by decide +kernel)
def n45T:=0x7eeea0007eeea
def n45R : List Nat:=[0,1,2,3,4]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x55555555,5,[4,2,3,1],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0x44444444,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0x550055,4,[4,1,2],false),(0xc0c0c0c,4,[0,3,4],false),(0xcc00cc,4,[0,2,4],false)]
def n45z1 : List SliceD:=[(0xf000f,4,[0,1,4],true),(0xa0a0505,5,[1,3,0],false)]
def n45Z : List SliceD:=(n45z0 ++ n45z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (zAppend (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x26490) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26050) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20650) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60412) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z1 from zCons (mkMap (m:=0x60053) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64026) n7B n7L (by decide +kernel)) (zNil))))
def n45C:=(BC (C 65536 15 8388608 22 [0x4401ac88034c000002200cc440191c0000300000900000440184c000010000050000080000040000000000]))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[],[1,3,5,6,7,9,10,11,13,14,15,16,17,18],[0,2,4,8,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 15 14 18 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n45d7:=F Wd 261 (Y n45w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 8:=by
  have f7:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 6) rfl rfl
  have q7 : L n45T 7 n45d7:=(f7 n45d7 (U 16 128 [0xe3d342424342444c21b1a191318127060303020205010]) (by decide +kernel))
  exact hh4 n45B q7 (by decide +kernel)
def n46T:=0x246024602460246
def n46R : List Nat:=[0,1,2,3]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n46Z : List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n46C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 5 4 12 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46d4:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 5:=by
  have f4:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 3) rfl rfl
  have q4 : L n46T 4 n46d4:=(f4 n46d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh4 n46B q4 (by decide +kernel)
def n47T:=0x246f2760246f276
def n47R : List Nat:=[0,1,2,3,4]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0xaaaaaaaa,4,[4,2,3,1],false),(0x330033,3,[0,2,4],false),(0xcccccccc,4,[2,3,4,0],false),(0xf0f,4,[0,3,1],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[2,4,1,0],false),(0xff00ff00,4,[0,2,1,4],false),(0xffff,6,[0,3,1,2],true)]
def n47z1 : List SliceD:=[(0xffff0000,5,[0,1,2,3],false),(0xaa55aa55,6,[0,1,2,4],true),(0xaa00aa00,3,[1,2,4],false),(0xc3c3c3c3,6,[3,4,1,0],false),(0xc0c0c0c0,3,[0,3,4],false),(0x33003300,3,[0,2,4],false),(0xcccc,3,[0,3,2],true),(0xf00ff00f,6,[0,1,2,4],false)]
def n47z2 : List SliceD:=[(0xf000f0,3,[4,1,0],true),(0xf0f0000,4,[0,3,1],false),(0xff,4,[1,2,0],true),(0xff0000,4,[1,2,0],false),(0xf00f,4,[0,1,2],true),(0xf00f0000,4,[0,1,2],false)]
def n47Z : List SliceD:=(n47z0 ++ (n47z1 ++ n47z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (zAppend (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x37581) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x65218) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86153) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x40268) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x81462) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4872) n12B n12L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n47R n47T n47z1 from zCons (mkMap (m:=0x18642) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x93643) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x61431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x42779) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4612) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n47R n47T n47z2 from zCons (mkMap (m:=0x20147) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x14062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10426) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6643) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x16642) n5B n5L (by decide +kernel)) (zNil)))))))))
def n47C:=(IC 16 (BC (C 65536 16 16777216 21 [0x4800003900403a4047500000210046600000280000900000400000700000300000180000000000080000200000100000])) (IC 16 (BC (C 65536 16 16777216 21 [0x410045a90046424566426645a10045890047790046190047110042410040410042800000780000390043310042680000])) (BC (C 65536 6 16777216 21 [0x980000380000590043390047410066580000]))))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[[]],[1,2,4,5,6,9,12,13,14,15,17,18,22,25],[0,3,7,8,10,11,16,19,20,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 38 14 18 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (J (J (V 262) (J (V 29) (V 102))) (J (J (V 105) (J (V 40) (V 55))) (J (J (V 63) (V 93)) (J (J (V 42) (V 46)) (J (V 151) (V 154)))))) (J (V 218) (V 131))) (J (J (J (J (J (J (V 168) (V 176)) (J (V 219) (V 277))) (V 182)) (V 261)) (V 167)) (J (V 111) (J (J (J (V 263) (V 264)) (V 38)) (V 186)))))
def n47h : Code:=(J (J (J (V 10) (J (J (J (V 33) (J (V 15) (J (V 36) (V 16)))) (V 11)) (V 4))) (J (J (V 5) (J (V 20) (V 23))) (V 3))) (J (J (V 0) (J (J (J (V 8) (J (V 19) (V 37))) (J (J (J (V 17) (V 21)) (J (V 26) (V 34))) (J (J (J (V 13) (V 14)) (J (V 18) (V 22))) (J (J (V 25) (V 27)) (J (V 28) (V 29)))))) (J (V 6) (J (J (J (J (V 30) (V 31)) (J (V 32) (V 35))) (V 9)) (V 24))))) (J (J (V 1) (V 2)) (J (V 38) (J (V 12) (V 7))))))
def n47d3:=F Wd 261 (Y n47w 277 512 [0x316a5e592e8])
def n47x3:=(B n47d3)
def n47d4:=F Wd 261 (Y n47w 277 512 [0x155902e6a5e7f320458f5e2e8])
def n47x4:=(B n47d4)
def n47d5:=F Wd 261 (Y n47w 277 512 [0x2bee649573b92ae6725468e80ce86cebe660abc02accbcfc730fb9e03ee7607e7a05cee8])
def n47x5:=(B n47d5)
def n47d6:=F Wd 261 (Y n47w 277 512 [0x57c675f068ebebcce57dcf12bee764afb9992bee7a4ab9de7ee68])
def n47x6:=(B n47d6)
def n47d7:=F Wd 261 ((U 256 64 [0xdabaa7836f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 8:=by
  have f3:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 2) rfl rfl
  have q3 : L n47T 3 n47d3:=(f3 n47d3 (U 32 102 [0x1b]) (by decide +kernel))
  have e3 : 2 = n47d3.length:=by decide +kernel
  have f4:=S n47cfg (nx:=n47x3) q3 e3 rfl
  have q4 : L n47T 4 n47d4:=(f4 n47d4 (U 64 85 [0x9a76265e65de5dd72728b]) (by decide +kernel))
  have e4 : 5 = n47d4.length:=by decide +kernel
  have f5:=S n47cfg (nx:=n47x4) q4 e4 rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (Y n47h 38 64 [0x3644ff7dbf7d7bec8815913e671a87d284dddddddd806965ef7bc5454bf5a9dd5ad6b5ad50fa8ecce30c6180a50067ad6d4ce57549de9a1e899fd0141a201297,0xd0f5399919206c4933bb694a1a1a9daaa4ebed00a51f6440ac84f6d55f6d222]) (by decide +kernel))
  have e5 : 14 = n47d5.length:=by decide +kernel
  have f6:=S n47cfg (nx:=n47x5) q5 e5 rfl
  have q6 : L n47T 6 n47d6:=(f6 n47d6 (Y n47h 38 64 [0x49e1899c41aad366ce76f0736f11ed787fb75b9363deab4ae710ad7f4af70428b6f2791a8d4267ca32ab01d4e615972ab27733cca1c0a5d5ffab3fff81ffffff,0x1a5e6b63dddd8189cdbfdd915e19dec4d0eb5bb18ed9bbfaf16cc7af6c056ef24f2721d8b4b48b64a4224133b599de54ccc0528f63031a67ff99a5b3348467b59,0x9fb49c6939391296cd4ed3333b2783a892492671d9befff6c6ec5accf1bc1dadfb6d8f60066e6ec5cb616f63c09c5fb6d8e]) (by decide +kernel))
  have e6 : 9 = n47d6.length:=by decide +kernel
  have f7:=S n47cfg (nx:=n47x6) q6 e6 rfl
  have q7 : L n47T 7 n47d7:=(f7 n47d7 (U 64 85 [0x1071c41261c79044d32441071c4227249248120b841071c420f248128b44aa9b2b]) (by decide +kernel))
  exact hh4 n47B q7 (by decide +kernel)
def n48T:=0xaee0aee0aee0aee
def n48R : List Nat:=[0,1,2,3]
def n48E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  zNil
def n48C:=(BC [])
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 0 8 8 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48d3:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 4:=by
  have f3:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 2) rfl rfl
  have q3 : L n48T 3 n48d3:=(f3 n48d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n48B q3 (by decide +kernel)
def n49T:=0xa32fa000a32fa
def n49R : List Nat:=[0,1,2,3,4]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xc3c3c3c3,6,[0,1,3,4],false)]
def n49Z : List SliceD:=n49z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x83651) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x68412) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n35B n35L (by decide +kernel)) (zNil)))))
def n49C:=(BC (C 65536 4 2097152 24 [0x800002000032004400000]))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[],[1,3,4,5,6,7,9,12,13,17,19],[0,2,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 4 11 21 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n49d5:=F Wd 261 (Y n49w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 6:=by
  have f5:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 4) rfl rfl
  have q5 : L n49T 5 n49d5:=(f5 n49d5 (U 4 256 [0xbe4]) (by decide +kernel))
  exact hh4 n49B q5 (by decide +kernel)
def n50T:=0x35e035e035e035e
def n50R : List Nat:=[0,1,2,3]
def n50E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n50B : Bp n50T n50R n50E:=by decide +kernel
def n50z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n50Z : List SliceD:=n50z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok : hh0 n50R n50T n50Z :=
  (show hh0 n50R n50T n50z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))))
def n50C:=(IC 16 (BC (C 65536 16 4194304 23 [0x24008aa45410400862614684008e10021c401048000080000300000600002800000000010000044008d10021])) (BC (C 65536 9 4194304 23 [0x22624404008b10045a4010724145c9150490021a4011590021])))
def n50X:=cutIndex n50Z n50C
def n50t : Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 25 7 9 n50X:=hh2 n50B n50tp (hh1 _ _) (by decide +kernel)
def n50w : Code:=(J (J (J (V 131) (J (J (J (V 213) (V 263)) (V 264)) (V 211))) (J (V 182) (J (V 262) (J (J (V 277) (V 37)) (J (V 45) (V 46)))))) (J (J (J (V 111) (J (J (V 265) (J (V 57) (V 80))) (J (J (V 82) (V 176)) (J (V 205) (V 212))))) (V 167)) (J (V 186) (J (V 203) (V 261)))))
def n50h : Code:=(J (J (V 2) (V 25)) (J (J (J (V 13) (V 16)) (J (J (V 4) (J (V 10) (V 23))) (J (J (J (V 11) (V 14)) (J (V 18) (V 22))) (J (J (J (V 7) (V 9)) (J (V 12) (V 17))) (J (J (V 19) (V 20)) (J (V 21) (V 24))))))) (J (J (V 3) (J (V 0) (J (V 6) (V 15)))) (J (V 5) (J (V 1) (V 8))))))
def n50d3:=F Wd 261 (Y n50w 277 512 [0xe3afc743eeab3d0d887ef7a1e])
def n50x3:=(B n50d3)
def n50d4:=F Wd 261 (Y n50w 277 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n50x4:=(B n50d4)
def n50d5:=F Wd 261 (Y n50w 277 512 [0xb55b1d1aa3b340fba2e])
def n50x5:=(B n50d5)
def n50d6:=F Wd 261 ((U 256 64 [0xbaa7836f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 7:=by
  have f3:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 2) rfl rfl
  have q3 : L n50T 3 n50d3:=(f3 n50d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3 : 6 = n50d3.length:=by decide +kernel
  have f4:=S n50cfg (nx:=n50x3) q3 e3 rfl
  have q4 : L n50T 4 n50d4:=(f4 n50d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4 : 15 = n50d4.length:=by decide +kernel
  have f5:=S n50cfg (nx:=n50x4) q4 e4 rfl
  have q5 : L n50T 5 n50d5:=(f5 n50d5 (Y n50h 25 64 [0x4100071c0826f0be134635f1618ddf59e29b76c2731be4fe4a40f9f06aca1a554c4f8aa2ee50ce528dfabf03ce294a5077bbdddddecddb7353dcdde66f333333,0x32f52d204d07c25b867a3a6e8551]) (by decide +kernel))
  have e5 : 5 = n50d5.length:=by decide +kernel
  have f6:=S n50cfg (nx:=n50x5) q5 e5 rfl
  have q6 : L n50T 6 n50d6:=(f6 n50d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact hh4 n50B q6 (by decide +kernel)
def n51T:=0xf33ae000f33ae
def n51R : List Nat:=[0,1,2,3,4]
def n51E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
theorem n51B : Bp n51T n51R n51E:=by decide +kernel
def n51z0 : List SliceD:=[(0x55555555,5,[3,1,4,2],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,5,[0,3,2,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xf0f0f0f0,4,[0,3,1,4],false),(0xff00ff,4,[0,4,1,2],true),(0xffff,5,[2,3,0,1],true),(0xa5a5a5a5,7,[0,1,4,3],false)]
def n51z1 : List SliceD:=[(0x330033,3,[0,4,2],false),(0xf0f0,3,[0,3,1],false)]
def n51Z : List SliceD:=(n51z0 ++ n51z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51Z_ok : hh0 n51R n51T n51Z :=
  (zAppend (show hh0 n51R n51T n51z0 from zCons (mkMap (m:=0x62840) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x83651) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x4296) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x68242) n50B n50L (by decide +kernel)) (zNil))))))))) (show hh0 n51R n51T n51z1 from zCons (mkMap (m:=0x40602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4162) n3B n3L (by decide +kernel)) (zNil))))
def n51C:=(BC (C 65536 10 8388608 22 [0xc0000100000600000e401840000020000080000120000140000080000]))
def n51X:=cutIndex n51Z n51C
def n51t : Tabs:=((Index.flatten n51C).map (mkCut true n51Z),[],[],[1,2,3,5,7,8,9,12,13,16,17,18,19],[0,4,6,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51tp : TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51cfg : Cf n51R n51T n51E n51t 10 13 19 n51X:=hh2 n51B n51tp (hh1 _ _) (by decide +kernel)
def n51w : Code:=(J (J (V 218) (V 277)) (J (J (V 111) (V 131)) (J (V 167) (V 186))))
def n51d6:=F Wd 261 (Y n51w 277 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51L : Lo n51R n51T 7:=by
  have f6:=S n51cfg (nx:=B []) (nl:=0) (Z n51T 5) rfl rfl
  have q6 : L n51T 6 n51d6:=(f6 n51d6 (U 16 128 [0x217142424996412837831331844305570205560104050503]) (by decide +kernel))
  exact hh4 n51B q6 (by decide +kernel)
def n52T:=0xcfcfff008ababa0a
def n52R : List Nat:=[0,1,2,3,4,5]
def n52E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,1,5),(3,4,12),(4,4,20),(5,1,33)]
theorem n52B : Bp n52T n52R n52E:=by decide +kernel
def n52z0 : List SliceD:=[(0x5555555555555555,8,[4,3,1,2,5],false),(0xaaaaaaaaaaaaaaaa,8,[5,4,1,2,3],true),(0x303030303030303,4,[3,5,4,0],true),(0xf0f0f0f0f0f0f0f0,8,[0,5,1,4,3],false),(0xff00ff00ff00ff,8,[0,1,5,2,4],false),(0xff00ff00ff00ff00,5,[4,0,1,2,5],true),(0xffff0000ffff,6,[0,1,5,2,3],false),(0xffff0000ffff0000,6,[3,5,1,2,0],true)]
def n52z1 : List SliceD:=[(0xffffffff,8,[3,4,2,1,0],false),(0x5555555500000000,4,[2,4,1,3],true),(0x1111111111111111,7,[2,5,4,3],false),(0x2222222222222222,7,[3,4,5,2],true),(0xa5a5a5a5a5a5a5a5,8,[1,0,5,4,3],false),(0x5050505050505050,7,[1,5,4,3],false),(0xa0a0a0a0a0a0a0a0,5,[5,4,1,3],true),(0x55005500550055,5,[1,2,5,4],false)]
def n52z2 : List SliceD:=[(0xaa00aa00aa00aa,5,[2,5,1,4],true),(0x5500550055005500,4,[4,1,2,5],true),(0xaaaa5555aaaa5555,8,[3,5,1,2,0],true),(0x5555000055550000,5,[1,2,3,5],false),(0x55555555,5,[3,4,1,2],false),(0xaaaaaaaa,5,[3,1,4,2],true),(0xaaaaaaaa00000000,4,[2,4,1,3],true),(0xc0c0c0c0c0c0c0c,4,[3,5,4,0],true)]
def n52z3 : List SliceD:=[(0x1010101010101010,4,[3,5,4],false),(0x33003300330033,6,[0,2,5,4],false),(0xcc00cc00cc00cc,4,[0,5,2,4],false),(0x3300330033003300,4,[0,2,5,4],true),(0x333300003333,4,[0,2,5,3],true),(0xcccc0000cccc,4,[0,5,2,3],false),(0x3333000033330000,5,[0,5,3,2],false),(0x33333333,6,[3,4,2,0],false)]
def n52z4 : List SliceD:=[(0x1111111100000000,3,[3,4,2],false),(0xf00ff00ff00ff00f,8,[4,2,5,1,0],true),(0x3000300030003,3,[0,5,4],true),(0xf000f000f000f0,5,[0,1,5,4],false),(0xf000f000f000f000,4,[0,1,5,4],true),(0x30300000303,3,[0,5,3],true),(0xf0f00000f0f00000,5,[3,5,0,1],true),(0xf0f0f0f0,6,[3,4,1,0],false)]
def n52z5 : List SliceD:=[(0x5050505000000000,3,[3,4,1],false),(0xff0000ffff0000ff,6,[0,1,5,2,3],false),(0xff000000ff0000,5,[5,1,2,0],true),(0xff00ff,4,[4,2,1,0],false),(0xff00ff00,4,[4,1,2,0],true),(0xffff00000000ffff,7,[3,1,0,4,2],true),(0xffff,4,[3,2,1,0],false),(0xffff0000,4,[3,1,2,0],true)]
def n52z6 : List SliceD:=[(0x2020202020202020,4,[3,5,4],false),(0x11001100110011,4,[2,5,4],false),(0x22002200220022,4,[2,5,4],true),(0x1100110011001100,3,[5,2,4],false),(0x1111000011110000,4,[5,3,2],false),(0x11111111,4,[3,4,2],false),(0x22222222,4,[3,4,2],true),(0x2222222200000000,3,[3,4,2],false)]
def n52z7 : List SliceD:=[(0x50005000500050,4,[1,5,4],false),(0x5000500050005000,3,[4,1,5],true),(0x5050000050500000,4,[5,3,1],false),(0x50505050,4,[3,4,1],false),(0xa0a0a0a0,4,[3,1,4],true),(0xa0a0a0a000000000,3,[3,4,1],false),(0x55000000550000,4,[1,2,5],true),(0xc000c000c000c,3,[0,5,4],true)]
def n52z8 : List SliceD:=[(0xc0c00000c0c,3,[0,5,3],true),(0x33000000330000,4,[5,0,2],true),(0x330033,3,[0,2,4],true),(0x33003300,3,[0,2,4],false),(0x3333,3,[0,2,3],true),(0x33330000,3,[0,2,3],false),(0xf0000000f00000,4,[5,0,1],true),(0xf000f000,3,[4,1,0],true)]
def n52z9 : List SliceD:=[(0xf0f00000,3,[3,1,0],true),(0xaa005500aa005500,5,[0,1,2,5],true),(0xc3c30000c3c3,4,[0,5,1,3],false),(0xc030c030c030c030,5,[4,5,0,1],true),(0xcc33cc33,4,[4,1,2,0],false),(0xc0c03030c0c0303,4,[1,5,3,0],true),(0xc0c03030c0c03030,4,[0,1,5,3],true),(0xcccc3333,4,[3,1,2,0],false)]
def n52z10 : List SliceD:=[(0x5005500550055005,6,[4,1,2,5],false),(0xa00aa00aa00aa00a,5,[2,4,5,1],true),(0x3003300330033003,6,[5,0,2,4],false),(0xf00f0000f00f,4,[0,5,1,2],true),(0x5050050550500505,7,[3,1,2,5],false),(0xa0a00a0aa0a00a0a,5,[2,3,1,5],true),(0x3030030330300303,6,[0,3,5,2],false),(0xf0f00f0f,4,[3,1,2,0],true)]
def n52z11 : List SliceD:=[(0xff00000000ff0000,5,[3,1,2,0],true),(0x5555000000005555,5,[1,2,3,4],false),(0x3333000000003333,5,[0,4,3,2],false),(0xf0f000000000f0f0,5,[0,4,3,1],false),(0xff0000000000ff00,5,[4,1,2,0],true)]
def n52Z : List SliceD:=(((n52z0 ++ (n52z1 ++ n52z2)) ++ (n52z3 ++ (n52z4 ++ n52z5))) ++ ((n52z6 ++ (n52z7 ++ n52z8)) ++ (n52z9 ++ (n52z10 ++ n52z11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52Z_ok : hh0 n52R n52T n52Z :=
  (zAppend (zAppend (zAppend (show hh0 n52R n52T n52z0 from zCons (mkMap (m:=0xb35960) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x25a961) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x563008) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x49b172) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x6b0852) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0xa21964) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x60b842) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x41296a) n39B n39L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n52R n52T n52z1 from zCons (mkMap (m:=0x5378b) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x158260) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x579300) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x743901) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x79b525) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x579120) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x258161) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x790520) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n52R n52T n52z2 from zCons (mkMap (m:=0x480261) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x821740) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x5a396a) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x916520) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42960) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x63941) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x158261) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x563018) n9B n9L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n52R n52T n52z3 from zCons (mkMap (m:=0x462100) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x690402) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x490612) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x691403) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x608403) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x409612) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x416802) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x42709) n23B n23L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n52R n52T n52z4 from zCons (mkMap (m:=0x142600) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x73448a) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x460003) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x690152) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x691153) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x406003) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x412186) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x53169) n30B n30L (by decide +kernel)) (zNil))))))))) (show hh0 n52R n52T n52z5 from zCons (mkMap (m:=0x142170) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6bb852) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x210748) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x20569) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x21748) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x883b46) n51B n51L (by decide +kernel)) (zCons (mkMap (m:=0x2569) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x12748) n4B n4L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n52R n52T n52z6 from zCons (mkMap (m:=0x462101) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x470200) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x460201) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x261400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x214600) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42700) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x43701) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x142601) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n52R n52T n52z7 from zCons (mkMap (m:=0x470130) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x621140) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x214170) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42160) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x63141) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x142171) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x610520) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x460013) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n52R n52T n52z8 from zCons (mkMap (m:=0x406013) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x210704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60403) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6403) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x210164) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x21146) n3B n3L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n52R n52T n52z9 from zCons (mkMap (m:=0x12146) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x821742) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x409662) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x438186) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x24749) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x536038) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x658153) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x42749) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n52R n52T n52z10 from zCons (mkMap (m:=0x937740) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x743381) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x386605) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x408873) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x972740) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x925261) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x684802) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x72748) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n52R n52T n52z11 from zCons (mkMap (m:=0x212748) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x997520) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x447802) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x447192) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x221748) n33B n33L (by decide +kernel)) (zNil))))))))))
def n52C:=(IC 160 (IC 80 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x7c00000e00002b00000e0000090000034000017000011800007800001e000010000008800001400002c00000200000480000])) (BC (C 65536 16 33554432 20 [0x10000014000019000013800000c000002000012000006000000000005400003b00001300000d40000280000320000001006b]))) (IC 16 (BC (C 65536 16 67108864 19 [0x584011cc000008600000a1006b1c0000140000048401042a856b5e4011e400000204010a38000060000002267411600000400000])) (IC 16 (BC (C 65536 16 67108864 19 [0x1688592280000a84011c5a646302ab1193900468c400862000001c401185900671699d92b100417200001d90041089059c490042])) (BC (C 65536 16 67108864 19 [0xaca3d04a2676b224011ca26b63a8a391dc0000002401ac9900237640114c10047400000059006476401185a4164169908e090021]))))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x168859c0a6b67aa401082a6b851e4008c5a8967604011d52476116a059e100000549851c5a2163029ae385a85634640104a26b67])) (BC (C 65536 16 67108864 19 [0x58000002100414e400800a816b029ae05810021029ae185a8e2316904840a856b029ae145a8c21169059eb2454136401045a2367]))) (IC 16 (BC (C 65536 16 67108864 19 [0x284019ea8000074000015100611699104a100641699084a10063a200000290085a8000009800005c000017800004240224590063])) (IC 16 (BC (C 65536 16 67108864 19 [0x164008c0a858108a2d040a81851688504410021024021809008502ab21442af21089061d98000020401ac0aab851640086b80000])) (BC (C 65536 16 33554432 20 [0x5400001e401acf200c7880000d000000840108d000000100850553c0889062c15490222416b0480409640107e00000410023])))))) (IC 80 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x9200002d000006e000012800008c000011000000440104e800008200000990020360000001006802401a069006aa00000051006a])) (BC (C 65536 16 67108864 19 [0x184018c51002216401acc90045024011a0000003c401acb9004106401ac5100404200002e00000ac00000300000a400002580000]))) (IC 16 (BC (C 65536 16 33554432 20 [0xf00000544011df2008e0a814605234302a1519f20086510062f400000e401aff000002100678480332c401085200d6190089])) (IC 16 (BC (C 65536 16 67108864 19 [0x18ab08c62b3232a4019c22a1679400000010082024008c0ab12302aac8409002116401140aab813040084510065424008422676b])) (BC (C 65536 16 67108864 19 [0xaca2d85b00000784011071004418ab88c91006b2688d1a3100470690daea28f47784011d31006b02ab9183ab16b18a918c62a663]))))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x3c401845a67231699c8681004754a351c0a676b42ac59919002302a39ac1900432a99dacaa6763189188c610023ac401840aae44])) (BC (C 65536 16 67108864 19 [0x4c401850a216638401146a436a00a81ae700000a8a351ee100471a4010c02a76b08aa59df100231aa21851900641a4018462238e]))) (IC 16 (BC (C 65536 16 67108864 19 [0x240114210087009ae0869004700a15ad3900421a40196d8000000acdac690021429991eb1006942aa5990a4766ac40115390044])) (IC 16 (BC (C 65536 16 67108864 19 [0x1040088990069984011e790047429988421006b024019c0aa16702a05900a6486b200000090064a60000009008e3e40112680000])) (BC (C 65536 8 67108864 19 [0x5a00002c00000084022041002008401a1480000108848021008b])))))))
def n52X:=cutIndex n52Z n52C
def n52t : Tabs:=((Index.flatten n52C).map (mkCut true n52Z),[],[[]],[1,3,9,11,12,13,15,17,19,20,21,23,25,27,31,40,41,42,43,44,45,46,47,48,49,50,51,54,55,56,57,58,59,62,63],[0,2,4,5,6,7,8,10,14,16,18,22,24,26,28,29,30,32,33,34,35,36,37,38,39,52,53,60,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52tp : TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52cfg : Cf n52R n52T n52E n52t 312 35 29 n52X:=hh2 n52B n52tp (hh1 _ _) (by decide +kernel)
def n52w : Code:=(J (J (J (J (J (J (J (J (V 205) (V 225)) (J (J (V 257) (V 69)) (V 84))) (V 267)) (V 244)) (V 277)) (J (V 111) (J (J (V 241) (V 266)) (V 73)))) (J (V 186) (J (J (J (J (J (J (V 88) (V 198)) (J (V 207) (V 258))) (J (V 234) (V 47))) (J (J (V 43) (V 140)) (J (J (V 162) (V 34)) (J (V 74) (V 121))))) (V 254)) (J (V 131) (V 263))))) (J (J (V 218) (V 232)) (J (J (J (J (J (J (J (V 153) (V 191)) (J (V 220) (V 233))) (J (J (V 247) (J (V 0) (V 11))) (J (J (V 49) (V 242)) (V 239)))) (J (V 119) (J (V 248) (V 216)))) (V 230)) (J (V 261) (J (V 265) (J (J (V 268) (V 83)) (J (V 142) (J (V 124) (J (V 31) (V 199)))))))) (J (V 167) (J (V 262) (J (J (J (J (J (V 209) (V 210)) (J (V 227) (V 246))) (V 67)) (J (J (J (V 251) (V 255)) (V 29)) (J (V 156) (V 189)))) (V 264)))))))
def n52h : Code:=(J (J (J (V 1) (J (J (V 172) (J (J (V 116) (V 118)) (J (J (J (V 37) (J (V 73) (V 131))) (J (V 44) (V 145))) (J (J (J (V 129) (J (V 152) (J (V 63) (V 105)))) (J (J (J (V 209) (V 248)) (J (V 258) (V 270))) (J (J (V 282) (V 286)) (J (J (V 53) (V 60)) (J (V 65) (V 82)))))) (V 74))))) (V 312))) (J (J (J (J (V 115) (J (J (J (J (J (J (J (V 84) (V 87)) (J (V 92) (V 96))) (J (J (V 99) (V 104)) (J (V 113) (V 122)))) (J (J (J (V 127) (V 175)) (J (V 180) (V 185))) (J (J (V 189) (V 190)) (J (V 205) (V 231))))) (V 228)) (J (J (J (J (J (V 249) (V 252)) (J (V 257) (V 264))) (J (J (V 273) (V 275)) (J (V 276) (V 290)))) (V 232)) (V 30))) (V 5))) (J (J (V 41) (V 171)) (V 8))) (J (J (V 28) (V 4)) (J (J (J (V 35) (J (J (J (V 55) (V 59)) (J (V 68) (J (J (V 300) (V 305)) (V 25)))) (V 177))) (V 45)) (V 48)))) (J (J (V 165) (J (J (V 51) (J (J (V 207) (J (V 117) (J (V 81) (V 110)))) (V 194))) (V 36))) (V 9)))) (J (J (J (J (J (J (J (J (J (J (V 143) (V 144)) (J (V 196) (J (V 49) (V 80)))) (J (J (J (V 140) (V 176)) (J (V 201) (V 208))) (J (J (V 211) (V 230)) (J (V 236) (V 244))))) (J (V 23) (V 97))) (V 6)) (V 14)) (J (J (J (J (V 155) (V 206)) (J (J (V 138) (J (J (V 245) (V 246)) (V 54))) (V 86))) (V 2)) (J (J (V 77) (J (J (V 16) (V 173)) (J (J (V 195) (J (V 303) (V 76))) (J (V 146) (J (V 88) (V 90)))))) (J (V 72) (V 184))))) (J (J (J (V 22) (J (J (J (J (J (V 102) (V 136)) (J (V 137) (V 163))) (J (J (V 164) (V 217)) (J (V 220) (V 237)))) (J (J (J (V 261) (J (V 66) (V 75))) (J (J (V 95) (V 108)) (J (V 126) (V 149)))) (J (J (J (V 200) (V 239)) (J (V 271) (V 292))) (J (J (V 298) (V 306)) (J (V 308) (J (V 67) (V 93))))))) (J (J (J (J (J (J (V 119) (V 154)) (J (V 159) (V 161))) (J (J (V 166) (V 174)) (J (V 191) (V 203)))) (J (J (J (V 204) (V 212)) (J (V 214) (V 216))) (J (J (V 223) (V 225)) (J (V 234) (V 240))))) (J (J (J (J (V 247) (V 250)) (J (V 255) (V 262))) (J (J (V 266) (V 267)) (J (V 268) (V 269)))) (J (J (J (V 274) (V 278)) (J (V 279) (V 283))) (J (J (V 284) (V 285)) (J (V 288) (V 291)))))) (J (J (J (J (J (V 310) (J (V 34) (V 50))) (J (J (V 71) (V 78)) (J (V 79) (V 98)))) (J (J (J (V 101) (V 107)) (J (V 120) (V 121))) (J (J (V 123) (V 128)) (J (V 133) (V 135))))) (J (J (J (J (V 139) (V 141)) (J (V 142) (V 148))) (J (J (V 150) (V 151)) (J (V 157) (V 158)))) (J (J (J (V 202) (V 210)) (J (V 213) (V 215))) (J (J (V 219) (V 222)) (J (V 224) (V 227)))))) (J (J (J (J (J (V 233) (V 235)) (J (V 242) (V 243))) (J (J (V 251) (V 253)) (J (V 254) (V 256)))) (J (J (J (V 259) (V 277)) (J (V 281) (V 287))) (J (J (V 289) (V 293)) (J (V 294) (V 295))))) (V 181)))))) (V 170)) (J (V 20) (J (J (V 167) (V 199)) (J (V 19) (J (V 179) (J (V 221) (J (J (J (J (J (V 296) (V 297)) (J (V 299) (V 301))) (J (J (V 302) (V 307)) (J (V 309) (V 311)))) (V 94)) (V 85))))))))) (J (J (J (V 15) (J (J (V 18) (V 198)) (V 39))) (J (V 46) (V 111))) (J (V 11) (J (J (V 193) (J (V 132) (J (J (J (V 147) (V 238)) (J (J (V 100) (V 130)) (J (V 134) (V 160)))) (J (V 156) (J (J (V 192) (V 218)) (V 58)))))) (V 114))))) (J (J (J (V 3) (V 10)) (J (V 0) (J (V 7) (J (J (V 169) (J (V 197) (J (J (V 103) (V 229)) (V 32)))) (J (J (V 125) (J (V 61) (V 124))) (V 47)))))) (J (J (J (V 12) (V 42)) (J (J (J (J (J (J (V 31) (V 33)) (J (V 91) (J (V 24) (V 83)))) (J (J (J (V 106) (V 109)) (J (V 182) (V 187))) (J (J (V 272) (V 304)) (J (J (V 52) (V 70)) (J (V 89) (V 162)))))) (J (J (V 40) (V 186)) (J (J (J (J (V 188) (V 241)) (J (V 263) (V 280))) (V 260)) (V 57)))) (J (V 43) (V 17))) (J (V 13) (V 38)))) (J (V 168) (J (J (J (J (J (V 26) (V 27)) (J (J (V 183) (V 226)) (J (J (V 64) (V 112)) (J (V 153) (V 265))))) (J (V 56) (V 29))) (V 69)) (J (V 21) (J (V 178) (V 62)))))))))
def n52j : Code:=(J (J (J (J (J (J (V 14) (V 0)) (J (J (V 132) (J (J (J (J (V 100) (V 130)) (J (V 134) (V 160))) (V 156)) (V 635))) (J (J (J (V 629) (V 640)) (J (V 657) (V 693))) (J (J (J (J (V 192) (V 218)) (V 58)) (V 698)) (V 197))))) (J (V 1) (J (V 28) (J (J (J (J (V 103) (V 229)) (V 32)) (V 125)) (J (J (V 61) (V 124)) (J (V 184) (V 646))))))) (J (J (J (V 46) (J (J (J (V 690) (V 694)) (V 118)) (V 47))) (J (V 114) (J (J (J (V 695) (V 614)) (V 199)) (J (J (V 650) (V 653)) (J (J (V 31) (V 33)) (J (V 91) (J (V 24) (V 83)))))))) (J (J (V 7) (J (J (J (J (J (V 106) (V 109)) (J (V 182) (V 187))) (J (J (V 272) (V 304)) (J (J (V 52) (V 70)) (J (V 89) (V 162))))) (V 615)) (J (J (V 40) (V 186)) (J (V 625) (J (J (J (V 188) (V 241)) (J (V 263) (V 280))) (V 260)))))) (J (V 4) (V 36))))) (J (J (J (J (J (V 43) (V 610)) (J (V 613) (J (V 623) (J (V 57) (V 642))))) (J (V 8) (J (J (J (V 656) (V 662)) (J (V 669) (V 674))) (J (J (V 676) (V 26)) (V 626))))) (J (J (J (V 48) (V 17)) (V 10)) (J (J (J (J (V 665) (V 27)) (J (V 641) (J (V 183) (V 226)))) (J (V 56) (V 621))) (V 42)))) (J (J (J (J (J (V 622) (J (J (V 697) (J (V 64) (V 112))) (V 638))) (V 39)) (V 3)) (J (J (J (J (V 667) (V 677)) (J (J (J (V 153) (V 265)) (V 73)) (V 37))) (V 178)) (J (V 608) (J (V 29) (J (V 660) (V 679)))))) (V 312)))) (J (J (J (J (J (J (V 62) (V 116)) (J (J (J (V 675) (V 682)) (J (J (V 131) (V 129)) (V 44))) (V 6))) (J (V 111) (V 15))) (J (J (J (J (J (V 145) (J (J (V 152) (J (V 63) (V 105))) (J (J (V 209) (V 248)) (J (V 258) (V 270))))) (J (J (J (J (V 282) (V 286)) (J (J (V 53) (V 60)) (J (V 65) (V 82)))) (J (J (J (V 84) (V 87)) (J (V 92) (V 96))) (J (J (V 99) (V 104)) (J (V 113) (V 122))))) (J (J (J (J (V 127) (V 175)) (J (V 180) (V 185))) (J (J (V 189) (V 190)) (J (V 205) (V 231)))) (J (J (J (V 249) (V 252)) (J (V 257) (V 264))) (J (J (V 273) (V 275)) (J (V 276) (V 290))))))) (J (V 41) (V 74))) (J (J (J (V 169) (V 228)) (J (V 648) (V 651))) (V 5))) (J (J (J (V 617) (J (V 654) (V 30))) (V 606)) (J (J (J (V 655) (V 661)) (J (J (V 232) (V 688)) (V 652))) (V 605))))) (J (J (J (V 20) (J (J (V 35) (J (V 666) (J (V 696) (V 671)))) (V 171))) (J (V 165) (J (J (V 612) (J (J (J (V 55) (V 59)) (J (V 68) (J (J (V 300) (V 305)) (V 25)))) (V 630))) (V 45)))) (J (J (J (V 51) (J (J (V 637) (V 678)) (J (V 177) (V 645)))) (V 11)) (J (J (J (J (V 673) (J (V 117) (V 663))) (V 194)) (J (J (V 207) (V 643)) (V 620))) (V 12))))) (J (J (J (J (J (J (J (J (V 659) (V 681)) (J (J (V 81) (V 110)) (J (V 143) (V 144)))) (J (J (J (V 196) (J (V 49) (V 80))) (J (J (V 140) (V 176)) (J (V 201) (V 208)))) (J (J (J (V 211) (V 230)) (J (V 236) (V 244))) (V 138)))) (J (J (V 23) (V 97)) (J (V 155) (V 206)))) (V 172)) (J (J (J (J (V 618) (V 633)) (V 619)) (V 69)) (J (J (J (V 634) (V 632)) (V 616)) (J (J (J (J (J (V 245) (V 246)) (V 54)) (V 16)) (V 86)) (V 77))))) (J (J (J (V 21) (J (J (J (V 173) (V 658)) (J (V 684) (J (V 195) (J (V 303) (V 76))))) (J (V 627) (V 649)))) (V 603)) (J (J (V 607) (V 38)) (V 168)))) (J (J (J (J (J (V 72) (J (V 628) (V 639))) (V 22)) (J (J (J (V 644) (J (V 683) (V 685))) (J (J (V 691) (V 692)) (V 624))) (V 115))) (J (J (J (J (V 636) (J (V 668) (J (V 146) (J (V 88) (V 90))))) (J (J (J (J (V 102) (V 136)) (J (V 137) (V 163))) (J (J (V 164) (V 217)) (J (V 220) (V 237)))) (J (J (J (V 261) (J (V 66) (V 75))) (J (J (V 95) (V 108)) (J (V 126) (V 149)))) (J (J (J (V 200) (V 239)) (J (V 271) (V 292))) (J (J (V 298) (V 306)) (J (V 308) (J (V 67) (V 93)))))))) (V 604)) (V 9))) (J (J (J (V 13) (J (J (J (J (J (J (J (V 119) (V 154)) (J (V 159) (V 161))) (J (J (V 166) (V 174)) (J (V 191) (V 203)))) (J (J (J (V 204) (V 212)) (J (V 214) (V 216))) (J (J (V 223) (V 225)) (J (V 234) (V 240))))) (J (J (J (J (V 247) (V 250)) (J (V 255) (V 262))) (J (J (V 266) (V 267)) (J (V 268) (V 269)))) (J (J (J (V 274) (V 278)) (J (V 279) (V 283))) (J (J (V 284) (V 285)) (J (V 288) (V 291)))))) (J (J (J (J (J (V 310) (J (V 34) (V 50))) (J (J (V 71) (V 78)) (J (V 79) (V 98)))) (J (J (J (V 101) (V 107)) (J (V 120) (V 121))) (J (J (V 123) (V 128)) (J (V 133) (V 135))))) (J (J (J (J (V 139) (V 141)) (J (V 142) (V 148))) (J (J (V 150) (V 151)) (J (V 157) (V 158)))) (J (J (J (V 202) (V 210)) (J (V 213) (V 215))) (J (J (V 219) (V 222)) (J (V 224) (V 227)))))) (V 664))) (V 167))) (J (J (V 611) (J (J (V 670) (V 680)) (V 179))) (J (J (J (J (J (J (J (J (V 233) (V 235)) (J (V 242) (V 243))) (J (J (V 251) (V 253)) (J (V 254) (V 256)))) (J (J (J (V 259) (V 277)) (J (V 281) (V 287))) (J (J (V 289) (V 293)) (J (V 294) (V 295))))) (V 181)) (V 2)) (V 631)) (V 19)))) (J (J (J (V 193) (V 18)) (J (V 198) (V 609))) (J (V 170) (J (J (J (V 221) (V 647)) (J (V 672) (V 686))) (J (J (J (J (J (J (J (V 296) (V 297)) (J (V 299) (V 301))) (J (J (V 302) (V 307)) (J (V 309) (V 311)))) (V 94)) (V 85)) (V 687)) (J (V 689) (J (V 147) (V 238))))))))))))
def n52g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(1,1),(9,9),(3,3),(1,9),(0,0),(0xa8,0xa8)]) (IL [(9,1),(11,11),(10,10),(1,0xa8),(0,2),(2,0)])) (IB 6 (IL [(0xa8,1),(0xa5,0xa5),(42,42),(10,1),(0x72,0x72),(48,48)]) (IL [(1,10),(0xac,0xac),(15,15),(12,12),(0,1),(0x6f,0x6f)]))) (IB 12 (IB 6 (IL [(10,0xa8),(1,7),(0xa8,9),(1,11),(0x73,0x73),(46,46)]) (IL [(9,0xa8),(9,10),(0xc1,0xc1),(3,10),(1,0xaa),(0,3)])) (IB 6 (IL [(69,69),(10,9),(1,0xac),(1,0),(20,1),(36,36)]) (IL [(0x76,0x76),(7,1),(0xaa,1),(3,0),(0xa5,7),(10,0xa5)])))) (IB 24 (IB 12 (IB 6 (IL [(0xa9,0xa9),(41,41),(46,1),(0xaa,0xaa),(1,3),(0xa5,10)]) (IL [(0xac,1),(10,3),(7,9),(13,13),(39,39),(1,46)])) (IB 6 (IL [(1,48),(9,3),(0xb8,0xb8),(11,3),(11,0xa8),(11,0xaa)]) (IL [(11,20),(0xaa,11),(0xa8,12),(10,11),(38,38),(12,0xa8)]))) (IB 12 (IB 6 (IL [(3,14),(21,21),(0xa8,46),(0xc7,42),(4,4),(11,10)]) (IL [(0xa8,10),(0x72,14),(1,20),(1,42),(7,7),(28,28)])) (IB 6 (IL [(0xa5,9),(11,1),(3,9),(0,6),(42,1),(9,7)]) (IL [(14,14),(8,1),(9,8),(0xa8,0xac),(9,0xa5),(21,28)])))))
def n52d4:=F Wd 261 (Y n52w 277 512 [0x18232193c8652461f2fb62f94f7c590f1f29f6c7e6efb587347da13734faf1f2bc53df0c35e3f673e4cbb63f3f5a6f7cafaece7c9b43])
def n52x4:=(B n52d4)
def n52d5_0:=F Wd 261 (Y n52w 277 512 [0x3ea500f8fa53d01f4a72243ecdbe194fea53ee7df53cfe33e95c1643e954deb33cf52a7c99f4f099fb7d9ae7aae6357f435d29e800a85d8a7be3ed03c7ed43,0x14ef62385c118ae599762ef7c7d2f7c267ed76815eb34e07a17684fd6871ff0a865eb36ec53dfad668fd6327fd72c7f51f49c7d4f7cc6afaea0cff4c0d7a949d8,0x5dcf21d2bd6b3746fb0ecff219857ac64dd1f6b34733c8702bd684df93eb815ea523f185270c35d29ef82c85d99fec53dfaa3e538fb347e32cd3d0b3e4f932e9,0x6d33fbf62c75c14fea52763d4a01bdbe949187dbd1aa1927174a74843e94ef7405da13])
def n52d5_1:=F Wd 261 (Y n52w 277 512 [0x309b761dcba53a4a11ae94e908c05d8c9ba5dae94e8c970bb58733eb3e3f57243751f291ccb97db17e053d19ba833fd3034f7c])
def n52d5:=(n52d5_0 ++ n52d5_1)
def n52x5:=(I 64 (B n52d5_0) (B n52d5_1))
def n52d6_0:=F Wd 261 (Y n52w 277 512 [0x129e99f6657f4a5cc3f1f4a7f529f93efa53f0850fa53f319f4ae133e94fcb33e94fc7edf4ae57df4a7e06e3435d29f93e0985d9948e602c2ed02bd4a47c27143,0x1fcca9398cf852bfb34e59abeba52398330ba52702d0ba553237d291b08fb3291fa907ffe1d8ec8b30761932938fa52501f4a47e30a49f0842f076529380e85d,0xf1fb5da053b9f66ee47da0a52703d0bb427fda1c69dcf859ff6815ea53dfacdbb5291fad67f9966dd8cb1d914b7682f1b75af0dd4324e3e949c1943e157f523,0xd291f8ca527a14afecd393e4cb46a5272ccba9dc82185da1377082174a77b])
def n52d6_1:=F Wd 261 (Y n52w 277 512 [0x1a57f6b374e4fae053b9f4a4e186b32a74bb7d29def8fa9d1f8ca9d3d0a9f93f8cba553237c2ccfa94f7eb328fc6599fe9feffa7bffbea20e1d293d66977c26,0x14efa53a37d29ced0f320784529d1f0a53e03e14a7e501766dda0e1d29fd4a7da379966dd8c29fd6b37778ca53ed1f6691ccf859b76814fea53a463d0a53efc43,0x1b2a3e5bb36b43661efa7f529491e30a337a94a08f194a01fa94e928f70e94fbf528f508fb59ba5dbe94e84b8e2e94e8c910ba53a379853a3ed029f84785c29,0x117ec21d6cca833fa35306fcca606bd6326dd72c1fecf8ffae48])
def n52d6_2:=F Wd 261 (Y n52w 277 512 [0x4fa14c0d3ed099f3d62c860cff681e3fe14a193be14a01bed65995fd29730ef6f76c588d5ba833fd3035eb599ff065ba7be9fd4a337a940346f3119b97e949c,0x4c3df4ee7d9f1ba0a1f67c6fe645da05396a16614e8065da132efb3e3fcc81e114a74c059966dd8c29d1f66e806bb5c294e5185daccfac3b3291ccb8237f0a83,0x6d09ff684cf1fad030ffa01164bf60bf06e0dd83fda05b309df684ffb438d3b7dcb8529cf70bb529e991aecdc11fd9b7e3fb36ec7f63267fae48b2a3e5b])
def n52d6:=(n52d6_0 ++ (n52d6_1 ++ n52d6_2))
def n52x6:=(I 64 (B n52d6_0) (I 64 (B n52d6_1) (B n52d6_2)))
def n52d7_0:=F Wd 261 (Y n52w 277 512 [0x5f4a74bb7d29d1fa94e708f5994e9c7d29d27df4a4e133e949caf812174a74e00e174a77200a176814ee7d29fcc8fa53a71f53b904100185da053b9f6a527143,0x29ea527319f4a4e599f4a4e06e0210ba53b901f0ba53b901d0ba53b90190ba53f3435d29f01e53b83300885d29dc8fa53a6001e174a74e01a174a7a6f5994ee4,0x2ba53b90230ba52ce3fa527e3fa527a3fb34dffe954ce47d29d301f4a47e32cb3b2c0595bd05ba401ba60cbfa5537f665393d4a4bbe3e94e4f529393efa9bee,0x34a7723e94e9c0bc2e94ee40b42cc29dc8fa53a603e94e8fc61b298327fe94664e3e949c267d29395f0ac2e94ee40a42e94ee409c2e94ee47d29d38128])
def n52d7_1:=F Wd 261 (Y n52w 277 512 [0x16380ca5ba60c938f854eef549cc67d293966afae14a7f529d1f0370ba53b90350bb4cbbbd4a74147a94fe647d29d301f4a7fe94ee4e066174a74bb7d29d38188,0x6949c9f265d29dc82785d29d382485c294fea53a3f59974e59976814ee7dacddc82085d8ee94ee40f42e166dda053b9f6b36ec7778d3b91f0a57a948fd66dda0,0xbcca53b91ec753a5dbe14a7f529d1f8ca53a7aa74bbe3ea74e4fe32e1665dcfa7fb6e9efbb91f66ee4bb7c295ea523f599fd8e03295fd2a9bfb32e4f5292ef8f,0x367658ef874a7fe94fb4e4fae94ee47d29d383285d29dc861ae1665fd0a9dbee])
def n52d7_2:=F Wd 261 (Y n52w 277 512 [0x17723e94e9c2442e94ee47d8ee94e9c23c2e94ee47d29d384685d29fd4a7723e94e980fa53a7280ba53a37b1c06529fd6765a94ee47c294fea53a3f529ceb1c9f,0x9403f5a94e8f8f5a94f4dea53a1a3ced8811a95fdaccb783838676ec83bc1d3653df4ffd28ccef529f68fa53a1661f63ba53a019f4a74c07d9d96a53a5df174a,0x7fb3201fd8cb307610207d440f38838703b220c1db18ceccb32dd8ee9e36e96bc374b5a1ba41f6e943374ff6dd2c586e9624374f7dba57709fd4a337a949e8f5,0x1a41f])
def n52d7_3:=F Wd 261 (Y n52w 277 512 [0x7016c766d994a7f5acddc8fb1dd29d00d76ba53fa94ee428c2e94ee427c2ecca4732ed06e16653be94ef6fc3416b65994e8deed8b11ab75067fa606bd6b32e9c,0x2fa539ee1f4a771ea1f6b33fd3c6dd3df4fe645d29d0b90bb414a742d42c814a7f59977201974a77215e174a77215a174a772156170adc2cca77daccfec74a74,0x15fd296b1fd29690feb32ea58f529d491ea53a8e3d4a750c7a94ea08f5acdbb3006ed78d3b7fd6a53d37a94e878f529d0b1ea53a121cfb59974143d8e94efb,0x2659d95c11656fc595bb05bb52d986e09178dba41f6e9684374b3a1ba57d0dd2bc8])
def n52d7_4:=F Wd 261 (Y n52w 277 512 [0xa35d29d1b0f63a53d33d8e94e8887dace03f20599fed059b76b33c7fda987ffa41ffe987c03fb53fdff48077ffb1964022097e017e07d440f988087070e94ee4,0x6d099f4122d06e08cdc2a0cff681e3fe14c3ffc296147f0a6069df6814ea587c294e9f87c2cdbb40a76fbe14a701b974a7a6])
def n52d7:=((n52d7_0 ++ n52d7_1) ++ (n52d7_2 ++ (n52d7_3 ++ n52d7_4)))
def n52x7:=(I 128 (I 64 (B n52d7_0) (B n52d7_1)) (I 64 (B n52d7_2) (I 64 (B n52d7_3) (B n52d7_4))))
def n52d8_0:=F Wd 261 (Y n52w 277 512 [0x1004ffd29bee47d29dc976fa57f4a7271f4a77263042174a772036176653b9f4a7763022174a77201a174a7723e94ffd29dc9c0242ec774a772006176a53b9143,0x5c9c0dc2ec16653b90330bb058029dc81885e1a0b382c01b2900b29efa7fe94e66fe94e86877a94fe647d29ffa53b938fa53b9099f4a77257c2b0bb382c01b29,0xbb9f665b63a53b91f4a7725dbe95fd29c9c265d29dc82485d29ffa53b939665d8ee94ee41042e14a773ececb1db1d29dc8fa57f4a7271f53b931abeba53ff4a7,0x694ee41842e14a773eccb7602c63a53ff53b7ddea53f991f53b92edf4a7fe94ee4e632e14a])
def n52d8_1:=F Wd 261 (Y n52w 277 512 [0x7d6765a94ee4bb5c294efa53a37e1a0b40c70196cb3b2c0595bd05ba401ba60c9fd4a7a6f618eed60b329dc8fa53a5df174a7723e94ffd29dc9c9f5d29dc8338,0x34a701fa94f4dea53a2e3d4a74547a94e888f529d0d0e7d994e8287d29dcfb7e1a0b5b2cca7f322e94ee42cc2ec774a77201976cb329fd4a772602d8ed9600a7,0x6d602cade8b2a0cb763ba78dba61f6e9fedba60cdd2c286e981b74f7d7f4a59c3fa94ea68f58ee94ea58f529ccdea53a7e3d4a74f47acecb1db1d3652009dbfe,0x58ecec])
def n52d8_2:=F Wd 261 (Y n52w 277 512 [0x1b41b85994ef8529dbee5daccff66403fb3806e091040e2020410483b205a07e440f3880c81dd103b62046b6573c14ee4])
def n52d8:=(n52d8_0 ++ (n52d8_1 ++ n52d8_2))
def n52x8:=(I 64 (B n52d8_0) (I 64 (B n52d8_1) (B n52d8_2)))
def n52d9:=F Wd 261 (Y n52w 277 512 [0x18529dcbc3416818ed96765802dd2009fd4a76fb9f4a7f322e94ee4bb5d29fd4a7727174a772632e94ee4265d29dc95f5d29dc81585d29dc81085d29dc088])
def n52x9:=(B n52d9)
def n52d10:=F Wd 261 (Y n52w 277 256 [0x694ee4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52L : Lo n52R n52T 11:=by
  have f4:=S n52cfg (nx:=B []) (nl:=0) (Z n52T 3) rfl rfl
  have q4 : L n52T 4 n52d4:=(f4 n52d4 (U 512 56 [0x148a21aa9]) (by decide +kernel))
  have e4 : 14 = n52d4.length:=by decide +kernel
  have f5:=S n52cfg (nx:=n52x4) q4 e4 rfl
  have q5 : L n52T 5 n52d5:=(A (f5 n52d5_0 (U 512 56 [0xa8c28a27260a4662454aa416a954aa4522914942733a148a44e29148a04e24a2ce67343544e952a9544e95233122a552a954ce1e9389c0b9ea2e26054da6d,0x5b068ae2a0aa680a9964fe82a954d01520c9f4fd5341a20c2803e1409e793d2e160b628140a050289e805f8aa9e932713b722a5d2a954ba1d0a99daa67628,0x4e68544]) (by decide +kernel)) (f5 n52d5_1 (U 512 56 [0x1480570835c34d58ac56045593f608309a2f17ab152a926ab1820c969355a28180a050281409c5143180c06030180c05028180985342180549d3ca18c06143,0xa45229]) (by decide +kernel)))
  have e5 : 78 = n52d5.length:=by decide +kernel
  have f6:=S n52cfg (nx:=n52x5) q5 e5 rfl
  have q6 : L n52T 6 n52d6:=(A (f6 n52d6_0 (Y n52h 312 512 [0x17171eba7e675356ee77e469f99f48ab3bf2a8a6fd874e83a431d725fae5c977e4b92e4bf538c25c45d04539ce89725fa25c97ff2fc9725d045ae045fad6374,0x33ec555ebab01a5e4f3df9ba341a780f8098fa75d3f33ebcefccf729393d1b152912919de4f3155669334956c07aea79ec069596037e6ecddb015757291291,0x2ad1f28b941c9e85945cb776eec06ddcfb2dddbba262aadbba1e09a1356eeddb89ed555f99f48ab3bf2abf33d8fa179df99de50b29193f80f80cf727f8aab40c,0x2010536ec014d2aabdc10002903ae80eb2401d019453d003ae8003a0073a77a00724ab3499a4aaad0315b76aaaacdd9baaab7dc05c055e499df9b019e7993fc,0x4c4c55148a3e4db6210ecef62108d690874e9898989d7400000a69275d0000074ef5d0040001d019453d001514936d8001a0653a74c4014d36eedd80407b122,0x1fb31fb31fbbf7eb13a747cbf63fd9d3bf6637fecc45ffb197aebacbd75add747729d3bd75d650084e4955523fea4442109c92422a4a7b936db66b72e53a755fb,0xe5cb9767b1dbfcecd5a7798222cf2917d2f7bd9e4d2fa5f496c11445efd9fabd4f32d6b32eb96d9a767676767677b3e5a7676767676767676767677f794e9d71,0x16d530e9dcaf7bdfbdb65e45def7bdefeba7b4e9dcaf7be9d8f698b98b800003a78caf7bdf2f6d97a9e0000b8e3c1d3ad6bdc55ce80cb962c4895333045c03b65,0x12d4d34d34d3c9a69a68fbea18422540d6ac5b95af7ed6b5b95b972d5732963b3bcb4fc6b4b54332b5b4dc7eda69f858a92a87d3f08443abf95efd9c55c75d65,0x1ff2b45a12244b92f81d7e01e017f51ca6654b1c5c7807805fbf6392aababbf7f7ac7f9495757ca4de3168b4d779a3e5234d431ef9e61524a934ab47e9a693b3b,0x491225efbfe4aa9950b65cbc0397292cb55cca4b2ed52c2a4e5572e5d9ec72e5cb972e57171ff354cff2ff2e57ffe4965aae652551c21171c97b1ff24bdf3097,0x6b18b4bae5d315c955f1bb4efc4eead8767676765b669d9d9d9d9db6af874ebdf56c7b645e45c000741e74ef400244890888912244aab84bfc912c2e12f4912,0x8d3ed3ff6343dd730eebb8c9d9d9d9d9dd7b0f676c9d9d9d9d9d9dd23b3b3b3b69dad665eb2f571ccbd6b34cb5d4a9509606a54a84b0351bd4a84896070359c,0x1b7739cebd849cfb2ee84001ec0a881262a2004feed772ee89f1f76b997747e34]) (by decide +kernel)) (A (f6 n52d6_1 (Y n52h 312 512 [0x4862022aee10ece674c7ecef1d3a63c77ece9d3a74ece674c7efec843a6243a77a3a74e9d98d1de8ecf14462343bd05db46f1378f8f8f8f89d9df8daf1f1f1f1,0x1fbfbfb7fb62fec19b6358cb0e18fa6d8ed8bf7eaaa341a3f7f949bce2babad169aef3e03e0339cff004522248884210eebd843b31312544421095110ed7f1ff7,0x1a8a73a163dd2a2a673a667b9cdef7ce74bdd1ee83431f1a724f24908010940c55527a1892a2212444211521898fded8fdfdfdf7b0e008bed5fbfbef5ccfbfbfb,0x366c3bb4e5b30effea7b509606a5970960703818352a54a953a3a74e9dca626365cfb31fbb1e1d8898d930e9da5e8e9dca74ea17e8e9d3a75e734a665cf15e9,0x1a6d1838ee2ce94daf292b24ecee9a6969a4ee93ba69cb96cd95cc6745797ffb362525fce342463e26ae593d9f0ee972c1a38bcf4b67cb565b73ffaffebad63b,0x667745c6746749b8d32299d9dd33719db3048929384c02441c44d51327316dc0f13a1e1dd2cc90f003dc913b4e535dc674169c09491e36ec3bb561dd0d3469a,0x24b62dddb6cb97efeee185bb6ad0910789d1f0b75c43c00580910789ceb0b75c43c005834162dd0d058b76d5ac1e6696fc2dd5a4f6a76cc7ce9915347ebd933b,0x2073a76fdfe800001e26efc7ffc70586ec94422f30d301c0e0d60f139e7b90f004e26f1ac1e273cf7200780271378e83c4e79fa13878000117253bf9f0258b12,0x17b5e7676633def076923661b4dcafe4f72094915041d079d3b3cfd000002778a679f2878001da5e80ca74efdfda171d00000032f1d745a8440ee13075d2a343a,0xf5d6b75d74364e4e3f744fb4e9deb2bc5e97145d1de8c6044f7bc94fc376fb4e11a74ed3b1e76f3b2db1898bded79d9d98cf7b5e469d3b56c79dbcecb6c6262f,0x40a5eb2f5d7474ef5d37bb7aebaeaf79d7591eb6ebad60297acbd7474ef5d75d7d8f5d647aff]) (by decide +kernel)) (f6 n52d6_2 (Y n52h 312 512 [0x19ee400f004e1ef1ac1e29a46508a1441e002c075d65ebaebaea9b1e75d75f63d75d65eba65178ff5ac77aa53b94e9d3a74e9dca74ef5d757ccebac89dfbebad6,0xc65d7bebad6d6009724a3f4bcfba51f210842108e24d6d6a6e69a3e052b20450a2a49e4d34d26262f792a186edf6cc1ac1e273cf721e009c0b925cbc6b078a67,0x2adbf16976cb162bd6f15028feb6b115f5a5d35b5b5a5d35b5a5d2a2d6d6eba79d6a8aa2eba015f5a8feb6b6b51fd6d6b266b6b53adadadd7d8f5acf3ad717d6,0x1efdefdf25dc972f54cabe12da7daa79af94b16244bbedb2d09757bce8965cbf7f773ca115fd968b4ace5df2738fea38fec18fd68b4d7d79e7bbe65255ea5961c,0xe47ec91224b4244897725c97246ec9725eab9949122577c37648977b36607033cf3cfde79e7ebacb97979ee2f3f7ef7efcf3cf3cf392253cfd75972f2f3dc5e7,0x72e5ff37ac7fd7d8f4ff2f5d6538be5cabdbd8d6b1e2ef62e3972ad3aebefef2b56fbfbfbfbbce7dd13f94c4c7ed684bf57cce897cbf64b92f97efefeef19022,0x9d1cee53131377f662749f780ccb68c3137676f9dbee5f79cb8a23b11c0618ebabe3f6bc42fd75d2d3a7f97ae9fbf2b2f5d3fcaffaebfcd9732f57cceb2ff9,0x9bba952a7a48954c0e0703812437f8f8d5a8cde3e267d59a7559a74f0599a760b334e5db5e26378f8f89bc7c7c6aaaa54b5b1dfb3a75e4e9d3a77ece9d3b7fc,0x243376ed6b5a7676d6f8f8b5addbe171b967bdefc166218e7cba231cecec6631aff8d318d56a61cececc6319e65dc8d45d4a9517ed4c0929bd6b0b7f0152a54,0x5bd4a849be173d25cbe46a546f5091225c22244897725e92244895bb3b92a95175770381b56b6b44916071f58980f898ecefc4de3e3e3e2bb91318ececc6f1f1,0x2dea54a8dea372550912a953038125816f522e4d4a952a54256f52a5425815aea540829efd45d4a952a7b52f984b0381c0ad6b5aea545f724482bde12be48914,0xd4]) (by decide +kernel))))
  have e6 : 184 = n52d6.length:=by decide +kernel
  have f7:=S n52cfg (nx:=n52x6) q6 e6 rfl
  have q7 : L n52T 7 n52d7:=(A (A (f7 n52d7_0 (Y n52h 312 512 [0x24b0381c0d4a8ba8ba9e8ca9bdd47f52a12a981a981a877aa474e91f9d3a74ef477404ef474ef5d7539ceba9c61d3a3efaeb5b23a772e8e9d88bf3a77a3a745,0x1bf7cc398c606680630be6be67bfae9ef3a7679fae9ef319ef9def7b5e6c43df935e277cef0f786996b58c6368ee58dc7517cbd47f52a545e5c9a950954a939c,0xce1e2626357807a4e02bce00038da65ad631c638c630368c0f86b1ac7517537ba952a54a8b2b93509542581a951751751bd4246a542550954c0d4c0d41ccf35f,0x42a080832983b9a3a07a1881c2e34000793a06401d7ef7d25159400f00003a7814f4001405457b1e052bc0a4521c5c40bf957000a5000a001d0789cf3f400000,0x200780009c3c3c4c4c4dd03d270009e922a27afc0d0f7da2c093398fba1e27f77eefdd1b001e00015003c4c00049a134006407f3990a2bec00400003a0498e80,0x5eae8f23def7bc69c05fc27dfc18c0df5629cc5176e00017bb9fd3eeeee632734eee87b86b0789cf3dc8b9003c0138b90f0f1313137407f72001d0789cf3f427,0x7872d6b5aed5ad7bb9fddc6e7f3fa631f777755d6aaeeebae7f4e79faebbbbbba7e7f4fa7dabc1dd97709fa7e1dd977022af0f04576780f78a1ef0a8d2a455ef,0xaed557b575c99fdf7bcf5545bffdf6faed555f3d846fce11bfaaf55eaba97aaf55eabd56517eaea5d4b9d73aefaefaf12d6516b5af9fdcb5ad63adeb98c6b0b,0x679f1e4cf395a77e7d2755f99f5f7dd6ad6ad6af6a6b93aec5b52defbdcb55516d6d2eeabbefbfebb554ba115d2cba7b08d6e942852af6aaaaaaa2d516a976a,0xcf3bf2fccf3bf341c9f651b28b9395a72b4f3cf3dc2b15a72b4f40c2b15a72b2afcceacefcd1f159e62b44ca1e2b3fc568593766ecdd57579df99df99df99df9,0x82b6b000770328a7b800523007e000005ad6071e898c600000585803852300016b581c0e2631800001616073117cb1cc432d6b58e075cc63016d007c16b5adf9,0xf40840d690874e9898988488904448414936d80a40003fd80a7e7401010521ff4015b58001a010e9d31000d701f8029a7bf70080001fec053b3a008291487fd0,0x120a4014bcb761fec05433a008291487fd0056d600064020a5c400006c07e000820820a9082082a420826b42082082a494929db62129a484dbae894d3b13ad6d6,0xaed774bd2ea8a418c63117628bb75d7014f2efbad6d6ebbbbbbb87067b89cbb71ee6f837dc3b82a470ee010439b80020000100100012814d3f77ee814acfba00,0x1a69a69148a696b69da96ce87e769074e98989a9dbae880680d24254736252a8d6b75add108aaa420205484210954c548c9084218b905207e4207120e4213870,0x1d6eb5ba210842020213b9094b9452e520cb949dfb9084eebaa7a9ea69a5c0db6d6eb5baeee1c3bbb9bdd4bf70ed7e074e9898f76dd754929da9036db5bad6ea9,0x1d85349087ba9635bb529d14a7761972eba1d21d218989b6eeba2004eea48bbefdf5bad6ebb9ff70ee017777777eee1d48ce1d97977dfbbb6eba2004a76a7bf7,0x1e95e95ebad6eb5bad6eb5ba7efdfaa404a560a45215e82bac1ff432e81010534a205523a1d07e03f036ebada9a76d8842524a76db5bad6eb6a6e54f36546d4cc,0x6925352ca758adac56d6d6d62b6b1358adad4aafc8575855308094bc148a43f7efd5d5f588bd82b10520a2056a415b586b1580d70a80af5d115ebaa494d3729,0xd3e3e34d3b6cd6d349d9dfb4b76e00410417041752e4e09f85c1044a5c2204104105e909af7752fdb6c3a99839bcfef7a631f7755db55dddcfceb6b11f9d6d6,0x1002d6b0381c4c630000000b0b14d3c3870013e9f4f80401b800214cc000db6681e8c60708150a696e0008700004fa7d3e07a0420001054ec1054d3b527676bb,0x473beb58c63af55cc63585b405f05ad6b18e77d6b18c75eab98c6b0b680be0b5ad739f5d533ce73cfd7539df9ce6d9be7b4e627379139e4d989e73cc4e600007,0x199890686208419a3b94991329dcaf7bdf972e57bdef7bfae9f972c47ae877e57bf7bf2bf2bf2bf2bc3de1fe578c6d5d37d6b18c75eab98c6b0b680be0b5ad63,0xce49bdb3a5b95ef7f5d3df967cb97ae9ef1def7e57bf7bf2bf2bf2cafcafcaf0f78fb213efbf7210a2884210842754ba265cb393ae872324fbfbca643b7bc3a4,0xf18dd72f7bf5b59ef25ccf3dc91ef7bc8f9df72f7be6fde64f7781ef5723c5cbee5e1ef13bdefeba7bc93cf3f5d4ef7befbdef6677bc3defd666ab03de03de07,0x87bf26bc4ef9de1ef1eaeab84bf7efad6b58e3f57318d616d017c16b5ad6f5ad6b7bdf7d6b856b587ad7ddc0b585af97abdeff7d23fd7bdf318e7cf6f54ff6a,0x17adef7df5ad6b1c3d7318d616d017c16b5adefeba7bc93cf3f5d3def7df7bdf3bde1ef9bdb379]) (by decide +kernel)) (f7 n52d7_1 (Y n52h 312 512 [0xce27d85fbe11d56ba22d0ee017a81c71fd08810438e38e41fb871e73ee1fd1c72109d33d132e524f3cfd74420e38e3909dcf047cdad986f4da460ea724e40420,0xdfbf7f5f4636b4a6b56b518d6b618df3d5f318e7cd6f559a6b5718ddb4ed6b7a67a6e5cbf7f67b9e79e7ebada7bf7e7b96b5f3d9f37b67a9c1f6dc9bf6279e7,0x98cd30c63d6aab5f4636b75bf7fdbfad5b36bf7ef94d6ad6a18c7f751f518f50d6817f5155fd6ab57cc66b6fdf9ef846fdfbf7cc61efda1e931af86b40bf7c5f,0x54d77ee35de731220f139e62ae21e0001c4159f9037b97203c4c4c29a01cc95449a03558c6d5f2e7be516b5ac631d7aae631ac2da02f82d6b58c6318fd6b463,0x20521c5c40bf957000173c783a74c4002940cf801c7bf72393df97e5fbf71aefdf2e5e5fbaaaf738bf7effffefd69de7579fbf77fb779f9393f7dbbf71a6db77,0x16b69d9f59c7d2f6becb967d6b2cbbe23b3f67efa5a56967967bdf2f88bdfb5311a696b692d4b8d2fa697e591367bdf57c7b6cbd6300a400065161c15dc7814af,0xaa354b8abd34d34d348a4534d3b4c6b69a53a153b483a74c4c4d4962c48956f3631fdb61116defbefb67267db7b6edc20b7b31fd9ab3696d3b5972d5bcb2e5a9,0x2ad2558b2b3963c577155c6fe555771546b2e5ca32865132895f1f555f1fa5e80bd2a0aeb739d78fcf3f8fecf3aebc7ef8a2abb6d969572be5edcb4b95af6b40,0xd29d1b8c3b111d74d69d3bd746140a5e7f7388b9ffef5df752f5dfff77ffffff0e1dcfeeeeeee1d4bc3ae9fdcbbebaee79ee02955cafcaf955efde53f7d7329,0x1a72e5cb96972b695b969696d2b7296cb4b969cb4e5a69a588e57e5afe5831fb6d972e5a72d2dcb64ccad57715771b2f65ed185597542a0ab16128a2365ecb911,0x1a44593fa48578b242f635c7992aaf6052b72b5fe56c469b26372d2c45b95c4b5a71c72966b4b52d6d3969b1e65a55695b4ada5a69abe35b11a5c4b5366c71,0xe5146b295a8fbe8f959e56a6cb94d6b1f4d9b28fbd5e7b856bf9572b3e8fd1f7d37f2af4aa1511978cbbc2af5ec52290e2e2e2565ec70717b0aeae4a57b1bfc,0x1ff368c2b2d6f3fce5b4e65ff367c7eaf7f2aeff2943594e2e717ca35957b7b1ac60d3d8ad3f49caaeb4ca5652b2f3b0a5ef2e55757cbfe57bcbcccff3957bd7,0x2d6d931bfed6fbedaf3d2de1c6fad6b5adf7dfff5b60cb560c7efadf5f91ad6d7f08f7936922eb5b5a318e3b8b8b8bfcaaf95fbf7f972e57f95fff957ff2565,0x94deed59bdbff7d7fbd92f6d79e92dec912deed19cb98f98f98ffa71bef753d79537b6e4ab5929224dea546fcbef781decc7f02df5ad7ed6b5beb4ecedadf1f1,0x16e3186d36ec234716cc0009179176e16070d1cc63000002c5105bdf4445efa4bdb5e7a4bddbd9fdf76dbdf7fffed39b7ffffffbee2f7df5bb7f7d6fb7beff94,0x6ae4b7a8dee39ed4e5dbef7cbb7c8f2f916edc956b6f52a3725a8dea626edf972449be05be470236e318c63698631b4d55571c6f53f8db8c6d698cd6e2db96fc,0x3378543c4e7f8addc90f130000583f22e43c3c4c6b81e9e8009cc8d3a76af8f3b79d96d8c4c5af7bcececc67bdfb2ad7bdef7bde72d7bdef7946f537ba8ddbb7,0x12db1898cfbbbbb6e9f9fd3e391dd97709f8b70eecbb8162db61c924498076d86b6dab19b7dfdaaaecaedb5ab4fd69b4eaf3edb6d3cfb71f36efb6db6bedb0d36,0x1bae0bb600413000177c4cb8fb179c04194c1dcd1d03d0c40e171a0000a40930e200a4006c1dc803b31f0e66ab598d6398e6318c0e6303e1ac750e6fe6f3ce9d,0x4c63b3b3348435a318c631d31d319406739de30931a4d8ffdf1cf0194f8edf30ef718f0d0c7ba7dddddc38752e24f9c7b9be3adf71dee6fbbeece73ba6126997,0x1032990eeba1d24d51a2188d0c48a90102ba108421084c0e2a425221192133443b910875c4841df2421ad4e7f66a5cc63a74d78c2789992789976d18c574c4c4,0x123242106c954eccee4acca7e50a4bf149bee0d3d1531e17546862a8d7dfdfd8fb0addb155555726fa3b97591da51743a1e3fb5c9e7ebabe298bd2213ec97acfb,0x9892fd87b31fbd743b4becee474ee474ee443b910e989d313a43a43a052fdc4501e3bc772e9da9ce97b463c636ad70e1dddddddc779e78ef5d752f3eebaee019,0x8e164ba022f6381840aeaf485932e806816481ae150193bf675ffdfd93bfde5977fb3d98e030f6626274e9890c7b98fd92fb9f6caac9d64eb24232425d3087b,0xaf7f7cdc6adf6aeaff634d7fb15ab7d95895110ac569b2495a646499dfb2a298d281856e171a1589510d0931a0d26a854607080977c0acc2b31e9e9e92e80a2,0x468ffecae5fedffd8d3edf8d0a7e57dfdb00fdbffbfb6011a6033ec697fc7e34e171a3ffb286bec6b971abae0d0d3ec6bec68b46adf6345a7dfd95f657dfdb56,0x23e18c7c31eb48c6d18ef78d318d56a31ac638f218c6368c663789bc7c4d78cf1f1f1f15db46f13789d9df8f8f8da378f8f8f8f8d2f1f1f1f1f1f1f4f4f47e34,0x19ce6734ce739ce6f7be739be73ca6faaad54e4ebaebdf59f5d76db5d6d5ac066d6ad5ad7557d75d750b5d75db5d6d0f5a463e18c63be6777755a8f51c790c63,0x25b9d3079117cef7bf51939294e7dba00574939ce6734ce739e1b27334e73e327349ce739cdef7cc6537ce737d34a736b270594a99e0f2731e739e131ac99e53,0xcf3ec34db6db8d9b6d3abcfb6dcbecaecf9be64a8ab58fa5ef254541ce74a89fcf248f9e131f323cb3df97dcbe73913f7581ef5723c544fb9787bc32f334959c,0x84105384dc2c410508efc36558848d635be669ce64b530829ce739cd7739be739be732c58912efb6db6dce9b6d5bcff3b6db7dfde1739d397c165ab4b49e7db6,0x11e1f1a631aaab119ad5318e158c638fd18c606d181f0e0ac63c550c7555a85e85aea17bb5ad75c5aea16bb6bada2c11224104dc209bec16c9f093fc220820b6,0xae6358c71fa318c0da303e1c158c78aa18e768a4b766d731b2f24eb4eb4b6cd9cc4c55698c595989daf6f77b5bae1adc9ad1e93b5aae59ad0d7e16318c7e8da6,0x21a369f269ccf72190a8d05465736034d93dcce631581e2611c5e388190c01e2600000ca60447f8d3607cbc4c4c640045503488d0002c619718da3334d56a3,0x19e271f3a59a696e9933b99d9ef1d8e34cf278ab339ce6774a6774ce73cbe1ee6cce67733b6e99ce739e270338dc5464b32d9a7c]) (by decide +kernel))) (A (f7 n52d7_2 (Y n52h 312 512 [0x46b179dfbce6150f13a1e2a6648542a15780f1313002a1f91721e2626348807b54013981a0f139de0d199200d00f1300012684d07e45c8789898d2207a2a00,0x3c1292dc630dd6dc6ba2aaafa4be93f771b982cc760d0d7dd1a5ec6aeb834a89a9342695fba34af7eea8d72e9f4fbf5a63327579c6969b4f3ecaaa34db61a691,0x1c1e64f13e1514acfba151e3eaddb15134ac9a544d2a34aabdfbec360aaaae43151a9e47079d2c9d9dd339d34a7e3e339d211674a66dce67733ba6739ce791c,0x36ee4d09ab76f91489f393426a62cc99148a4d0b7632b81555f3131f7272980f67b3d81cfeee9ce60705cf4ff04112f77737eee7f777701dcac97be73fbb92c,0x5c46c33781e1e2626003d96033b87b036138787898986c0f49c057b9000913e44fb773cb64f098f9e5f24539152f0788a441ebd8f11104eef83c454813544c,0x4000044b75740ee0dc2c0e1e2631800082b031510399e7f4c2399c5dedb9be1cfe1d3e6c7737dc5b9bed7bab9cfe7f4c63eee2957756ee69d5770643c4cf798c,0x67015ee400367f77b66d9be6d9b699819687d28a5689d20cb46c7b2d9ec3d96796eef9b5b30e2d6b88d866b03c3c4c4c36d83d9619cc3d80c8789f0e1c3870e,0x43c098006872e46c065380f0f131319a03d27015ee40007a3b801efadc085600e1e2631800082b0315100770f13efdfb80270f0001b00cce03c3c4c4c69700f4,0x37236138787898986c0f49c057b90009bc37131dc0700ddb8e6e041580387898c600020ac0c544006e99fc0d9ee55da734f733783740f133743743740068327,0x339ce7e2267e269ce63727349ce739e93399762df37b269cb55ee9e0992d01078e1dc000821cdc2c0e1e2631800082b0315100321e267bfbae204e1f30001a2c,0x2bbdb74fc39fc3a7cd8ee6fb84fd73daf75b39fcfe98c7ddc52aeeaddcd3aaee1887b99e13d263e6bb64c6bc64fc67e2111d1757699cfc67e2dd339ce7d4c55b,0x1e5af9f3eeeea3b7268f72c43dc38cec418c31ae88e6febfcfe98a2dfe1d3f3f9fc3a7d9a1dd97709fae7b97d9c5f3f863eeea3264d1ee18cbb8733cfe984474,0xedb3fc3e9452904db07348ff08aba446bfdffffef9aa353085db6d0b8ff0a87cbc36f13130d8190011546915475fe7f4c516ff0e9f873fa7d3e6c7737dc27eb9,0x1beeeebdc5de2edc2c7a16174418dc383de6d7bb8a8c606fab4c9ff78be1e0dc3870e1c380003607fffdf03b800b03801b00003fdffefff99ccce5f36ffe7fed8,0x350808be1e27c3870e1c38001b02e2ef17be0770f42c3c3c4c4c00014581f6344017c70e1dd7dddd76e16005d117c70e1dd7dddd76e16005d117c5fe1c3870,0xd620377ffefdfbfff7ef98d7e9cbd0e9bca32b7d0eb28ffcb96fc46f9cdfbf7efdffb1bf7f5bad6eb237ffef8415f9efd62f79bfdefd267731bb1bf5f067b91c,0x8e1cfe9f4c7776970777ef7f89dc4e5af87eeecbb872c77016afdf2280df31afdf31afe56befa1d37f63efaebee95fa57ed7dfddfbf7efdfd6eb5bac8dfbf3df,0x1b2e5b8d965cb3cb32fa5ada42176b50b8d86a303c3c521a1b00502cb961bacb2e2718a89ec29d1176b67b92324a2d1e3dafc9a2b445d57980f933aff3fa7c4e,0x4713a419a427cf6e2a68693e3f7ee3cdc46a610bf7ee85c27c2a1f23865e26261b03200f6e214d2a367b2f6d2da5ecd2cb5ed888dbe343e9452b43694445a36,0x43e9452e514e681b1a4652a72a7cafcb95f4cf734842f3ce85c15946ab270f0f148a43600a01d9338dde5c84f8e9f1d3f3a53a43cd9ef34fd230329f03d28a5,0x5a5b62cd6ce6263b6b3150d0f798c5b798d9b66f9b6736814b696cde4e8c8eb4668e83a0b6d36b66626339cc4c0069ce7997cafcafdf9699f2bf2e57e5a50565,0x16b6662633989b331313069ce7b4e79be73989ce74aaf7cdb98ca6d139aa3539ee66ad339cc4c4e63ce736ced9be6d7ced7bdefd9b95adcd1d191d68bde1d69d,0x215d1e38ef7b66d989b6736be7dcbb6aedb36ce86ceb45f30ef1de2db4dad99898ce626ccc4fa7c69ce6d9b66f9b6736be6052da5b36ce8c8eb4668e83a0b6d3,0x16eba1d6aa75ad2db166b672cd69631319cd96b21ad0d55ed9016bcc62cabe96cf9de03def6bdf355ed99295771e1e1f9f78a57b41290bc9e3e3e7b97d2200f0f,0x23bdef9f613bdef7eb71f36cc8abe5e47bdedbc64f6822aa8d4ef7fa3e7577dcbd523def0f038ef7b676ec26d7b766ecf5a4b5ef7ecd7cc45ad6b73474529d68,0x33252afe3c8f7bed98f193da094a45e45df3dcbe911ef78781c77bdf3ecf9de03f27cf638f6cc862f5ec787878af14af68218b98b98bbe7b9798b91ef01e1e07,0x6fcf72dee797bed74ebba5daaf4db3b75d93bfefadc6e5b2c3369b9e3f3d8f2fb8581255cde64f1edeedeed252b065b71bc8c7cfb4e77bdef7ec31ed7be6fded,0x19e7579e79e79faeb613802fdf9ee40eef9dfddf3bdb36cfbce79b6919d0cba689e9d9d067a9c65cb4a79fd279d5e79e79cf73cfc9c9e79faeb6138ee271dfbdf,0xbe77bded9b67f7676b7d0cba68a86743a1e3f3de7279fd279d5e79e79e7ebad84e00bf7e7b90367cef7bdb36cdad149d9bafd0cba68a7e743a161c9fefee7f4,0x1d84ef7bdb36cda2f4297a68eba7ccf7ac9e79e79e79c6a79fae99138567bf7e7b9eed84ef7bdb36cdadf41be9a3aebfe7399e79e79e79faeb6138bf7e7b9036,0x904e90669139ee7e564f3be7b97ce7b998719e7711dc4e19787b226261b6c1ee71bdcb91d4bfb9fd39bfb871b1e1d75cf3a767ee9e79faeb2ee1dc3bbbbb9ef,0xbfc7c5ef7bcc67be6329e77be77f3ce798a4ecb2945d0e875d58b271499e79ea933cfd7538d064e27d8c072597efcf73ddf3bfbce79be7de73d27033387d28a5,0xeba3556b7654b0d2a59e59692f2cd69622ad6aa4d9eabdef97bd57aaabdb202f7cbe48a967aaabe73d9ef02b5ef7bdf4bb4e9d6dfe2ff17bce5ed2db1898b5ef,0x767ad25edd9bb3d692d7b6a38455a47be5f2f922ad55ed]) (by decide +kernel)) (A (f7 n52d7_3 (Y n52h 312 512 [0x7ee234d2d311a4eaa769a4e9da6cb98d3bfcb2e62dd9af7ed6b5bb35afd8635edefae875a75bb34e9db26656b5a58b72f362c6262f7edb2c6b7be270c62dbec,0x72e52644c88e2e24e063893ee234bf67623f7b8c3bf676969a53b49dfb3bf676969a53b4d2d29dfbb2e63cccb2e62e2634a626285ce9d42e626274e98fdd3b3c,0xed3222bdf5adc1cd6eb2d5732d2e5cb972e5cb4b4b972e5965c8996972932265a5ca4cae2e3cdc71ca4a5cb950b90997291c5c5c5c72936b995f24cb4b9484,0xbfcb997a5cbd52f4ff2e1f32f5b8ceb2e588f5d4472c472e588f485fae90bf4574575cec297bebad6eb5bad6eb5ba79cbd0bd652b2f5b9ceb2be72e55ee2373c,0x7acbacbedfe5f7d65d65f7f79654bef2e90bf5d217ebaf4e8aebad6eb5bad6eb5ba79fbeb2ebefefaebee952a54b2fbfbcbd3ad6e166b754b4bd14552e5ea97a,0x6e459b28fd347e9bf6544491128d80937322b904991024824d44e2092ac895122cee48848a797c914def4b252c92c5b22baa5fbea97afbfba5d754becacb2fb,0x6e4145ac15f5ae46b6b5972e5926e6e6e6e6e6e67aa4cf737372adcaa2e7439720c06e7c9996cac6b19e77e6e6e5f99cea2df63def9be752c915caf747c2bd1f,0x5e5e5e55d5d5defb97e6e5f72fa8a7733b95ef582beb5c8d6d6a3f73515cdcdcdcdccf3dcdcab72a8b9d165c89148ab1ac679e73913ee5f72fcdccee66c93bec,0xbf5a3fe2e3f5a6172e19c4ce1e2d1fbf7eaeb457b3e3f7eaefd5eff8fdfabbf5a7a2d1fad168fd68fd68fd68fd68fd68b4575a2d168fdfbf7eb4555555555555,0x1d7d72c5b69e75a6d3cfb6ddc96dcbcd896db6db77db6049db69d7bfbd95fee7dad39976cbb6033ef6fbdb89827246b6576db3d9b6633be3b36e5ed5a5a3f7eb4,0xcf3bf7efc93f253927e3424c0234e5e121a129ce12289122894e4aa93392b4672e512e5c93009228912117244b3f9c5c7f3c9c99df88bf2e22f8dc1a122434d7,0xb8988e8e262e2634a7694eb898d298e531313a74c7ee759cfcfb569694ed29d5ee9696972e5c7e52c451fc9d3b1188b898b88e8e2633fa1224fe7e5c912e463f,0x2b5f1b8dc063e1dc0635d1a2be371863ee5db465af8dc6e031f0ee031ae8d15d29dab67dd29d79fbfbcb97ee969729d88fdf430efdd2c44ed29da5cb4b11a5fb,0x231f7751a3c387bb57f778e6398e639b79bcfe6f4c63ed4f757470f753eaef55431d5d536a371b8dc6e98c7cdf7733d571aae371b8dc6e18e7dddcbb68d57546,0x117bfbfeaeddb75fbeaab3998c6378f8f4b0de3e2635a31b49865d5d3776974cba6f17f3789b23ff91c37a676238c631ce7d2c7cc51784f73fa7dddd9a2d66ee,0x5e3e1cfbbbad55d55ab50f770fb9bf773fbba669cde67684f8cfc673b4f9cd77e3e36a76ad4e739e467e3e2bb9f77bebdf398bd3cc367533bbbb345745d5cd05,0x399caaad734d6b775d75d75f6a6bd8cd6a6baebafbaedaebb7bb6bb6beb6bdb5adab5b0f518db746318f518c7d7c1bc7e8dad6d5576335a866198c63378cfee,0x2b82bea38a8f2ca1429ee69ed6eebefbaeb9a6b9a36eebab9c9d75d7dd734db34dab775db6d76f7defb6baed6b34b55bbadab5adaf7dffb5aeb6bcb96b6b59ec,0x2678c6b5bfba7dc10546880be1f9fd318f87705ae0afa8e2a3cb9bd6be9f76ba81af87e7f4c63e1dc16b82bea38a8f2d61639fddefa00857dc3f3fa631f0ee0b,0xb7a631f2ca2db756ba2ba2ba8635d15d15996be371ba631f37ddccf2e8d158d6378c7318f9635ae11f774e7e3e26798dd2c7f8f899e65db467bcc631bc5fc7f1,0x474d75d232577fd7574c65d2cd6ae9ad1ad1bfcdfe6318cd99a665b32e99746bf46378c631ac7e8da31f2c635ad7dac5acc31f19baad6f1ac731cc736ad7cfe,0x34bc8e61c838e1a0703878f91c88f7eb11cd7cd49a930f7cc61cc66830334c0c0c669976d2e98d7ed7fffda35a35a37f99b6ecdb4d6ffdacf76b26332db4115d,0x690d680baba0770d2e000370b0381c4c63000003605fbe17441ad18cf26318d91318ddbc30e6c899ad698c6318cd32eae9bbb4ba3dfc88f7c7318c3f6f073187,0x4c637431a631aaa8ddeb501d4bf7752bb5d80fee0df06fcfeeeffeffffb44ff21a93526a4d4b434343434185a1681010181832d8b4115df2e045748bbfe4a4c6,0x11dc16bee5af5d68ae8af82c70e1c3180000be00017ef85d113372d63871b86303b82d7c618fb863bf7e8ae8ae8d11ea31bc8c631ea318fb9831c7e8dad69863,0x169dbfb4edbddbef8f8b5ad6e473b962de7cd8b53e3e2df169d9db7c7c4efc4efc7c7c5be3e3e3e3e3e25b6eed18c63f363718c76e333c7688bf2c639fc3f0c73,0xcc6300000001042085e214400b0d02158038f44c63007000003df4410bc42880161a070ac01c7a2631803538000001aea2085e214436968efdad6b4269d9decd,0x85d11c163870e18c0be0000013ce174435bb5b91a767646b5a39dbf8e7631b5be3e2d6bde5b60b1c342c0e1a2631803578000000d813ce174405809a1607010,0x238c7c3181f7755ad431ac6b1cc7e8c758c6368c606de18c34d56b50c6b1ac731cc7358c7318e63181f70c63873355ad431ae6fe0b1c3870c60344c0c00009e7,0x11ac6dc7318e3d47a8f44431c636b5a31868c6d9cc7c31c231202330c63334d56b50c6ba863ab96b1c63879cc798f873e1c387eee9f727d3f457456358db8de3,0xf8b0730e1a387c071c83b76f45745616b6ed1fa3b76e3039b5bf873d6b40c70e14b22ddbfa71bed28ae8ac636e318e36e3f460d772c1b718c6b6e31b4636996b,0x8d63ef62de7d5110e0f831bd6cbfd4cab172d6381f0e3e1ce73f1e0f3e1c3bb87eec8e468ae8af96b1c0c71c7c39987]) (by decide +kernel)) (f7 n52d7_4 (G 603 n52g (Y n52j 312 1024 [0x183b80dfb32a466ec766f5d7366cdd6040a406fdc3497b5f1576f8377619e2adb6eea9e1cd9b37e2e6eb1e6fd83dc34979e0b5d95efbb37e0ea9c184de980d9b,0x152cc397fc72dc75aad9aa70c6debe3758102901bf552a9125505b6e161abae73d9f156dbf5b4e11b366deae366c7bb3d83d995357bb37dd853d3366cd929bac0,0x3e85fc99e54b32b379ac55c47c42437dc1df01ba87b1e0eadd9e837366dd3ea7d5337a4d9b1f86f60f70d25dbed766fbb0a7a66cd9b7b38de1842a4de7df3e54,0xfaaebfd56a0d5f3af562caf7af55111c2511cf5ccc4fdbcb91b96b8ab9db81747cfbe4cf239f239d3ebb88cc17f7ccff9f23e61fe5ff7ffca955fb0708b9079,0x1b5afdbcb9eb959c8dcb5c55cedcf47f9a58f774c8f9ad37be67fcf91f30ff3bfe54aafd9ede45c47dcfecc8cc8cd9899bdb63b51f75f1dbaff6d994bdabdabaf,0x6d994b095f2af9b3b5573cb9f67bf87b932333dbd1fede5ef2f797b63b47db3297d5bba3b6b74aaf6abafcaf977395adeaaf1f7aab61ddabdbb7ca8fb5ab96b5,0xad776fac615e605f5d902cd91e8185703b81025f676766f172bed98694b61ab3515b6ac9870a10991f3dfe7cd69bd92d4a1a995f21aed5711987cde7cf91f30f,0x8b6edcab2592cbc99f820b6c5b62d41b84da25ae1388a22c97edc9fc1069288341c6db1a3610d1a0f081c6883441bef4ad96bb8edf1389b66c3fbaedbbc6113,0xca638b45a5ac5848b0916f13e66d2891caed60d47e99ac1c58494ca62cb0622c1891c06f94ca446966729c9efc0ef96f96f96dbb5c26d54fbc59796af8b6d7ed,0xd0c68ddcdbf2dfe5e1b9f9f1e9303d5d0248fcf26f6f21fe4e3778a184f78a7e5394f729efa5cb9793ba5fb94ca7b94aa9d189296967b27b231238b4a581e8c4,0x293e3cfde24dbc4e33e09ed8fce3f3c989dc5e09f4a7db822dc4f371cade7249b6f3f5bdcde2f0923f9a3e7cdcfee748fb748f6f525b1f78bc389c4653e86e2,0x2922d2772f6dcd2314893cd49dc9b1e923d247a4f35279bb91f4349a18d1bb9f3ca789e4fcbc373e3cd8fce3d4ce3fc87f909d9eef02853f25794c68df3d136f,0x1cf3e3f3c0f67419c7f9672068dbfcb38f059d11e40edfa541f9e9ad67206b5f644dcfcf8fa481ebe82907a2a223f9aa23e43fcbc47cebe54dccef3af5ea92f6,0x1a41ef7f3dddcdd2f6c47d23d9c4b573cdc92b7f24bda8773a1b91d73fb226e7c79b1e88f473d222f6f23488e7f21fe5e23e3a3c8f5f2948d3ea8f9d7273cf9b,0x7abc53374d436a0193a778a6a1a9b9dcc78bb965363a629c193373e3cd8ff25081a23d11fe59c7a96d4b6064e9b9bd6c08102097b736f0f69f363f9af6ecb8f,0xd2736f1c0e939bcd814a449e6a4d224bb5d4943e6caa4a1d0e91268624373f00b50d9c9850d8b5059bbc311ca40f5f40a5e24ef1d1be9436a365fa93476df4e2,0xa9cd7bf9eee534a8507a74a893cddce94928349e6ee56be5125e7eb743e6d0e550f4d0dd8ea1f342a7d0c3803430e14a1b97c1c50d2438a1f360e6c1490520f,0xe9e6941cfd27371a49fa4d3493e953d71e])) (by decide +kernel)))))
  have e7 : 291 = n52d7.length:=by decide +kernel
  have f8:=S n52cfg (nx:=n52x7) q7 e7 rfl
  have q8 : L n52T 8 n52d8:=(A (f8 n52d8_0 (Y n52h 312 1024 [0x5b90f26bf8db33f8e1fc336382bc43c4b8231ae90c647e318c6b19d24650da3cd0c70c6138c698c658c6b5ad39c5af218f258e33c1891bf18da330cc358d63,0x4c330d6358f55ac71ac7a8ee9225fc63b56bd47234768c6d7ad661cc398c31993bc799e9e619700570056ba2ba2ba8635d15d15d15d158912b7f7f1c917f1fc9,0x8789898000b112c0311510050f0f13130f203f01577401ad7009401ad3ac1891bf8c718c6358ec5c6d18da618ccd32c635ad69ee2d708c625636e32446368da3,0x2262605144d93385172e42aacef4e3d90cbd3fc194cd88787279014514163e9364ceae1345751327f40fdf817c3c4f870e1c3870000a00a2df03b80af215580f,0x5e43f7e10306c44bc4185f118897043f7cef7f39e6f9a87939ca054e1ea06028826a0e02a913953953cef9ee5f39ee6616c99e75b243f55fab3bf0a463c3d42c,0x3057897897056f2b5bde56b9be6a3e4e70b0f04131487fc16fc28d9c3851c381400142c558ab5d15d15d15d1585d1017440aaadfdf0885efe20cf343e4ce0879,0x1096b1c25ae63cffe612d7c3f13a7d3f72d63f0fc3f4fa6a4e7770bcb1562ad7457457457457457457457456db6b79791e0cdfd716e4e0ae29cec97973fac57fe,0xd4bbf17edd5d2ddbaba4bac01ab69a92d50608450a55b42de957a16c326a77577b76ada2ebbb5224ed36815452aaaaaaa2d516a976a5da90c9aa0d4864d506a,0x84574b04576124a1429541a8a5506a2957b555555516a8b54bb52ed5a8416b56b56a520c1295410b5d8b6a16d0a16f8b845aaa8b6abb6b5edd0977689f0976a,0xfb56d35246ad4a6d2a29541f4a4183aec5b5f42c52a2951ecb1629efa7bee58f75547b2daaedad54dc28115d29514a8528eeae847ffd29eae84576a08d4ba7b,0x2382c70e1c381400282ca594b5d15d15d15d1585d10174432cadfbf1e0d2fe3e4d30414fe1b0fe220c0d882bc4312e0829529984894d4a5429294d75f7dd60c1,0xea152aae054908aa6108426db6cb5929a76202100ee0ba3456d68e420fb0c64d7533de6a89b54fc64124024847f18b79212d6fc7096b087a7b8e10581c105229,0x34dfac6f8a1ff15b9f82515e42b7c942c7840455f052290fdf8b115f0622ac40aadf2361b20a7340aa436fc141f815b143bb7c5f7741286c0a2bf0094929d5ad,0x959f9453f7ebd9453f29f9b128a7e5162fdfbf2c5fbf14529f94f37ef91e6fdfa494ab394bfe140bcfc2b19c2857b3851a03c2857338517c5be2dfbe4bf58df,0x7bb9bee29dafcffb9be0df73ff07e514fdf9453f55334055fcd017e53f29fbf2b3f2b3f2b3f2b3f29f94b0614fd5ac54b15dc55b340553c56f3405c7df95961c,0x40ee0cb3ddf850885f90522904a2102b2fc0000ee3b822ec2eee0b89cf648e1c45633bbb85149db2d7c053cbbe0ffbb957c1ddcba3456cf0fc4e9f2efbbb946c,0xf766861f8fb5f84c63eeeeeeeabb6a9f84104fc20a928255702a564cee112b210642250fdf8548a470e1c3870e0abe00b3e00114fca7e105dfb854bf2b523bf7,0xf02777702057b3bbbbbf7a2ba2befcffba1e10f72a19c07ef7a7cbbeeeeeeeefddfb96ba7a9ea69a5c0d7bba97ee1c3bb85215cceeeedb6a2ba2b6f3fa97ed7,0x2458b36e1c2ec176bba5e9757f3656736db6da8ae8adad7fb6d08c423d951cd86defbdf6174190627626ba9947cd8d562daae5ac8013ba922efdeee7fdc3965c,0x11c9e8eb6e11ef27be84b585efa27d13e8e38ef78eba3457efaffdf7d27b4827a0770f49e91ffbeecb5ed4d3b6c42129253ab5babfda713acd9b0da95933bd24,0x217a909af7ee427d93f64908b76108421450a11174964087f7d1e721083bde3ae8d15b24d75ca920da5c19290d681dc2a262ab343f7222f227afe35fbefbe93d,0x22907145bf7c8f790509eb5d316f78ef78e25ea2278e3bdf7bab7d1a49a2f5b6f7be6f74f26e9607bd523c0a1ea4e73ddbce78a1eeebf5dee2e07be5eb55ef7f,0x1148764cef5cb2e5ecb33bf7efcbba778f78b3be4f7830a5bf0993cac8a214ff49d5deaf3fa3dc4c7aaf55e9fe3e8c97bdf7efbde429e4791ef7bde4790ee48ef,0x6feb8faf7ddd1f32ecf76677efef3cfddfdfbbe728854e47adb84288f9d6ec21539272a72a79df3dcbee67b99c9764cf3dd9242bbbd71c9def7bdf49eb863c5,0x90721079c9392f8f7c71c71c714714728525f16f8b7ef8f7eb11eb1bf58df25f9ef8f7ef8edb77de5e47cbfd3cc1e18cffc8728990f910a1db1c51c51db1ddd,0x11dc3d27a4f471c77ad638e38e3bc778ef1de3ad638ef1d6bf7da2ba2bf471c798fecf87f79b1c71dff9628ebf47f47a325b4fb77de474fdfbe9f1ffffc79efdf,0x57efbaeb07df7d7f1ac1c912bf5adee6fff4d5488bdabdf7df56b1c7096b087f7d1e7f67f56b5bf08f791e3bc7f7da2ba2bf7d7fefbe93da5fc8bf5fc2f2f7d,0x2f7bc7123be97145a2ba2b6def7ebbdefe35c5f837ebbd7af378e40c1be7cf6f1bb8d53f155afbeea12d610fefa3ad638eb5cfefa4211e3bc77bfbfffbed15d1,0x8feb5bdcdffe9aac5ed4f5ac7f471c71c71def1c7f477bc71c71c71c778fefb457457e8ef238e38f31fd9f0fef0fdc3fa3fa3eaf7bdeb5843bde3bde38f3bde4,0x15b0bc22ae1147f57eafd5fab1d63ad6b5ac25ac2d7df75f7df7d1c71fd1c4cfefa4f7b908b9e7af1de2fa3fffaf7f7fff7da2ba2bf7d5b1f7dd75f5fc638c4c1,0x1f68ae8afb89471c71c71e63fb3e1fde1fb87f47f478610825ac21fdf47096b087f7d1e724e47ad638e38e3bc778ecbc77b63ad6b5d15d15d15d15d15d15d15d1,0xae8ae18564a3c2b84715707d4fb171767b05713e7b92f2f550c5928e2ac51db5c15e25e25c15c3ef42be1c71c71c7f7d1c7f7d20fefa3f72f3838e38e38e41fd,0x46275d756b7635ad4d562d6a87d5c2b1fd5afd1fdf4767d5b2bf47f7d1e724e417d58ab1d79c1c71c51c48e28ebc610720a3ac558ab5d15d15d15d15d15d15d1,0xc439ab6b82bc4bc4b82b8751c2b1ebafbafa3d57fcd47aebaebeead6cfaebb7bb6bb2f99adad755fb35bf6bdb5aed68a6b56b5515d158c64baebafbafbabf8f5,0xad7afffbedfb5aeb7d7bc5eb2fcebee5f5a99848945922b28ba2ba2ba2ba2ba2ba2ba2ba2b861592eb0ae1d455c1d5fd648eb0571366b92f2d551c5b7aa978b,0x40ee1e8543e5e21781313000050a01a45a9200af203af8ea600f13130a2e011f01577401ad701fc08755c2bd491d5762ebd75f7512ceab657acfefbde7d75db5,0x865f2f65ec898986db07b710c0e2a0a7ecf7643e98f7633dd90cb2fca6c8a53c83bf8cb20b1f465c5909a2bb2e2c823ec89cc321e27c3870e1c38001b0151a71,0x2dda9134c1a5ad834bf89a691349cd3496a4a539644eefeefef3a53a4f9b3de7dd52c0cf70fa514a413a419a4773db8b05835ddfdfbbe6e23530e3dfbb88ee15,0x1775c438b61b0d81456c06d2da5b4b696b5ad5dd2bba696b69613291cd2d3969cd3b6d0b30b9b42d4b5b4d2d6d34965dd22766ecfdb0c2d6e4dc9ada5a4696696,0xd28a5e6c4479b073cd8ff08b8e911aff7ffffbe9711aa5b0e3c11e711fe150dbe5e1b7b6291486d9011711a4551fed87673fc36d9296c1cd21b6c5286c0add28,0x2c1e30d9115edc6fe58bcbf971297ba57ef17ba528aa588af74afce44694b171a5717326957b169744bdd2b7fefff7113ffe939a4e5f4b7fef2b9b0c467361be,0x722b5f4fd3e5df773cf774959ddcba3456552adb94a514544589c88b09911a562b2962252f6e2c665fcb8b8d2d2b8c45c6cbb894a0630f853e5f34abdd2af711,0xb71308c47b83130b70dd6b6ed6b718dbd2126127265d1a2b021ef7b9c45c4ffa5d77dd4aed77c383fbbbbb87a3a976233bbbbffbbfffffde7ba1588eb17d0f0,0xb616c3ec18696c2d87d661a6987d6e9f4b7b0fb4d3089f49eb1b8c76136dbdf7da7da5beb1f9eb7b8ee04b5a27870627291c9c9cab945729b4da321856d234c,0x1689a58fc6fb0896b696fb0e4d6c2d85ad65ad65bed2bbf615db5b0d2dd2d6db4b158cb74b5b6b74fa50b323853d2cd696a5ada696b69a4b2ee9f7df7d2a187d,0x1f7ffdf7ff7bff31fff6330ad2235fe5772bfc95a938bdc4ae4be8a4a57a57b2c614ab7a4beababfb8b7b55bd94f37bc5e94ab77d7ff55bdd23ffafec2df5affd,0x616f06185be28616e50a147feabfafdfbff7df5ffaff7b57decaf77b6430af585cdefd6473ddefbabf757f7bf7f5a92afdd5fd55bbf7e5fbef6fffd5fffdffff,0x722dfffdf722df23916ecb791eede45b9428b6251bc3efb0b72851b94efdca644a14c892b785bad8b785bc30fb05bc2dc4b785bb3de16f97785bb79185bb791,0x2de9645b94da376edd95c6fb47f6eddbad6dc636e4a36e35b16ede935adccdf2265d1a2b6eb63ec3eb76eddbb7130b787d6edfbf76fde1f7d67bb767bb76f91,0x81dc350a8787856615180001864d4058f819203c875703c3c4c6b81900abba00d6b810406edd3ac189847eb75adbb76eddbb71b76533d1b7a5ddb89a4df2391,0xbc3c64acd59e43359a08a22c197c543fd8d887bf367e1e6c7b21979b10aab3cfe7f3e0b1f4451165709a2b9b12de832c84de150f13e1c3870e1c0019a0151a5d,0x11db6c673d90f2e7f18913d06ac43c55411ecfa4f6cdb37a019b2d8d9b553c07bad0f60f01eeb44f340f75a3645116663068b3cb0d3e6d6cc6592d6e592360a8,0x575dd10436051720351c21c731cc6dcdb1cdbcde1f9bd318fb8dc6e37184f0c6266cce7771cf6bdbb5001d7a87a9baaa18eaea9b51aaea89757f19cea4a3d7d7,0x119766867fb2168692bb63faeba45dd724cc69e687a770bf7a0b41504041055985670465901a4ae8b1fd716b341dacb408d86c81554cde43343202b79a0eeae8,0x2807271ff4e1768b385fd323639a7f3322b25ee93f5995228ac8b1cbd322c7d321735a2cb3568872450134cca033367e6cee1a6576683419c506733a90a5d9a,0xf2efbb9beeea5ddc53b5fb2ee6f86df73ff0e92dd948a28ac90095952403934394b229c7fd1a3ce17f4e17f4a5e997a7a6452838cfe14cf652a4cde66b2cd1b1,0xdacbbb34b1e4be79e1e456be7f52fd3f7777772e8d15a80aecc46930869f77139ec91c388ce677770d26c7c9daf1cf01953c369b07dc3b87755d8aa0ba970fc4,0x6a254da8d52ed5a8ba0e96a3299c863c86c8d9c883c88c8d912d30ba0e918750ea1814bf71140787c3cba9b4bb5dd2fc384fbbbbb86a3a976833bbbad55d55a,0x1c5b6bdab1fd6c7ed6beac8f51bfd75277d72cbbb48dd59c9a3c86cb5ac91ac935352e664c31b2669308664866871967708665ac9b53dd4d3e1eeaa863a89577,0xebb72fb72f880c9d95f5c5b6bdac56b5b56b5b1fb5cbdab5aeb69a3c2ac7c6ad15b156895ab62d716225d49752b52b525d654c6acab6b2be3566116aaeafae2,0x2f9cdb79c87bd523c0a1ecce73e973c50f775faef121ef978c4bdefe07e9e9e8ff1627fa95cbeaff5c5abfc453f2b5d7ab6aff5d7ab6269f35c5b62d95f5db6,0x3e8fa4f55eabcd8bdf37cc948e5f4bde633c8f23538f9be93e6f7b5e4699e724376e8015d211ef26af6bb1e3897cdefe3ce08c6f319efda54f7a24e27d4f2f39,0x12cd6673a1679665e59ad2c4a4d6d9726cf6ab1efa4f7b518fc9ed79c9c93e2e59ed5e73a3dfec9de3e96cfdf964f6596bbd94a22dc9e565116d27fa16577ab96,0x199c92647f9891335d9b7308c119b6cc4310cd8934c4cdb32e9974d066d9856c48f3d9ecbdbb376672c996e4f6aa984a4d23d84c88d22445b49eda4da4d6edf17,0xb6919b31c98e4cd99dd5dd736baebba634cd3089482998d399c99adc9984ce731336a726699c982edd5d003ae14cc6991775c87269f193330530a705b9cdb9c1,0x9ad37936d9b21da469073923690ed319b68d68c72398e47318c63523925aedd5d003aeba3aeb63ae98cba46b4865d5d33cda4f30c7369e4d9643b6d98e5b91b2,0x2f1de3bc7a4f1df4877f1c7a438e17c5cb35f8ef242a5ada696b691cb3238ef78efc21c27e3b2cb44b721f212d1e08f90e5322471c71c71cb0e587b43a7c735a,0x179176f7bde6d4cd6e3e737be97b553eab5684bdefeb1895bde5e3c8ad6f9ced3f9f3f3fb9eba3456da5a13555ca693426b5ad08708782cd23b2d82389134bc7,0x8e2673a43ccc69ccd33097f9ce739d299a6726b5b45d003aeba3ce63ccc699175921a7335a35a309123c309886219b34e6d9974cba6319e3bc71bc769f37cdaf,0x4d0986384cd8e6847332f33db36a52a6c30a5550c750f57b512a6d46a9f56afe313a8d85e11238448ecb46d64666c6d98750ea1cc798e699a738339c19da2324,0x2006d6c006d12ef78b5c58897525d600eb007525d71620a125b0cd64ecd95f557d9845aebda003a801b5afa8f51eba8e10f0c3eb48dd5a31b4787d6b23bccf,0x1aa08f69b4da6f61620b5082d75c5ae2803aebd5b5d7ab62c4d866b882db16c893aedb6a130b9bdecd7e05b6baedaf6b15ad6d5ad400856800a7c2b5aeb69acc,0x198c7399a6699a6613319c8e74a6699c9b5da540075ea1ea86aa863a89536a3553a89669f60c4cc94706708e19891c308c4cf21e53a438337f1899b63835621e2,0x751d3e38e6398e19c239b48dd472347]) (by decide +kernel)) (A (f8 n52d8_1 (Y n52h 312 1024 [0x1d4d68c1193e630c66a472669c9b5da550076950554355431d45aa6d46a976a83abf8c4ea4a38214238421238611896e43c9b486d98e4624cd8e0d58878aa823,0x4700028b80a8d2a0770082a1f2380abc4c4c00028baa029a540790eb607898986c064055dd006b5c0840d420b5189d6008f51c30c2309bb3756c2d09b486312d,0x17d2989d2047d45c265d59341bfc934dce2a1ffdd4ff03e18dae3f0aaafca66c43c993c83a3847db4c058fa265d55709a2bb71835e819644e6150f13e1c3870e,0x1c4185f13fbfc10cbd97fdd9b6d936a31f36df199b2ab6023ec87af608f904d9bc047e903499755bac1a55ecb2f9aa3531564b2cd5921550b037b8a855ec8655,0x5b0d904c523945c37d9c3990cf0a5c3a9023e0023e02517554d0d043b6d8f3546a6196449a1d26b81284fe238c08943e5f23c19bf8f933821b6c32c840c17f7f,0x3937c47fbd1b57e576fd38551b3a0ac57957c3d0aafe133e989e6dbed12ac64f68be8bc1757b2e859e29b5788ff0438438536ef26fe3cdbcc6e612af808fb207,0x172f26d4e3e6e663736558ce23ecf3dbe6c9d3673388faef85d12b05c6857b6dbe6a8d4f822cb211e7eda939cf8e36ff8515f94d99ce79727973a3847dbecb8a,0x1c9ed7db1af6da66b6d98223a6bb6dbbababad960896d547c8df3555b56118846db858d86e1f67eb798dce08ba0de31305e6335a52a08e2849c43a54dbdb78b3,0xb718db98cd6a745cdc9a23768bb15b6bd636f3399cbb18f7be6f9ab38ce4d983666c37ff4ffd2cee188626cdbdb9b39b8df32d0cb7856c3998dcfbb3de6dd2,0x9c98ce7639f9c2b43e78de1451b4f3ece5e0b485c9adc9a668a29b5dddd77775c57622ebdfbf733dcceab7573430a8d57231b815b8ab8ff16602de22c1225bbc,0x16dbbfaedb6ee8a2dfbf733dccea84ac2b10adb72b02012d6105efa1093939137efcf39458468a993456e4ae736dedbde5e5e66f33cfbb199668c153642fdf39,0x5ecbe5ecbd57aaabd5a4f7cbe48cb2f55555f26e2aaaaf7bdb6db7bcbce66dcf26ef86efb62fdfffff3965d0c6f999c333f0ad8ef3cfddbefddb88b672dcf7e7,0x9157b2cf6115648fd555ef962afde47d57a01c955557bef8f3e2aae4fd12aa93279592a415eaaaa8d2aabd965eaaaaaa455965522bbfd155757d1eaa918f555,0xab3d952c34a9654b2a595e7e8d576fa4e6d6ce955ad569da6acd59ab3cb29e535679480cd556954b4d5566cbd9798bd2773293d965ecab58455923df2f97c915,0x60ab3e56707b5f5fb445ba0bebf6cb8652d9fb569c9aad7f355accd96bc7936cdb36cdb354f766d56f2955b4b586ca556d394c5545694ae4d567336280556aad,0xb6628b36ab99c7bade79cf1cb7b5f2e3ddecbb3faf9fe9e7fb3ededb445a0beb96796d77abd3e9cafde94cdad9f3bad6bbbdb72bcfe7f15aeaf1eef65d072e,0x11a57babbd9eecf7f47bfbf77c45c5571238f7eee24eef55ecaaf65ecbd955f117aaf6db22ae2f5557ecf397bfecfd2f9e73fa599ce65ecf67ded9b66fcfcdf6c,0x33e9f36df1edc7a0babccf75db1ecf77efeefeef6597f788d2ef49f97767be4f7f7eefeeaee119ee4c9e2d2b242a972232f7af74ac92948cbfbd2233dc9dd571,0x66cf79f757b399efcce5ccf65cefe32cf3e97a949d3a5ccaefbb9edc60b8d7757233ccf7a11fdfbbe6e2353e71efddc7bbf2bc532af33d973247f9955fccbd9e,0x96716b5c4b6ca1e3d99b4998caacb2d65ae1e32e0632cb3dfbb6f8ce4cb635b4b26db6cf658f6fee1ecb33cbc6119e7e4eefeef6597f79d29d29e5ccf653a4f,0x7bb696cfc63766693596e5dd9cb26abf9b32ddb26af74acb4aa5c9acb5ac5652b3de95acf76b4394996b2d65bb1ecb40387b2cae5996b2df42ce25bb962cd696,0x55579cb157d274d15579fd279d59c6a79ee67b99ee67b99e75679d59dfbf7efdfab3bf55faaaaaab7b8aaaaaaa8a28aacf72adccecb57bcd996bfdb6efdf6cb2,0x6e7952a76555676677a3157eb8e4f394fdb2c5729d59f254a7f3beb93bf6ab0525ecc149ca7145167295ca75679d60c2959d59d59e761f1556756767f15567,0x338bc2cfcf62338a9fa6d067153f2bcfe9cafde93ce2ce2cf3be7b97ce7b99f3ccf3bcf0af22f15d9712bfe2515e7959c97a4bc7f3dbece9f4f9e5e7b453f417,0x2eee1b16aad71b1c7c2b69df5c9f677329526db326b72145155e4cf72ff65cce28b3b2f527399e15ef2f9de2cf2e7cf3b29bcce79be6f6e4de72e2bb2e15e45e,0x2dca77f96cd40393f18dcb269b14e30a694564d29ad2a729b3b589ca453693500b4a6b55e7f46abb7d272a72a780b0aaa4cf3dccf733966b679f6c96b76c99d5,0x2ccfe93ce7b9ca9e7b99ee67b99ee679dc679dc6755966766772719ef3cfdd9efdd988d2a5116db6cf73dcbff9733e594ecd24ef1acb5eac7af369e7d9fbf6bf,0x2dce2acbe2ac93893a254b12c5564a9d967bb3dd99dfb3de93394eccf933de79fbb3dfbb394ebdd2b33954b94eccf3953b33cf3d2f7a59fbcf499667655e7667,0x5925fdc649575870ad522ae565762f2a46a455ea455da2ca91a9157a915753b0ac9a2b9595d34574d15d34574d15d1e4ababa68aeaa8b8a95a4dc5581c55bfc,0x300e30094aeaeae9a2bab94fca577eaec661452b94aed1e1452b950063f574d15dfbf2869f8d305834dd60d331834872451452b2e58ffe158acc92ff6159abc,0x2535ca6b8aec45d7144c96dbffbf8f9b1ffbfb7e6eb5b731b3edffc720e0ffdb9cb5adde0912ba345658962fdfababbf7e514fdfababbf29f9501614fdacc601,0x2bacaeb66984666b53ff9b6dffc19b739c16e6daee6bb6f3270c335d9ffce73ff1ffc70820a614cdff04e7f999e67a07c823387e6c51c51449849848972f05d7,0x2cf7ff7ff1ad1ad18e6704e1a6dbf9ad2ed95db6632ee6d2618c7339b6682f2666e6d9a62b6d9add04b739b736e6e664cd36cd6822ba3a6baeae98cbb331a6bb,0xf2f383c3c3843843c308e14c4ce70f7099891e70fb30bbbf743dccf0fdef4f977c1142905ca04507e87871fdf47994293eefdf82e0b985e16fa16c79f4f9beee,0x2f9c179ff3e51b3b85e0b85e7f52fd3e5df0a9fed17e4f842bc8af213ffffdf3799bb3e799bbc2bcb7dd0f12f12b61736112f3cbcbe7d3e8773bb9beceffeffe,0xffbe6634f9759e6cc53823c50c4a652f39b312f36687a1337d066ffcdce0f37d9737ce167430f41362ec4683cdb69f7985fd0f3cbc2784f989ee1330a62cdadc,0x131a1f4cdff99b18db336669996ea5d35569ffef34cd334cd3b5ccf3fa97e9f1b9b779b34199cd99be84d0f36613cdcce79b9b9b9cdf33cdf5a08ae8e9aebaf5d,0x1846dbbaebefbac30fa313ac1b83d611238470fb08985bb37565b08e11b2d6c3eb59eed646365ba94aa0ec29514aa11c232954357b55431d45aa6d46b46d4585b,0x16dd136e8244c30896562c65b759861659a4c89add5370a41f95ba50a4309412536850f651928da958db6eb70c2db672d898731b65b70f1c1c28116ca4235f335,0xcf3fd373b3bb85e6e2df16fb77dfac5f331a7d7eb1e14dd264f1894d0785312f3f9a1e84cffd0664bc2ce0f66bb2ecb9c8ce1614ce826c5d88d07a15cf216dd,0x78cb5c118618dcfc337319bb76eec5bdfa345b318cb5b733733730c66334cdc635d1a2b6efbef34cd3367e709e1a6dfaff3fa97e9f1bb8530bc681f38dc29b85,0x6f84fbf58be77eb19f5fac79bbfc11ebe4a10bcd844bcdbe1e85edf4199cf37383cdf65cdf3959d0c3d06fe2ec57e0f4e6dcc6798c69b79b7337e370a3342983,0x6d0457474d75dd75d6ccd99dd5d232577fd7574c65d2cd6ae997574c13c27853bf37cffe6175fe7f52fd3e5df7377c5e0ba17c3cf13d3e6e6e8677737c10b7c5,0x16ccf36ad7fffda6dbff31cda86b0d69b3933666ffdbc9b6ecdb5935b336665ad6ffdacf76b26332db46b4685f1b6ccd99b30adb666ffccdff99b319b31996db,0x3934a364629adbed9da72da4d319a299b30a66cd7cd7cc2985318c631428baf7ddd36b99ddbfaf7c5beec45d7bf7eb1bf58df5d31afced6df35fbe66ccbee5a,0xdf6efb77d96dbd7beddf6efbbb7ef8b7c5bf7eb1bf58dfac6fd637e7bf3dfbf7efdfcb2bede453cc336686732391bf7f22f2f26793657de72c89b3f9186b0d91,0x847862105bc4dc10d8b7db6d3eda7dbbef2da7ce53eddf6efe49f4fdfbe9f4fffffa7f29dbbeddf6679efdf9e7ff9d3f3b33b2ddf6efb77dbbf7efdfbe9fbe9f,0x1148a473621dce1cd86f81cf0e6c3a3847db01b0d825ff6c4739fe4a1b2422123620d2d839a6087f6c36216c36056db1fe1157488d7f93fffc94aa35486590d8e,0xb7535a35ba42d99bff343e99b30db19a03c65b6ccdb5b36a52a1d0a5452a84708ca550d5ed550c7516a9b51aa5dabfc9fe4ffa4e6939252dffd3fe190d9011b,0xfa2df16ffa3fbe8f3bf58cfafd63d88783d8ba08e3f70f08d7ecd611bcebafbeeb0c3e8c4eb0f60f58448e11c3ec22616ecdd596c23846cb5b0fad67bb5918d9,0x10d8e08f0f47f47f677e63cfd9fbd7f87ef7a7cbbe25e14787894725e84787851e0f335938bf3a0cdc5cecbb2e86f3b851c5e1dff87e147e9f4ddbceee179fc5e,0x1ff0c8782098a412f3623ace250df4221e6c41e6c1cf410fe1b1906c73624ace1d0887809e1cd823e006c4308ff0894d2235fefffff7cca0d4c146462107b1741,0x72e251974221e7f107b2197411043632190e1c2970ea43b21970c80190cb342d7a2ed8febaebd775df331a6177218841ec5d040ee1fefff7ffcce6672f9b7ff3,0x113d9765d4bb8dc613c6e126e13313d3a5ddc73c25ffad6d17400ebae8ebad8f331a7cbbafd88d07b174131bb8d69e72f34cd33653a469da1907820983025ecd0,0x11db1c25551a5421db6c7555555232c9310f05f389f30477c8ef55e3da1d3e39a66999b9b669daea5c3f13a7c6e25e53f0c27894d07a1343c24d0784ce1e833,0xb246484a13e478ef02251dfdf23e7e0be5f2f91e43c8c71f2f98238a2be4990f0b646c77be4792f1e3be4764765f238f49e3bdf23aaf1def91f21d984729f2f9,0x87f123870e1c387077b291c80720e4090d8390d8db685a4ecda162166494b5b486b462105b89b040ee010e10e11cc45810edb6384b1e1156421db7c91b23e47,0x79fc6191f6bf0d79f0e42c1f7777770a477777728ba9aa7ba9eab155b11923696d2d66965b4b43409686890d1204b412b4488f31a4a04b6110b60882d84096c1,0xbd77c38727fb9fccf73fac32be79e1915af9fd3e5df7777700873fb9beceeee79ee4ff727d3e9fa2ba2bd9fd4f05cfe1def8931ed03a9773fb870d7a973f99e,0x3ddbdc77055268912d65bf77f18647ddfdb86eb5b76b73edfb8e44c1f76e244f0e14a937786a465728ae50a2a4fc2bde4d15d1580cf3fb8de4f0e9f7aefba9,0x2bba5774b2bb6b59a6952d8931b4b34b5acd2de6534b34d3b1ecb4a187b2c59ad2d4b5b4d2d6d3496ef4d259774d34b34bb8fddfe23c1f6d82082a42a5bde25c,0x5b09f3d94534349f1fbf71e9283548efdc62107be2ef040ee0cb766bfd9b4a98971b4b2fed6ac994b2da726b726b5acb5acb76a7bd3965de0d2cb5b059a61869,0xf04f8e9f1d3f4d2a690f4b3dc74facb819ee0784424148a412a7d50c0ca7c94643c2211d91069a419a6088611c3833c3991c383bf8ca8b80c86432fe1b0c8159,0x2d0da41968256aa38196928c9b0885ac882d7f0cb6088611c3870e1c383200643878cb8581b0c81596c6c7b2d28e1ecb10b77252d6d20a35a5062105b89b040e,0x8834e687c9a6087f7f1c3870e1c383c1853a580140a0e2e06c45781b1e953953fa4f7d2533dcd2279c621067c53c103b86c4ee46d2da5b4b696acd819686c221,0x11c3814002839181b116606c372a72a76e49ee48ddad6e1ad188416e26c103b8665fdf7d7fefb4cfe93df69f4a054e1fc83d7f148a412fb082bd2502fb0887d25,0x118f8706b5b99a66ed6b76ede52c6f3d15d15b724eddfb5bb5fb76d3f96f15635bb4a0534343437340a68256c10534943fb6110b5fc41692815b04159a1c3870e,0x23870e1c38706400c872b036190d808f739538414f721533dcd2279c621067c53c103b835bb76b5bbf6b5ad6ed6ed6e6860a1b56b18f26b5ab5b76b76b768c6d,0x16400c84f9ed5534349f1fbf71e6a8d4f1083d8ba081dfb81dc1908209f84153384153dc208a0cce0284424148a41284fe19089464142210991069a419a608861,0x1c438355431d45aa6d46a976a4f8e9f1d3f3a53a43cd9ef325e5a3033c4a32e8443cc883d4833d0427d67c0cf703b61b2098a436211906470e0cf0e6470e0cbf8,0x1f46fe25fdfc6dd9bab7d6f7c9b9a1e43f92d6b4b831d8bb7535a37f9bd3409866c717e0db358b9872060ccf163a7866c3186d491a891d326a91155ed58aa823,0x11266c67236cc618ccfce5239a4c72d3936bb4aa53cda5452a86ac55411e21c1aaa18eaa6a6d46a976ad7df75251923ac2383a928e1f6118be8c1c9d4911eafe3,0x47c43c1cb165047cb2cb226591077bc7d44c3a928c4eb1ee0c9751238698470691ea3d470d308e98611b696eada5b4c16bf8f21896b690c625ba997665d99766,0xbfe43859641643e59339643e43e50e45659650470899043e442643e43e44849047c89911e3bc71c71c7c876c78c3076c778ef1f278efc870bd3d254cf4087659,0x8c59cd518d59ccd334cd3314aab36c790f2833ca4066354794d599a6a9b556a1ad7aa44556bd58aa823c438355431d54d4da8d54ea087087250b21e3ec08947,0xb737972669b66d42350e9af53757fd58aa823c438355431d45aa6d46aa756aa2239d4946b564d5192cdf2386708dfe6398e6398e6ae686da5bab696d3066d8f2,0x1d7ffff5251ad7936c64b36c70ce11b7319cce41c1cdb1cc6dcdb7f1b576dd5abb6aef29b636c7f267369b063399ccd334cd335ba36dcdb1c236e0cc4b731b63,0xeada5b4c16c23c86cb5ac8c6cb7532eccbb32ecd0363302e19b1b231596cd48c390b066669335936a7baa55c3dd4cd5deac55411e21c1aaa18eaa6a6d46a976a,0x178ef867076ef49da3d27a92dc712247c43c17fc4ff0476fb4da37252a441def1f5efdf5251ad99ab2325d721c34c236691d2d644c1eac8e91b34b2fe36d2d,0x49477f7f1dbb76eddfc77f6f2363fb3f9123928eff0b715fc56f0476e4a4dc76370847f1f21d92c26447f1db9293778ef1c71c71dfc76c78db076c778ef1deac,0x231b76eddbb76e36f23e48b831ad8b76e2b71b76e4a4dd8ec88f1ac9e35bbc778edcd9133d79916fb4ea4b76ede56c6fd49a2ba2b6efe3bd2421e16f0477a4b7,0x93d252feb6487d87d6c84f7d252e4a5c8fd664d908d91b27a50a4af853dc4487d87d82427be90a1428509dfb9094bd2e46eddbbf8c78cb06256b85bb76eb5b7,0xfa50a0d14f713e1f61f60bdfefaf2850a14277ee423de487d5d73d87d25f7df7df6187df72cbdc890fb0fb049913d87d27a4efee4487d87dc88487df72277277,0x68ae1f577c7c3e92bfd7faf8617fa244fa25f0fb0fb05eff7d7fa4efee4f87d87d65ef87df597f727723c8ff4a85b7c2f85f0b6f85b7be17c2f791e465e47b64,0xdaab1556ad515d15ce70b7e4fb063c23e8d71b8edd6b6fe8fe8e637befb3f6636e36e6f649cf4ddfbbf344b6970fc3891449849a90bae535ca6b8aec45d7a2b,0x98d0e446a5e2ed42b1bce46d6456bc8fbffeda9cc625f6a48c78ed5ab4f7be6f9b547c6da9fa7e5daee97a5f5d7536a68332d75fe79b57e0bcff9ced3def6e5a]) (by decide +kernel)) (f8 n52d8_2 (G 603 n52g (Y n52j 312 1024 [0xa2219ff2ed4ef61dc9725811fc85eafdeddc6821108bbc4eddc2fa7dff7fc448153dff7fbff258bbd7a9d182e54305cd2e0844385cedc53ede5cddcb5c55cddc,0x1624d836c29afea4d1db7d65ea3c21ca190475d0192661b31403274e3d3cfa6fdf30ecf314d8e98a7a6012698048c40c412c73003fcda244891224489108580e,0x3d7ca9bf9c93b5c9534ba4a9e98049a60c26f26060da24489122448916c20dfe438c00402e7d4dec90c00402d46c7941247bd061938e6e3a91e4e3cfa95a04a0,0x144891224489124c400229400415bcb29bca8b092488912812c288b491812812f2492ca8a53e88912812f248da48f4974975e5e423c899025019e46d1cb4f2d3,0x31cdc7463a224020c28c74608f079478f1d1ce9231e04a0cbe46d1cf1facfd79799e89904780cf2368e7a6b59faf953cb9f4facfa7a6012698309b04c1c0cda2,0x8c89d09d09d08c098d33204a0173f4c5e34e0c60174e0aec69b153c69e34c4c69f58d3d3010c4125c84d3061378c189b448912244891228f5a00111201047f2,0x1329f4653d300934c184de30626d122448912244884c60004d7c0041584ef5d38de3ded9f0824120c2263df047fd077b5dc3d91bf0f64ff464094188c886f1,0x1448912244891198c006732002032de61b333e7e71219061b79bb781039d2ce6406411475bcddbc0f59facfeb3ccce6400413f9cccf01905be9ad67329994df1e,0x39c5ce29b162e7cb9c482c186de6ede1dcf3f9c0812805b78a6c5b7dbeb3f42f42c25d9cc80580cb79bb7d35acf969e5a628b4fa169e98049a60c26ee2060da2,0xccaf9c66b3f2adaaaa70ca9c31b9678d99e6561b0d73f373b9f9efbfcf9f2a9b9a97cc2f2ffab0a74cffe332b6aaa9c32a70c6d8b9b16b402819d2800818145,0x3bc4eddc2fa7c29d8d736adff7fbff25be7dbd7c77d30619b4cd84de30626d122726c3224489156f34b2654aa4788549a32e9a3f03f3e7caa5452f985329616e,0x2a6e33eb700cae6d40378981dcc2602ef5ea7d300100106137060c4da24489122448914a95001dd698435bb44df7dfdfe5521776aa48e92c68cd9929a37ef69b,0x615e03962110e2072d136a81554b3f2a8bcbb797a601088709b8307066d122726c32244891018c1b0ed437dc7a80800830d4a1ba996a543402002017750def13,0x6a190c80a803a01cb00ca8c2f30bc5a8e9cb52090a860a842cc8005e406474f0216c81d06407070012144da2047f2a9466526012b442211611b46d52db76cca5,0x2fb776af7cb4586e5432bede5cedc03f6f2e0d72d71573b71551552a52a500a803a62048558f5493c74023aa0540178186a53c2da96ecfc3c002f17c2a16cc5,0x54706b96b8ab841c9919bcbb03de4e066cf4648e99132633ce264a98c98cee632505ad96a36cca5eccb65b127058c27ce7dbdabdabcb33c99cb33b54ced58fcb,0x1b4c27cc55d0bcb51b7cc263f94b625eb709f2b3491d32a8abd5583795f30f72b04f015649e5157e39d8e56d86b9573cb85068f06e4b5dc1941941fdbcb843fdc,0x1476d8b5a04b59d696adeb4b59dc4b4ad5698255ab6c2d2b5cf29695aad4acf1e3a33f356f2c5c1cd3f32ffc8cd3fc1a2ca7295bcc8dd23f56917919345d9d2d4,0x1b78bce2c10216c677149fcc676bfb3db943ade7b60ad82cec5b62de7059d1db6c020eb8adb8a7ede9cfa6dcfe79fcec67633cfe7040b3e9b6e89cf2af5bd39d8,0x14412328f09d91e93943adf8d3f79503f2575d3d51ebd5183fa0eea87aca46a1471a86575a840a950a9d6a1ea8d428f5807aa1ebe543d6e2e0e56f3db179c5e7,0x6530c5e54183067d1d3a74a33f12f3e8f068f068cfa2a695225d193474e9511d28e9e0d1e0d196bb83a07e4d8724ba2d8723a54a07a74f9a7c897444e882f11d,0x165793de967a56e7ffa74bffc589ffe9d3a5ffe9a0740f4cb5d40f4b09cf3129731a74bff6190e624fed340d8d2c5e5317952b4e994c5e531795a654ad3017317,0x7490c84e921bff])) (by decide +kernel))))
  have e8 : 146 = n52d8.length:=by decide +kernel
  have f9:=S n52cfg (nx:=n52x8) q8 e8 rfl
  have q9 : L n52T 9 n52d9:=(f9 n52d9 (G 603 n52g (Y n52j 312 1024 [0x243178ce270c5389c629ff409ea07409f8eff8b08eb0259812cc0966262cce399c7338e67112d99c58cce3722190c86432190c86432190c86432190f12190f1,0xa8bd8a91d89e5f151fb15139850fae170631177060e45d165d165d165d167239622cba2d8b85c11d62e0a0f31708dec5c1d98621788b4f798b83110c5bf41770,0x589da96273d59ace5479dab34fca87315b7f507ab3127dd599be53f988871c3ad6b5caa5c87585efe7262e0a171e5d49e3cbe370b8622ee17051bae170b8310b,0x2aa756c77fc6b295cc56614be6296313156c553ec69662a9762a6f299d8b0a77314e2384e2a5f1ad1c2a5eb54bc70a978e152f1c188e18c70a97c670aaf4e31,0xec20c7820983710458264161c1c5847406e791dc40dfc0768e8e80d6f477602348e8b8988e80ce7198804382fd00b941eb5031e1ff8aabd38c58a7138c6b52c,0x2fd326e4910f258014ae018dfe3ac1d1d5ce8e02c3c047158158d7ebc560047451728b1d8315fec9f60647333cc57ba34aef468c8d0b1a3184760ac5d03fe0c1,0xad1d1a4a3494699ac096c95b7bf1393f89c9cb92964e4a59292592cdc9fc4e4e2946f66b75c962c35dc923b95b4e4a37e5dfd276764b14a37b359de4b16690d2,0x2c478df5b18eb3f5667ba3e358871fad6b5ca390eb6552fb2b1bfa47a309653d125b3b2a49309309654b2b35849849d92619ab5f30b5765cacd499aec92d3d1a,0x2b87568eba747ad1f3f3e3adfcb7767e55c7b3d25d3fe04aedc92e09ad1e3d68e0904c7497cb94139e09497cfc63a73d59bbe8f8d676768e7a2ebd1da0e8ec56,0x579e761237acbcd7f08eced8b16fe210c879911fa0972b95e8210c48f5a3d6e071cf48e7a3b475d7a3bb47caa1765e07595ce8f1d72ead1f2e58fc0f3d73ecf,0x1c584ecce671106ed99c582e76cce2c31302666358b16644bd097125109442510966739cce731296c67312961273c5893de4ef9bce11899fe111d56b9b5e117be,0x88359b981e1071accc684b4e74b315d4b4e78a99cbff313b2fdd8addcecbef3b62a1f311a131115de8d46848d08b4746a3423b318e67161fb16315f3b3399,0x1616fe106c2f0836144e6234c6feaf746a34c46985a7a351a6234c0969cd8bea5a73a5a73a5a73a5a73a5a73a5a739cd89ce73613ce61b9860395be60f97ae,0x6b67b0f1630f1630f1630f1618c3c58c3331313eeacdef18c4c463b18b3f566c38c76acccf18c5660c5efab6658ee3086675ad6b91843acc29bcc4f6fe20d88e,0x4a5f25f132b18c59ec6762b8756318de32b62a2f3358d6c9eb67ad5ccd67e399318fec4ccce2631dc6626444e7999f99317cecc98cd664cc732c3bd316635b27,0xdc62a77331cc4eccbf62b8f3b32dced8eff8b11a6234c4698766262cce399c5db176c635998d6399297bd325f1c97297c97297c97297c97297c9729760a5f1,0x4576ad1a47456116345cc56145ad9516343d96351a1458d4697bead88ad5f0b8d6604b5c38fdb97b8ac28b5b2dc6e5ee2e0516e1fa56218b7214875b72f71b97,0x4872ae528872a54a952a5542554254a9529816b0ac56632b47d9572eac2b49c2d61546e62342efe2a3a2c698145ca2e5c45507ab37dc2e35b7f15d858df59b1e,0xbb4a717b3e5314ac547e0e18870cfcf68798951bdd9876769529d9da5632b1959f2b3e53b3b4a76958ca76c65305ced29d9da54accd42f4955095509550b94a,0x18e66798c27664c173266399837a686f837283d6a05c8021c183b0831e08260dc4116099058707154bb3f1627694e0f3b632967ecf7694dc767bb4ac653b4acf,0x80abf2adce1700c402a7c062c40631db6e8ebbf477601b8e01da3ae9d1c0713808e2a91c2e2c0a8e80c00d2f0a2ec051728b1f1331318eecc98c771988199c4c,0xb23cc8719880dc7019966bb1318de3007138030f48e638bd9e630bcbef182b2dc644ba81d05c8e897837283d6a05c8021c183b0831e08260dc41160990587071,0x558e70f80c7830154e0383767603833d23b8dc7a475d78f48ebaf477600f4768e2a93c2f06c0a8e80c00d370a2ac3db069385156ceca29e91f8331b7e3192e,0x161a2e616be61d98bbf1efc7bd8bbd8fec7bd8bbf1efc7bd87ec7bd8bbf1ef21f7dcbbf1efefc7bf1efeffffdffffbffff7fffeffffdffffbfbfbfbfbf10159e,0x17ff8bff212ffc84bff212ffc84bff212c109c484bffc58bbf1ef4fbb170b98bbfbd8bbf1ef76c5c1e62efef62ef5cf9d9b7e76c7bd3dec5862efef62ef615fe,0xa71dbfb51cd4f63bfe2c2c1cc347cc1e8c3b327cca731383cdff313131319d8b6dd8bb62ed8b11cbf762c32fd8dc9ff90c84dc9ff90c84bffc670425c9e9c3ff,0x102e4010e0e3388338513e0c1d8418f041306e208b04c82c382ed389c2c7cb27273c9d7387ce07365cd9f63389c3131313b4e319c627a1e8ece371e8edbfc6f,0x338c6718af1d1dd8070f80768f8c79c478fb08ec0a8e80c00d570a2b02e22ec051728b1d95e33101c2e031331331c9f60647333cc62797fe3056638cb941eb5,0x1c6e572b95ca718ce1c9e9c62bb7503723a81b17262e58eff8b0b1730e3f30b6f3140ee58dcb16262bd31bd31bd31bd3162faf4c58bd31557a7138620310155e,0x90c8643b95cae572c67138])) (by decide +kernel))
  have e9 : 18 = n52d9.length:=by decide +kernel
  have f10:=S n52cfg (nx:=n52x9) q9 e9 rfl
  have q10 : L n52T 10 n52d10:=(f10 n52d10 (U 512 56 [0x9e87e8a1f104e436200dcec37420dcf0361f1007a8c20a007a881e0f87a861e9fcf8361ba087835380bd2434170d05c34170d05c34170d05c34170d05c3417,0x104ea90201007e8e20]) (by decide +kernel))
  exact hh4 n52B q10 (by decide +kernel)
def U0:=0x3f3fff002aeaea0a
theorem B0 : baseOK U0 n52R [(0,0,1),(1,12,14),(2,1,5),(3,5,13),(4,5,21),(5,1,33)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n52R U0 11 :=
  hh60 (show hh23 true n52R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8652) n52B n52L (by decide +kernel))

def raw : Nat:=4557641724107352586
def wit : Circuit:=⟨[⟨.or,[5,0]⟩,⟨.and,[2,1]⟩,⟨.and,[7,4]⟩,⟨.or,[5,2]⟩,⟨.or,[5,3]⟩,⟨.not,[9]⟩,⟨.and,[10,8]⟩,⟨.or,[4,3]⟩,⟨.not,[12]⟩,⟨.or,[13,11]⟩,⟨.and,[15,14]⟩,⟨.or,[7,6]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=1) (p1:=5) (p2:=13) (p3:=31)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128480__k13

theorem PEqualNP.Outside.V_meta_128480__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557641724107352586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557641724107352586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128480__k13.upper, PEqualNP.Outside.V_meta_128480__k13.lower⟩
