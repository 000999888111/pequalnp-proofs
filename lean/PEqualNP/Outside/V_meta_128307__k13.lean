import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128307__k13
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
def hh2 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,hh2 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ hh2 u bank a ∧
      hh2 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : hh2 u bank a)
      (hb : hh2 u bank b),motive p bank h →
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
theorem hh13 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh2 u bank a) : hh2 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh18 h))
  · exact Or.inl h
theorem hh51 {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh53 {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : hh2 u bank a) (hb : hh2 u bank b) : hh2 u bank (combine op a b):=by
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
theorem hhc {R u} {bank v} (w : Wire R) (h : hh2 u bank v) : hh2 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh75 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (combine op a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem hh52 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh2 u bank x ∧ hh2 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh6e {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh2 u bank a) (hb : hh2 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh2 u next (comb d a b) ∧
      (∀ v,hh2 u bank v → hh2 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,← cx,← cy]
  exact hh75 roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh41 {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh2 u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem hh1d {u} {bank : List (Wire Row)} {a} (h : hh2 u bank a) :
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
    (h : Reach u (roots.map observe) p bank) (hit : hh2 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (observe T) → L ≤ p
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
theorem hh5 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def hh4 {R S : Type} (rows : S → R) (a : Wire R) : Wire S:=fun r=>a (rows r)
theorem hh59 {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (hh4 rows) = kept k (hh4 rows a) (ws.map (hh4 rows)):=by cases k <;> rfl
theorem hh31 {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    hh4 rows (comb d a b) = comb d (hh4 rows a) (hh4 rows b):=by unfold comb; split_ifs <;> rfl
theorem hh61 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (hh4 rows goal) s (ws.map (hh4 rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,hh59,hh31] at ih ⊢; exact Run.two op hd ka kb ih
theorem hh40 {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (hh4 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (hh4 rows)))
    (hl : ∀ q bs,Reach u roots q bs → hh2 u bs (hh4 rows goal) → L ≤ q) :
    L + mass (ws.map (hh4 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh61 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh23 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh2 u (roots.map observe) (hh4 f (observe a))) ∧
    ¬Constant (hh4 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f : Row → Row) (v : Nat) : Wire Row:=hh4 f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,hh2 u bank (RF f v)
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
    (h : av u d P v = true) : hh2 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh13 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh2 u bank (RF f a)) (hb : hh2 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh2 u next (RF f (nb o a b)) ∧ ∀ v,hh2 u bank v → hh2 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh31]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh2 u bank (RF f (P.getD i 0)):=by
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
    hh2 u bank (RF f v):=by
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
      (∀ v ∈ l,hh2 u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ((kidW rest a b z ka kb).map observe).map (hh4 f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (hh4 f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh2 u bank (hh4 f (observe (W T))) → c.2.1 ≤ p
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh2 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh2 u bank v → hh2 u bank' v) ∧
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
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (hh4 f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh2 u bank' v:=by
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
theorem hh3 {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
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
  have hs : ∀ a ∈ rootsW R,hh2 true ((rootsW R').map observe) (hh4 f (observe a)):=by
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
      have av : hh2 true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : hh4 f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e : hh4 f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      change hh2 true bank (inv (observe (W G))) at ha
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh60 {R T d k vs fl} (h : hh23 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,hh2 true dst (hh4 f a)) {a}
      (ha : hh2 true src a) : hh2 true dst (hh4 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh2 true dst (inv (inv (hh4 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,hh2 true dst (hh4 f a):=by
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
      · have eq : hh4 f (combine op a b) = combine op (hh4 f a) (hh4 f b):=by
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
def Wd : Index Nat:=(IB 272 (IB 136 (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xcccc,0x55005500,0xcccc0000,0xcccccccc,0xf0f0f0f0,0xf5f0f5f0,0xfafafafa,0xff000000]) (IB 4 (IL [0xff00ff00,0xffff0000,0xffff5500,0xffffaaaa]) (IL [0xfffff0f0,0xee000000ee,0x4444cccccccc,0x505000005050,0x550000005500]))) (IB 8 (IL [0x555500000000,0x5555f0f0f0f0,0x88cccccccccc,0xaaaa0000ffaa,0xafaa0000afaa,0xc0c00000c0c0,0xc0c0cccccccc,0xcccc00000000]) (IB 4 (IL [0xcccc0000cccc,0xcccccccccccc,0xeeee0000eeee,0xf0f000000000]) (IL [0xf0f00000f0f0,0xf0f00000fcfc,0xf0f00000fff0,0xf0f05050f0f0,0xf0f0c0c0f0f0])))) (IB 17 (IB 8 (IL [0xf0f0ccccfcfc,0xf0f0f000f0f0,0xf0f0f0f0f0f0,0xf0f0ff00fff0,0xf0fc0000fcfc,0xf5f00000f5f0,0xf5f50000f0f0,0xfafa0000fafa]) (IB 4 (IL [0xfafafafafafa,0xfcfc0000f0f0,0xfcfc0000fcfc,0xfefe0000fefe]) (IL [0xff000000ff00,0xff00ff00ff00,0xffaa0000ffaa,0xffcc0000ffcc,0xfff00000f0f0]))) (IB 8 (IL [0xfff00000fff0,0xffff00000000,0xffff00000c0c,0xffff00000f00,0xffff00005500,0xffff0000aaaa,0xffff0000f0f0,0xa000a000a000a]) (IB 4 (IL [0x22002200220022,0x88008800880088,0xaa00aa00aa00aa,0xaaaaaa00aaaaaa]) (IL [0xcc00cc00cc00cc,0xcc00cccccccccc,0xcccccccccccccc,0xce00ce00ce00ce,0xe0e0e000e0e0e0]))))) (IB 34 (IB 17 (IB 8 (IL [0xee000000ee0000,0xee00ee00ee00ee,0xeeeeee00eeeeee,0xf000f000f000f0,0xf000f0f0f0f0f0,0xf0f0f000f0f0f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc]) (IB 4 (IL [0xfe00fe00fe00fe,0xff000000ff0000,0xff0000ffff0000,0xff00aa00ff00aa]) (IL [0xff00cc00ff00cc,0xffff0000ffff00,0xffffff00000000,0xffffff00f0f0f0,0x202020202020202]))) (IB 8 (IL [0x300030003000300,0x500050005000500,0xa0a0a0a0a0a0a0a,0xa8a0a8a0a8a0a8a,0xaaa0aaa0aaa0aaa,0xb0a0b0a0b0a0b0a,0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc]) (IB 4 (IL [0xc0ccccc0c0c0c0c,0xc0ccccc0c0ccccc,0xc0ccccccccccccc,0xc0cffff0c0c0c0c]) (IL [0xccc0ccc0ccc0ccc,0xccc0ccccccccccc,0xd0c0d0c0d0c0d0c,0xe0e0e0e0e0e0e0e,0xf000f000f000f00])))) (IB 17 (IB 8 (IL [0xf000f00ff00ff00,0xf00ff000f000f00,0xf00ff000f00ff00,0xf00ffff0f000f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f00000f0f0000]) (IB 4 (IL [0xf0f00000f0f0c0c,0xf0f00000f0f0f00,0xf0f0000cfcfcccc,0xf0f0000ff0fff00]) (IL [0xf0f0000ffff0000,0xf0f000c0f0f0c0c,0xf0f05000f0f0500,0xf0f0a0a0f0f0a0a,0xf0f0a0affffaaaa]))) (IB 8 (IL [0xf0f0f0f00000000,0xf0f0f0f05000500,0xf0f0f0f0a0a0a0a,0xf0f0f0f0f0f0000,0xf0f0f0fffff0000,0xf0f5f5f00000000,0xf0fffff00000000,0xf0fffff0000f0f0]) (IB 4 (IL [0xf0fffff0a0aaaaa,0xf0fffff0f0f0000,0xfaa0faa0faa0faa,0xfcf00cccfcfcccc]) (IL [0xff00ff00ff00ff0,0xfff00000fff0000,0xfff0fff00000000,0xfff0fff0fff0000,0xfffffff00000000])))))) (IB 68 (IB 34 (IB 17 (IB 8 (IL [0x11ff000011ff0000,0x2222222222222222,0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa,0x3030303030303030,0x30303030f0f0f0f0,0x3030f0f03030f0f0,0x3232323232323232]) (IB 4 (IL [0x3300330033003300,0x3322332233223322,0x3330333033303330,0x3333000033330000]) (IL [0x33330000ffff0000,0x3333330033333300,0x3333332233333322,0x3333ffff00000000,0x3f003f003f003f00]))) (IB 8 (IL [0x3f3f00003f3f0000,0x3f3f3f3f00000000,0x4400cccccccccccc,0x4444444444444444,0x5000500050005000,0x50005000f0f0f0f0,0x5000550050005500,0x5000f0f05000f0f0]) (IB 4 (IL [0x5000ff005000ff00,0x5000ffff00000000,0x5000ffff50005000,0x5050505000000000]) (IL [0x5050505050505050,0x5050f0f00000f0f0,0x5050ffff00000000,0x5050ffff50505050,0x5454545454545454])))) (IB 17 (IB 8 (IL [0x5500000055000000,0x55000000ffff0000,0x5500550000000000,0x5500550000005500,0x5500550005000500,0x5500550055005500,0x55005500ffff5500,0x55005500fffff5f0]) (IB 4 (IL [0x55005500ffffffaa,0x5500f5f00000f0f0,0x5500f5f05500f5f0,0x5500ff000000ff00]) (IL [0x5500ffff00000000,0x5500ffff5000f0f0,0x5500ffff55000000,0x5500ffff55005500,0x5544554455445544]))) (IB 8 (IL [0x5555000055550000,0x5555505055555050,0x5555550055555500,0x5555555500000000,0x5555555500004444,0x5555555500005500,0x5555555504040404,0x5555555504044444]) (IB 4 (IL [0x5555555505000500,0x5555555505005500,0x5555555505050000,0x5555555550505050]) (IL [0x5555555555005500,0x5555555555550000,0x5555f5f50000f0f0,0x55aa55aa55aa55aa,0x5f005f000f000f00]))))) (IB 34 (IB 17 (IB 8 (IL [0x5f0f00005f0f0000,0x5f0f55005f0f5500,0x5f0f5500ffff5500,0x5f0f5f0a5f0f5f0a,0x5f0f5f0f00000000,0x5f5f0f0f00000000,0x5f5f55550f0f0000,0x8080808080808080]) (IB 4 (IL [0x8800880088008800,0x8888888888888888,0x88cc88cccccccccc,0x8f008f008f008f00]) (IL [0xa0a0a0a0a0a0a0a0,0xa0a0a0a0f0f0f0f0,0xa0a0f0f0a0a0f0f0,0xa0f00000a0f00000,0xa0f00000f0f0f0f0]))) (IB 8 (IL [0xa0f0a0f000000000,0xa0f0a0f0a0f0a0f0,0xa0f0a0f0f0f0f0f0,0xa0f0f0f0a0f0f0f0,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa00aa00ff00ff00,0xaa00ff00aa00ff00]) (IB 4 (IL [0xaa0aaa0aaa0aaa0a,0xaa80aa80aa80aa80,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000]) (IL [0xaaaa0000ffff0000,0xaaaaaaaa0000aaaa,0xaaaaaaaaaaaaaaaa,0xaaaaaaaafafafafa,0xaaaaaaaaffaaffaa])))) (IB 17 (IB 8 (IL [0xaaaaaaaaffffaaaa,0xaaaaaaaafffffafa,0xaaaaeaeaaaaaeaea,0xaaaaeeeeaaaaaaaa,0xaaaaeeeeeeeeeeee,0xaaaafafaaaaafafa,0xaaaaffaaaaaaffaa,0xaaaaffff00000000]) (IB 4 (IL [0xaaaaffffa0a0f0f0,0xaaaaffffaaaaaaaa,0xaaff000000000000,0xaaff0000aaff0000]) (IL [0xaaff0000ffff0000,0xaaffa0f0aaffa0f0,0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffaaffa0f0a0f0]))) (IB 8 (IL [0xaaffaaffaaff0000,0xaaffffff00000000,0xab00ab00ab00ab00,0xaf00af00af00af00,0xafaaafaaafaaafaa,0xafaf0000afaf0000,0xafafaaaaafafaaaa,0xafafafaf00000000]) (IB 4 (IL [0xafafafafafaf0000,0xafff00000f0f0000,0xafff0000afff0000,0xafffafff00000000]) (IL [0xb0b0b0b0b0b0b0b0,0xc0c00000c0c00000,0xc0c00000cccccccc,0xc0c0c0c000000000,0xc0c0c0c0c0c0c0c0]))))))) (IB 136 (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xc0c0ccccc0c0cccc,0xc0c0f0f00000f0f0,0xc0c0ffff00000000,0xc0c0ffffc0c0c0c0,0xc8ccc8ccc8ccc8cc,0xcc00cc00cc00cc00,0xcc88cc88cc88cc88,0xcccc000000000000]) (IB 4 (IL [0xcccc0000cccc0000,0xcccc0000cccccccc,0xcccc0c0ccccc0c0c,0xccccc0c0ccccc0c0]) (IL [0xcccccccc00000000,0xcccccccc0000cccc,0xccccccccc0c00000,0xccccccccc0c0c0c0,0xcccccccccccc0000]))) (IB 8 (IL [0xcccccccccccccccc,0xccccfcfc0000f0f0,0xccff0000ccff0000,0xccffccccccffcccc,0xcececececececece,0xcfcfcccc0f0f0000,0xddccddccddccddcc,0xe0e0e0e0e0e0e0e0]) (IB 4 (IL [0xeaeaeaeaeaeaeaea,0xecececececececec,0xee00ee00ee00ee00,0xee00eeeeee00eeee]) (IL [0xeecceecceecceecc,0xeeee0000eeee0000,0xeeee00eeeeee00ee,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee])))) (IB 17 (IB 8 (IL [0xf0000000f0000000,0xf000f00000000000,0xf000f000f000f000,0xf000f0f00000f0f0,0xf000ff000000ff00,0xf000ff00f000ff00,0xf000ffff00000000,0xf000fffff000f000]) (IB 4 (IL [0xf0a0ffaa0000ffaa,0xf0a0ffaaf0a0ffaa,0xf0c0f0c0f0c0f0c0,0xf0f0000000000000]) (IL [0xf0f0000030300000,0xf0f00000f0f00000,0xf0f00000f0f05050,0xf0f00000f0f0c0c0,0xf0f00000f0f0f000]))) (IB 8 (IL [0xf0f00000f0f0f0f0,0xf0f00000f5f50000,0xf0f00000fcfc0000,0xf0f00000fcfccccc,0xf0f00000fff00000,0xf0f00000fff0ff00,0xf0f000c0f0f0c0c0,0xf0f000f0f0f000f0]) (IB 4 (IL [0xf0f03030f0f03030,0xf0f03030f0f0f0f0,0xf0f05000f0f05000,0xf0f05050f0f00000]) (IL [0xf0f0a0a0f0f0a0a0,0xf0f0a0a0f0f0f0f0,0xf0f0a0f0f0f0a0f0,0xf0f0c0c0f0f00000,0xf0f0f000f0f00000]))))) (IB 34 (IB 17 (IB 8 (IL [0xf0f0f0f000000000,0xf0f0f0f000f000f0,0xf0f0f0f030303030,0xf0f0f0f050005000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0fcfcfcfc]) (IB 4 (IL [0xf0f0f0f0fff0fff0,0xf0f0f5f000005500,0xf0f0fcfc0000cccc,0xf0f0fcfcfcfcfcfc]) (IL [0xf0f0fff00000ff00,0xf0f0ffff50005500,0xf0f0ffffa0a0aaaa,0xf0f0fffff0f0f0f0,0xf0f0fffff0f0fafa]))) (IB 8 (IL [0xf0fc0000fcfc0000,0xf0fcf0fcfcfcfcfc,0xf0ff0000f0ff0000,0xf0ff00ff00000000,0xf2f2f2f2f2f2f2f2,0xf3f30000f3f30000,0xf3f3333300000000,0xf500f500f500f500]) (IB 4 (IL [0xf5f00000f5f00000,0xf5f05500f5f05500,0xf5f0f5f00000f5f0,0xf5f0f5f055005500]) (IL [0xf5f0f5f0f5f0f5f0,0xf5f50000f0f00000,0xf5f55555f0f00000,0xf5f5f5f5f0f0f0f0,0xfa00fa00fa00fa00])))) (IB 17 (IB 8 (IL [0xfaaafaaa00000000,0xfaaafaaafaaafaaa,0xfaaaffaafaaaffaa,0xfaf0faf0faf0faf0,0xfafa0000fafa0000,0xfafa0000fafafafa,0xfafaaaaa00000000,0xfafaaaaafafaaaaa]) (IB 4 (IL [0xfafaaaaafafafafa,0xfafafaaafafafaaa,0xfafafafa0000fafa,0xfafafafaaaaaaaaa]) (IL [0xfafafafafafa0000,0xfafafafafafafafa,0xfaff0000faff0000,0xfcccfcccfcccfccc,0xfcfc0000f0f00000]))) (IB 8 (IL [0xfcfcccccf0f00000,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfcfcfc,0xfef0fef0fef0fef0,0xfefefefefefefefe,0xff00000000000000,0xff000000ff000000,0xff000000ff00ff00]) (IB 4 (IL [0xff000f00ff000f00,0xff00330033003300,0xff00aa00ff00aa00,0xff00f000ff00f000]) (IL [0xff00ff0000000000,0xff00ff0000000f00,0xff00ff0000005500,0xff00ff000000cc00,0xff00ff000000ff00])))))) (IB 68 (IB 34 (IB 17 (IB 8 (IL [0xff00ff0005000500,0xff00ff000c000c00,0xff00ff000f000000,0xff00ff003300ff00,0xff00ff00aa00aa00,0xff00ff00f000f000,0xff00ff00ff000000,0xff00ff00ff00ff00]) (IB 4 (IL [0xff00ff00ffffff00,0xff00ffeeff00ffee,0xff00fff00000f0f0,0xff0aff0aff0aff0a]) (IL [0xff0eff0eff0eff0e,0xff0f0f0f00000000,0xff0fff000f0f0000,0xff110000ff110000,0xff222222ff222222]))) (IB 8 (IL [0xff2aff2aff2aff2a,0xff33000033330000,0xff33ff00ff33ff00,0xff55ff00ff55ff00,0xff88ff88ff88ff88,0xffaa0000ffaa0000,0xffaaaaaa00000000,0xffaaaaaaffaaaaaa]) (IB 4 (IL [0xffaaff00ffaaff00,0xffaaffaa00000f0a,0xffaaffaa0000ffaa,0xffaaffaa0f0a0f0a]) (IL [0xffaaffaaaaaaaaaa,0xffaaffaaaaaaffaa,0xffaaffaaffaaffaa,0xffaaffaaffffffaa,0xffafffaaffafffaa])))) (IB 17 (IB 8 (IL [0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccffccffccffcc,0xffe0ffe0ffe0ffe0,0xffeeff00ffeeff00,0xffeeffeeffeeffee,0xfff00000f0f00000,0xfff0ff00f0f00000]) (IB 4 (IL [0xfff0fff0f0f0f0f0,0xfff0fff0fff0fff0,0xffff000000000000,0xffff000000ff0000]) (IL [0xffff000033330000,0xffff000055000000,0xffff0000aaaa0000,0xffff0000aaff0000,0xffff0000f0f00000]))) (IB 8 (IL [0xffff0000ffff0000,0xffff0000ffff5500,0xffff0000ffffcccc,0xffff0000fffff0f0,0xffff0000fffffafa,0xffff0000ffffff00,0xffff0022ffff0022,0xffff00ccffffcccc]) (IB 4 (IL [0xffff00eeffff00ee,0xffff00ff00000000,0xffff050005000500,0xffff0500ffff0500]) (IL [0xffff0c0c0c0c0c0c,0xffff0c0cffff0c0c,0xffff0f000f000f00,0xffff0f00ffff0f00,0xffff0f0f00000000]))))) (IB 34 (IB 17 (IB 8 (IL [0xffff0f0f55000500,0xffff0f0faaaa0a0a,0xffff0f0fffff0a0a,0xffff0fffffff0000,0xffff2222ffff2222,0xffff3300ffff3300,0xffff333300000000,0xffff3f3f00000000]) (IB 4 (IL [0xffff5000ffff5000,0xffff5050ffff5050,0xffff550000000000,0xffff550000005500]) (IL [0xffff55000f0f0500,0xffff550055005500,0xffff5500ffff0000,0xffff5500ffff5500,0xffff5555aaff0000]))) (IB 8 (IL [0xffff5555ffff0000,0xffff5555ffff5050,0xffffa0f0ffffa0f0,0xffffaaaa00000000,0xffffaaaa0f0f0a0a,0xffffaaaa55000000,0xffffaaaaaaaaaaaa,0xffffaaaaf0f0a0a0]) (IB 4 (IL [0xffffaaaaffffaaaa,0xffffaaff00000000,0xffffaaffffff0000,0xffffafaf00000000]) (IL [0xffffafafffff0000,0xffffc0c0ffffc0c0,0xffffcccccccccccc,0xffffccccffff0000,0xffffccccffffc0c0])))) (IB 17 (IB 8 (IL [0xffffccccffffcccc,0xffffee00ffffee00,0xfffff000fffff000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffaaffffffaa]) (IB 4 (IL [0xffffffccffffffcc,0xffffffff00000000,0xffffffff00005500,0xffffffff0000cccc]) (IL [0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff05000500,0xffffffff0c0c0c0c,0xffffffff0c0ccccc]))) (IB 9 (IB 4 (IL [0xffffffff0f000f00,0xffffffff0f00ff00,0xffffffff0f0f0000,0xffffffff0f0f0a0a]) (IL [0xffffffff50505050,0xffffffff55000000,0xffffffff55005500,0xffffffff55550000,0xffffffffaaaaaaaa])) (IB 4 (IL [0xffffffffaaff0000,0xffffffffcccc0000,0xfffffffff000f000,0xfffffffff0f00000]) (IL [0xfffffffff0f0f0f0,0xffffffffff000000,0xffffffffffff0000,0xffffffffffff5500,0xffffffffffffaaaa]))))))))
def n0T:=0x1818181818181818
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 2 6 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (V 346) (J (J (J (V 387) (V 547)) (J (V 561) (V 87))) (J (J (V 213) (V 305)) (J (V 546) (J (V 137) (V 138)))))) (J (J (J (J (J (V 140) (V 143)) (J (V 165) (V 216))) (J (J (V 225) (V 267)) (J (V 298) (V 361)))) (V 235)) (J (V 545) (V 289))))
def n0d2:=F Wd 545 (Y n0w 561 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n0x2:=(B n0d2)
def n0d3:=F Wd 545 (Y n0w 561 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n0x3:=(B n0d3)
def n0d4:=F Wd 545 ((U 512 56 [0x56a42eb]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 5:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n0d3.length:=by decide +kernel
  have f4:=S n0cfg (nx:=n0x3) q3 e3 rfl
  have q4 : L n0T 4 n0d4:=(f4 n0d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh5 n0B q4 (by decide +kernel)
def n1T:=0x180018001800180
def n1R : List Nat:=[0,1,2,3]
def n1E : List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1z0 : List SliceD:=[(0x9999,5,[0,2,3],false),(0xa5a5,5,[0,1,3],false),(0xc3c3,5,[0,1,3],false)]
def n1Z : List SliceD:=n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  (show hh0 n1R n1T n1z0 from zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n0B n0L (by decide +kernel)) (zNil))))
def n1C:=(IC 16 (BC (C 65536 16 2097152 24 [0x8011890d0a4c08a100418801149a48a2004090020080104000012008610043480210401090000000000])) (BC (C 65536 16 2097152 24 [0x92323a9a8892008026a22521a144011c4ca801002293511a9090c200811002148010a4010420042a2120])))
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[7,8],[0,1,2,3,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 32 2 14 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (J (V 545) (J (J (V 547) (V 548)) (J (J (J (J (V 393) (V 394)) (J (V 420) (V 425))) (V 101)) (J (J (V 89) (V 106)) (J (V 144) (V 175)))))) (J (V 235) (V 415))) (J (J (J (J (J (J (V 308) (V 561)) (V 226)) (J (V 439) (V 549))) (V 546)) (V 346)) (J (V 289) (J (J (J (J (V 61) (V 444)) (J (V 451) (J (V 60) (V 88)))) (J (J (J (V 107) (V 131)) (J (V 145) (V 213))) (J (J (V 216) (V 229)) (J (V 231) (V 305))))) (J (J (J (J (V 377) (V 387)) (J (J (V 69) (V 85)) (J (V 86) (V 90)))) (J (J (J (V 97) (V 99)) (J (V 100) (V 108))) (J (J (V 129) (V 138)) (J (V 139) (V 146))))) (J (J (J (J (V 152) (V 186)) (J (V 202) (V 211))) (J (J (V 212) (V 215)) (J (V 230) (V 257)))) (J (J (J (V 259) (V 277)) (J (V 278) (V 295))) (J (J (V 299) (V 301)) (J (V 316) (V 389))))))))))
def n1d2:=F Wd 545 ((U 1024 51 [0x15a24a2256891889211ac598855a240588852118c3d]).take 17)
def n1x2:=(B n1d2)
def n1d3:=F Wd 545 (Y n1w 561 1024 [0x40164cbf239fa96a19c95ee06ade5c26f2d4bd8335cf1bff653d23d11ae6bf935bc9aec9d45e706af9c278f25dfb9ad3f35c7e6bf92d0bcb5726b6787153c67,0x1c1f7f9d184cca265735f7d0cff6ee356df15aaf8d5bbc6a56a5c568de335af])
def n1x3:=(B n1d3)
def n1d4:=F Wd 545 (Y n1w 561 1024 [0xa2f8d5acf8d5a0f8d5ab78471d4d5ab813ea6b4a05a9ad4339a37b06ad2bc6a4d40b9d5a38356a9e35689e35f7731f1471d5a9d5c33b1ac95af935ab038d5a67,0x14fa3c8dfc1c51c5ad83a998b8349a9fdceac7e847d5bb8d5ab708eae707d23e28e3ab508c1954eae1d71ab])
def n1x4:=(B n1d4)
def n1d5:=F Wd 545 (Y n1w 561 1024 [0x147526beed0d5a846ad6b8d5ab06ad07])
def n1x5:=(B n1d5)
def n1d6:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 7:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  have e2 : 5 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 64 85 [0x64a5cdb16a1ecc1c017d6aa406271b8e18006ce58e]) (by decide +kernel))
  have e3 : 40 = n1d3.length:=by decide +kernel
  have f4:=S n1cfg (nx:=n1x3) q3 e3 rfl
  have q4 : L n1T 4 n1d4:=(f4 n1d4 (U 256 64 [0xcda4013448051218e34400002b302c2f032e2b2a31012d2e01e9711a4950150223255000224a24002424030200b6214f4927d5e8ad70ab26b51b21483c207002,0xb6120c03a9470388b2b4cfa6375fb5d0a80301020011100f095c080000df0102020908070bb845000722363901733822373a05ed3a01c41a0500c4c47b2b0034,0x11401283b0104040501040005e100000c1413110346000015ef01055a0089420404350103a1001d15]) (by decide +kernel))
  have e4 : 44 = n1d4.length:=by decide +kernel
  have f5:=S n1cfg (nx:=n1x4) q4 e4 rfl
  have q5 : L n1T 5 n1d5:=(f5 n1d5 (U 512 56 [0x8e8000000001a6d4690d064794486910211881460ee193e4680615a740c014191402212a1345023120884e250195404292489de601009318e00000807c25,0xc4d85d202d84a421f874d0151e2dd6cde6e374020100904ceb2582c40000001b476261297128091ead078084a800000000001d220240edd001,0x138986c371a804ec0190006091c3118cc2002500138004026170b75c09c843f093ec18cf6d8a89446008bc8e01409dc28ed0000052cf09c640000]) (by decide +kernel))
  have e5 : 6 = n1d5.length:=by decide +kernel
  have f6:=S n1cfg (nx:=n1x5) q5 e5 rfl
  have q6 : L n1T 6 n1d6:=(f6 n1d6 (U 64 85 [0x878f7b9ecc6f186db4ce0963041aa8000922]) (by decide +kernel))
  exact hh5 n1B q6 (by decide +kernel)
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
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d2:=F Wd 545 ((U 512 56 [0x56a42eb]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3:=by
  have f2:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n2B q2 (by decide +kernel)
def n3T:=0x1a1a1a1a1a1a1a1a
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 3 5 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (V 235) (J (J (V 305) (V 546)) (V 545))) (J (V 346) (J (J (V 561) (J (V 140) (V 156))) (J (J (V 267) (V 271)) (J (V 289) (V 297))))))
def n3d1:=F Wd 545 ((U 1024 51 [0x15a4a62142ceb]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 545 (Y n3w 561 1024 [0xa54dcc9bc8b])
def n3x2:=(B n3d2)
def n3d3:=F Wd 545 ((U 512 56 [0x56a42eb]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1 : L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh5 n3B q3 (by decide +kernel)
def n4T:=0x2ee02ee02ee02ee
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 7 9 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4d3:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3 : L n4T 3 n4d3:=(f3 n4d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n4B q3 (by decide +kernel)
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
theorem n5cfg : Cf n5R n5T n5E n5t 0 2 6 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5d1:=F Wd 545 ((U 1024 51 [0x18960e2116c57]).take 5)
def n5x1:=(B n5d1)
def n5d2:=F Wd 545 ((U 1024 51 [0x189568eb8855a48457]).take 7)
def n5x2:=(B n5d2)
def n5d3:=F Wd 545 ((U 512 56 [0x56a42eb]).take 3)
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
  exact hh5 n5B q3 (by decide +kernel)
def n6T:=0x2e002e002e002e
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 12 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d3:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n6B q3 (by decide +kernel)
def n7T:=0x18a018a018a018a
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zNil)))))
def n7C:=(BC (C 65536 5 2097152 24 [0x190043c00004000010000000000]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 4 12 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 346) (J (V 545) (J (V 61) (V 175)))) (J (J (J (J (V 145) (V 226)) (J (V 439) (V 561))) (V 235)) (J (V 289) (V 415))))
def n7d3:=F Wd 545 ((U 1024 51 [0x19f568eb24621569212bc3d]).take 9)
def n7x3:=(B n7d3)
def n7d4:=F Wd 545 (Y n7w 561 1024 [0xa78eae3b15c77971d6])
def n7x4:=(B n7d4)
def n7d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 16 128 [0x11110000000000658711110000]) (by decide +kernel))
  exact hh5 n7B q5 (by decide +kernel)
def n8T:=0x3ea03ea03ea03ea
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n3B n3L (by decide +kernel)) (zNil))))))
def n8C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 10 7 9 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 6:=by
  have f5:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 4) rfl rfl
  have q5 : L n8T 5 n8d5:=(f5 n8d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh5 n8B q5 (by decide +kernel)
def n9T:=0x2e3a2a002e3a2a
def n9R : List Nat:=[0,1,2,3,4]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,4,12),(4,2,18)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x99999999,6,[0,3,4,2],false),(0xa5a5a5a5,6,[0,4,3,1],false),(0xaa55aa55,6,[0,1,2,4],false),(0xaaaa5555,6,[0,2,1,3],false),(0xcccc3333,6,[0,2,3,1],false),(0xf00ff00f,6,[0,1,4,2],false),(0x44441111,5,[2,3,1],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x86430) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x65822) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x56282) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x82652) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x28562) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64260) n0B n0L (by decide +kernel)) (zNil)))))))))
def n9C:=(IC 16 (BC (C 65536 16 4194304 23 [0x401841006004010c100420401041004004008c1002204008410020800001800004000008000000000380000])) (BC (C 65536 12 4194304 23 [0x401ac1006a0401a41006804019c1006604019410064c000001004504011280000])))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,3,5,9,11,12,13,17,18,19,21],[0,2,4,6,7,8,10,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 28 11 21 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d7:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 8:=by
  have f7:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 6) rfl rfl
  have q7 : L n9T 7 n9d7:=(f7 n9d7 (U 32 102 [0xdeb38bdab49ce51841ee6b16a4a0e6294202102018c2010820]) (by decide +kernel))
  exact hh5 n9B q7 (by decide +kernel)
def n10T:=0x24e024e024e024e
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x624) n2B n2L (by decide +kernel)) (zNil)))
def n10C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 2 5 11 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d3:=F Wd 545 ((U 512 56 [0xad485d63f]).take 4)
def n10x3:=(B n10d3)
def n10d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh5 n10B q4 (by decide +kernel)
def n11T:=0x2ce02ce02ce02ce
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 1 2 512 [0x0]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 1 6 10 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d3:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n11B q3 (by decide +kernel)
def n12T:=0x3ae03ae03ae03ae
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x4620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n5B n5L (by decide +kernel)) (zNil)))))
def n12C:=(BC (C 65536 5 2097152 24 [0x180000800004400850000000000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 5 7 9 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 289) (V 415)) (J (J (J (V 561) (V 545)) (V 235)) (J (V 346) (J (J (V 107) (V 144)) (J (V 439) (V 444))))))
def n12d3:=F Wd 545 ((U 512 56 [0xcfc85d66b]).take 4)
def n12x3:=(B n12d3)
def n12d4:=F Wd 545 (Y n12w 561 1024 [0x5f327f32cccb7])
def n12x4:=(B n12d4)
def n12d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 8 170 [0x12ac4]) (by decide +kernel))
  have e4 : 3 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 8 170 [0x6dba716cb6401c0000201]) (by decide +kernel))
  exact hh5 n12B q5 (by decide +kernel)
def n13T:=0x7ae07ae07ae07ae
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x3333,3,[0,3,2],false),(0xcccc,3,[2,0,3],false),(0xf0f,5,[1,3,0],true),(0xa5a5,4,[3,1,0],true),(0xaa55,4,[0,1,2],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6314) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2747) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n5B n5L (by decide +kernel)) (zNil))))))
def n13C:=(BC (C 65536 7 4194304 23 [0x200000440115100446000010000000000080000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 7 8 8 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 6:=by
  have f5:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 4) rfl rfl
  have q5 : L n13T 5 n13d5:=(f5 n13d5 (U 8 170 [0x12481042281dac6d2201]) (by decide +kernel))
  exact hh5 n13B q5 (by decide +kernel)
def n14T:=0x3ce03ce03ce03ce
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n14C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 4 7 9 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh5 n14B q4 (by decide +kernel)
def n15T:=0x2ef0fe002ef0fe
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[4,2,1,3],true),(0x44444444,3,[3,2,4],false),(0xffff0000,4,[0,1,2,3],false),(0x550055,3,[1,2,4],false),(0xaaaa5555,6,[2,1,3,0],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x86420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x29571) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86248) n13B n13L (by decide +kernel)) (zNil)))))))
def n15C:=(BC (C 65536 6 4194304 23 [0x600002900608000010000000000080000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,4,5,6,7,12,13,14,15,17,18,19,21],[0,8,9,10,11,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 6 15 17 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d5:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f5:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 4) rfl rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0xb1a208]) (by decide +kernel))
  exact hh5 n15B q5 (by decide +kernel)
def n16T:=0x1a801a801a801a8
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x3333,5,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n3B n3L (by decide +kernel)) (zNil))))
def n16C:=(BC (C 65536 13 2097152 24 [0x10047080230401142008810043080210401042008100000080108400810000000000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 13 4 12 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f5:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 4) rfl rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0xcba90000000000000876544321100]) (by decide +kernel))
  exact hh5 n16B q5 (by decide +kernel)
def n17T:=0x188018801880188
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zNil)))
def n17C:=(BC (C 65536 12 1048576 25 [0x100471004610045100441004310042100411004080000100211002000000]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 12 3 13 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6:=by
  have f5:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 4) rfl rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact hh5 n17B q5 (by decide +kernel)
def n18T:=0x2ae02ae02ae02ae
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))
def n18C:=(BC (C 65536 1 2 512 [0x0]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 6 10 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n18B q4 (by decide +kernel)
def n19T:=0x2de02de02de02de
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n5B n5L (by decide +kernel)) (zNil)))))
def n19C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 4 7 9 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d4:=F Wd 545 ((U 512 56 [0x19fad485d657]).take 5)
def n19x4:=(B n19d4)
def n19d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh5 n19B q5 (by decide +kernel)
def n20T:=0x3ee03ee03ee03ee
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n2B n2L (by decide +kernel)) (zNil)))
def n20C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 4 8 8 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh5 n20B q4 (by decide +kernel)
def n21T:=0xef2fe000ef2fe
def n21R : List Nat:=[0,1,2,3,4]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,4,20)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,4,[0,2,3,4],false),(0x44444444,3,[3,2,4],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xff00ff,4,[0,2,1,4],true),(0xffff,4,[3,1,0,2],true),(0x550055,3,[1,2,4],false)]
def n21z1 : List SliceD:=[(0x330033,3,[0,2,4],false),(0xf0f,3,[0,1,3],false)]
def n21Z : List SliceD:=(n21z0 ++ n21z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (zAppend (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x86420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x90463) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2856) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n21R n21T n21z1 from zCons (mkMap (m:=0x60402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zNil))))
def n21C:=(BC (C 65536 11 8388608 22 [0x1200001800002800007000010000014802098000020000080000000000080000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[1,2,3,4,5,6,7,9,12,13,14,15,17,18,19],[0,8,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 11 15 17 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=(J (J (J (J (J (V 137) (V 305)) (J (V 361) (V 549))) (J (J (J (V 51) (V 87)) (J (V 91) (V 100))) (J (J (V 101) (V 387)) (J (V 393) (V 516))))) (J (J (V 235) (J (J (V 548) (V 561)) (V 546))) (V 289))) (J (J (V 415) (V 346)) (J (J (V 451) (V 545)) (V 459))))
def n21d3:=F Wd 545 ((U 512 56 [0xe5f0ed321]).take 4)
def n21x3:=(B n21d3)
def n21d4:=F Wd 545 (Y n21w 561 1024 [0x3ca2eb9d86be7702f9bb4b3c1b884])
def n21x4:=(B n21d4)
def n21d5:=F Wd 545 (Y n21w 561 1024 [0x3cd975cd86be5cbae6579f1ccdc57cdc0bf71197cd252f9ba4])
def n21x5:=(B n21d5)
def n21d6:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0xb4b4]) (by decide +kernel))
  have e4 : 6 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 32 102 [0x210424008467800d00c8518c81088431908213142520421084e7ad283b8641903000442108e6120421086310c631084200424]) (by decide +kernel))
  have e5 : 10 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6:=(f6 n21d6 (U 32 102 [0x4a208489426a0517892320d0320c4c1c883004010040102c340040e0cc01]) (by decide +kernel))
  exact hh5 n21B q6 (by decide +kernel)
def n22T:=0x25e025e025e025e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x247) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n5B n5L (by decide +kernel)) (zNil))))))
def n22C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 6 6 10 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 415) (J (V 289) (V 393))) (J (J (J (V 87) (V 545)) (J (J (V 75) (V 387)) (J (V 546) (V 561)))) (J (V 235) (V 346))))
def n22d3:=F Wd 545 ((U 1024 51 [0x19f624eb15e216255a3ac4b]).take 9)
def n22x3:=(B n22d3)
def n22d4:=F Wd 545 (Y n22w 561 1024 [0x137695e9c9d31])
def n22x4:=(B n22d4)
def n22d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh5 n22B q5 (by decide +kernel)
def n23T:=0x1aa01aa01aa01aa
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 5 5 11 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh5 n23B q4 (by decide +kernel)
def n24T:=0x3ca03ca03ca03ca
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[3,0,1],true)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n3B n3L (by decide +kernel)) (zNil)))))))
def n24C:=(BC (C 65536 10 4194304 23 [0x401141004204010680000040086000000000018000040000080000]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 10 6 10 n24X:=hh3 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact hh5 n24B q5 (by decide +kernel)
def n25T:=0x3c8aa0003c8aa
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,10,14),(3,1,9),(4,0,16)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0xf0f0f0f,5,[1,4,3,0],false),(0xa5a5a5a5,6,[0,1,3,4],false),(0xaa55aa55,6,[0,1,2,4],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0xcc33cc33,6,[0,1,2,4],false),(0xf00ff00f,6,[0,1,2,4],false),(0x41414141,5,[1,3,4],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x86420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x56039) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x82642) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x84642) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x64220) n0B n0L (by decide +kernel)) (zNil)))))))))
def n25C:=(IC 16 (BC (C 65536 16 4194304 23 [0x401141006304018810060a00000100410401020000004008500000200000100690401878000000000180000])) (BC (C 65536 6 4194304 23 [0x401ac1006a0401a01006704019700000])))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,3,5,7,11,14,15,16,17],[0,2,4,6,8,9,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 22 9 23 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d7:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 8:=by
  have f7:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 6) rfl rfl
  have q7 : L n25T 7 n25d7:=(f7 n25d7 (U 32 102 [0x2b424e4589605795cd1b16b524a83942110422000222982508822]) (by decide +kernel))
  exact hh5 n25B q7 (by decide +kernel)
def n26T:=0x3e003e003e003e
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zNil))
def n26C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 5 11 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh5 n26B q4 (by decide +kernel)
def n27T:=0xefe00000efe
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12),(4,1,17)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86420) n6B n6L (by decide +kernel)) (zNil))
def n27C:=(BC (C 65536 1 2 512 [0x0]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 1 10 22 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d4:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n27B q4 (by decide +kernel)
def n28T:=0x2eeee0002eeee
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,17,25),(4,2,18)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x86042) n4B n4L (by decide +kernel)) (zNil))
def n28C:=(BC (C 65536 1 2 512 [0x0]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17],[0,4,8,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 1 13 19 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d4:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n28B q4 (by decide +kernel)
def n29T:=0x246024602460246
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zNil))
def n29C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 5 4 12 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh5 n29B q4 (by decide +kernel)
def n30T:=0x3c8fa0003c8fa
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,5,[0,2,4,3],false),(0xf0f0f0f,5,[1,4,3,0],false),(0xff00ff,5,[0,2,1,4],false),(0x11111111,4,[2,4,3],false),(0xa0a0a0a,3,[3,1,4],false),(0xf000f,3,[0,4,1],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x86240) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x68402) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x56039) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x80462) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40062) n2B n2L (by decide +kernel)) (zNil)))))))))
def n30C:=(BC (C 65536 8 4194304 23 [0x28000080000180000e0000100000c0000080000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,3,4,5,6,7,11,14,15,16,17],[0,2,8,9,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 8 11 21 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30d6:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 7:=by
  have f6:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 5) rfl rfl
  have q6 : L n30T 6 n30d6:=(f6 n30d6 (U 8 170 [0x2bae18596524934932911b71850c4301082]) (by decide +kernel))
  exact hh5 n30B q6 (by decide +kernel)
def n31T:=0x7f007f007f007f0
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6241) n3B n3L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 5 7 9 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n31B q4 (by decide +kernel)
def n32T:=0x7f207f207f207f2
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6431) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n3B n3L (by decide +kernel)) (zNil))))))
def n32C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 10 8 8 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (V 346) (J (J (J (V 451) (V 546)) (J (V 548) (V 561))) (V 545))) (J (J (V 235) (V 415)) (J (J (J (V 87) (V 364)) (J (J (V 101) (V 226)) (J (V 387) (V 419)))) (V 289))))
def n32d3:=F Wd 545 ((U 1024 51 [0x16c569213ae2168e245b15a48457]).take 11)
def n32x3:=(B n32d3)
def n32d4:=F Wd 545 (Y n32w 561 1024 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n32x4:=(B n32d4)
def n32d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 6:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n32d3.length:=by decide +kernel
  have f4:=S n32cfg (nx:=n32x3) q3 e3 rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5:=(f5 n32d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh5 n32B q5 (by decide +kernel)
def n33T:=0x2e5f0e002e5f0e
def n33R : List Nat:=[0,1,2,3,4]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,5,21)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[3,4,1,2],false),(0x33333333,6,[2,3,0,4],false),(0xcccccccc,4,[4,3,0,2],false),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,4,[0,1,4,2],false),(0xffff,4,[3,0,1,2],true)]
def n33z1 : List SliceD:=[(0xffff0000,4,[0,1,2,3],false),(0x22222222,3,[2,4,3],false),(0x44444444,3,[2,3,4],false),(0x5050505,3,[1,3,4],false),(0xaaaa5555,6,[1,2,3,0],false),(0xcc33cc33,6,[2,1,0,4],false),(0x3333,3,[3,0,2],false),(0xff0000,3,[0,1,2],false)]
def n33z2 : List SliceD:=[(0x21212121,5,[0,4,3],false)]
def n33Z : List SliceD:=(n33z0 ++ (n33z1 ++ n33z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (zAppend (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x84620) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x53861) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84307) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x35816) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x84163) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x70842) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x3964) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n33R n33T n33z1 from zCons (mkMap (m:=0x18642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x46301) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x84347) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n33R n33T n33z2 from zCons (mkMap (m:=0x46202) n0B n0L (by decide +kernel)) (zNil))))
def n33C:=(IC 16 (BC (C 65536 16 8388608 22 [0x520043400002c0000680000200000a000020000038000052008ea401164000020000010000000000180000180000])) (BC (C 65536 8 16777216 21 [0x290066110066700000800000110047600000610041780000])))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[1,2,3,8,9,10,11,12,14,17,18,19,21],[0,4,5,6,7,13,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 24 13 19 n33X:=hh3 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (J (V 545) (V 235)) (J (V 289) (V 346))) (J (J (J (J (J (V 561) (V 46)) (V 439)) (J (J (V 77) (V 232)) (J (V 397) (V 546)))) (V 415)) (J (V 459) (J (J (J (J (V 48) (V 61)) (J (V 62) (V 73))) (J (J (V 175) (V 226)) (J (V 433) (V 442)))) (J (J (J (V 501) (V 516)) (J (V 549) (V 550))) (J (V 444) (V 548)))))))
def n33d5:=F Wd 545 (Y n33w 561 1024 [0x2dfeffb7e3772dbdfdc59ca071ca121d53387724e2e5038b94a61])
def n33x5:=(B n33d5)
def n33d6:=F Wd 545 (Y n33w 561 1024 [0x2dfbb99fbc7b5ee37f759ca077294877295c3b942e1dca121dca470ee521])
def n33x6:=(B n33d6)
def n33d7:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 8:=by
  have f5:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 4) rfl rfl
  have q5 : L n33T 5 n33d5:=(f5 n33d5 (U 32 102 [0x746111a44208421108b04a529]) (by decide +kernel))
  have e5 : 9 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (U 64 85 [0x30c320120155041c0412481084041400080830c24ce0900420823422022420c21023421420020822010412575890412582410411012842c50403000410830c2,0x309821538208808308109e08408d08508008208104208108238808908308408d08b14208c0020820900410410830850c80c90c20941030ca2830cb1430cc003,0x51500c30c22024031430d92430d220371d0822830c40030c515f4030c30c20420cf04120120104140805b04428128421504100b04530100140805d0da042481,0x100204014012c72c641018600018118605139038e00038139f04638638104820804804a1091002401504030830820900c304a0c31000c3]) (by decide +kernel))
  have e6 : 11 = n33d6.length:=by decide +kernel
  have f7:=S n33cfg (nx:=n33x6) q6 e6 rfl
  have q7 : L n33T 7 n33d7:=(f7 n33d7 (U 64 85 [0x69885e28a28a28a28a2cb2cb2cb2e22cb28a28a49281d6d97dc28a28a2cb2cb]) (by decide +kernel))
  exact hh5 n33B q7 (by decide +kernel)
def n34T:=0x3c203c203c203c2
def n34R : List Nat:=[0,1,2,3]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xff,4,[2,0,1],false),(0xc3c3,4,[3,0,1],true)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x275) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n3B n3L (by decide +kernel)) (zNil)))))
def n34C:=(BC (C 65536 6 2097152 24 [0x30000010021080104000000000080000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 6 5 11 n34X:=hh3 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d5:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 6:=by
  have f5:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 4) rfl rfl
  have q5 : L n34T 5 n34d5:=(f5 n34d5 (U 8 170 [0x124924ad8c2000040001000]) (by decide +kernel))
  exact hh5 n34B q5 (by decide +kernel)
def n35T:=0x8e8e8e8e8e8e8e8e
def n35R : List Nat:=[0,1,2]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  zNil
def n35C:=(BC [])
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 0 4 4 n35X:=hh3 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35d3:=F Wd 545 ((U 512 56 [0x56a42eb]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 4:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n35B q3 (by decide +kernel)
def n36T:=0x8e008e008e008e
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0xff,4,[0,1,2],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x642) n35B n35L (by decide +kernel)) (zNil))
def n36C:=(BC (C 65536 1 2 512 [0x0]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 1 4 12 n36X:=hh3 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 5:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n36B q4 (by decide +kernel)
def n37T:=0x8ee08ee08ee08ee
def n37R : List Nat:=[0,1,2,3]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x6042) n35B n35L (by decide +kernel)) (zNil))
def n37C:=(BC (C 65536 1 2 512 [0x0]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 1 7 9 n37X:=hh3 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 5:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n37B q4 (by decide +kernel)
def n38T:=0x1ee01ee01ee01ee
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n38C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 5 7 9 n38X:=hh3 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38d4:=F Wd 545 ((U 512 56 [0xcfd6a42eb]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 5:=by
  have f4:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 3) rfl rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh5 n38B q4 (by decide +kernel)
def n39T:=0x7f2f20007f2f2
def n39R : List Nat:=[0,1,2,3,4]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,3,4],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xff00ff,6,[0,1,2,4],false),(0xaa00aa,3,[1,2,4],false),(0xaaaa5555,5,[2,1,3,0],false)]
def n39z1 : List SliceD:=[(0x3030303,3,[0,4,3],false),(0x330033,4,[4,0,2],true),(0xf000f,3,[4,0,1],false)]
def n39Z : List SliceD:=(n39z0 ++ n39z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (zAppend (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x86214) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x60431) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86248) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n39R n39T n39z1 from zCons (mkMap (m:=0x46002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20064) n2B n2L (by decide +kernel)) (zNil)))))
def n39C:=(BC (C 65536 11 8388608 22 [0xa000024000050000070000000000100000180000200000c0000200000080000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,4,5,6,7,9,12,13,14,15,16,17,18],[0,2,3,8,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 11 13 19 n39X:=hh3 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d6:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7:=by
  have f6:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 5) rfl rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (U 16 128 [0xa9299251515215823131213213141107060202055501043031]) (by decide +kernel))
  exact hh5 n39B q6 (by decide +kernel)
def n40T:=0x1fee02001fee02
def n40R : List Nat:=[0,1,2,3,4]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,0,16)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,6,[2,4,0,3],false),(0x44444444,4,[3,2,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xff00ff,5,[4,0,1,2],false),(0xffff,4,[0,1,2,3],false),(0x22222222,3,[2,3,4],false),(0x88888888,4,[3,2,4],false)]
def n40z1 : List SliceD:=[(0x5050505,4,[4,1,3],false),(0xa0a0a0a,4,[4,1,3],true),(0x50505050,5,[1,3,4],false),(0xaa55aa55,5,[1,2,0,4],false),(0xaaaa5555,5,[0,3,2,1],false),(0xc3c3c3c3,6,[0,3,1,4],false),(0x3030303,3,[0,4,3],false),(0x30303030,5,[0,3,4],false)]
def n40z2 : List SliceD:=[(0x330033,3,[4,0,2],false),(0xcccc3333,5,[1,3,0,2],false),(0xf0f,3,[0,1,3],true),(0xa050a050,4,[0,1,4],false),(0xc030c03,4,[4,0,1],true),(0xc030c030,4,[1,0,4],false),(0xa00aa00a,4,[4,1,2],true),(0x30300303,4,[0,3,2],false)]
def n40z3 : List SliceD:=[(0xf0000f,4,[0,2,1],false)]
def n40Z : List SliceD:=((n40z0 ++ n40z1) ++ (n40z2 ++ n40z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (zAppend (zAppend (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x84631) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x48307) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x62410) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x68035) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x20864) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x9642) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62411) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n40R n40T n40z1 from zCons (mkMap (m:=0x26050) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x27051) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x24692) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x84662) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n40R n40T n40z2 from zCons (mkMap (m:=0x20604) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x35837) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62142) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x27074) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x62124) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x27751) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64602) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n40R n40T n40z3 from zCons (mkMap (m:=0x40462) n5B n5L (by decide +kernel)) (zNil))))
def n40C:=(IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x200000180000500000400000100000090065900000090062090061600000280000080000000000700000800000300000])) (BC (C 65536 16 16777216 21 [0x510045b0000052624451004451004209004751004052654009004451002258000009006a480000090066c00000980000]))) (IC 16 (BC (C 65536 16 16777216 21 [0x510041490021010061028f2199002179004511002349004578000051002101002151004719006b510046526045190069])) (IC 16 (BC (C 65536 16 8388608 22 [0x2008fe4010bc80207a6540150cd5840184542b579002214808e291d0088010810045151a80240103c8023ca6b21])) (BC (C 65536 15 16777216 21 [0x5247465100438800001a8f41190041a00000a80000680000380000b800007900467a60457a62447900440a6662])))))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[1,9,10,11,13,14,15,16,17,18,19,20],[0,2,3,4,5,6,7,8,12,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 79 12 20 n40X:=hh3 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (J (J (J (J (V 137) (V 397)) (J (V 550) (J (V 302) (V 561)))) (V 235)) (J (V 545) (J (V 547) (J (J (J (V 70) (V 79)) (J (V 187) (V 300))) (V 77))))) (J (J (V 305) (V 546)) (V 346))) (J (J (V 415) (J (J (J (J (J (V 439) (J (V 511) (V 48))) (V 80)) (V 548)) (J (V 510) (J (V 551) (V 444)))) (J (J (J (J (V 27) (V 46)) (J (V 69) (V 71))) (J (J (V 147) (V 451)) (J (J (V 49) (V 81)) (J (V 149) (V 292))))) (J (J (J (J (V 299) (V 303)) (J (V 304) (V 417))) (J (J (V 427) (V 430)) (J (V 446) (V 467)))) (J (J (J (V 518) (J (V 13) (V 67))) (J (J (V 68) (V 136)) (J (V 150) (V 189)))) (J (J (J (V 249) (V 252)) (J (V 291) (V 423))) (J (J (V 424) (V 428)) (J (V 442) (V 481))))))))) (J (V 459) (J (J (J (J (V 296) (J (V 445) (V 501))) (V 549)) (V 516)) (V 289)))))
def n40h : Code:=(J (J (J (V 79) (V 0)) (J (V 11) (J (J (J (J (J (V 52) (J (V 21) (V 55))) (V 36)) (J (J (J (V 74) (J (J (V 67) (V 78)) (V 43))) (V 30)) (J (V 63) (V 16)))) (V 19)) (J (J (J (J (V 23) (V 53)) (J (J (V 37) (V 48)) (J (V 64) (J (V 54) (V 72))))) (V 41)) (V 13))))) (J (J (J (V 3) (J (V 9) (J (J (V 8) (J (V 7) (V 47))) (J (J (V 70) (J (J (V 75) (V 77)) (V 38))) (J (V 14) (V 20)))))) (V 1)) (J (J (J (V 15) (V 2)) (V 5)) (J (J (J (J (J (V 26) (V 28)) (J (J (V 49) (V 42)) (J (V 50) (J (V 29) (V 40))))) (V 10)) (J (J (J (J (J (V 51) (V 71)) (J (V 76) (J (V 22) (V 33)))) (J (J (J (V 35) (V 44)) (J (V 56) (V 66))) (J (J (V 68) (V 69)) (J (V 73) (J (V 24) (V 25)))))) (V 31)) (V 12))) (J (J (J (V 18) (J (J (J (J (J (V 27) (V 57)) (J (V 58) (V 59))) (J (J (V 60) (V 61)) (J (V 62) (V 65)))) (V 32)) (V 6))) (J (J (V 34) (V 39)) (J (J (V 45) (V 46)) (V 17)))) (V 4))))))
def n40j : Code:=(J (J (J (J (J (V 10) (V 160)) (J (J (J (J (J (V 51) (V 71)) (J (V 76) (J (V 22) (V 33)))) (J (J (J (V 35) (V 44)) (J (V 56) (V 66))) (J (J (V 68) (V 69)) (J (V 73) (J (V 24) (V 25)))))) (V 31)) (V 12))) (J (J (V 4) (V 161)) (J (J (V 18) (V 165)) (J (J (J (J (J (J (V 27) (V 57)) (J (V 58) (V 59))) (J (J (V 60) (V 61)) (J (V 62) (V 65)))) (V 32)) (V 6)) (J (V 34) (V 39)))))) (J (J (J (V 159) (J (J (V 170) (J (V 45) (V 46))) (V 166))) (V 5)) (J (J (J (J (V 17) (J (V 52) (J (V 21) (V 55)))) (J (V 36) (J (J (V 74) (J (J (V 67) (V 78)) (V 43))) (V 30)))) (V 3)) (J (J (V 164) (V 163)) (V 11))))) (J (J (V 79) (J (J (J (J (J (V 63) (V 16)) (V 167)) (J (V 169) (J (V 23) (V 53)))) (V 19)) (J (J (V 162) (J (J (J (V 37) (V 48)) (J (V 64) (J (V 54) (V 72)))) (V 168))) (V 13)))) (J (J (J (J (V 41) (J (V 8) (J (V 7) (V 47)))) (V 0)) (J (V 9) (J (J (J (V 70) (J (J (V 75) (V 77)) (V 38))) (J (V 14) (V 20))) (J (J (V 26) (V 28)) (J (J (V 49) (V 42)) (J (V 50) (J (V 29) (V 40)))))))) (J (V 1) (J (V 15) (V 2))))))
def n40g : Index (Nat × Nat):=(IB 6 (IL [(1,1),(11,11),(11,0),(0,3),(4,4),(5,5)]) (IL [(0,11),(0,0),(3,0),(3,3),(1,11),(11,1)]))
def n40d3:=F Wd 545 ((U 1024 51 [0x811bd4841b]).take 4)
def n40x3:=(B n40d3)
def n40d4:=F Wd 545 (Y n40w 561 1024 [0x6ed1ca99dc0fe8f17d3de05b52ef145472b25173515675321fc7119f1ccf51a397d3c51695c5e46a3472cb90ff443ff95bfc4d0d])
def n40x4:=(B n40d4)
def n40d5_0:=F Wd 545 (Y n40w 561 1024 [0x14d4671797a8ce236a5cef8a3be3cc2a2ace2a6483fd3df1169ef89ca78bd8aef863de0791a973898ce60c643fd5cef8a38bd877c794cef4d0d46717d33be13d,0x1f6d5de261c4c18f10758c907fabbadf8abbde0788ab95f5255764be9974fc55d9f029cecfc45a64bd8cf81e66a3398ce2fa677c0e238317d3837c53c5ec7be3c,0x2ccacc041fd3bae76dd9ef5d9de74e63393ac6747597398319db9f09767437a97706fabb39da02338bebd4ba0f7c5b519c5577be22a5def89c455cefa9c54ce2,0x37])
def n40d5_1:=F Wd 545 (Y n40w 561 1024 [0x23dbcf755cb77d4b15660c48cfd3a9a3962150eeb9db7677becef3a65bb831533893b4ce28ed5ce2614ce2dcf])
def n40d5:=(n40d5_0 ++ n40d5_1)
def n40x5:=(I 64 (B n40d5_0) (B n40d5_1))
def n40d6_0:=F Wd 545 (Y n40w 561 1024 [0x1f1192faba0ab9df53f14cfc16d33e0533f1e66a338be99df09a8cef836a33be30a8ce2fa55ae3b3a56717c533be17299df05b4cef029ef8f23519c5f4cef80d,0x16778fb097677c77a97677c2e25d9df0ed4bb3be0b52eccacc1bc04677c454677c4e2338be9d6996ee7bb555ae3b5683ea83053a56714acef6fb19df3ec533bc0,0x3775a583d6b02f06b742eaa17c741ebe087fae7bbeb3b7f67bb059dd76777ececba65bb9d56b8ecc1997667660c4c673063397dfa])
def n40d6_1:=F Wd 545 (Y n40w 561 1024 [0x5572bea71236c381d57665660c54ce2614ce20ed3241fd1b77c0e8])
def n40d6:=(n40d6_0 ++ n40d6_1)
def n40x6:=(I 64 (B n40d6_0) (B n40d6_1))
def n40d7:=F Wd 545 (Y n40w 561 1024 [0x16717a3ad2cba0aa18ee77d6760a65660cc6717c233be17119df057f04677c16a33be090e08cef0119df1e233f19a8cef88d])
def n40x7:=(B n40d7)
def n40d8:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 9:=by
  have f3:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 2) rfl rfl
  have q3 : L n40T 3 n40d3:=(f3 n40d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n40d3.length:=by decide +kernel
  have f4:=S n40cfg (nx:=n40x3) q3 e3 rfl
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 128 73 [0x13d4a960c14a960a584f6b3c58b]) (by decide +kernel))
  have e4 : 17 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5 : L n40T 5 n40d5:=(A (f5 n40d5_0 (U 128 73 [0x2c162c50100040811aac08b0216a53082972faa08f0017525d3bb4ee51160058b0142893264e9376e2c5b76e2db8b00009936c2db36013e80b9e2c59302e8000,0x204a40a9020548150a548252a4140816a029972c829b3001290204081036008102761560274081855ce9e042c01d20082800a0058b013c580000058102040ac,0x2ee00002ee5da96ed5960c580b162c58b160020a16ad58b176c285a6040810228000002c5d0bc0000b020400205694d952a54a952a57295cb83ae52a40a9,0xa37c00bae0011e002c01004605804240100]) (by decide +kernel)) (f5 n40d5_1 (U 128 73 [0x6d80156c00a02a892e5f6168102000000156f820549a3468d1a336acdab36ad1980002c01e042c03978005823c05d80162c05d868400b3c085801778580]) (by decide +kernel)))
  have e5 : 80 = n40d5.length:=by decide +kernel
  have f6:=S n40cfg (nx:=n40x5) q5 e5 rfl
  have q6 : L n40T 6 n40d6:=(A (f6 n40d6_0 (G 159 n40g (Y n40j 79 256 [0xbd4cab9ab1cb64ac544db6aa9ad8ecee07677e3bf58ef27503285ff5afecac6877e3b24ced48aa1a81c3b3b3bf5b286df1ddb274f3125ff5afeae1dcebd162dc,0x172429ae17592bc48e0999b8c9e5b2ef037b27c7358f048798e687393ce193af9a8a5d360582e213c78ef00e2c7c5debfe62a64f4ba59359a960ad1a39eb7bf9a,0x3dab115c7eb3636dcc533768842809849203d4c58f8bb0affa153275f2c06af321bb655712feb5fd2cacae2d17108c85d2ebc5c4f1e381c55f8bbd7fc89c9c93,0x561fc3582ad6b7ad7f5fd90b31aa90a26cf93eddbf6dedc36f6fd6db952a065cb11cbfdaa915afea2a6dfb6c93db632ca6ac46dfb6f6fd67c9f6ed49e630d65f,0x5c4b86ff0fef9b70d7f5fd1a3ffdd6de5d1ac3582ad6b635ad6bfafed45db8ba3fa3fbfdff80f01b8787478478fe3ec78c7ffff87fc7d6eb756ab5a8b5913d7f,0x1ffebff896b5badc3f87f050c1436e2e0437fbf0d38fa3ff6d21b6170de1bad6bfafe8c3050c143468dc8a30ccdf0fe663331f1ad6b70dfff70dc5f7fb860ae2,0x1632f4cb4d0a6a754b28f2667265f8e582ee65da8a6313080e67f6477f330c9d946b2ee05c16a0b57a82ba347f7228fee8fee25ff8468ebfafd8eb5ad7e0b5fa3,0x17bddd0bad698f620c1a170f742fcbcafca8c8dcafa732f06c0a39df4b742eb25ecb9c997774739cb79861c0afd2ea74657aa74f4ef45e814497cd7aa756291a,0x185fce8ca64c65b2f86a9b2c86ed573d597fb54d5c7eb4b1ea2ad17782ed64f6a65dcb217627b75263d931e89899318203c1fd91dfc79c988926619e31e4cc326,0x107a08cdc4e64c732f065fbfefdb8d1e8220980809d280a05065cc108587ff5fbf723d053bbbba129a2f315dae17d2da5b09ecf67b30c81863f133d532503df85,0xbd3399d5dae7658f7750c57f20e7a8b35fa59c7329d4a6538e99d72d53a65b3d2de73d02bf4b38ca9995e3aca30c7a5be7473d02bf4ba9d78e98ddaae4ea8a3c,0xd7f5a2cb2e1a6be4376a7051c706fc2fdbcded11e04c130026c6a000f4fe600d1c71c7419932619b8c901b9b29aed78e69c324f33882a8618d1394a528c73329,0x1fbde09828000597290002a60715ed2ce1a39e8477d742a39cea539deaf57ad53a155ca3018a34528e8a3448efae977744aa578e3a675cb54e86ed4e0a38e0df,0x1bdcddf4f813c6e3017c344e42104e8151cf4e1bf0bf7bc13065728003cc047d2ff1274cee51f0be89ca654e07106fd7f57fa99657275931ac376154c0e20df85,0x11060d0b406a1d0bdd0bbde87f2bf2bbef68dca8dcafa28])) (by decide +kernel)) (f6 n40d6_1 (Y n40h 79 256 [0x1b31b55aada86dfd8ad8ea1744708d115408c18306d3b4ed69cc8b4c6c2c763c4c78c763c4c782c79363c539755dd1ddb6da53752ad1a47e75b4aea495a954a49,0xcfd7d36616348ad006cbc9f1a2cd8b6fec56cb0f0f5dc480b527c56030464ac425859dad315601c1c9070720e421c1df0e890747616d96c11811660592d3b7d6,0x144e4af3e5dd1d8c96d29b19136c91dadc39b520c965898732d7803de059317d3f4dc051e28092415c480a3c709ff3c53c2793ce89e704f5ebcf6c98a3edb6db5,0xaf09d1363c924b66dfb36fd97216fafd9b79bd237a46f48de91bd1bd1bd237a498454abd0b382fff773e3ee7c7f5495ae23c7afdcd272272a91395a91395272,0x1fffefc12493d8]) (by decide +kernel)))
  have e6 : 73 = n40d6.length:=by decide +kernel
  have f7:=S n40cfg (nx:=n40x6) q6 e6 rfl
  have q7 : L n40T 7 n40d7:=(f7 n40d7 (Y n40h 79 256 [0x1f19dde4cefbefba8818c631defef2f12f46318ea98aae2db6997a5f55017ab02fa31d2f2f2f2faa40bd602a8b1606318ebcee318efbc31ef7f5557f50c688d5,0x6c719a00d31a3247b208ce019c0f18ee2c3706d1ba7d7e4ef7f1ead330fda8c362ca15ae81b101af832c20c8ccb00336dedbdb7b6e65786ec62c65e7779dfde,0xfbc942f7eaa43452ac81483a0731edfdbf9786fef6ffffffffffffffffe5e5e5e5badd7fdf51031b706d03bb4a6c6ba12de2326c7b60b18f6903d23e326e3358,0x7ff4da569249493ffffffffff634ae04257ba55f930bdfd7d21b14ac7477bfbfce72f46e5c7e75fdfdffeabfbfbfa92552a9257ffffebd04ac384afff5e77495,0x1183a3bdfdf6dedb71daa8a59628a4182861118360c18730647902322008c435e771119eb088cfc18a0c1196a61d45da5375caf84d7d72945d1745d7ff7ffffe9,0x57e7ff17e0fe0c423108c423108c4231088c19ef8cf8cb540ee2ed29bb593eb26e2b5144c533f3f3c60dc18306261cc1910d8c46e0808dee91bb246ff06d41b1,0x11fec781abfb4d87b70efc2e8c746fc343950311ab4c3c3a6b9887930f82b38550fa1f05b7b6f6b6feb6e313c08c7b02316c08c188cf584463cee23ffc5f9ffc,0x8e100c50db7b6f61183371b5b7f5b75145060cfc5145149e11822306088c460c18730641d8ec0018da80ec63b694dd1a463a3b791ee9f0fc9deeebf8bb6d57f,0x88cf08c11832c30e60c892d0a9428ad22c30bffddcd7ee6bfd617496f6b00afafdcdffeafd5faafefff7f7f52486a4295a95492fdffe587d7e8c5902320c0b40,0x2bff5fffffffffff5ffaffffff8a48524924924925fffff2e3ebff142e20460c18b58561121f8786c23063c8ee36dedbdadbfadba83067e28a28a28a08c1823e,0xfe77513c509c73c309e8f3d79c5e02ae3181577715e24571d78403af5ebd79dd057940fa27fffee412490d360571141fc7942e92dd6cd7ecd7ecb08afafd9af,0x5bc0e380fcf3eaf59af59f2cf9646b35eb3ef7bdef7bc3f786b3ef57f964631b706a0da1b836818e000c7eafbd3fd5f7a7d7a7d7a78d8853e38571a761f9d468,0x2e01604a0931eb7ade6316aff585400c9015c032206bec3202dfffe5c7fffffe587ffffffdfffbfff7bde]) (by decide +kernel))
  have e7 : 17 = n40d7.length:=by decide +kernel
  have f8:=S n40cfg (nx:=n40x7) q7 e7 rfl
  have q8 : L n40T 8 n40d8:=(f8 n40d8 (U 128 73 [0xa33eed81a3868e1b4075e1a3aa04b812984b4113841a12b0db636a8db23468d1a342521b7eb84]) (by decide +kernel))
  exact hh5 n40B q8 (by decide +kernel)
def n41T:=0x254de000254de
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0xaaaaaaaa,4,[2,1,4,3],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,6,[3,2,1,0],true),(0x99999999,4,[2,0,3,4],false),(0xaa00aa,3,[2,1,4],false),(0xaaaa5555,5,[1,2,3,0],false)]
def n41z1 : List SliceD:=[(0x330033,4,[0,4,2],false),(0x3333,4,[2,3,0],false),(0xf000f,3,[0,1,4],false),(0xf0f,3,[1,0,3],false),(0xff,4,[0,2,1],true),(0x22221111,4,[2,3,0],false),(0xa0a0505,4,[1,3,0],false),(0x30033003,4,[0,4,2],false)]
def n41Z : List SliceD:=(n41z0 ++ n41z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (zAppend (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x68341) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x2469) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86244) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n38B n38L (by decide +kernel)) (zNil))))))))) (show hh0 n41R n41T n41z1 from zCons (mkMap (m:=0x40602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x463) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x64206) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64026) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46602) n3B n3L (by decide +kernel)) (zNil))))))))))
def n41C:=(IC 16 (BC (C 65536 16 8388608 22 [0xe000002401860801089004292008f20000200000380000b000006000030000030000020000140000040000000000])) (IC 16 (BC (C 65536 16 8388608 22 [0xd00000240199000002100634200ce64010888021710047c2008b891509c8010c1004712008184010940000110066])) (BC (C 65536 3 8388608 22 [0x184011848032780000]))))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[]],[1,2,3,4,6,7,10,12,14,17],[0,5,8,9,11,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 35 10 22 n41X:=hh3 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (J (J (J (J (J (V 561) (V 59)) (V 87)) (J (V 169) (J (V 66) (V 74)))) (J (J (J (V 140) (V 143)) (J (V 293) (V 387))) (J (J (V 465) (J (V 45) (V 58))) (J (J (V 69) (V 76)) (J (V 100) (V 305)))))) (V 289)) (J (V 235) (V 415))) (J (J (J (J (V 61) (V 548)) (J (J (J (J (V 361) (V 395)) (V 44)) (V 225)) (J (V 480) (J (V 84) (V 549))))) (V 459)) (J (J (V 346) (J (V 546) (J (V 137) (V 547)))) (J (V 545) (V 393)))))
def n41d3:=F Wd 545 ((U 1024 51 [0x72d893ac42885e0891d1624eb0f62167ce122622484e10f42c]).take 20)
def n41x3:=(B n41d3)
def n41d4:=F Wd 545 (Y n41w 561 1024 [0x15ddea13ddea43b3bd2eefa5777a0dbdd1072f7e2b87bf1707a7130767c9838977e34e52bbf105df4d85efa0c07df12c3e8a95ef8e34daf4502f44e57fe4e20c9,0x2cef])
def n41x4:=(B n41d4)
def n41d5:=F Wd 545 (Y n41w 561 1024 [0x7e371c54bddf120f71c521eefeeef3ed9c7136f71c4f0f77c503ddf1b8e272f4e2e0f4e2387bf1be712ec42174e26d74e2802f4e20c07a710761f7c779de7149,0x6e89feeefd1db3a37049f771a889ee])
def n41x5:=(B n41d5)
def n41d6:=F Wd 545 (Y n41w 561 1024 [0xddfdddf1bb41f771fc44f74421ee389b7b8e281e9c41])
def n41x6:=(B n41d6)
def n41d7:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 8:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 2 512 []) (by decide +kernel))
  have e3 : 5 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 64 85 [0x40798d9cd9169e69639935a5263914910523]) (by decide +kernel))
  have e4 : 25 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 64 85 [0x19cd800000c30b0001000242cc2d930b2edbec32b3135e315902e2cb319082659b05c53ad217024251479441e914969a1e85741e41479479e8d49909de41e407,0xa97d17e735c1e4138eecf3b1372102ea9bf7081b81b75d978010f90a828a296b09589db7295ecae0924308106724f002e0d1e6000ea5d577fa1c8]) (by decide +kernel))
  have e5 : 28 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6:=(f6 n41d6 (U 64 85 [0x331c4249102bfb0800010436c3c4f6e868200008721b1c469a100001bfa04208565c64530b32a64cb2b30071c700140a00640a403047041449846449c4305144,0x40410012800002440000000010070a20870411c204108728a1c2a892490810410470870830820c20810c10c20c204a041d7404a292a49489440001147288f0a,0x91170ca0d70c90c104128124208308104206b240bc0e03c7d0f40403c01c0b840001440041000f6000043f4f0000000000020002801c0b44000144000c80084,0x175d75d794a28a5d72495c10412810410412410430415ca2975ec249257df0fb90750410411e42a32851ca109]) (by decide +kernel))
  have e6 : 8 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7 : L n41T 7 n41d7:=(f7 n41d7 (U 64 85 [0x14514514374314318314128114124198306aa4115d7451631861850e4a030659c1]) (by decide +kernel))
  exact hh5 n41B q7 (by decide +kernel)
def n42T:=0x3feaaa003feaaa
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,0,16)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x3030303,3,[0,4,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,4,[2,4,1,0],true),(0xc0c0c0c,3,[0,4,3],false),(0x30303030,3,[0,4,3],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x46002) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x50278) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x46012) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46102) n2B n2L (by decide +kernel)) (zNil))))))
def n42C:=(BC (C 65536 13 4194304 23 [0x9006b2401a4900632401809004224010500000800001800002000000000024018890061]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,3,5,7,9,11,13,14,15,16,17,18,19,20,21],[0,2,4,6,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 13 15 17 n42X:=hh3 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d6:=F Wd 545 ((U 512 56 [0x1cbcfd6a42eb]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 7:=by
  have f6:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 5) rfl rfl
  have q6 : L n42T 6 n42d6:=(f6 n42d6 (U 16 128 [0xc6b65252625642426246323223332a11009687625522442]) (by decide +kernel))
  exact hh5 n42B q6 (by decide +kernel)
def n43T:=0x5f0fffeecfcfc8cc
def n43R : List Nat:=[0,1,2,3,4,5]
def n43E : List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,10,14),(3,2,10),(4,0,16),(5,1,33)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x5555555555555555,8,[1,2,4,5,3],true),(0xaa00aa00aa00aa,5,[4,5,2,1],true),(0x3333333333333333,6,[3,0,4,5,2],false),(0xf0f0f0f0f0f0f0f0,7,[3,0,5,4,1],true),(0xff00ff00ff00ff00,8,[1,4,0,2,5],true),(0xffff0000ffff0000,5,[0,3,5,1,2],true),(0xffffffff,5,[4,2,0,3,1],true),(0x9999999999999999,7,[3,4,5,2,0],true)]
def n43z1 : List SliceD:=[(0x22002200220022,3,[5,4,2],false),(0x4444444444444444,7,[2,4,5,3],true),(0x505050505050505,4,[1,3,5,4],true),(0x5050505050505050,4,[3,5,4,1],true),(0xa000a000a000a0,3,[1,5,4],false),(0x55005500550055,4,[2,4,5,1],true),(0x5500550055005500,4,[1,2,4,5],true),(0xaa00aa00aa00aa00,5,[4,5,2,1],true)]
def n43z2 : List SliceD:=[(0xaaaa5555aaaa5555,8,[5,3,1,0,2],true),(0x555500005555,4,[5,3,2,1],true),(0x5555000055550000,4,[1,5,3,2],true),(0x55555555,4,[4,2,3,1],true),(0x5555555500000000,4,[1,4,2,3],true),(0x3030303030303030,4,[3,0,4,5],false),(0x33003300330033,4,[5,4,0,2],false),(0x3300330033003300,4,[2,4,0,5],true)]
def n43z3 : List SliceD:=[(0xcc00cc00cc00cc00,7,[2,4,5,0],true),(0xcccc3333cccc3333,7,[0,3,5,2,1],true),(0x3333333300000000,5,[0,4,3,2],true),(0xf000f000f000f0,4,[4,5,0,1],false),(0xf000f000f000f000,4,[4,5,0,1],true),(0xf0f00000f0f,5,[1,3,0,5],true),(0xf0f00000f0f00000,4,[3,5,0,1],false),(0xf0f0f0f00f0f0f0f,9,[3,0,1,4,2],true)]
def n43z4 : List SliceD:=[(0xf0f0f0f000000000,4,[3,0,1,4],true),(0xff0000ffff0000ff,8,[3,5,0,2,1],true),(0xff000000ff000000,4,[1,5,0,2],true),(0xff00ff00,4,[4,2,0,1],true),(0xff00ff00000000,4,[0,4,1,2],true),(0xffff00000000ffff,7,[1,0,3,2,4],true),(0x2200220022002200,3,[5,4,2],false),(0xa000a000a000a000,3,[1,5,4],false)]
def n43z5 : List SliceD:=[(0x50500000505,3,[1,3,5],true),(0x5050000050500000,3,[1,5,3],true),(0x55005500,3,[4,2,1],false),(0x55005500000000,3,[1,4,2],false),(0x3030303000000000,3,[3,0,4],false),(0x33003300000000,3,[0,4,2],false),(0xf0000000f0000000,3,[1,5,0],false),(0x9999000099990000,5,[3,0,5,2],true)]
def n43z6 : List SliceD:=[(0x8484848484848484,6,[4,5,3,0],true),(0xa500a500a500a5,6,[4,5,0,1],true),(0xa500a500a500a500,6,[1,4,5,0],true),(0xa5a5a5a500000000,5,[4,1,3,0],true),(0x8888444488884444,6,[2,5,3,0],true),(0xaa005500aa005500,6,[1,0,5,2],true),(0x8888888844444444,6,[2,4,3,0],true),(0xaa00aa0055005500,6,[1,4,0,2],true)]
def n43z7 : List SliceD:=[(0x4141414141414141,6,[1,5,3,4],true),(0xc300c300c300c3,6,[0,1,4,5],true),(0xc300c300c300c300,6,[1,4,0,5],true),(0xc3c3c3c300000000,6,[4,0,3,1],true),(0xc030c030c030c03,5,[0,1,5,4],true),(0xcc330000cc33,5,[0,5,2,1],true),(0xc0c03030c0c03030,6,[0,3,5,1],true),(0xcc003300cc0033,5,[0,5,2,1],true)]
def n43z8 : List SliceD:=[(0xcccc333300000000,5,[0,1,3,2],true),(0x3003300330033003,6,[4,0,5,2],false),(0xf00ff00f00000000,6,[2,4,1,0],true),(0x5050050550500505,6,[5,2,1,3],false),(0x3030030330300303,4,[3,0,2,5],false),(0xc0c00c0cc0c00c0c,6,[5,0,3,2],true),(0xf0000f00f0000f,4,[2,5,0,1],false),(0xf0000f00f0000f00,6,[1,0,2,5],true)]
def n43z9 : List SliceD:=[(0xf0f00f0f00000000,4,[3,0,1,2],true),(0x5050505005050505,6,[1,2,4,3],true),(0x3030303003030303,6,[0,3,2,4],true),(0xc0c0c0c00c0c0c0c,6,[4,0,3,2],true),(0xf0f000000f0f,5,[1,3,0,2],true),(0x3300003333000033,6,[2,0,5,3],false),(0xf00000f0f00000f0,6,[3,5,0,1],true),(0xff0000ff00000000,5,[0,3,1,2],true)]
def n43z10 : List SliceD:=[(0xaa00aa0000aa00aa,5,[3,4,1,2],true),(0xff00000000ff0000,4,[1,3,0,2],true),(0x5555000000005555,6,[1,2,3,4],true),(0xcccc00000000cccc,6,[4,0,3,2],true),(0xf0f000000000f0f0,4,[3,4,0,1],false),(0xff0000000000ff00,6,[1,0,2,4],true)]
def n43Z : List SliceD:=(((n43z0 ++ n43z1) ++ (n43z2 ++ (n43z3 ++ n43z4))) ++ ((n43z5 ++ (n43z6 ++ n43z7)) ++ (n43z8 ++ (n43z9 ++ n43z10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (zAppend (zAppend (zAppend (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x86a530) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x520781) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x962a04) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x7931a4) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0xa51937) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x715b82) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x394a6) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x7539aa) n30B n30L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z1 from zCons (mkMap (m:=0x240601) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x648210) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x684030) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x573180) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x460121) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x750280) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x861530) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x521781) n10B n10L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n43R n43T n43z2 from zCons (mkMap (m:=0x385b68) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x305680) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x416930) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x37480) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x148730) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x962104) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x240807) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x851207) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n43R n43T n43z3 from zCons (mkMap (m:=0x641219) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x7a49a3) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x146903) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x530197) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x521187) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x804036) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x512196) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0xb83b64) n40B n40L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z4 from zCons (mkMap (m:=0x193164) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x5229a7) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x411937) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x31486) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x140963) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0xaa6935) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x241601) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x461121) n2B n2L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n43R n43T n43z5 from zCons (mkMap (m:=0x604030) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x416130) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x21470) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x140620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x162104) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x140602) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x411126) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x713944) n26B n26L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n43R n43T n43z6 from zCons (mkMap (m:=0x427919) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x520787) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x641939) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x126949) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x497219) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x641934) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x947219) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x641936) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z7 from zCons (mkMap (m:=0x586330) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x960443) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x851337) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x126994) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x685053) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x508683) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x784183) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x580783) n20B n20L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n43R n43T n43z8 from zCons (mkMap (m:=0x146943) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x728804) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x142269) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x249470) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x962604) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x297914) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x530397) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x871735) n8B n8L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n43R n43T n43z9 from zCons (mkMap (m:=0x193964) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x468430) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x784703) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x927914) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x804836) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x799305) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x522187) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x144963) n29B n29L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z10 from zCons (mkMap (m:=0x343961) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x414937) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x886530) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x227914) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x552196) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x881735) n8B n8L (by decide +kernel)) (zNil)))))))))))
def n43C:=(IC 224 (IC 112 (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x8000000800000400000a000001c0000058000026000003000002200000280000a4000023800001a00000a800001000000500000])) (IC 16 (BC (C 65536 16 67108864 19 [0x8a000004900207a00000f000000840191700000004011048000006000000000004a000024800003a000020800003400001800000])) (BC (C 65536 16 67108864 19 [0x8a8a10b800005800000b00000540000021008446000000100683e0000140000024000017800003e402311000008600000f9008f])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x64011060000006401a9d800005a000015800003600002a80000200000100000000401a52000000840215480000840000002a268])) (BC (C 65536 16 33554432 20 [0x7c8046be402143200d01900402480116800001c000000100840880447c00000f00001300000688032024010032008fb10061]))) (IC 16 (BC (C 65536 16 67108864 19 [0x3e402398100607800001810061124008c4a8a23800000198000012400840100454e000007900407e000000100874200002980000])) (BC (C 65536 16 67108864 19 [0x4a401144a8e2368401a6290045344010422658408401941900223e886304a41200640084f9002160401a5d000004a4019d810062]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x8a86104900443ea3c844900417c40085d900450840234fa8e2108a9a3049004008402300100641288d1c1a68218e401a0fa218e])) (IC 16 (BC (C 65536 16 67108864 19 [0x6a00000490062004021821006872000019000003e8863c4a8247124011db1006966401a69900451240118fa8d21124011422ae84])) (BC (C 65536 16 67108864 19 [0x4023021008812401984a8a66004022822ae4408401127100206c401910900209e00000faad229c000004900659a00000010089])))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x2480306c401a8520046f10042188035e0401a9f4ca45c90041c4000006aa8889200d401008e008046be4008b700001b00000])) (BC (C 65536 16 67108864 19 [0xa8a30490068004022c490067a0000004900640040220fa228e8a4011e30000072401104a6320124018c1a68223ea30884a6020]))) (IC 16 (BC (C 65536 16 67108864 19 [0x3eac489f10023700000001008512401844a616a129808c02aa8468401a8fa228fa64011e1100624a4011c01008f12401add90047])) (BC (C 65536 16 67108864 19 [0xa9e244a836512a01944a652360981aa2a8f4764401a04a656a3eac8884a8f4012a3c804a65627e401a039008200abe144a8761])))))) (IC 112 (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0xa68851db28f454aa151e59004712a1da5b900676e401904900696ca1da402aa8c00a9a310aa64012a3d104a8266424010002af89])) (IC 16 (BC (C 65536 16 67108864 19 [0x6889a22a476312a348e9a614712885104a8a2012a20804a8d204aa1d1db2646a6c981a8fa872260a3d063900674240119790022])) (BC (C 65536 16 67108864 19 [0x3e9961db100653ea34884a824400a85a04a8d4412a1d04fa8f2200401969a60471291500fa8e2212a19004a8d408a91d8a2a6047])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x3ea1e3db100603ea1e38f900873ea321db10020124010a4000004a4021da100663e4019e9900214a40214faaf879600000f90065])) (BC (C 65536 16 67108864 19 [0x304011dd9006212a051cc22347a64018a3900403040080226460124010df1006a304008c22a6603040084c000000840180010020]))) (IC 16 (BC (C 65536 16 67108864 19 [0x7c401a00242620840208c1004608ac4882100220040108c1002208ab88250000008400800100403040111d100201290880c80000])) (BC (C 65536 16 67108864 19 [0x12a248a200000824018022a6808a401844a45203040114c1004208aba0299006398000002100800040180c100403240238c9008c]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x4a40208c28a2312a2888226582089920822a6828e40189d9006030a091c22a58208aba0822ad82964018c0100624a402004a8923])) (IC 16 (BC (C 65536 16 67108864 19 [0x1288104c2212030a2880c288208e401a84a6863128818e110020a200000228e6408402384a85638a401a04a2060084023c4a8660])) (BC (C 65536 16 67108864 19 [0x309148a39006130a248a71002230a288929008eaa401aa9900614a402326900603091480fa808c3090480c28920aa4018a790064])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x12a0990c24047129011e990060129a1004a8e4008a8a3002a2643ea3a3e2900603e4020a1100238a40188fa808e3e40200c24622])) (BC (C 65536 16 67108864 19 [0x12a09a0c2874130401052aa288724011679004708a3a0a1100437440188210081a64010c4a4467129a19cf90062424008cf90060]))) (IC 16 (BC (C 65536 16 33554432 20 [0x7d52c7bea8a39f54b1c02a06925472230a09134200c8090065948040ca40228950ad6fa808f94804412911a0950cd0faad80])) (BC (C 65536 1 67108864 19 [0x2a00000])))))))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[[]],[2,3,6,7,11,14,15,16,17,18,19,22,23,24,25,26,27,30,31,33,34,35,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,56,57,58,59,60,62],[0,1,4,5,8,9,10,12,13,20,21,28,29,32,36,52,53,54,55,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 433 43 21 n43X:=hh3 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=(J (J (J (J (J (V 547) (J (J (J (V 529) (J (V 369) (V 64))) (J (J (V 249) (V 475)) (V 323))) (V 551))) (J (J (V 501) (J (V 552) (J (J (V 29) (V 387)) (J (J (V 36) (V 165)) (J (V 185) (V 237)))))) (V 549))) (V 346)) (J (J (J (V 550) (J (V 319) (J (V 190) (J (J (J (V 238) (V 271)) (J (V 375) (V 397))) (V 535))))) (V 235)) (J (J (J (J (V 403) (J (J (J (V 437) (V 466)) (V 308)) (V 540))) (V 175)) (V 548)) (J (J (J (V 514) (J (J (J (V 46) (V 78)) (J (V 261) (V 272))) (J (J (V 458) (V 489)) (J (V 496) (V 513))))) (J (J (J (V 52) (V 508)) (V 340)) (V 452))) (V 546))))) (J (J (V 459) (J (J (V 545) (J (J (J (J (V 109) (J (V 222) (V 499))) (V 253)) (J (V 439) (J (V 493) (V 515)))) (J (J (V 491) (J (V 533) (V 284))) (V 542)))) (V 289))) (J (V 519) (J (V 415) (V 561)))))
def n43h : Code:=(J (J (J (J (J (J (V 45) (J (J (J (J (J (V 297) (J (V 165) (V 169))) (J (J (V 185) (V 191)) (V 105))) (V 49)) (J (J (V 143) (J (V 117) (V 317))) (V 104))) (V 26))) (V 52)) (J (J (J (J (J (J (V 61) (V 149)) (J (J (J (J (V 396) (V 102)) (V 72)) (J (V 82) (V 100))) (V 199))) (J (J (J (J (V 113) (V 124)) (J (V 136) (V 178))) (J (J (V 188) (V 193)) (J (V 281) (V 293)))) (J (J (J (V 304) (J (V 134) (V 141))) (J (J (V 144) (V 179)) (J (V 181) (V 244)))) (J (J (J (V 250) (V 270)) (J (V 280) (V 284))) (J (J (V 308) (V 316)) (J (V 385) (J (V 63) (V 64)))))))) (J (V 66) (V 69))) (J (V 24) (V 73))) (V 19))) (J (J (V 37) (V 38)) (J (J (J (V 171) (J (J (J (J (J (J (J (V 92) (V 94)) (J (V 112) (V 156))) (J (J (V 198) (V 204)) (J (V 221) (V 237)))) (J (J (J (V 292) (V 296)) (J (V 305) (V 311))) (J (J (V 318) (V 327)) (J (V 328) (V 329))))) (V 39)) (J (J (J (J (J (V 349) (V 377)) (J (V 378) (V 389))) (V 166)) (J (V 167) (V 194))) (V 118))) (V 31))) (V 62)) (V 2)))) (J (J (J (J (V 41) (V 50)) (V 57)) (J (J (J (J (J (J (J (J (V 333) (J (J (V 419) (V 428)) (V 79))) (V 65)) (V 129)) (V 30)) (J (V 68) (J (J (V 81) (V 89)) (V 174)))) (J (J (V 126) (J (V 290) (J (V 138) (V 98)))) (J (J (V 160) (J (J (V 86) (V 242)) (J (J (V 84) (V 95)) (J (V 108) (V 115))))) (J (J (J (J (V 132) (V 142)) (J (V 155) (V 163))) (J (J (V 203) (V 206)) (J (V 222) (V 268)))) (J (J (J (V 289) (V 298)) (J (V 309) (V 313))) (J (J (V 353) (V 357)) (J (V 360) (J (J (V 432) (V 96)) (V 78))))))))) (J (V 33) (J (J (J (V 195) (J (V 77) (V 162))) (J (V 139) (V 25))) (V 16)))) (V 1))) (J (V 7) (J (J (V 34) (V 5)) (V 10))))) (J (J (J (J (V 11) (J (J (V 23) (J (J (J (J (V 197) (J (V 312) (V 76))) (V 27)) (V 67)) (J (J (V 60) (V 170)) (V 80)))) (V 13))) (V 0)) (J (J (J (J (J (J (J (J (V 32) (J (V 116) (V 146))) (J (J (V 189) (V 310)) (J (V 334) (J (V 99) (V 106))))) (J (J (J (J (V 150) (V 175)) (J (V 192) (V 232))) (J (J (V 307) (V 314)) (J (J (V 90) (V 140)) (J (V 177) (V 236))))) (J (J (J (J (V 247) (V 251)) (J (V 259) (V 261))) (J (J (V 265) (V 275)) (J (V 279) (V 301)))) (J (J (J (V 322) (V 332)) (J (V 343) (V 376))) (J (J (J (V 122) (V 123)) (J (V 127) (V 137))) (J (J (V 148) (V 151)) (J (V 152) (V 154)))))))) (J (J (J (J (J (J (J (V 168) (V 176)) (J (V 180) (V 200))) (J (J (V 210) (V 218)) (J (V 223) (V 225)))) (J (J (J (V 229) (V 230)) (J (V 233) (V 234))) (J (J (V 235) (V 267)) (J (V 274) (V 277))))) (J (J (J (J (V 278) (V 291)) (J (V 319) (V 326))) (J (J (V 335) (V 336)) (J (V 339) (V 341)))) (J (J (J (V 342) (V 346)) (J (V 350) (V 352))) (J (J (V 354) (V 355)) (J (V 358) (V 359)))))) (J (J (J (J (J (V 367) (V 380)) (J (V 399) (V 400))) (J (J (V 401) (V 406)) (J (V 417) (V 423)))) (J (J (J (V 427) (J (V 97) (V 103))) (J (J (V 110) (V 120)) (J (V 125) (V 130)))) (J (J (J (V 133) (V 187)) (J (V 196) (V 201))) (J (J (V 202) (V 207)) (J (V 208) (V 209)))))) (J (J (J (J (J (V 211) (V 212)) (J (V 213) (V 214))) (J (J (V 215) (V 216)) (J (V 217) (V 219)))) (J (J (J (V 220) (V 224)) (J (V 226) (V 227))) (J (J (V 228) (V 231)) (J (V 238) (V 239))))) (J (J (J (J (V 240) (V 241)) (J (V 243) (V 245))) (J (J (V 246) (V 248)) (J (V 252) (V 253)))) (J (J (J (V 254) (V 255)) (J (V 256) (V 257))) (J (J (V 258) (V 260)) (J (V 262) (V 264)))))))) (J (J (J (J (J (J (J (V 266) (V 269)) (J (V 271) (V 276))) (J (J (V 282) (V 283)) (J (V 285) (V 286)))) (J (J (J (V 287) (V 294)) (J (V 299) (V 300))) (J (J (V 302) (V 306)) (J (V 315) (V 320))))) (J (J (J (J (V 321) (V 330)) (J (V 331) (V 337))) (J (J (V 340) (V 348)) (J (V 351) (V 356)))) (J (J (J (V 361) (V 362)) (J (V 363) (V 364))) (J (J (V 365) (V 366)) (J (V 368) (V 370)))))) (J (J (J (J (J (V 371) (V 372)) (J (V 373) (V 374))) (J (J (V 375) (V 379)) (J (V 381) (V 382)))) (J (J (J (V 383) (V 384)) (J (V 386) (V 388))) (J (J (V 390) (V 391)) (J (V 392) (V 393))))) (J (J (J (J (V 394) (V 395)) (J (V 397) (V 398))) (J (J (V 402) (V 403)) (J (V 404) (V 405)))) (J (J (J (V 407) (V 408)) (J (V 409) (V 410))) (J (J (V 411) (V 412)) (J (V 413) (V 414))))))) (V 29)))) (J (V 59) (J (V 18) (J (V 74) (J (V 42) (V 55)))))) (J (V 173) (J (V 22) (V 15)))) (J (V 54) (J (J (J (J (V 71) (J (J (V 47) (V 131)) (J (V 182) (J (J (J (J (V 415) (V 416)) (J (V 418) (V 420))) (J (J (V 421) (V 422)) (J (V 424) (V 425)))) (V 109))))) (V 58)) (V 172)) (V 21)))) (J (V 12) (V 28)))) (J (J (J (J (V 4) (J (J (J (J (J (V 53) (V 145)) (V 85)) (J (J (V 40) (V 51)) (J (V 91) (J (V 111) (V 345))))) (J (J (J (J (J (V 119) (V 164)) (J (V 186) (V 263))) (J (J (V 272) (V 303)) (J (V 323) (V 324)))) (J (J (J (V 325) (V 338)) (J (V 369) (J (J (J (V 426) (V 429)) (J (V 430) (V 431))) (V 114)))) (V 87))) (J (V 20) (J (V 107) (V 35))))) (J (V 46) (J (J (J (V 75) (V 93)) (J (J (V 159) (V 273)) (V 88))) (J (J (V 135) (V 147)) (J (J (V 48) (V 101)) (J (V 121) (V 158)))))))) (J (V 17) (V 44))) (J (V 8) (V 6))) (J (J (J (J (V 43) (J (V 56) (J (J (V 83) (J (J (V 161) (J (V 128) (J (V 153) (V 184)))) (V 36))) (J (J (V 70) (J (J (J (V 249) (V 288)) (J (V 295) (V 344))) (V 205))) (J (J (J (J (V 347) (V 387)) (V 157)) (V 190)) (V 183)))))) (V 9)) (V 433)) (J (V 3) (V 14))))))
def n43j : Code:=(J (J (J (J (J (V 14) (J (J (J (J (J (J (J (V 119) (V 164)) (J (V 186) (V 263))) (J (J (V 272) (V 303)) (J (V 323) (V 324)))) (J (J (J (V 325) (V 338)) (J (V 369) (J (J (J (V 426) (V 429)) (J (V 430) (V 431))) (V 114)))) (V 87))) (V 1194)) (J (J (V 1246) (V 20)) (J (V 1228) (V 1239)))) (V 5))) (J (J (V 45) (J (J (J (V 1254) (V 1261)) (J (J (V 107) (V 35)) (J (V 75) (V 93)))) (J (J (V 1216) (J (J (V 159) (V 273)) (V 88))) (V 1189)))) (J (V 43) (V 54)))) (J (J (V 0) (J (V 13) (J (J (V 1200) (J (J (V 135) (V 1250)) (V 1235))) (J (V 1188) (J (V 1237) (V 1253)))))) (J (V 7) (J (J (V 23) (J (J (V 1217) (J (V 147) (J (V 48) (V 101)))) (J (J (J (V 121) (V 158)) (J (V 161) (J (V 128) (J (V 153) (V 184))))) (V 83)))) (J (V 56) (J (J (V 1249) (J (V 36) (V 70))) (J (V 1212) (J (J (J (J (V 249) (V 288)) (J (V 295) (V 344))) (V 205)) (J (J (J (V 347) (V 387)) (V 157)) (V 190)))))))))) (J (J (V 433) (J (J (V 62) (J (J (J (V 1244) (V 1229)) (J (V 1247) (V 1257))) (J (J (J (V 183) (V 1256)) (V 1230)) (J (J (J (V 297) (J (V 165) (V 169))) (J (J (V 185) (V 191)) (V 105))) (V 49))))) (V 8))) (J (J (J (V 3) (J (V 1173) (J (J (V 1233) (V 1203)) (V 1179)))) (J (V 4) (J (V 26) (V 1174)))) (J (J (J (J (J (J (V 143) (J (V 117) (V 317))) (V 1231)) (V 1187)) (J (J (V 1236) (V 104)) (J (V 1225) (V 1255)))) (J (J (J (J (V 61) (V 149)) (J (J (J (J (V 396) (V 102)) (V 72)) (J (V 82) (V 100))) (V 199))) (J (J (J (J (V 113) (V 124)) (J (V 136) (V 178))) (J (J (V 188) (V 193)) (J (V 281) (V 293)))) (J (J (J (V 304) (J (V 134) (V 141))) (J (J (V 144) (V 179)) (J (V 181) (V 244)))) (J (J (J (V 250) (V 270)) (J (V 280) (V 284))) (J (J (V 308) (V 316)) (J (V 385) (J (V 63) (V 64)))))))) (J (V 1183) (J (V 1251) (V 1258))))) (J (V 11) (V 17)))))) (J (J (J (J (J (J (J (V 66) (V 1181)) (J (J (V 1215) (J (J (J (J (J (V 92) (V 94)) (J (V 112) (V 156))) (J (J (V 198) (V 204)) (J (V 221) (V 237)))) (J (J (J (V 292) (V 296)) (J (V 305) (V 311))) (J (J (V 318) (V 327)) (J (V 328) (V 329))))) (V 1242))) (V 1180))) (V 28)) (J (J (V 24) (V 73)) (J (J (V 69) (J (V 1192) (V 1252))) (J (J (V 1202) (J (V 39) (V 1227))) (J (V 1201) (V 1226)))))) (J (J (V 6) (V 1)) (J (J (J (V 1185) (J (J (J (J (J (J (V 349) (V 377)) (J (V 378) (V 389))) (V 166)) (J (V 167) (V 194))) (V 118)) (V 1211))) (J (J (V 1221) (V 1232)) (V 31))) (V 9)))) (J (J (J (J (V 1172) (J (J (V 1218) (V 1197)) (J (J (J (J (V 333) (J (J (V 419) (V 428)) (V 79))) (V 65)) (V 129)) (V 30)))) (J (J (J (V 1196) (J (V 1234) (J (V 81) (V 89)))) (J (V 68) (V 1204))) (J (V 171) (J (V 1206) (V 126))))) (J (J (J (J (V 1220) (J (V 174) (V 290))) (V 1184)) (J (J (V 1209) (J (J (V 138) (V 98)) (V 160))) (J (V 1186) (V 1208)))) (V 44))) (J (J (J (J (J (V 1224) (J (J (J (V 86) (V 242)) (J (J (V 84) (V 95)) (J (V 108) (V 115)))) (J (J (J (V 132) (V 142)) (J (V 155) (V 163))) (J (J (V 203) (V 206)) (J (V 222) (V 268)))))) (J (V 1241) (J (J (J (J (V 289) (V 298)) (J (V 309) (V 313))) (J (J (V 353) (V 357)) (J (V 360) (J (J (V 432) (V 96)) (V 78))))) (V 195)))) (V 1170)) (J (V 33) (V 1168))) (J (V 2) (J (J (V 173) (V 1177)) (J (J (V 1214) (V 1182)) (V 1176))))))) (J (J (J (J (J (J (J (V 1213) (J (V 1262) (J (V 77) (V 162)))) (J (J (V 139) (V 1245)) (V 1199))) (J (V 16) (J (V 1223) (J (V 1238) (V 25))))) (J (J (J (V 1193) (V 1219)) (J (J (V 1243) (V 1260)) (V 1207))) (V 1167))) (J (V 57) (V 10))) (J (J (V 19) (V 12)) (J (J (J (J (J (J (V 197) (J (V 312) (V 76))) (V 27)) (V 67)) (J (J (V 60) (V 170)) (V 80))) (J (J (V 1205) (J (J (V 32) (J (V 116) (V 146))) (J (J (V 189) (V 310)) (J (V 334) (J (V 99) (V 106)))))) (J (J (J (J (J (V 150) (V 175)) (J (V 192) (V 232))) (J (J (V 307) (V 314)) (J (J (V 90) (V 140)) (J (V 177) (V 236))))) (J (J (J (J (V 247) (V 251)) (J (V 259) (V 261))) (J (J (V 265) (V 275)) (J (V 279) (V 301)))) (J (J (J (V 322) (V 332)) (J (V 343) (V 376))) (J (J (J (V 122) (V 123)) (J (V 127) (V 137))) (J (J (V 148) (V 151)) (J (V 152) (V 154))))))) (J (J (J (J (J (J (V 168) (V 176)) (J (V 180) (V 200))) (J (J (V 210) (V 218)) (J (V 223) (V 225)))) (J (J (J (V 229) (V 230)) (J (V 233) (V 234))) (J (J (V 235) (V 267)) (J (V 274) (V 277))))) (J (J (J (J (V 278) (V 291)) (J (V 319) (V 326))) (J (J (V 335) (V 336)) (J (V 339) (V 341)))) (J (J (J (V 342) (V 346)) (J (V 350) (V 352))) (J (J (V 354) (V 355)) (J (V 358) (V 359)))))) (J (J (J (J (J (V 367) (V 380)) (J (V 399) (V 400))) (J (J (V 401) (V 406)) (J (V 417) (V 423)))) (J (J (J (V 427) (J (V 97) (V 103))) (J (J (V 110) (V 120)) (J (V 125) (V 130)))) (J (J (J (V 133) (V 187)) (J (V 196) (V 201))) (J (J (V 202) (V 207)) (J (V 208) (V 209)))))) (J (J (J (J (J (V 211) (V 212)) (J (V 213) (V 214))) (J (J (V 215) (V 216)) (J (V 217) (V 219)))) (J (J (J (V 220) (V 224)) (J (V 226) (V 227))) (J (J (V 228) (V 231)) (J (V 238) (V 239))))) (J (J (J (J (V 240) (V 241)) (J (V 243) (V 245))) (J (J (V 246) (V 248)) (J (V 252) (V 253)))) (J (J (J (V 254) (V 255)) (J (V 256) (V 257))) (J (J (V 258) (V 260)) (J (V 262) (V 264))))))))))) (V 37)))) (J (J (J (J (J (V 59) (J (J (J (J (J (J (J (J (V 266) (V 269)) (J (V 271) (V 276))) (J (J (V 282) (V 283)) (J (V 285) (V 286)))) (J (J (J (V 287) (V 294)) (J (V 299) (V 300))) (J (J (V 302) (V 306)) (J (V 315) (V 320))))) (J (J (J (J (V 321) (V 330)) (J (V 331) (V 337))) (J (J (V 340) (V 348)) (J (V 351) (V 356)))) (J (J (J (V 361) (V 362)) (J (V 363) (V 364))) (J (J (V 365) (V 366)) (J (V 368) (V 370)))))) (J (J (J (J (J (V 371) (V 372)) (J (V 373) (V 374))) (J (J (V 375) (V 379)) (J (V 381) (V 382)))) (J (J (J (V 383) (V 384)) (J (V 386) (V 388))) (J (J (V 390) (V 391)) (J (V 392) (V 393))))) (J (J (J (J (V 394) (V 395)) (J (V 397) (V 398))) (J (J (V 402) (V 403)) (J (V 404) (V 405)))) (J (J (J (V 407) (V 408)) (J (V 409) (V 410))) (J (J (V 411) (V 412)) (J (V 413) (V 414))))))) (V 29)) (V 18))) (V 50)) (V 52)) (J (V 38) (J (J (J (J (V 74) (V 1240)) (V 1210)) (V 22)) (V 1171)))) (J (J (J (V 34) (J (V 1178) (V 15))) (J (J (J (J (J (V 42) (V 55)) (V 71)) (V 1191)) (J (J (J (J (V 47) (V 131)) (J (V 182) (J (J (J (J (V 415) (V 416)) (J (V 418) (V 420))) (J (J (V 421) (V 422)) (J (V 424) (V 425)))) (V 109)))) (V 1248)) (V 58))) (V 1169))) (J (J (J (J (V 1190) (J (J (V 53) (V 145)) (V 1198))) (V 21)) (V 41)) (J (J (V 172) (V 1175)) (J (J (V 46) (J (V 85) (V 1195))) (J (J (V 1222) (V 1259)) (J (J (V 40) (V 51)) (J (V 91) (J (V 111) (V 345)))))))))))))
def n43g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(0,0),(7,7),(6,6),(28,28),(12,12),(3,14)]) (IL [(11,11),(8,8),(10,10),(2,2),(57,57),(37,37)])) (IB 6 (IL [(14,3),(9,9),(1,14),(14,14),(3,1),(54,54)]) (IL [(2,13),(14,0),(52,52),(0,28),(50,50),(3,3)]))) (IB 12 (IB 6 (IL [(38,7),(28,0),(1,1),(0xad,0xad),(1,3),(57,3)]) (IL [(0,10),(14,7),(7,14),(34,34),(10,0),(3,44)])) (IB 6 (IL [(19,19),(3,57),(0,14),(7,38),(17,17),(8,9)]) (IL [(38,38),(41,41),(7,8),(6,28),(7,5),(3,11)])))) (IB 24 (IB 12 (IB 6 (IL [(0,7),(7,1),(11,3),(0,8),(0,1),(12,14)]) (IL [(7,28),(28,6),(38,19),(0,57),(0,4),(14,11)])) (IB 6 (IL [(28,7),(44,3),(1,7),(4,0),(4,4),(0,5)]) (IL [(0,19),(5,7),(6,4),(0xab,0xab),(19,7),(0,11)]))) (IB 12 (IB 6 (IL [(3,7),(13,2),(45,17),(13,13),(46,44),(62,62)]) (IL [(14,10),(6,37),(6,21),(3,5),(23,23),(6,7)])) (IB 6 (IL [(3,52),(44,46),(12,17),(7,19),(0,6),(7,0)]) (IL [(7,21),(34,6),(19,28),(21,21),(10,7),(11,0)])))))
def n43d5:=F Wd 545 (Y n43w 561 1024 [0x337cca63fa6e7cc5641b3298fecaf8ecab21d3cade8fda9bcf6a628fc2a56aba76781b69fb407a767cc07b45778545c533655904fe56d532606bcaccd9812f,0x165b4f9a7bf9594914f95a2b3131fd33bcadf1f35b321e8f])
def n43x5:=(B n43d5)
def n43d6_0:=F Wd 545 (Y n43w 561 1024 [0xecc02f959559a7bff9f55d2daf33b466ff9905216641acd03296b29bccd76acceb2982be33594c06abb567b530545de666cc08f809e572e789579cb9e51a003f,0x5555ff95e6461e2a6019c33ba1e5e0655ff9406632981af2b3366057caccd9814f2b32a604fcac8c3738c980ef2b20cd980af2b20d66cde676a61d3c09f2b20c,0x72013795f544e5cf36bcccd653799795903a0acb2df36bccbcd303fccbcd2fffcc88d340ccdfa00cca35bc066cab29bcfaaf280cca980de549d903415b54bd99,0x284fd018e9aca6f39b53109fe746dab39aca603da989df0a8b8acbcac8065e5643686d09c565e6b20abcaccd653051e5666cad7999aca6f33368acf09fcacbca,0x16f12a93bccba54247e40accd653073e5666cad7999a63fcc1bf95cd])
def n43d6_1:=F Wd 545 (Y n43w 561 1024 [0xed091e565c1fc32e07e1968bdeccbacbf00cbc54fc0e462ea4f8197b32f3400c71c32e17bd9f55e24065e26bf5e7231966625537989c8c5e873ff3919e549d90,0x12bb39e6819acd95af379b4f47995cb40ece1379be6d01ee9ac80e6d3d007368b6f982a5643686d0cfe5652d95a197cacaacaf332a617fcaca5b2b42b795f55d2,0x1d65314de5666d4c51f95cd427ea628bcaccd653141e56654c4df95cb9d2da237cacbca20bcacb67f36877f2b3b2b5e641d033aca6f33b45678e9e5666b29872f,0x2ccd0b633131c70cae9e968199a700c4b6540ca5a6cfb2f320cd031d369e8f33368b8ff33368b7ff320cd031d368b6ff320cd2d3fcccda2cffcc8334b0f98acc,0x59c3314dfb338])
def n43d6_2:=F Wd 545 (Y n43w 561 1024 [0x2cc4a8d6ff3334d2ff33ba59995da647f9971fe5998abfe98ffe6774b329698dfe10334c5ff0809f9c70c99d86385d4eec32b97e195b7e5ba995d66629dfaca6,0x163acec31cf37e1bcfe26ee789bb3e26eaf9c32d17e195bff0cac3f86560fc32aefcb41ff8419eca5a06774b329229e073508f0084d28579b54cd457cced1b9fe,0x81b54cae0320d995ffd4df0320d995fbf400cae566446896f990669de6774b3296a07fe6419a7fffbab230dab86d5334a1e6774b332bb4f4ff3312dfa3c206b8,0x164540dbab230dab86d53baccb5ff6657cfb32bb7d995cfecc82b87c])
def n43d6_3:=F Wd 545 (Y n43w 561 1024 [0x12f368b3f2b20cd2cbcaccda2c7cac83664179a58795b54d6c202863f084bf0106461be9f8eaf15c2d706f97e3a8bae18cdcec37bbf0decfc322cec321e6f3366,0x9597896989e565d2d30fcacbc4b4c2f2b2e96983e565e25a607959789697fe565d7bf806417b32f68b32ebf7e86f8d4e0a426caf999a66fb22b1cf369e82b,0x366599fb32cc7a4066275fbe638d70ddaf1375bccd033114f95a2b353b46ff95906b35152b2f12a35bcac8334cff2b3368cef2b20cdf3346da337cac82f34c9f,0x5906b65ab230c83536641484d952b2d97d98eb3b0ddcf2f00dfdf7])
def n43d6:=((n43d6_0 ++ n43d6_1) ++ (n43d6_2 ++ n43d6_3))
def n43x6:=(I 128 (I 64 (B n43d6_0) (B n43d6_1)) (I 64 (B n43d6_2) (B n43d6_3)))
def n43d7_0:=F Wd 545 (Y n43w 561 1024 [0x2cbcda3a3ccbcda08bfccbcda087fccbcda07bfccbab7f865d56fdb32f36b468f32f12a032f28d00cf807e565e25a0666cad799896d4de65e6d0199b531a001f,0xf9cb8bc03a8179665e28df665e28bf665f0cbcd0b32f865e283f6638ba5665e27df665e27bfa065e25b5af32f3687dff32fb4377f9978950bdfe2f2bb685de,0xd98e2f864344b40ccd95af3312da9bccbed0dffe65e6d1d1e65e6d047fe65e6d03ffe6434da03336a634011e565d2daf179b42e01bcaccda9805f2b2f354e,0x1666d4c067959066cc05f9599b53015e566a266a5e6d79905e6b2f320e1905e6819a899a9132909b6734a140666b29809f2b2f147fb32f865e685997c32f142f,0x16e71794077959559b5e])
def n43d7_1:=F Wd 545 (Y n43w 561 1024 [0x337997942ef32f282ff06bcaea05e5997d0da067caea05e6d02fe565e6d02be565e6d029e5666cc08f9599b2b5e666d22be6774c332bb6a6043cac4c82f280ef,0x1f379bb5a253fcdc34da93bccbe1970d2b21e6434da138d05670cee55b313204f152f665c35997643eccbda2ccbabff00c899dcf0f2faf32f299799c33bb0cbca,0x5f55c34d032f3520f03973cdda81979a8cf81979b2a065e6fd15e65e6d1c7fef278320bcd65e6419a05ab226434db33365680c89979aca6f32f3680ccda98acf,0x2c89979b531d0565e6d045e5f265e6d041e57d51397096aa20bf5104fbc1bc5f83753c899119f0cbb39f8])
def n43d7_2:=F Wd 545 (Y n43w 561 1024 [0x3e666d10bfe6434da1709c565e6ed682bf2b2f3682af2b2f359053e565e6d320a3cac89979b5304fe565e6d04be565571e4cbe1970d340cbcddad79979b4c8e8,0x1f3551370d30df430de8db66fb39501bcda64078379b5301bed5d015f32f2b202e2b2e1a6d065e57502f2cc8695d665f42cc868968199b2b5e6774c332bb6a6,0x33504faf320be197b44d031cf3699799066818e131ce267729832bb0cca36d0199aca6f3336a62abfcccda989dff379b44cff9bcda213fcde6d101fe6f36872f,0xb2f36835f2b2f354ef31cab8700789bf5e26f2f8a0ffc20df2f8639c34b155175795d66384dcef7d0b33137fd032f34e037])
def n43d7_3:=F Wd 545 (Y n43w 561 1024 [0x5979415f32f2a4ef32f2848fc815955c32e1a59974b6bccbcda65e644cbcda9839f2b1cf36bccbcd65e6f3682a1c795979b5e5aa8644cbcda9837f2b2f36836f,0x599b5349c5666d4c24f95f54bcb32e192daf3336a6123cacbca107cafaa26384e463867761970bf0cb55ef6723170d665d66f8065e570197c32e1a255e6654de,0x9dd30ca5b530cbe565e50c5e565e6d0c1e565e50bfe565f43685df2b2fa1b42df9599b2b5e6774c3296d4c2b795979b429f9599b530a5e565c2f7966e1a25b5e,0x166a25ab227b84f73cc3346db333656ce694280ccd653799da989df0a95979b434f9590d12da1a3cacbe86d0cfe565f42cc864b40ccd95af3])
def n43d7_4:=F Wd 545 (Y n43w 561 1024 [0xb13353865f6a61d3cacaae1970d36bccbcda65e644cbcda9872f2b2f36871f2b2f36870f2b2eb959ee55c3dce1a68197d40bc0cbcd95af3dcf3699799066cc15,0x1336a6213cacbcda203cacbcda1ffcacba5b43f7959559665f4340cbcd437ebcccda987df2b2f3687cf2f52f3687bf2ad599b530f1e565e6d0ede56419b30ebe5,0x76a6283caccd53bcccda27fcaccda989ef2b35336bcca5b5313be565d88f9a06f12ddad129e572e2f340cba5bb5a237cacbcda21fcacbcda21bcaccda9885f2b,0x12dbfcccda2d3fcccda2c3e62b33472f33368adf2b353865212ccbc4b6bccc4b6a62b3caccda98abf2b2f368a8f2b2f368a7f2b2f369914de5666d143e5644cbc,0x4cd9503334a006669d3e0666a2a06669b3ecbcccda7a3cccda])
def n43d7_5:=F Wd 545 (Y n43w 561 1024 [0x1f3328d6ff33368d0ff33368cdff33368ccff75c199a647f96accd31ffcccd31bfdd70c6626384daa266a70ceec32ba7e19484b332bacc89978968199b2aca6,0x206669fde0638cc3312d9503334fbf0313334faf075626385d54633334a006669f1f5e666d1c1fe670ccda37ffcc833418cce3ab336915f33368ddff33368dbf,0x597c32265e29bf666295f6670cbe19132f342d8cc4c71c633c18e2f85ab2264344accc4f7ecca546d033114f03334e033350af031333509f0333500f03334fff,0xb133538])
def n43d7_6:=F Wd 545 (Y n43w 561 1024 [0x2cb8bf8eac4c70bae1d546333bb02183f388993384cb8fe263b0ea773e19613f0cae1f8656efc32265d6dfc32b3fcb2d598abfdbae1d591752f2baccc547f6a6,0x60cfc20bfc208f627d512d58e13f384e00f137dfc4df6f137bfc4deaf13b384de6f13793c4ea026ed789bade26ea789ba1e26e679c3267619727f0b550cb8ff8,0x1646190668199a7e7943cccd3d3fcccd1cbcccdfa3dd5898e35c37abf0de4fc080a1ffc21dfc218fc214fc043083ff0])
def n43d7_7:=F Wd 545 (Y n43w 561 1024 [0xe1b570c835366409e2a7759911accb61f66e709b54e190773d995f7eccae566414840320e1905e570190629fe0641c32befc4b7cccd53bcccd40ffcc8336566,0xcd0b633c18e2f865d74f4b40cbcd3abccba5b46cfb22b2f369e82b2f368b6f2b3368b5f2b2f368b4f2b3865e6d161e5641adbae18d82d5898e230f15c31321ce,0x4c0f2b2f34bff2f564099a9c320ee7b33b9ed100c82f2b80cbda2de4f06417c32ebefc4b7c2183f388993384c761d4ee7c32eb97cb752f2baccbc53beccbe197,0x2cba5b46379440bcda317cacbcd30fcacbcd307cacbcd])
def n43d7_8:=F Wd 545 (Y n43w 561 1024 [0x9597da37fcb8ccbd99a99b48a9597946b795979b469795979b468f95979b4687959c32f368cdf2b3368cbf2b2f368c9f2b3b9e599795db4647959dcf368c6f,0xf9979a7fff9979a7f7f96ac4cd4e18e2f865212ccbc4b657ccd4e3ab79a50f32f34f6ff33b9e599795da7a7f997896fd14565a0fb32cbfcd3abcacbc4b68e3f,0x1c3973c4accbc48bf76be65e25a8cff9979a89ff9979a897f9979bb5447fccaad9905e69de65e25a86ff9979a857f9979a83ff99dcf2ccba5a81ff9974b502f,0x40cbc4e3c0cc4dbc0cb8689af819a9946032f126f032f122fdf32f12d483fccba5a8fff997896a3dfe65d87fc32ec37cb32f152fb32f865e68598e2f865d88f,0x2cbad1f12032ab13df03313bf032f139f])
def n43d7_9:=F Wd 545 (Y n43w 561 1024 [0xb17931c5eccbb3bf6c67831c44cb85ee1accbae5665d75fb3ea89cb84b551087a883bd4417ea209f78378bf06ea79132233e197673f0faae1b0cbad7f12da,0x4ba99e065e291e065e28de0f265e289e06556dd70f2626417b32e1accbda2ccbafdf665571e4cbe1970d3401e4cbdbc9978a078319898e2ab66fd7e20ffc20df,0x3665d62fb32eb07d99757beccb8deeadfc03737cbc55bc1d70eacaae1f57072ec1b5706e6f97c32ecf7e3a970d2b80cb868a9f8197543c18ccba9fe065d4df03,0x2caf1f665d76fb32eb9fd9975c3eccbaddf665d68f])
def n43d7_10:=F Wd 545 (Y n43w 561 1024 [0xd9965feccb2df66595fb32ca7d99a89bb5e26e879c0860fce2264ce131d8753b84cb83e265c0f132d17b86b32ec3fd99760beccbb01f665d7cfb32ebdfcda,0x5d7f175753c4dcff387d513970bab204daa27d5c1cbb06d53bb0cb83f865affc32d37e19697f0cb45ef66773b3df66773b3bf6659bfb081766beccb33f66598f,0x2dfdf137e7c4df8f137dfc4218425ea0419026fa78babc545d70eaa319b9c26f7789d9c26f3789e3f1377fc5e4ddef13777c5d70eaf0645404dd9f13])
def n43d7_11:=F Wd 545 (Y n43w 561 1024 [0x1d3c3cacbcd3bfcacb71f66556ccb41f66597f9a3917ab7eff73cf7932eb278040420c4fce13a81c326763ab131c2eb875518ccee55b32db7d996cfedd59abcda,0x2c82f3506f2b2dcfd9955b7565e6f9979bb5538ac82f3654acaacd3dfcacaacd3cfcacbcd3c7cacbc])
def n43d7:=(((n43d7_0 ++ (n43d7_1 ++ n43d7_2)) ++ (n43d7_3 ++ (n43d7_4 ++ n43d7_5))) ++ ((n43d7_6 ++ (n43d7_7 ++ n43d7_8)) ++ (n43d7_9 ++ (n43d7_10 ++ n43d7_11))))
def n43x7:=(I 384 (I 192 (I 64 (B n43d7_0) (I 64 (B n43d7_1) (B n43d7_2))) (I 64 (B n43d7_3) (I 64 (B n43d7_4) (B n43d7_5)))) (I 192 (I 64 (B n43d7_6) (I 64 (B n43d7_7) (B n43d7_8))) (I 64 (B n43d7_9) (I 64 (B n43d7_10) (B n43d7_11)))))
def n43d8_0:=F Wd 545 (Y n43w 561 1024 [0x489971bc4cee7c32eadfcb32f156fb32f2baccbc4b40cbcdad79979b415f32f3685de65e6d1a3ccbca067c03f2b2f36802f2b2f36bcccda9801f2b2f36800f,0x813e563b06e879132e2f899dcf86436197573e59978aafd99795d665e25b5e666d4de65e6d057ccbcda1779979b468023cacbcda01fcacbcda01bcac760dcdf,0x95979b407f95979b406795e0c82f3680bf2b2f3472f32ab865a0fc75c1e0c8227b9f0cb2ff865c36197b44daf32f34eaff32f3699799132f36a6f32f3684e,0x59133b9e6d035e56773cb32f2baccbc4b40cbc463c0cbc9cabccbcda1779979b468067cacbcda063cacbcda05bcacbcda047caccda9810f])
def n43d8_1:=F Wd 545 (Y n43w 561 1024 [0x76829f2b2f368e82b2ab8eaa3c94415ea1e0c8c1d40be1970d2ccba5a065e6ed6bccbcda65e644cbcda9bccbcda1779979b4271a0acbcda073cace19dcf281af,0xf99132f36a6f32f36ae8f3c1979b415f32f36865ff32f3685bf17159133b9e6d05fe5eac899dcf86434b32f2baccbc4accca36d7999b5379979b42e138acbc,0xa8c651e4a1e0c760c8226a0ee7c32e1b0cbee5865ed1865d63f966a0bcaeb32f865e685997895997946d032f376a065e6a31e065e6ce55e65e6d32f32f368bbf,0x2cbac7f665571d5898e175])
def n43d8_2:=F Wd 545 (Y n43w 561 1024 [0x3b42e7959dcf2ccba5b42df9599b530ade565f0cbee536852f2b2f865c34da938acbcda127cacbe1970d36848f2b2f665c34ac815979b41cf97c9432f36838f,0x1da8197d9cabccbcda65e644cbcda9bccbed5d0152b2f2ccbc4b6868f2b2f2ccbcaeda19bcacee7c321a59974b6bcccda9865f2b2f2ccbc4b685ef2b2f2ccbcae,0x165e5997946da217cacbcda213cacbcb32f12da1f7cbd5979b43d797c9979b43cf95905e6d0ebe565e6d0e5e565571d54793c19044f73e1970d2ccbd1b40cbcd,0xb2f2ccba5a065e6a0df57415979b452795979b5e666d4c4ef95979b44d795979b44cf95979b44bf95979a065e6ed6894f2b2f3688ef2b2f340cbcddad11be5,0x1eaa213f])
def n43d8_3:=F Wd 545 (Y n43w 561 1024 [0x17c321b0cee58644cba42599132f2bacc899789599946d032265e6ca819132f34a15e644cbcda457cce1979aca62b2f36bcccda98acf2b336a62abcac82f36e8,0x12eba7cb32f2baccbc4b6bccbcda3a7fccbcda367d915979b45e797aa8c665e6d177e5641b320bcdf75c31b05ab131c266a70ceec75518ca16af063b066a44cee,0x3f4515979b474f95979b472795979b471f95979b48a95979b46d795979b46cf97aa865e6d191e565e6d18de5f2626417b32f689beeaa319e0c760daa44cee7c3,0x2cbcd3d3fccbcd3cffccbcd1cbccbcd])
def n43d8_4:=F Wd 545 (Y n43w 561 1024 [0x7ccbcd45ffccbc032f374ef32e96ce5e65e6a1dfe65e6a19fe65e6a0dfe65e6a9de65e6a09fe65e6a07fe65e6a05fe65e6caf9979a50f32f34f7ff32f34f5fa,0x1eaa21af65e59974a8c065e267e065e265fbe65e6a41fe65e6a3ffe65e6a3bfe63b072e226773e197623e599795d665e25bb5f32f351bff32f351aff32f3519f,0x5970d865d81f95c078320bc53fc0cbc52fc0cbc52bc0cbd9979a00c662638bd997b459955c75510dfa8f250f06417c32e1b0cbafbf12032f13df033865e26fe0,0x2cbaebf665d6afb32eb3fc07565e2b3e0f265e2b1e065571d70eaa3c9e0c82f8])
def n43d8_5:=F Wd 545 (Y n43w 561 1024 [0x6dd54633c1f570638899dc265c2f70d665d92fb32ec8fd99763feccbb1df6eaa21df518ccbee5665d8cfb75644cee7b45997607eccbafbf665d7afb32eb94da,0x44dd4f13743c4dcdf3864cec792865c8fc32e37e19717f1d5898e175c3aa8c651e4a1e0c8c1e2a7761911b0cb61ef6eaa19767beccbb3bf665d9cfb33865d97f,0x1eaa3c98e13f384e00f139709bf5e2eaa319e0c710278a89e0c87384daa266a26f2f89bc5e27501376bc4dd8f])
def n43d8_6:=F Wd 545 ((U 1024 51 [0x1cb7119f56a2287a278720789a07809cb8960772dc46de24846268822787a27876278662785a27856278462783e278362782e278260789a0780dcb67d5a484eb,0x81dcb67d5a485058860772d9f569213ba2181dfb]).take 67)
def n43d8:=((n43d8_0 ++ (n43d8_1 ++ n43d8_2)) ++ ((n43d8_3 ++ n43d8_4) ++ (n43d8_5 ++ n43d8_6)))
def n43x8:=(I 192 (I 64 (B n43d8_0) (I 64 (B n43d8_1) (B n43d8_2))) (I 128 (I 64 (B n43d8_3) (B n43d8_4)) (I 64 (B n43d8_5) (B n43d8_6))))
def n43d9:=F Wd 545 (Y n43w 561 1024 [0xd322b2f368bbf2b3865e6d4c565e6d5d0565e6d054acbcda197cacbcda16fcacbcda1715979b42715979b4682b2f36819f2b2f36809f2b2f36808f2b2f36803f,0xb2ab6eb86361e4c4c7099070cee7b32e1accbee5665ed100cbcae032f12032f28dbe65e6ed7ccbcd463fccbcd9ca8acbcd])
def n43x9:=(B n43d9)
def n43d10:=F Wd 545 ((U 1024 51 [0x81dcb67d5a484eb]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 11:=by
  have f5:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 4) rfl rfl
  have q5 : L n43T 5 n43d5:=(f5 n43d5 (U 128 73 [0x21267cf85be]) (by decide +kernel))
  have e5 : 18 = n43d5.length:=by decide +kernel
  have f6:=S n43cfg (nx:=n43x5) q5 e5 rfl
  have q6 : L n43T 6 n43d6:=(A (A (f6 n43d6_0 (G 1167 n43g (Y n43j 433 2048 [0x9c221fdd20248095582a9547f6d762fd72a8a972aa99553a5737e47a6f88f6979963809b92293656243732ab282db60db11b72e881b52368595dc69ed2c1b12,0x165a596965a59699018f5964242429b3d0f9eb2c8485367a313b9a79d79d79d49ccda7f954aa54ca4e632ca89cc536ca8ab0c9097ca9ecca4de6187ac3d5dfffb,0x190b7db01ec811391d646dde435b1b82d2e7aca7a6cc8d992f2b5bb989ded1b22341399b4ff2a954a89ccdbb4ff2a277969d75d41f6ebab5ca72e650765271b22,0x7403a3d65])) (by decide +kernel)) (f6 n43d6_1 (G 1167 n43g (Y n43j 433 2048 [0x37b7b7a556f49ddcec10a8e0369db2f217b7b8d3bdbd4c0d8f3d7ddb4e49d721ff9d484e2107526a02704804975d6ffff05d6e775b4c83dff7f4cafdfd8bc83,0x2c264c6f09e376499344cc4cbd132f33ed9eb07ac4851db3d378453c7af1e9f9e9f9e9f9f9f9fdfc815476cdd130985498542a150a854c30530526bdbd293bd,0x190dad968b21acb7e7e7e23119fe9019de65013d2e480fa4f74b9d27aca7acb2f3f6277a406cde904c98dc13c693d227239c9cf31e4da92995fa30deda6f1ba2,0x1296e3903f3f639f6d3262a765ae435693a4194fd946a6561958])) (by decide +kernel))) (A (f6 n43d6_2 (G 1167 n43g (Y n43j 433 2048 [0x26f4b1e32a92fe3dffbb2e75b2c81559558a935362b2d3dbc7af6575370dae9cefe40fcfd88fdefcfeb2ab9eb8ea35f7bf3facaad34751ee7b585b60f215b2f7,0x4a9d3db7a527d929dff2bb5ee11bb32a965cc3e024010126576bdcce9bf07db8e031cfcfcfcfe3809c12018edb6ed9f1839369063993ed299b536267e4e22e4,0x13f3d5cf573d5cf573d27481fe3c78cfc87e43f904f1e33e9f9fb2fd87ec3fb0ff2bb5ee674dfc81f9fa63d4c7af138472149eebdc65dfd9463f8e4e3c71f9fc7,0xc813a9b650765199584e9027536cb4dd24e789d204ea6d941d94627485375a6653d2a9ec81f9e9f9eae7ab9ebc7af1e9f92428e3c78cfd0340cf59573d903f3d,0x4f59794190ac9d5b293983de34d9122a4e])) (by decide +kernel)) (f6 n43d6_3 (G 1167 n43g (Y n43j 433 2048 [0xed3d61eb0ff69fb0f5964187e98d07b4c832c8329b11b2bc98f5921b4f69e34f40d9b12f36cf594f6b909090a6cf5e3dd7c832c8315bc98f5e904ccac90a72e,0x534ef5299356f0a982930aafcfcfca1527eda61fd9340d6997781d326618c3132fb5df6d3264cc3d6590906183d9060fcfcfd87ecbf3fda7eca2c3f3d66d3d,0x2f5fae7e7f4aec30998f1c024c9931fb0fd97eb9f9fed3f4c98fca4d7f293149934c55fa64c50d01950101950101e0aa440e73744f149854f5299356f30c1b32,0x43e1f25d8be369f7bd475002020d0101012630f87e72935f6264e0903bbb9a7a63b5e0d783ce7f8e8e0fb0bd2bb17e95c0bd2b80aab17abdeae7e98a798f263f,0x14c9a9798f265fe27a6f09edaf2e55])) (by decide +kernel))))
  have e6 : 250 = n43d6.length:=by decide +kernel
  have f7:=S n43cfg (nx:=n43x6) q6 e6 rfl
  have q7 : L n43T 7 n43d7:=(A (A (A (f7 n43d7_0 (Y n43h 433 1024 [0xefd9935c7d1dedb3361acb5adeb65b1becd1a33353892169d997f6676bdff193ce327fce8a3279c6042d0ed0e1da58f3b676bf514cbe2995efb787dbab797879,0xe66e8db6ef2c506b3de58a38ed95d762a6a2b58b8eaf39ce571f2b8fb05ec1795c7ce738af3a3bdf25cd1ce73dcb3dee73d62a66678d94d53e4d5399b6cb485,0x1a8cf7b2b5cec7488955bcb153deccfbb3c0d6a21a86a1a86b981af9186bae3a4424406b99510d69bdd170538e0d67bd90d43590d522278de58a9ef667dd9605,0x1f739cf735e5ad6b5ad8d8db1bb657d6a0a8293c71c71c730e386abb15d0d65b99cb14dded277d656a2ba8d45751cc082a8eb8e91091151cca8d469bdd170538e,0x5a3f77ba66a517da53b489bef076b7df50adf35bfbb515a10b5b0f7988469f7a736876dd2d6fdad97b65a30b5eaf39ce38bcd6b5cd2bcc373871fbc69734739e,0x1905bdcb14652e482e7a417bd2979b214f8297c85bf05216f1476f0b7b7852eade65e1e7bd484899566a333333d9deea1ba44cccc86b333899ef7bda51ad94bbe,0x7b211c70520c38471c16f740829ef6429c61244870a64f9ef667dd9635dd2521e12dab5ae79feb9d61684d0826e42db3cefd4532f8a6657bcab294a414a52968,0xbd99e3030568c456b30d4d456c1b0841ad68c19d886d8dd3515a08dadfc1ad2c7835added277d7ace396a861c238e0b7ba2d73dec8538c2a8c870a556cf7b33e,0xb07d31cdaa06f3ce1c3c201c387458419a900f02103c252843fa87df083c8e05e8c8e1dc1bb4a770ffe193afef37ac906766683322b3341a1066933fecccdf66,0x5eb5c20d00e1e9084201f7b0f0fbe107ca5087f50db32b4082fc21fb4fa45106a6e1312a5666a330516476706e9529236666a35ab69b086fe99a82bc3d766476,0x85afb92a564a9599bfad37dbe9529236664a95a8d6ada6c21bfa66a12ff662103b5a19685685ae15da8ad085ad8042cf234fbd39b43b6e96b7ed6cbda1b82d,0x15994d211ad9afbd4a41bef33643235aa6bbda10c2d7cfbd2c6d746dba5adfb5b2d211bef528d6b68d45841b0f799b2a88d69f7a736a2b6e96b7ed6cfded0d077,0x15ad6cb66584b5e6c6b5d38b5b2d996e1dc2666ea]) (by decide +kernel)) (A (f7 n43d7_1 (Y n43h 433 1024 [0x2b6016bcd8d6d9b1b2e9c5b538dc63e66b69d6cccc7c79b1f1b1b69b8cbe00b6e62d9f33e739ce3734cb6d2d99b36366d71b4ccccccce25f4ccda66e699b4da,0xa5b4749743525fe92bdecd0a7e1a8426bf9aa2c0e841ad08612988b08426b084aca5adaea54b254667bce9043ef59294b331dfa67ca77966f47cbe4bbccb17,0x3b7ef61bf7b9dfb7cdf56e76fda51a928c18d9ded465aa54b6a335c50ce292a5d7156b6ba19a0e303a54bab2d6d75ad6b448c6a1808c6a4a355aa51aad52e86a,0x1a8eea3bdf7a422f751def676cedcefbba6e764dad6b5e6751cf7ef7bf7bdb71eeff7bcbdb77bdbf7b0dfbd873bdfb7be6fab73bf6daf7edfb71aef7bdebdb77b,0x1cf99f16cb584ba2c00173cf3ad602f35b1af145ae8178b5b2e75ad35f135848ab5b3059e612f3635b66c6cb585ce66d984d9e79f33e6673a97d15ecd1df7751,0xe9b3cf3cd9a769d999a8d4a30c18ccc7c6cce65d999b30ecc15885625339579f3454ed9a29b34522b30820facd88d73d32f30eb6cc3b33539ccd8f3cf3cf3cf3,0xadcfbaf35b1ae8be2e75af5a9d7cd2e764569e88b3b528ce45e769cf8d98f8d9cdbb369b4d3e61e76cc3b5330f991a91aea7cd1676cc94d4cdc9be67c6d9b977,0x799f38e4ddcebe9b8dae739ce738b034b62569b36363cf5ce500d771ae9cbbe7ad67ce739a6e35666e37167c7a59f1e9cabb8ab4d6cb5cfa722e14f3cf3e96b6,0x1cf3cd78af94a1579af363cd8d79b1adb3636e739ce31f33cd8f36636cf99f33cd74e2da9c6e31f336666d535ae6b8dc6e739ce739c581c5b638dc63e660731c,0x599b36366d71b4ccccccce6df4ccda66e699b4da5b4eb6666666cd8d9b5c65ad6b66732fa666d33734cda5a2ad6bcf3096b65c235e6bcc25d38b9d73ceb69d6b,0xe999a769d99829d826366a3528ccccc132f056252d805af3635b66c6cba716d4e3718f99ada75b3331f1e6c46ac6da6e32f802db98b67ccf9ce738dcd32db4b,0x3cb0af097e46ffdd740df0a15fcb3b3a369c8d42632359d88d58da7a3a39da9462356363a4ed3b333311a9f1eb4da69d8dd1cecc64a663636363a31b9d763663,0x180414201e9b9eec79c6f097ba16fba1262752ff1dd6bbc3be61fbced6b742f2b0bb7ad6c0bce791ba37f235c20be71ec6c6f0f1fc8dfad3f9e46b571d0bba57,0x38425d25882e9439d10b295e433423a37f8eeb5e5f327de5e1dd3b9d21984c03595658aa652a5f8ff1dd3be88538318d68cb2cda95695715a18d68c8070f038e,0x15ef7cdf4add1b1bad7be6fa56e6015ee1b9756efd85b7e9fb0b7b9daaa94814aea94ba5a512a54a952a5b54a9689689689689670ba5c204a952a54a952b25d25,0x1defdbdb63749852117bc77bdefbbe6e4ea92fb0ee8ec5e5356dbb39d9bbaf794d5b6efa2da2c05ed5daf6aee014bad77ef5b7a29fa7a29fb456e8e95c56156f,0x679f4dcd33e9999ce6d1999997c86558f21e0f90cbe433ce66662485cc053014c5b5bb6ded9e10be7de95ec3e4eb533ccf3edb77edec845efaef7bdbf7bdf76f,0x34a4f2d332edde6693dca90f2ac7]) (by decide +kernel)) (f7 n43d7_2 (Y n43h 433 1024 [0x85f3ef4f27185c9d0534a2b1d58f3cb4ccab1e679f4dcd33e997c866658e5c0b374ccfe666799e7d2da3bb776af38e0f0973a374772e02e7a56ddbbb67d2e7db,0x67814aaad69ad78aeddae7d2f6ddfbd5ca23c172254a47a85786eefdc21a50874e4693de9f7a7325a2492125f2179c1dbe42f7ec3b082948384b6876dbdbd7b,0x6658bcc28f7b340ed43468d1a2111c21043e08792f247eaf4f242ed6bd9a3bef5a665e3bcccccae7db6dee5f2195cccf27aa57332a955554cccb5aaab082a,0x147dd0e7aaf54e792fb3b7beefbdc6c845ed1f7bd9db9df7751de66e764dd19ec901bdecd0a6a135f9d06b42184a622c210842135ccc77e99e8f2cdda8f97c997,0x60c6bd83af144aab162203bd8a28a28a28a22119a28a28977b0ab5a6b0009e75ae0b7ad8d6fdddfabad740bc5adeb9d7c5a6b85336f2dff615e12f61ed673d7b,0x800000000000000528028c2815179eeae3ad6b6b29b4bd22a45eca79ef145145bd0b13cd78b044d1a9b1109145145144cc1cc514dadac504de28a27a2f83b8,0xabdef7b83a045145def7af5ef7bbdf7bded3ac6bdc1def5817b99d9ec53deaaaf7a000f45f063060c18301c760c183052983060c0aaba30a077becaf6501eca,0x1c1de811def63c7ec5dead55ae79d6bdf5557bb9d55af12b5ad55b6b7a4548b045ecac1145144d7236c514442451451330731453145144aeac2f408f1e1d47635,0xc49779aef5dc98265a99243979a53d95eca6b7bb4facd89c48c2cf380014a3d37c0d6e0ef77830333de1ce0c133308547bdef7076a3145177adeadef7bbde3bd,0x93012652488e752303051831b6b8c79eef55cf18c18306251a928c18144607181c60c68c8baf16dc60cec4583066867143060d43128c1a862580c0e30ea4b4f,0x7084ba4b135d2b4842528489eab908dd0a43a84544212648494a94912dce86e86b90edcd42d2473e9469e76a4f3dacefd0b38549e7f7a76f2a9e71831e8bbd37,0x1d5dd6e4db465ec6c26aa746dd5a2eeabd576eda9528d4312f098952a54a96d6d6d528514bed0a943a50e9592a51a92a54a35254a952cc97b54a97082d52a5d25,0x3dee0ee3b144cdde87def88fbbd7e8d0fe77339eeebcab75bbdef53ec513377b9b1b1e61f7be23eef79d4f9eeebd4a35b145ddc51762664522954c514eb5145a,0x33853d270a79fde9dbc1cf3cf3f7bd5b573cfd5ad6b5a299bdefbddf484a6c3def7bd9dddef336445337bdf7bbe9094def676cedb47ddd47799b9d936ab75bbd,0xef7deefbbd9094d87bdef7b3a77bdeb7b2337c854fabef7bd4e28a24fad6bdfdf11f759b027d5f7bdea7145127d6b73cfbe23eef39dd4299b037058528d3ced4,0x1968d120fbdf11f77bce8099cf775e69084a50911c4a103210932424908ddef7deefbbd9094d87bdef6fd873bdee76ddef7deefbbd9094de3bdef61cef7be6dbb,0x16ec08df77b4f6422f6ddef6fd877d677bf6f7cdf5dcec9b55baddef7a1217bd8a2899bbd]) (by decide +kernel)))) (A (f7 n43d7_3 (Y n43h 433 1024 [0x12c72254a4310af6dcb1c2121ccf690219f7a7325a249f912906a94af085e7076f085e73dfb0edbb3933b61efbbda7b2117b6ef7b7ec3beb3bdfb7be6d3dcec9b,0x1567d4f3ceaf7b6740555b2cb3bd6dcdef7bbdf7bdeff5d6e873decf7add9c9f769ed32108bdb77bdbf61dcefdbe6d3dcec9b085ecb90b1dedbb7c2d2444310a4,0x1a13de23dd72254a42c148734b49ef493d77893992d124fc894974a57842f39e10be473dfb0edbbdf552136422bb0f7bdee77bdcf3aaa9093cf3ced9e13cf3c0a,0xc8761792e3494a13de21c469693de7842f927aef1258c8e0525d2427c84982369960af097b8236ba8ef7d21361ef676faf761aef647baeddae7d2f6ddb494,0x17bfeaa35c20b5afef551b1b1aa8defb5f9c551d103d547afe9546f31df1b98fcbc7e4976156b93df77ca4f958f7ae1c5cbc8e4aa3fbe4c7c93d6b7ea4f9d85,0xbeb7cd6ace59d103f3fe9efcf3780001c605e739c94acb3940abe71387161e3f18afe735031f1fce2a63f9cfeb8fe7398f390bdf9ce2d7bb0af551bdd0bbe17,0x14848d3f4f0d43531f8b571f0bbef7487beefc5de12d54700dd7c2cf084f3c253c9d1bc9f4bfe77cf440fd5103ffa7e9f27cef83c3bc3be4f93fff7cf9c2731f3,0x1e8ae1c5f1debf1febbd8f8fe725669fc7f39ce738b016b5f16b01602deb635c173ceb7ceb580be00ba8d479e46fcdf801490b8417ce3d8d8dfe47e46fa5c3c7,0xaf15f062169ad70e2f8f2df9005d8dfc7ad7c7e2eb5bdfa7f1f2b1efe739ce717082f9c637b1bf8b570c7d3f4f31e642e3c31f863e213ef1d708d6f8de11c96a,0x79ce71f9bf34fe3e56739ce2e105f38c6f637be777cafcf23e2d4fe5d6ad3f4f7d6e321714cc7c4c7e63c3d85c56b5a6b5c16b7b1ac0016ed5f8b5be75cf3ad3,0x78f5be75b3d9ff7bfef7e9fc7af905b73167f337f39ce3f9a7ae105ad6b5b1bd8def7f3c8f8feddd2bbef7d3f4f7bfff31f908f863c235c38b000e791b1bf8f,0x1999997cfa69294c05796f732dfe9015deb5bdf79c691d5cf329b266c999b25499904ca653cfa5a493339cca66667ef99f4cada0b5bd8d6cf637ae1c5b538cf63,0x614c615187edcca41ef58914151bd6b7c2fc2f573b51beccf67b7d9a0860ec8f3b102f7cfbd39b5a2d74b37d9a6e7b042cf69b264e9b25d994f2d969f4cce732,0x1c11493721228a47ba0858a28a5ebc514ccbb2948e91cb96adb7b0bc3edcafd3c3a5c93a52cd09c60c9ce9d14e3a739ef621033ef4e73c279479c64f748c7842f,0x77dc1d3bbdecccf62994c80eef7ccfe1a8426bf9aa2c34420d6c29db8434e5d161084213586446663fb4de942fe922e4a97efef24456b6b6b6b1244077480862,0x15cf16d3c9e4f25733ada5a604be7302dd8e666657c016dcc5b3e67c9e72679a9e77bda8d466a3d98a25f6a2beef7dc1d3bbdecccf629f77bda8f62897da8afbb,0x1637ae78be4f25f3c95ccebd4ea7ef9fbe666657c82e9cc78fe66f9e72679a957a0477bdea7d8a25f9ab6defcf085fd67bef7773bebc9eea56c02d79b1adb3636,0x199d426bfd106b614f5c2145842108426b911998fed37a51bfa5fbb7bc9115adadadac491035d20218b045255c848a2410b14514bd78a2998a25c20b5bd8d6c6f,0x1eef7d99ef671f733b3d8a703f2bddef4218a25f6a2beef7d99ef671f733b3d8a706048489491d21212121212122a290901ca461212030ea2909091299035def,0x1206496d42ca0dbd92f7a529994a52905a5065292bdc1200fbdef4eec512fcd5b6f7e9d85fd67bef777ced8ae4f752d33329016081efdecbbde9d3d98a25f6a2b,0x1b2cb2c647ef5adad9659f1ecb2cb2cb3459d881963639bb6c19b55965914df5659c571566be32c6c8376d833f0b2ca1ef659079af4b294b2964a5495929758f2,0xca533294a5294834adc3289a9eb347a0fbca64f0454200fa1e0fe01a4a54822ed2cd36333358cd29349a4cd22de0d266697fd999beccf667bcf782aedbdecaca,0xfe0189a9910d2d2cd911482aeccccccbd0ad065e7a168c110ccd696b99a8ccccccd91140886842ead20f45e9288c8488e5652964a506de5652c94bb2f7a52d12,0x6282eedc5e5290e2990b42d915adad928ac83ef26694a52b25294ad784a29109294a5fd4bef949f137a967ac936fe0f83b51720a1]) (by decide +kernel)) (A (f7 n43d7_4 (Y n43h 433 1024 [0x1eb7a9e5c201453297e82c3f82aead156b59b6ad6adef52d52a54b6a959ad6d68da1ad6d6cc20c20669fef3e5d9953199992a5982fa665184337f4cd4b5ec66,0x1d1a267468d1a3468d1a226088088a7546d2d2111466ea8e8110cccccd696b9999a8cccccad1503858323c5888e5e577b97b9ef59ef7bdef45ef7bdef7bde94c,0x10b9320a55e302f38b2155e739ccce791f386829a0a682f39981af8d6f173bdb3c217c91f7373c5f3c1f39c9e6a7052cd0ae8defded12e72ca594836f2b344a52,0x308dd999930560ec0a3553b311bd333ef4e6d68b5d2cdf669fbd834bdc2cf051b0793c217bf4f085eaca52565294820d726864b9ded972f06193e51fd2dccb92,0xcbc1f4a4194bc1f4eccc0a3051d104c99051b073b311bd33505dec10c2cf9f7a58d9c0ad74b37d9a68a81c2ade12d8e5bf508de8aaf414fa5b1173b3353ac799,0x10870e4091b9410b72838425025f34a4a1f05294094216e50438421090210aa0c4494510628821906412065208656042707cd2821f06c0c8320ef72f78320f021,0x2dca0f5ca211b9509decf58c217c4283d0a5c9eb1842f9b9567a15b864184af2090320c832694d2821fda0f45e27b41a0f68341ed07bcd2bde6952f6803e087,0x2ab332acb6dad7bdb7dec10c2cf9f6e78c032d9becd36adef52d52daa564a95ad6d74da1ad6d75840d3edd99992a564a974d8437f4cd4c5ec66238172070edca,0x118327b59c71138532c427ae99fde9e739ed19e7f38c9ee918f085eb95ae79d6b6ded6f5857d656bf2f7c5f52e573afbdef40ec5175566eb07d67ac94c966555,0x87bde0ef7a1af7b1334f33cc51053ccb109e7842f0e67f7a79639dc0b3dd33cff9e79ead72b5f7b3ceb5f77b584b397d5d457ae3ae573aea2b5d8a669e6798a2,0xef7dee0c77b518bb1451756deeadeae77ddfbaf085fd67bedef7ced8ae4f7533cfdecf3cf3cf3ae675b6f7e7842f0e67f7a7df27b153cae79a8f7bdd71fb145b,0x311cf11c03e8d13e8996211a7de9ce784f3f9c64f231e10f9e9bb4cc46cd2d2d11b35e3688db44ecd6999f7a736b45ae966fb34aa7b042deeb61b077151ef7bd,0x1347d4151ad6bef2618bf37b9e6e90c5d6b5f596f5c0295cf3ad6dbdadeb0ae57e5f1705cae75c21dd1a3468d10d0b66ae77b67877e9f6e79a21c9d1099918327,0xfa65a30ccc20f7b4a8bdea5252a7e9ab5b5d6ad7f6baa7c3d22a140d4a30434a4a522669332914a4cc865225d059924ccaa99810b3315e6629c90ac2a3347db9,0x59173866d9c4d4f7b3febd055e655efb7bdef7b355efebd07c1ff67fe27cbde7e6fcde186f9e693099a4a2c293321984f3e991aed32a8933339ca2cdd333f999,0x666667d219fe0b217fa433ed8662689bd4f53d4f3611ac234da89a9ef6bfaf69579957bedef7bded2af7f5efcbf2fb4bf134bde96a5a9061ea26837a1ea7a9e,0x306f43d4f53cc8b9c336ce26a7bd9ebd0f32af7dbdef7bd9fb5e83e0ffb3ff13e5ef3f37e6ff2a786ff34ccc35799a4ab42d29219fe0b3cb67ed33e9999ce6d1,0x2df6697b06e0b3fdef45eefbdef2e7cbf6f73e0f9f3edf5f7a7dd5ee4fbdb65d16682afcb9f13ceb5b6f6b7ac2b95efaf96be2ec52e573ee1dbcb67557b6ae26,0x5efcf3b0387b352d483d810ca52934a994a652b2490f09fa6ecf657d5d337e15fa4878768a6297c53215e1530de76833332285982d09d88f0867de9cd915ae96,0x1fb3f4f93f3b9ffd3e0f6bfecfffdf27c9f9bf37dc8ef6b6107be12b879483ca59e61c3e83870b41fffd07f8421c3940c1c3b5377a070f40e1c3876b5dfbca12,0x2cd6b1ada352c6456b74dac21a9ab35f6b36e66b9becda6d36ae6fe9a0d6c3ed0ffdac8590d4350b91f435335a4d6d1a926456b736cf086a672cfed7b6e7b5cf,0x3290708620b87e385a19c24f3e7de90da21ce421908720667e384308666010c3d70a285a1785e169f7a4300e774842184321686018058300c0300c11c210846a,0x1b4439cfc2108d5210ce408510a384210ced3b527822f10df04c9c60c9e22bcf826043f69c849df21de67f347e9e739ed19e7f38c9c6a918109b42879c20bc2f,0xb46346043607b21642cb0211832c89ee31ad19636c68c19a6d8d99b1b60c68cb1ad6d8db2c6fdb09036c6d8d84209bc4b70e10c4d708510bc3384817cfbd21,0xce770ed1810fe01e01c38423060c6b460c190eddb6374de29acd70c68cfb411b5b356870edfb611d0ad0ed9ab61018d68cb03d81e10d07b353364897b2cb2d1,0x19a8c9a8cb065833433432e1833e30607f0a26e1807f0a22e187141807f04c47c233f0f84642165831ad19084357b2c0fa0fc568210e1e5bbcb570e1f086fc38c,0x6c74ef64517e2b5c56b8ad59a80c80c80c80c80c80c]) (by decide +kernel)) (f7 n43d7_5 (Y n43h 433 1024 [0xc03c304a2909100828600a6a9100f8064203064203064203060c80c80c80c80c80c80c183064d464d6e18306063067c6413103023201e01c3c063460cfe3181,0x8c183064cf7183060c183067a0a3038c80718303b7378b2f62a8aef60c6b465962a550a85715ae2b5336b6b13de2abb7f6a3269bdab467c7f8f145d442a42407,0x16d8db1ad85966868c6b4658f05ec8cef08421c56acd7bd6b6ad18d196596172a88b87086cb2cb21642c086c19195c60c1960c1908dc6471718d18333a1466b8a,0xd830617428c722e335c50ce2860c183064dd79b6e3060d4306328c18306051181c64038c181c635a31af15db1a5c60cb22ab8c19c535baf7ad5ad6b465832c,0x2d68c8421084ee1ec0f646170f17decb38ad07d042d1a928c2812b46074b405d2870f80b44dc38421c3870f0fc03fc38421c60c191adc60c68c82af1b5c63b77,0xaab2cb2c8aef6715ab35ef346346254b67c7b2cb21642cb345831ad183060c19635b18df8a6b744235ad1a928cf8c6dab7edfb43a166ad0ed6c038739ad9a8c,0x4646b7b1adec43632ba2b5ba6a2dcd6908952a2b60d6c20d840e6b5af75dad8dee3060c68cb2c8b2e8ad6e9a36b7deb56d8d835b083610d0d18d68c7aaf1b5ec,0x210842d0843135b1e5fcdf68341e8bd1dde2456b755cad45a482fbdabbcdf7dbefea74bfb5ef7bdefead1f6a0d6cbf28a5f97bfe96a5a907af7fd26b460c18d,0xa2b5ba82884d2417566ae2349f6906a20232109a2689fd5a24d41ad87fe4f921642c86a1a807a27c900b5ecb8431f5ec0863dba2843ab821087ed0fc28a1fe3,0xb525336333333593b35a667de9cdad16ba59becd21660ca4d2f33d5305e469084234961091362452135710846a54a8a481090810e211a4902f635b1fdec2122,0x33d932c4237e67f7a79ce7b46799e7908641e529e5e785e1e5604360421b02d0cf2f0b4e83c1f484320e7748421843219064190583e0f9a5482190641843ef07,0x199fcccb04332190cf084f3c253c9d4bca42bfe77cf440fd5103ffa7e9f27cf9c2731f3e2b3e2b39664215f9ff4f9df07877877c9f27ffefcdf9be799e460c9ec,0x1b5d5adaccfe5a94a100f607b2529e79077be51592f7a164ca49314ce3064d271a16796924cce7368cccccd03332190c87990f32d3328d0b3cb65a66739b466e9,0xbda54a67994ca65339ca6c99b266666c9e7d2d24999ce65333332a4cbda54ca6653f97cfa6ca4cd2ca59652ca3254acc952b6b5aa59a0dada8436b4d5ed436ba,0x1999b2796cb4fa6673994ccccca8f9994bfd33c213cf9c27a6768e7f9e67110b3a110b3fd4e768cff533cca65329ce65333333be0fa7df4ddc3bf37e6fffdf3f,0x199b29a952ca58f7909649a24bfc21e5cba5a464694a23bfbc1f07f86cf58d3b5270b067de9866f9842a2d108460c0b075a1437067e10cb042108664d332b266c,0x5f3b419a9266cf0869d8817be7de9cdad16fb3610cffb33dbed734fd9a599e50307786e67b05edf6694a148079e7fc35084201d143877bc840f08499a21bd254,0x192067de9cc320d810d81b03219207def78219e129e7ce13d339673b41a8d26cdb086fcef9e442bf4f93f3c21ffd3db087fd9f3be0f93e4fcdf9bdbef2803bfff,0x428a184321b832d09030086010842f96858240cfbd3986418043606c0c2190dc1968641f7832f782187bc1252cd1e8069fbcc52184c5170ff04c07780670b42f,0x3f6696fb5cd3f669667940df785533d83e6fb34279e0f7b10819f7a739e13fc64f38c9ff3a2a38c9e67b864bdf00e1785f384f0b42f09033ef4e61806010cbb7,0x517386739ca61bbb41a5a539b5a2dfd4c3042ccccce768cff52d844fda60f83e5f29cdf9bdbef283efffdef5dda0cd3296ced169d9ad333ef4e6d68b7d9b0869,0xebda55e655e982edef7bdecd57be3ebc8b9a2e6d9c4d2f7b3cf3cf30c3d4ccf0996211a7de9ce784ff193ce327fce8bf193ccf70c97be01e01c2f0fa70a5329,0x18bd23de245ce1998f9c59f4af7b3febd0dc7f6b71fdfd7bdef7b3210befebd4e5e0f87dff7c4f97bcfcdf9bfff7c4d137a9ea7a9e645cd1736ce26a7bd9c537,0x2f0ecd33cccf2d3333025e73dc79b46460c969ba67f33322e3cbc33214a65d059924ccaa99810b291334999998af33291deccc8662999c11421245fd0f68341e,0xc56b6b6b6b144222480f1458284990c8def128c48aeeccc952b337c72518e892123075203f4946353b748a6290cca32a2143f68a627cc52fa5e1530ddfa948,0x8749924ccf3e9f4caa24ccccc514ce714c5b799b599999ba67f3333f1e628a65e199c0c6b14c5307c86703f53deccbc3332424514f3fbd144223bbc514514597,0xcdd74fc7ba670e1e7a109498a290ff1c3a44061879c3879e842518d438a629f8e1c3a440411c71d219c1e43e00ff1d61c3ae9bdd2667bd90f38c3ec738e9e629,0x190ce07e89e8667c1999492796cfa493339cce729b266d66666666c7ccbfd33225093cf314874954499d223e3cf4212931453175e799ee925d3325c93374cc779,0x109c190c2190e00a4043843877ba4ccf43219c61d8e10c53148749924ccf2d9f4caa24ccccc514ce714c5f799b599999ba67f3333f1e620ccf833382514865fe,0x438438481a4c4190a4052030c210e10e1c81268031444f8e10b0981c215496434a190a528128436a1613021c21084810d02108708709034907148652021480e1,0x24a12914c521d2551243b099f1c3d084a4c514c6170f21d549154ccd724caa9996f32a954fc75521]) (by decide +kernel))))) (A (A (f7 n43d7_6 (Y n43h 433 1024 [0x59ae69fb34b7c2f0cb6090fa3dbc963cf3fbd15199ad8a96b6b4cc16915304edbe858fef3195e9829d99492796cfa493339cce729b266d66666666c7ccbfd332,0x1908435d0a10e169990c84219d9adef522f7bd3e9689b389a33bb3335cd3f669666f8e10cbc2f8a8d81f217c54c0f38219d85fda342766b7bdef7a7d2d9c4df66,0xc4df666fb335cd3f6696fbde17865b079e19c240b421e9f4da210e61c219a2e190c84fa1433cccc84216867f3c2c1e29483e9f2a0c98e10e61c21b50dc190c21,0x18426b64bc1cacf4d6c835b2c34a578fb26f7a5ef4b9245e68905e179c1dedf4d85e17bf5802f0bc2f0bde723842bd85fe05a54b71a8e684ecd6f7bdef4fa5b3,0x1a52948c1692ade9e05230d44666a3311988c952b330516388c3522c15205da35bb4f37dc93d5d9bfd0b911e9d16b951e5dbd642106b64d288dbd2f4a511c472,0x2cccd734fd9a58288421785ec8ecd205acf7b4bd3e96ced1609999ae69fb34b7c2f0bd82661a9b3909910d9db3ced9c60c9e79d16784e135a42528cd334a46d7,0x65b389a37bb3335cd3f6696f8e1785ed819a40b59ef697a7d2d9da2c1d99beccd734fd9a5bef785e17b0708491f5d8b1c3f6691ed6085a9e9f4b0516ced162c7,0x15449910c721330884b92ca3a524a54a4f84105e1790e2342cd23dfa027a7ca8932218e42661c84b92ca3a524912fd2909f0e1c2f0bdef21ccd24b5bdef7bd3e,0x1f7b404f4f8924f788639099fc84b92c86949244bf4a427e9dbfc3217bdf4a10e7bc840b11bd3e99f384e3067c64f338c99ff3a285e17ce111a16691efd013d3e,0x66484f311a67d3e90d54ff1e7ced19c60c9e6799e70bcff1c2f0be7088d24f027bd904f4f8924f788639099fc844b21a524a54a4fd3d7f8642fa508711a49e04,0x19f3513da338c0dc3033dd3cfe79e679c6f38510842f0be7088d24e48129324f4f95124324a4849a1099d084cfe425c967e9492454967e94924f87c17d1e4790e,0xbfe948f27c2f0bc3bc8f21c17867841e10b7a7d3065e55b98e10e61c21b8321843219cae101850ce10858340842124f391f3b5d391bd3e982ef2a5e70a33b8b7,0x119f193ccf70c99ff3a2bde1785f3844692725267d3e999a1099d84249252a525817f9e109241624e481277bfd3e99109118e4266639099fc84b92cfd29249725,0x67ca8924924d084ce232112cfd292552594b2488c3e0be2321343d893927087d3e9452133813e42492e24a54a4450bc2f084873de420588de9f4cf9c27f8c9e7,0x1624e49deff4fa49118e4267f2112cfd2926e4af4af27c2f0bc39087783ea12967acf312724f33e9f4ccd084ce38b9092494a949f1c2f0be8421c46927252649e,0xbdaf6be106c1ef2305884f4fa515adcfed6cb6e6cb5adfb515a1786e6bdad841b07bc8c16213d3e9456b73fb5b2db9b3f6b5ad6fda8ad0bc3735ed7b5f083601,0x16ca106c3de2311a26fa7d3ef6824aba2b5b9fdad96dcd96b5bf6a2b4321fb5ed6c20d87bc462344df4fa7ded04937456b73fb5b2db9b3f6b5ad6fda8ad0c87ed,0x196d115adcd15bf6b65b7367ed6b5adfb5142f0bdef841b0f79a4925cd61a9b1335ade9f4f9bea22b5b9a2b5a8bf6b65b736639bb5be6dcdf367cbb5142f0be0d,0x4210b4217bc8123337a7d2da22b5b9fdad96dcd96b5a735142f0be1069c1091e4666f4fa5b40ed6e6d0ff6b65b7365ad6cfd76a285e17842d83de409199bd3e,0xf9915ad4568a26a7bd48eaedf36ef35de9feedef7bdeb2ef7c7b3d06b6522dda52b5e2697bd245922c830ec0b424d007d3e5419450873f84321b832d0a54a145,0x17cef83c3bc8f93e4fcdf9bee4779204a4a6521ca48aa5173867421339ce53fd4c1549154fc9333339aa9fea60f83e8f23e5f29cdf9bc30de3544cdb9bcdf53d4,0x1791f08121140874084952f2f54421244924d842112a52594fde44791e494a44912049e784a7910914f9c2731c84cf8ace59fe77cf73c973fe47e9f27e773ffa,0x109adccc7cea233482e72cfed7b6e784e35de8e13c27c9f9da2ff84ff84ffb5e1de1df27c9f9bf37dcf786f792047dc4210939244844427c84212044a9488a4,0x193f37e6fb9ef0def1a99ad635b46a58c8ad6e9b584353566bed66dccd737d9b4da6d5cdfd341ad87da1ffb590b21a86a1735d0b83d304d68526b4293ab794af7,0x1fb043f0e10e160d0360741c2037042c1084212802124092cde5094b179109122e70ccc721335ab3967fd3e173c9caf0c8fd3e4fced17ff4f83e0fffdff23e4f,0x421c3fc21a81b03a0e1010e83a0e82c1d0741d074507c21d83b4b976085a96337db5843445769faed84333351ad5b4d843052a50a5d140942c952b076b038421,0xe9b4d652ca36b4c1f58469b5a6a6acd07]) (by decide +kernel)) (A (f7 n43d7_7 (Y n43h 433 1024 [0x1f7b3b47dfd7a0f83fef89ff97bfe7e6fcdf779e1bfc306043c57f5a61a928c4bfc6c3192a56a5adad3584611afeaa9be83ff843faaaf545c3fa9ee841faa6ff,0x1d7b4abcd77bedef7bded2af7f5efcbf2fb4bf134bde96a5a92af2a9061ebd14212fdfd0f68341e8bd2f5e245ce1998f9c59e83decffaf41a3f69c7bf83d7bde,0x6d5953333254ad6ad6b6b46b5b566b56b5b5a35adab5accb4daccb4ccdacdacb4dd333336b6b336b6b336b6b336b6b31344dea7a9ea79b08d611a6d44d4f7b5f,0x52b5294f4169ac23540a81e9a9a2fa0b471da0a9ab5699a5ab254b6a952dab5ab333254ac952b5adae9ad6d59ad5ad6d74d6b6ad6acd6b334b54a9592a5b5b56,0x347e07dd2f0df3f97fe539bf37da87f7ad5bfbdae103254acc952b3777b5b5b52e55ae116b6baa9ef604210dad96b6b6ba1832d6d666d698416b6b6ac952b325,0x6d6d5ad19b5fdaccdadacff5fd35adab7e6d43b599b5b59d6b5ac10853fa2744d579d0aa7fa265329836f2994c579999945ce19d33c19da339ff44ce72983e0f,0x2cf08e08e38e6b66a19c14a94271c725474a71d6a75acd6d13a6a71d3508439c424d426d1cda50ccd6ad6adfb59b59aef2d74fda6d66d65a6d666666d1d5a3a6,0x13a4cf3a4f45ce19b66735a2fcfe73e99cb383e0ffb3fe73ee7bc37be4f93f37e6f38e38e79c33e10417c604302106104637c26f8415020940568fc20bfa08216,0x19df3f2bf573ffa7cf094f275af2986efd49f3e709cc7cf8aced17e7fd3f8ace59fe77fe0f0ef0efb9ef0def93e4fcdf9bce63991ce79d365ded73fecf942546,0x1fa5d5ada8c1895a6fba5664a96e66666a352d59828b1299cdbb6943610cc13076d4e57618319a76669dae66666a352c660a2ce65db44a6c219826d0769e109c3,0xdadacd60a9af15354a1d2b8574b38dee4a95286952a5706e943a54a952c2974b6a952ccd74b6b6a952dae02a5c212a5d602a54baaa2ff2812852a54ac50250a5,0x2d1a92b52cdd79b6e350d496d5ad99ef6a952dadaa54b6bc535b055a3c525b452c15c5254b057156b6b054d5ad9ab58f354a50259acb7796ae9680ba59ac897,0x2d425715419f0e1fe33f8c6072c70e31be1da9f0f40ff0ff1a86256ffd2a54acc952b32564acd4a3352d59bff66712eda50d8436b4df099b5f660e35256a565,0x3a66d610d4d59a9f41e7fb683d33683b59ab35ad6b4350d4306a18d3bde76b8c1a86332b0c1949d6e30652831a946184ae2865a231c3b929412ad1e286312b8a,0x1fd537d7f410842968968968952a54a968952a54a9592a54a952dad12a5d512d8952eac4b6251aa769c91b4ed3d5dae66fb34f4b276d699a9634fac227b45b5f,0x14ac967bbdab5aceb74ac95bdeb5b5b5b5c20b5b5b5b5b5c22d6d75e82dad96b6bab34596b65aeb5ffa564b3c5e79bb070e9592b0436b4b5a611ac235905fd537,0xfc2952ff4507c34d5c36a1fe83a0e92b0d4952a54aca952a54b3bde76ba54a952a59bee952a5b54a96d6d6d52dae10952e828a5976e952ea91a5972e96d69fb5,0x1deda4210f5086e7867de90c03ceb210843297e943a50e943dc952a5fa5b56eaf6a1ed52a5b5282d52a5282d43eb0175a4a97450254ba010b6b6baaaae1d07fa,0x876450a2d4450a342c7685b705ae0d05760d0340a2dc10a37042d0c0300b06018060185c1b821a3842168601805a010c2010c2010d03708428e108428ab6ed6b,0x167e9f27e6fd3e0f6bfecfffdf27c9f9bf37bee7dcf7843903294cfc7087084e08430843f1d6d0ac3bdbe7721b9e19f7a4338c3c908761d9ac1dada3528c1dad,0x4373c33ef487a83c90c210ec2b65af015178c6098b9f13ceb5fd97bdad6fd857895ada3f2d7c5d8a5cae7ddccd6935b46a49915adcdb3c21a99cb36bdaf6b9ff,0x34dc55748d4ad6af95f2ad4537d6b5a555d6bde6ef5b36363cecf7b5cd6b8aab13df490b485afb080672060ebd0d70a21082138214708421456f0ac3bdbe761,0x76d5c65769231ba44eacb656d5d652a5cad73d1978bae14f3cf3d157a8ceb5d37b584b3972beaea2bcc5cebaca6c5b79e8bbcfa95f572bf2d222cbcd65244577,0x2913b6521533519922799996b5b2d96d91cde0d6b5aad8df79bad66e86c9bef58db1bc6b675638bb6f6b9f51bdd9b3b6ae36bb5ad82a73c6b76dc6979f490cd9,0x19dad66b5b084201c3879fe1e01e1f840a0eaaa1ecb03ff5a085ad0e1c3876ea710ccccf1dd5575fc4515555a36aa32912a921212155552a48a8cce2521225ad,0xc35a800aaba6b5ad6e9ba6a3e9bf83556e9ba6e936b53835b0454115055ad55575eead1d756c560035ba4f49ea1ad400555d35ad6b74dd37fa6fe0d55ba6e9ba,0x16ab0295814ad217814ad8ac006b749e93d435a800aaba6b5ad6e9ba6ff4dfc1aab74dd3748ed6a3a3c1adfc1150454156b5555d8bab47dd5b15800d6e93d27a,0x1f58db1bc6b536b53c8835bf822a08a82ad6ab0295814ad257814ad8ac006b749e93d435a800aaba6b5ad6e9ba6ff4dfc1aab74dd3749b5a9c1ad822a08a82ad,0xfbd12477b1ddd2228a2ef522298b7b8923bd8835ef5ad6f9be6d91d5e0d6b5aad8df79bad66e86c9be]) (by decide +kernel)) (f7 n43d7_8 (Y n43h 433 1024 [0x19ce75307b5f47fdff97fe539bf37cfdff7cd652a6d2976b57b6adb7b5bc217cafd2dea6f25addea0a26a40bb2d7a22e3fb915556a9169ab471fda8f2ecd5ebcb,0x7d4adc3290432b021b021f0610f8210d8b68573bdb4fbde0c21b9e19695e0ee42190781c84210ce1ada4a5b3894cb128ad6e74ced1ce7394b65b3a68e7fa9999,0x16f2f4d07a9ea7983f742fc70ed144d4f7a943decf58abccabd4b5dbcabde55ef58abdf1ecf06419064160e83de69520c83255e5410c30f8320c8320b07907c1,0x15fbdd5ad5cef6cf085f3edadb63781cb5ad6ccae7b279d6b6ded6f58572bf2f8bea5cae75c825cad7294f64f3ad6dbdadeb0aff2b5f96be2fa972b9d71344de,0x421f058210d0210ae105adec6b637b1bd70e2f9b1f94cddec7c7adf3af4fd3fef7fdefd3f8f5f20bc798f1fccdfce738fe69ed6b7cdf36c906f635ad6b556d8d,0xbf3cdeb99d7ac4ff53f7cfdf39cea57325ca653f7ce44a73994ccccccbdf288f520f64ac9496b90797a910654883ef06520e1084210869abda84210c342870aa,0x8400dc1eacd683daf67a3bd56b556a2acfa2af01ad01804d9e022be8aab46bdaf67b3ee7bee7be8f55e03ee7bf5d997f657082d6f09617df9013d79c174cfab3,0x1d144116b7e96cfd4b37453d55cadeaae58bbf53d997f6657ba43f41d9ac168601805956b556a2aca84300ed6876013680430a2aad1a168582c1b821b821a055,0x19ecafab0fd8816085881c37042c1a04384295284294a04a10f8d4294a008599ef94a148075ae04d4201ce0f658422e5ab6dee5e10be57e9e12c2108426e492cf,0x210858210d0344dc3842108421086aabd5170869a14210860186f6bdd3cd0842f0dc308060145905a308433210cd1170e1084353dc210842750a10843035e019,0x32d5b6f61b9e10fbd32bf4f032086c08432190cef6dc329810a2dc10ce1fe30842313103021181aa6e14518108c6842184030856e194c0860fbd3f70a2870dc1,0x1ef4358a248ef65eba445145de80545de9b2923de88d95bdccf7a1ac5145145145d89a1206010c1616adfbd86e7843b0ccfbd3c0c02138210ec32d0c83ef064b,0x10a57009705adb7b5bd615cafcbe2e0b5cf3fe79d733ae2dc7ef2fcd5cef7e7f83e9f6e79edc7ef77def7bdbf4a6ad1c75fb4b6f6a5fb9b2923de89237b998a2,0xc4c6dea7a9ea79bcc7ed0e8d8dd1b1b31c4cc6c6c6c74f798f5ed79bcde0d56bdef798fdaf75badef366c6deef99b9d6d333379bd305f4ccdd6e77b32decbd70,0x1a5294c63bd4d35cb56dbdcbc217c98c2efafab8e7dbebcec17b05d4ea59612e8b5a6b5b6f6b7ac2b95efaf96be6faad73cf3ae675c9a2bd9a2b89a26630d8c36,0x67b2beccd8a6ecefab9ecafab605a8ad6ba8ad78a2f7d76b584b3972beaea2b9e75cceb605029d95f572bead8169b6d8a8fb2b5b4317ead6d95f337cef6679d9,0x10f9ce5485a90bc9d4b028a8d7b6adb7b5bc217cafd39868eda1f0a429485d4ea79decf679d9e7035a8f7bdecd4435dd477d86a901af7bde8285050a1aa473add,0xb3d9fa7c9ff7bfef7e6fd3e640f097b0d6fb5e71c3af791efbddeca5d0f4ee8d1dbc6d11f5821fd35a35da500039c5f3dd5bc5cef6cf085f3edaf9c579ce7b8d,0x3a27ab9a3911e8d4e8965af4602a2d6b6ded6fd8572bdf5f2d6b2156be58a5cf3ae675c8195692b255a92683d57b3fef93e4f0335736cf0d4ce59bf3cdfa7aaf,0xb44dea7a9ea79b43f43d9fa1fa3de7bb2a6b352a8568a26a7bd47e8d0fb3d679bcde55ef2af78354ff06f0fd67acf77468d1a3068d0b96adb7b9f6c2f9d1bebe,0xcf57d5cf56cc14f33cccf2d2f90ccccc0b7963e952e0590a666662]) (by decide +kernel)))) (A (f7 n43d7_9 (Y n43h 433 1024 [0x2da46f2dd9ecb57d6d1f79c1c2f67bd96afada3af3d9eafab9eada7abeae7ab99ea43e7b2f454c3748d3d227af453e7b2c91015faf5adf7ba2c2f67abeae7ab9,0x6666704a44ccccb7b7efb7bf7702d7293dfbdf7161628a2ebdf51efb7bf7702d7ce6f6d95e2617a1af391451767b3d90ce09ecf642beb693bce0e17b3decb57d,0x194bbdef70005600d5230246048790af30bda8c421229b6db1abf37e1520547d97ad6fc5c1616949c1bdf666744cccce09489a4cc57c13333333dece0defb329,0xd4523bdef5554350d692bd452122a3255de42f7bbdf7b519c7515ea291516c477bdeaaac86a1a86b485ea29091515132a2a2628994dae2123077b38346f7a3bd,0xd09324383237bc4a31198e6dd3743833833b7b3bb3d90c3ef67b3510d6a21ad37ba0671c1acf7b2aa554937b9541c8674cccc86b2aa7bddefbda8ce2a2915148,0xccccccf3d95679f4b69d6357e504b9eae0f0973a16fd5e71ccee9b9e70e74f3cf655553ec7489e79e799e679e79ecab3cfa5b3242458228a79fde8a211145822,0x1dcf67b3e999999ef668bbcccccccae7abeef73d9ecf6666667bd9a2af3d998ef82666666666798a43a4c9266293a679f4fa64324cbe43333314532c714e09999,0x1dae9bdecedeceeef73ddd37ba537465c9b26f7b9992e71084e916b59cf25c25ad1e8bdf5dad612d8d4381ee12e7ab0aa2b7eeeba8e62f3173ceb99d6b9eafbb,0x1250338e0e628a6799e492490ee0f333374dd3ba6f7bdaf676f671dbeef73def7751deea351d937b926c8499dd373ce1ce9e79ecaaaa7d8f519d6b5cae679f74,0x10e7bc2f3bc882d4f66a3de77bcee05b5abf6f6cf085fbf77c1cf7a1acafbc8a28bba9ecced4ecedb925093ce11d39c421d3cc521d24324c5274ce910eca9e84,0xcaa0c86199999d8f2aa774dad79b1ad8f7bcd73c5f37b9e4f257c0174def99f33e4f392b99d64dee6ece436399999e4ea42082eca5d096d0afdbdb2e42fdfbbe,0x3bd68e3b53decae675937b9bb5219d33333a9d4ccef7dd77ab5fbbdd6bb659ba6e810e10e1deceecf643eec3dcf64321f3204c0f4dee818421cf7b21e43c937b,0x1aa85ead5ded7b5f56aef6bdaf1e8f56aef6b99eebeab2aef6b576abd57ad55d3a0660a913d784b9eadfdbce3dd36b58472cedece5cf57ddee7b3d95eb71ae9b,0x55555555dcfa40e2bc932e0a3d4ab3deaf6d5b6f6b7842fe2aaf373e95b2bc5554c15305d4ab3d16f666e78d217dce4f39bdcf374e4f3c583de8a8ccd6e0a4ed,0x870842190c842bebd6b5b6f6b7ac2b5cf96be4173ceb99d6b9f4e1ae76dee5e10be79f73cdd3fa67e2b3cfe9fd3cf3ae670e799e7ef55557b6adb7b5bd6a87ef,0x2cf085ebdfa7a9ade4d379ab5ad6cb65ad0ceb78561deda5721b9e155599f4fa400878a84210c85610e165b42bf6f6d3321b9e10fd94832190fb7e0c33c2843c,0xbf43fd4f53d4f37b479fe35d4d74da899fa343e9ef6b5ed79bcde0d53fdef7b5ed79e12d6dbdadeb586f5ae65732b5e2be752fa96b99aaef9995ccad72d5fb7b,0x189a26d0fd0f6]) (by decide +kernel)) (A (f7 n43d7_10 (Y n43h 433 1024 [0x3bdadf2196999999e2b2acccccccf599995b04b5adb7b5bd615ae656bc57cea5f52d7335dc29995ccad73e5fb7b97c8655766666773d66679d9a36f3333b9999,0x5153e15e14a44037f985784dd9df5691005f85785b7feecb0ab96afdbdb3c217af7e9b1562a5bde74358a2d4f6572d5fb7b97c86677333ceccccee67bd5edab6,0x2d6bde71c1041058a214a414a59e6105a0820f0805ad0c83d1269759ad94bd2f48094939733248bc9592f59e7ab4ded60663c26eb6fab4f85a2a0460a40504db,0xe9fa7fdeffbdfa7c9f9bf4f6b6107bc210e1c38782183876c510f290794a94cf30e1c387d05ad070ed6aaabde71d0407047f94394830e520e94cf3fff5affdad,0x1935aab524cf949e035b9b669b3f3cdf4ce59fdaf6dcf67b3ee7bee7bf4f93f37e9e9b5b483dafa3fef935aae2549628f949e035b9d334f37e79be99cb36bdaf,0x167dcf7dcf7e9f27e6fd3d36b78583dafe15ff7c9ad564ecde5c2be52780d6e7c2e69e6fe173fe6f033966d7b5fa7e9ff7bfef7e9f27e6fd3ee66b41ed7b3fef,0x338a3299543797cca406b73a669e6ffe7fcdf39ca7ed96a73a9d4fdf3f7ccccce73a9eacd683daf67a3be4d6aad4933e52780d6e6d9a6cfcf37d33966d7b5ecf,0x28bc9592f59e4dad4e0f6be087fdf26b55c5194e3954579c6f949e035b998f9a79be71e7fcde0672cdaf6bf4fd3fef7fdefd3e4fcdfa7a6d6d20f6be8ffbe52d,0x569ab331fab3598ded7b3d8dfc6b556a719ec7c780d6f1b98b3f99bf9ce71af6bd9ecfb9efb9efd3f8fe3f4f8424d6ca41e8934bacd6ca5e97a404a49cb9992,0x1c65cea97570094a7532b16b6ded72096f0ae56b9f2d7cea5ae675cf3af6d5b6f6b850a1ede17b1a86b9f4ce3e757353a993ee1bce65ade72f331dfa1820ab7e8,0xeda5e17af7e9ee0e179de6a7b3144b5b6f6b7b2d6f0d6f5ae7cb5e2be752fa96b7ae5eb9b2ef7bde8e8eb97bab64b9deda5256520fd278720be52f4ed7294a52,0xad7d15adeb9e7dad7bdec05aaabb975ad6b4f15f16b9e75b560ad37dd6bdedab59cab56d5ad73cdd70a79e7dee108fa3bdec0c46237beae7dcca9b6eb96afdb,0xabddb6d82f0bfd3e5e15570ba4f5613e529a9d4f72bb95b86f7bdedfde909b6ed6ddef61dedfbf6f7d772ab7ddee9bdf29b4c84dee772422d7bdc16f5aaabbb7,0x17fa7d2aab3f3aa79e75ee799e7dd37bdef73d6ccde3642536b6ded7bd34e17df9abeaaaf76db6904817217fa7cb5985555c529c2f3ab9a9d4ca37563efcd5f55,0xef79ae78be6f73c9e4af802e9bdf33e67c9e725733ac9bdcdd9c86c733333c9d4edb6bdaf7b0ef6fd1bef7dbdca2ef7c26f72426db73ee7815b99d7b6db05e1,0x15c21b0ed83385721b82f0b7a7d3085ea5b869c2843c082190ac21def6b5ef6b6eabdad6f0ad73e5bf057e0abbe0abc57cea5f52c2b5cceb9e7dd36b5e6c6b63,0x33ddec666d6f6db9f4d3d5f6dbdef7b3bacccdb9dee733375dac0e8ced7710ab5f2b8e75bedbb5edbbd877b79dbdfb7b0f73bdf56f7cf6f73edce973bdef6de1,0x3edee5177be137b9213acd6eb7bcd2d0deef9bacdceb58cccde6f4ff7b199badb9db336db4cd3edf73b6eb359bada6b1a7cbee5abdfb6c1785ebdfa5b9d66969,0x1dec3dcef751df7dc536def9be137b92136db5ed7bd877b7f7bedee7ab7be137b92137bdef6db584b5bc2b95ae7cb5ee35f371ad73ae675cf3edb6bdaf7b0ef6f,0xedbb5ed3dec3bdbf7e]) (by decide +kernel)) (f7 n43d7_11 (Y n43h 433 1024 [0x1477c2d76b68d4a33e88ef746d6ba367461ca67a3a3be8e8c39546bdaf67b3d1ee7bee7dcfa3e8fb9f73f70defaef7bdaf7bdede7437b96fbddefbdd937b81084,0x1663988ce46e8e0a66b542f547e9dd1cf0572366b69ed7b3f4fb1ada352c67eb4f746d6e9b5e3567eb4fa6acd35ed7b3d9e8f73f4fd3f4fd3dc8d9ad357b5ecf,0x7d3e90c39dd953b1b81679e6790a766925adef05e17fbde9f4b31c4cd2d381999c8db3909d51b676cf3853b5a42529e05f02b34cd29e05a119c8c8ccc43a8cc4,0xfacf7bcd2492e6b391b6266b582f0bf435b35f4fa7cdf51d1b5ac6e8dad746d96cb7cdf41be624e49e642f0bfd3e999a108c649249c499213cc460a70bc2f99,0x7db5773cf2d13f95f4eacf3f159e054f3cfe9fd3ceacee471336e6d0d6cd5a2d0de6fa9ea79bda3da1d1b5ae8da289a6ba344d69ef51be6f9bcde0eeb3def7ac,0x2d741ae453229956453229bab35a0d6c1a08ecab5aab515656c560035ba6d26d0d6a14555d359accccd741aed369956d369996b4f942f2855ad602f09e173cfe,0x2d4b1acd6ac746d6e9b5e356d6b5aa6acd359accccc8f769aed5cda6d369b4dd59ad06b60d04532ad6aad45595452b001ad453229368229150a2aaa29acd6666,0x7f06ff4dd3556e9ba6b91b35b48ed6a3cd5a6ba6b1ada352c6b35ab1d1b5ba6d78d5b5ad6a9ab34d66b333323ddad369b4da672366b691dad479ab4d74d635b4,0xc87cdec39e4f240e01ca6f7ccf99f279c9d4ea49bdcaace436399999e4ea536b6906b608a822a0ab5aae15a2b8a2b62b001add5349ea1ad428aaba6b5add374d,0xc9243d49c1cccccea753b036b5e6c6b63def3581c5f37bef18f99af1e2602f1def99f33e739ce2c93ac9bd92ecc97319344e1384d1374dd18f363cd8f7bcf93c,0xd871d64fa4c44e9882135a38ed2623566a724e42108447d10eb89a2689a26884a128706706710875936487649039b24e9702e9c0baa109ad1c76a7564ea7524,0xe897bbeef7bde81cef35eefa28b9c578071b9d69734739ef739cd6b9ed7821feb235ffff23f9191fd69999bfafe43528472324f38474e710874edf5ec9ec2122,0xebdaf379bc1aad7bdef6bdaf44d13680f406d1686f53d4f53cc1fb4783d1e35d78d74da89b5a346a9ef6b5ed79bcde0d56bc1e80fdef7bdaf6bccddef5956d12,0x1f7a94f7b5a6666d6a8d1344da03d01b45a1bd4f53d4f307ed1e0f478d75e35d36a26d68d1aa7bda]) (by decide +kernel))))))
  have e7 : 734 = n43d7.length:=by decide +kernel
  have f8:=S n43cfg (nx:=n43x7) q7 e7 rfl
  have q8 : L n43T 8 n43d8:=(A (A (f8 n43d8_0 (G 1167 n43g (Y n43j 433 2048 [0x27fee51efd5defc3a49fee9fddd48ef1bef77577577f7f6beeb4fdfdd8baf7629ffba7b77b77ba7bf94af36a120d54256d5424b8dc9391b92a0ce1da8483b509,0x1d51b7aa7a8546af2677fc991a077f12b4326799b8da10270a85606604a2568343982ec342ad28980ad3098abf81a6169c985aaed4291d42b6b2bef30526b27e,0x112e958efaf735fb5681c48d53d42a357f0cdcdc17983edda538b77c152d80ac9589fe60a5a78718e26154d42fdaa9cc158eec27dd84cd89266cc98efaf735aae,0x1dbb525d5253fb0d0eb1d61a3e52b2d46448278a6aa333d6535518b896a46ec385a91bb1419b7c14628c85f828c518c7760c5dd585528ca512f7e13364499b52,0xe83a8ce0ed5dfdfda4648d2efca105a833a08ceaeeae96efe8cd2ed2e8c8ca0b2d07f7555b0ffdf56146c77bf12f758e9fddd48eeeb064b519abbabbfbfb5b2b,0x309c84dd11364dc1117c6a09b4d95366b45c5b26f49426b4691f6c763b1d8ba43a43a6d89d36e4e9fddd69229fa9350693504894647634fe9a83f28446e40c91,0x1af473fbe7e840d3e2e6fddbb5f0b4efcb9bf9d6ff767676764dc11b62d9ffffff6a1a86a364e6977d9fd28f63c5d9750d0ddac475ececafbd741b3441b331b92,0x7f4e66ee65fefee6e959ad9ba335ab827637cfbb443d79bfa843e37e52bad1ebecdcdcb4f8b42d3ecdfd9bee51ec4e511c92cdbb6b6ee6f65d23f6be19d5623,0x5daf3d419e7bf3c4abaeb7fbfbd5dc7efeecbbffffaffdffbfffdd9b5be1dafe9fbc5770fafee0e3ffefe8cfe9177f6442bfd39e54bb5f0e8a3f77c85d626ed1,0x938bc526bbf6efad8ec75df4e9b8274e193a7f775f94d683a39c4a6b553583b5d3ba77b73d5a79a7923af244ffcd3cbbca9ae48f57e52b52b52bd6bd6b76b,0x7678bb3b270c8db97147f83fc8be2fe4aa1c02749be2a1bbc5e2f178b4d74d7c5e2ececee2591d4d9b0ea21c862f84cd17998e29290d705ca13984a12be29c32,0xf777f78d9e0e21147b1efa238d114ccdc87787699a669af8ac8a66557e21017036df17f824a92b44ae88bc53248dc6ddd938c4e8628ea3845dce217e947b1d9,0x1aff7374acfb9b92fdd5defc3bb2e9c5274feeebdf8fdfda65debb7fbfbfb4cd334bb4d6ed6ed33c3abbb0989d1b6ddebb6e8cd71b92b39fbfa4769921bf2e1d,0x39bf89b737f97f981afaccfde563bdf874dd93a72c9d3fbbaf73745fbaf7e3f7f6b43a510ffbfbfa9fc4fe535bb5d3fb5a38761393b0ba9bb45d2ff637ceb19,0x7caa797e5341af36a32bcde6d426da8f145d484e4be82c53caccdf7d1e6fbec7632ae9be274e216b47afbcbf29f3a47cbf3b37a6ba6bf2f97ef2e8d9f66d99b,0x34d74d6232d0b45337f285e6d4cda84d7a0d742068a42629aa683da85a77dfeeff77d75d8ec5dfd3784e9c52fb41d0467caee823247caa46f376e911d74d7e5,0x5dc43874b763726b384ba335b0dd277c27f53768ba5fee6733fdfdcdd2b3fbbfddfbec763aea704b36eecba720b3671cbf7e5341d04648e6d48dc67371b8ddb,0x2d50ab0d6922b92f3e488a40fa76767adf4e5b33564e13e22847c446a84c3e216d7107c4acbbdf8957764fffbafefe9c62778fdfdfdfdc41da887a6b76bc4310,0x11adf09f1a7c685f84f8d3e31d12fa7d179c1dc13af398cf50e09f421ce09c1d222704e0847721723e5e7201e724a93e0a902bf11722e4a84e4a86bc98f190d5,0x2b5fda0daaad8eeac6e83c12f7e25e9b04ba523beacd7e6340e2bea9eb58d58dd0e8601fc03edda538b77d3f597aa8884f27c62d39f18b4e7c65359f1bed54,0x77cff6bf37ebff5ffbb62ff60be6ff76cd0ea1257deac74c96bfdefa7a59b8d0dadaac4debbfb71a2fbd758ea12c5d106fa8d941b21b2243c44da5f02c32362,0x3a5a298a2f55c8536277a7334f32ef5d4c87734cacd6cd306955c95ecfe6357595f5dfd1a6bebf2bf5f62fcdfb8d3718f011df2be9e1329cdf5bff1c6fb71a5f,0x1abf81a6169c985aaed4291d42dbe0142b6b2005c3982d5f6e00a178954ef784d2bef6f6f484c549e133c275fd2f61b4c2dee7a7a5bdfb5bdaae213d52646bd81,0x121b527844463bb09f76133a6499d9263bebdcd6abb546dea9ea151abc99dff264681dfc4ad0c99e66e3b440770542b03302512b41a1cc14c42ad1c980ad3498,0xdf2436d9b1db28dc6d358ee12602037fbdf4f4b371a1d1b8df73526f53b250d8080b737366db89661b3b64439080c26601335f0423418286fcf9061d543ec8ea,0x3aa7371b4bc277d3be9de8131296c62c6dedf4ef8353be4bfc6aff1a4fba77bc5fe2f8d7f81bbdfe2febc6bc5f626e37034adfe2ff1a22ca90b1b2b7f8bfc138,0x1d5a0179b983fc5edef7e133aa499e1212e97b87c3e46a9ea9df6ed2d14efa70a78377a5a77b87cf9b4aea77ddcd3bf9f09def7184bdf84efa77c4ba50fdfd53,0x57bf43dff98c5f66bbebe06a2ed03b77d26750933b65abdeddf5dcd7ed740d41ae88d53d7437569dff9b4305d37694e2ddf056f8587c57c6cfbe8942e0de97e,0x19bebf6b7c66e62fcdc016fcff41e5f9bcdc17d7bf43dfc1b17d97fbfd37efa9beaf8d7c6954ceb92737faffd7f5aaebff6ac4dc66e62fcdd9f5f63c9bf6bff5f,0x6ff70fdf349b8d7c60f9d82be9df4cef15f3ba57bdcd6feadd7c662f9a177e6ef0919e3c1a1f15f9bcd05f05f076c5fefbdfef7c3f379b87ef8d7c4b7a75893,0x11eee2ef67d6707d4d6c68e817702f8e4fbf12a9adc277ba5d2dede9dc24c8d53d6912894aa29977b87246784a60d2b0d3255c253bdbdbf4dd4c87734caceff7,0x19c1e7d7cf1cc4e167c1e618bd3d5ece077b3eb383eb6e34740bb82cf3ef31c693d3cf8cc9f7cf1cc8e97c76be7ef3bc9d92f959c89c1e764faf66f2e70b38fcf,0x406441c076f800c06db0b00180d7310309c06e38974161380e7e3678eef3b2778c9d7791c0e0f3c76bcf394ec793ebd9af079fbce288e3d647a8a7db2f959c8,0x5797b941fb83b01c0dcbc1c0dae788ab65786d019e82dae5728380c0d80e7ef39e3264e7988f294be73c85383ce0f3e0f35e47f0acff80f81ae03a72e038af07,0xeaa17e1aad35b75ebeeecad959e923c453f7efc115b36cfd6caf5f5cf5f15af5fd08efdfb40f731bfdf75d5955d35fd355e7b83bf247fbf1bc6f1b85603f6e77,0x7553f79d93bc671df897f0ce17e2723b90c23e64e403cebcaaf5b2bdbb5259d25d7b1cbc308600fe9facbd53c02793f3ea9e093c9f9e7de9c4fbd38d5237548d,0x1bd9f59c1f52d034740bbb89b2bdf897f0ce17e2766d97caaf2a55e17e19c326afc013e2898d1e1386644e27f3c7f3e27e6a78d15de0876dc92b03c12a3a8eb,0x672f89f7a71aa46ea91baa780586ab55200b0d56ab4462cfa9fbc73c8e64faaefc4aafc4e0f3911df4e466e7078ed7cfaf9d9af647760b3dfcfbeeebff1cfae,0xb27efb389f7a70c2184327f6cfeda8ea3af553f79d93bc671df897f0ce17e2723b90c23e64e403cebcaaf5b2bdbb5259d25d7b1cbc308600fe9facbd567bc9f,0x5cbbcffeddb03b4c47ed72964d01bb2dd9b707b6a3eddfb4dfb77ecbf1ae2ff13ebbf64697f6a79bcebcaaf99e7b6dd613a4b7d8e5e1843007f4fd79e5eaa7e7,0x3c308600fe9facbd54442793f3eab3d69f9e7de9c4fbd38d52846a91aa32df0d56aa17e1aad56aab655b7bf6ed9de325fc4bf6919b61e9266ddbb4f411e7266d,0x1729648600f3fe9facbd54fcec9f1ef4e371d510c2193fb67f6d4751d7aa9fbcec9de338efc4bf8670bf1391dc8611f327201e75e557ad95edda92ce92ebd8e5,0x1e1843007f4fd65eaa2213c9f9cbe27de9c6a91baa46ea9e0961aad54812c355aaa8fdc4fb99bf71de59dfb88f86723790cdec9cd275e6afdefdbbd259d251ec,0x15b0d780f4b97599d71701c57e00323800edf00180e411600301d4751d7aa9fbcec9de338efc4bf8670bf1391dc8611f327201e75e557ad95edda92ce92ebd8e5,0xbffbffe1580f5ef3bbcd7b35ef188a0f75e5ee5d7aef172a3b950c2a061acd7bc79af5ca8186af5b2b66ddaf30d7b95ca0301dffc2b05e038e44f30d7acccf,0x1671df897f0ce17e2723b90c23e64e403cebcaaf5b2bdbb5259d25d7b1cbc308600fe9facbd54802793f3eaa4093c9f9e7de9c4fbd38d5237548dd55be1aa7ff,0x5449407aa85f86092a4b8138564b37b254689f072fe36900c7f07b76edda7b4b07b5cbbcffb36ef640ed311fb5ca593406ecb766dc1eda8ea3af553f79d93bc,0x19cc59c77e25fc3385f89c8ee4308f993900f3af2abfd85692d786dda92ce92ebd8e5e18424b8fe158a0076ecd544220613acccf5b09f07a700339c00d420068d,0x2bd67b8a7acf796beb5ebe2b22bfa7df42fe5d6ad712fe5e7eb88240fa75abcf5be9c2a5f13f597c7d1423e88d52bb7c3e81590840fa615e1824b5b2707704ec,0x71e391c8e3712db4f965517b4587ed161fb42d9ca53b443a54256b3be2fe9f4f979fbcebce5ce5f15fd382f85f861f0bf1391dc85c8f979c8079d7955fbf75eb,0x5ab94e15ae94f5796b81db3124c2d3935a31576a148ea15b695f798292b92b8fa47d23c9f742b1b543bd9ce8e8874ed14afbc46694ac5d24723287396d36a1e4,0x155294aa90e9509c27d3e7ecfa1273a67cc934f8e0facfaf713f520f54f50374e6b63766b7cddefe25681adf3371f62774e178ed82fbd853ea498940d0687305,0x1be3f43c9f769cedc3a877cd1f0d3aa755d6abbc46694eab369d77d5ef7f67dc9e614f780fc3ba7b87ba7ba7b3ff3fa23eaa783d54b0f5541c22e7e1551f27e1,0x1210e90eafbddd5dd5d27e924723287396eb6a3f931e3749238c25f284284ae3f28428496a12c956535509cf594d5424b508a0cdbe0a114264292d508a6f5576,0x3de1af781ffba7b77b77ba7bf94d58aa12c95e29aa84e7aca6aa130648b523724f8a46e4a8336f829da84c862c14ed4deb92b9fca328f7eae91db53bbd9ce91d,0x92fc19dfbe21ef28141139128a0b7fbbdc4b3b79c877afce24a0b6f5379cdea13bc827b147a3fefd7443ba7493fdd3fbbae8651ba537bbabbabbfbfbaefabdef,0x49fb7cd4ff89dfa927f24fd943bf7c7778cefe4bf6f281427f5bf37f13bfddee25f8fcf89281427f7a9bc8ef509deeef36c5b248443ef9a9e7f089209dfa927f,0x17572dd85d2e174feeea40ca35d2d45e378467577574b19a57a57a66ae44a323b1a7f577446e90e90e96a43abbaba32325a9fa32327341fda5da5d209df35f9a3,0x1d8b37b1d5dd72ef63a7f77521462359dc519ab357a3ac8de552adbbd84756113fb0d0eb36ed2092092d427527525d25d273d419ad3b3fd7857d8ec763b1757,0x4aa42299246e1777bb0b6848bfff4a3d8ef36e5c567843c3b8dff0c5fdc6771d85463b1fa21a7b87b7ec50bf72866b685b3a1c84ff6713b3376ac63909ad19b1,0x3a3d17f66cbfa879bfcbfc5b976fde564d74821dfd2379651ec482082172085caa42843a44821da6699a7ba7bd4ae8b206db9b90495217a214e098505c10a689,0x54d3b43cdfe5fe61d2d7292fcbe5f99e566b4799f850865fd43cdfe5fe61eb33f796b42082779046c762410e96e97a3668d9dc53e746b8bf9d2ad3dd3df97cba,0xd25f94a3f2ec69fd2c65ae53e5a4651a328d192d4194350641a8cada8c96e8c9c8de3719c291981192c8234659046c762410e96e97ad1e67e14725d7de52fe,0xa348fb63b1d8ec5d21d21d2dd2dd3fbbaa34651a33c95419f2a833e5d4642bf5192dd19f2ba334914fd4b5c])) (by decide +kernel)) (A (f8 n43d8_1 (G 1167 n43g (Y n43j 433 2048 [0x19be9e97de9a3fa57c2bef97d97fb45cbd86f4d30d865e8b9baf99e733b5e9a6b8c4124f4d2002618830afb1cae5d68f33f0a0897e52e879bfcbfc5b97e4064c,0x7465d9acd87c385796808b46d70b6b88288b40247fc82bd069057b5c2dae20622fe53e50b53caa2072502bd42d440a4a35c51021285ebe67c5fc7f88bd68d9a,0x174d6cece97debac68b2c5d08bd52873b062d43c98f1af84acd513fa2d54b0f552c3d5554173e4527d54873ea135955565547f8b465857e8d0411747c2bcbb5b,0xef4c93feff253d131128a4b7fb89676f5a1de8364ecf38928245226727785df9e3f7bf35248324624a187deb6fcfdfb4deb93daf8fd0f27dda58e967e2dce74,0xebbfb705873c4b8f27a1c31284c93be69ffbd3d7dfeef712cede721de88089d9e712509fd6f2b7f6f0b89f77b897e7c4e6c9281427f7adbce6f557b90717b89,0x6d474c964304ba7ae95f7ab4724720d50e6a10a92d1e696a1ece5a3521f236448a890a12fbd7c6b1746a3a8d95f0d188e62f42acb5c3317965a3121b5b55883,0x1ed6910d1764c78d6ad20d4b4885c8d8921924264ba7ae4e82350350d4d42d0e6a24b569381adacd396f7e1ad2350b56908ad5a4acad22d260d55ab48ba496ad,0x562e8d46cecaf8b50e16bbe8554cde9f0d6d2b755a6df95b4c0ade41a5ab564bb42ad6cfe89ed7ed78e48e4872eb7b5a41a9a81a9a85d3d7274110b12d22d5a4,0x4dc1350d42f846a09a208d7e947b1e2ecba86871beb65626c97ce4f6cb654d13c88f990d152d5a4438445a86c90b121525ab56ad98ad42dc6bef5d0e91a2142,0x562e8b48b495a7396ad6a1e4c78d7c22db56d2a8da17b4587fbb699e5b3b67690ee76d1690975bfdd9d93705b3b3b3b2c342444a2b2251092e83668836b174d9,0xa0deca0deca0da182590a1111291351dabd0ab5fcfbeb736a1db489650d8969fd130dadaac41ebbfb7135a307ac3d666f63a3a4398e8e9b3b3b3b2cdeca1cd16,0xecececad22d22d876d2a89fd13f550b3032e1d3758b5b656d95b9596f23cea12c3d0712c68c342244a2c2251192eb1d424afbd5b06d685636a41bea108120f2,0x4ffdeb738ffdebef2a9286c8a1defe721a21fda7c3dc5b224840939bd6de0dfb4dfeef7135a52486e4dbb3780a1bf7ef5c95c7ac3d6c6e8e8bae5d743b67677c,0x18768ce7474d9d9d9d95f7aeb1a2cb1745a45a4287396ad6a1e4c78d7c22d2550b6d3e59545ed161fb4587ed0b6728b6d10d6509aced16dab7ae49577fb89f72d,0x3aad3c88f9277ae4ae4fb961eb3a3a635d74aadb3b3be6cececad22d22d5aa8aa16aa16ac95b692b3c3a7aa0b588589b22b596d64ae4ae3d61eb0f27dce8e90e,0x77fd09dfeef712fc20926c928143192b92b8f36443d1213a3a2eba556ecaf9b2d421c25a87088b48b56c5e2e56ad592155ab724f3df9959d4aa59fc35b4ad,0xaccedd4b76b0f5ad43d9d0db39a8599c456675be0ce6748725ace6712befde5fbb79a1270ffdeb73a69ffbf677a2222c928738a09e737adbfedf3fbe2e945c2,0x96cb33285a1910cb509592d96eb3dafdae3d61eb0f4f1f1c91c90e5d6ed9d1c83c8d0d6a1a1ad42e9ebac68cee822d22d2764eed4b56c78d6916923d12cced2e,0x2461998cc66f869be2f86a3225cb61f51d436e0d102166646244468445c8b9118122f2223526dc263c7f0d27c3495417f13e2e7c8b896c36716c39f6a96b5a8b,0x48b4790cd8d6917c22d2550b5693f2d550169201fb4587ad24b5a4c093e2d26d145ab49435aa1359da2d260496c32d86db875c9b711992e5b0cad998b3316c3,0x3adef1e13bfdc4bf1f9f139b24a0509fde0df9fbd55bd72571e01e01e4fb9d1d16ad7e2d25691d1d1a86a1a86a17deb80d00b1744744b48b569169416f396ad,0x1abcc41db2b24c2d3935a31576a148ea1700a15b69002e1cc16afb70050b3eff723d2f76f9afc9bd90e4a7964ef0bbe2e1fbd21943bd5c4f7ea495712312509f,0x138f37307fb9fb48049ce9a3f24d3e383eb3ebdc4fd483d53d40dd39ad8dd9adf377bf895a06b7ccdc9049dd3852efbcdd852d31281a0d0e60ad38a70ad78a7,0x63ac678574e74d72d38532e147c4ee9c29605f9a10a581307d67d57d61d57d53d5a0716e7737423376942f307ce2dcee771608409e1c62c1a50b8718e5f43e71,0x33fa248ea2b4104571e1911b242263685e90a7bd386ff6d367bfd3d2c5c3f710acde5c37ff7358758fd10b74233f5285fc14d2c904e427fb3895a6d0f0ecc2b1,0x39f7d0a162210028942e0de97ed5a0179b983f350724425e6eba71c9956f4bde58c58f5c7855e3aaaea41ea8fc90737376a575372a925485e8b0704c292e15c,0xfcc06dbc42623d28e06de78278ba2e8bb9afa259d348849a0e24d2110c5de8507d67d7b9ad643ebcda80e241ea9eadd3effbff307c2efe25686ffcd385f80ee,0x3593bfdc4bf1f84120e4943bdf1c4ef8e05e0db64dd9173078c3c1d0b3265a65954b6c87ee51f2f52ae2cabb56e6e48040bf5f3cd4dde3c78c97fa98743d0f9b,0x7526ddf17b7adf19b98bfa9be9e97d8b4dfb5ff55f5efd0f7fe6317eb49f7ef9c9cff76f01230f9fddbd324ff9b341f7ebdef193f3f7837adbe7f7c5829f7bc,0x53d6f8cee6e6e0bcc1f6ed29c5b817df0ab5f9f18bbe156bf3fcc14b4f0e32c9855350a87aa8355e142d5f7e6e5cde7bfdb6c5da9b834359932d39baf7cfe95f,0xfd0f70c7efe866947b15365373399cd761f9dce1a73533867df8a78a6a99937e3af82fbe35f0b175f1af804b3a77d32d32c62ef42dfd67d7b9a8bdbd5a0712f5,0xe9f87fb6866fd0e6e1ee18fdfaa19a351a232a429b99cce6bb0d6b9dce1a73c3e70cfbf15394d9fcc9e219b342e866cdfa6f415bd4d4d25f43a7e1feda11f0cd,0x256f536a387535319369af07cdde988be9b9bcdcdc3b9a9bca3c3ded9a9d1a29ad373399cd761d977384acd6694de219adbd5342e9b347c337a0adea6a6a2fa1,0x85cda10b82e842e2210b88842e8f085d1effb33685b430e49c5342e856848867f90c7863c217252287865fe286d35b59a19a7f85c7fcd6c5cd22ff8f37a3a21,0x125b4aa4f286d21cbe02ebff80ba16d0a4d26c44a913fc21b10405d352611092ca563a4a249251d281368e920a3c217431c88f3fc8e17713f0d461771085cda1,0xb13e31297b6bc75caa920ba3a26f443dc3debe8fa4c25d04a6b2263f41a169f1c9b8ebe4d2af452a552d2668f99cce39298e8723a6465b8f3f992b80b38f3e4,0x40db0c169371e69dbc1ec76c01bd30c698de5a7b10dfec66d85f0d1862382b183dd98bcc55fdb29264e4c27c0d3618d5822717948fa5e0c3c2b13ef12e489e,0x13ff87247f0ed9513282c23e1df03a7611f0ecb4c30ec8e18778767dcb0e37bc3bb7c38dec0c61daeb2630ee7e367639618e584f4b444a0b092492d947623a582,0x1c3bc30494125063a592e525147ed2e1771f92d00df206d3cb4037d05a2572e7be704fc3b4ba49f1fb8fde187606f0ef9618e584f4ac4c742552600db05a60f18,0x1d5bf3d81cf60769fd136fda7f44b5b6ced8558fd85db28143b4fd4ff7aed3c7f65f70f71fb2fb5f37ed4fa7b52f6c34ff3b6527d3d86fdb13d847d3f8de378d,0x5ec97d9b509cea647a6b6fb0843e925925e22d3b77db94c0495cafe0e0a5f2fb9ed861a2555dafe87e8bd43afb59bd757b57abfabfa7324e60bb6eb8aed4eb55,0x5dcdaeee8ddb17ecdca8d042e42e55498459041737e9bf6b47a4a845fc4a6c2274742069f137f4d2d0b45f3b2d3b2a904147b13316e9c7736477471b93e9ff89,0x3df57b11ad747fd3e027be5dad6ddec33d88fdd94ed3fa248f65344f57aa43086154823edff6aa3d17f5081a7c5cdfb79685a2f9d969ded20828f62c32ddb5b,0x2d9b7c9609b17db6ecab3bba8d118ccd93389b6216db4fd125f69516d3e42756d0dbd494c8f5910fdafebed1046bb7ddb365e895576bfa1fa26f50ebeed83d5,0x3990ba19a3e16dbeff26e6fd1fa218fdc3ded9ada16d099a69c85d1719af68a1d985631c93af3af34aa9349b366cda134875f36d25326cd894da44b66d34d09b,0x185b68bfa1bff5085d0bf0ad9ff347c2db7970dfe4dcdfa3f4770f71fb87b5e19ada16d0cfbf2a89b3e424e4dcdc3b30ac6390921d859b34d9bbe6b6d4feaaff,0x1785c37febbeaf7bfbc18ef01fdc7ee1ed7cef0ecb9fd4142553c1eaa587aa8e5513f0e6e7d55b33eaac3b5561daa8ec6c33756686ffd42938a17e26523fe68f,0xf55321f9097725a66286feafe8b86a1a2cadc3a2f550d1c2cadf60976825daeaf567ea3554ff6be3f43c9f76acd7fe92713f132113347c2db59bcde8bde5bc34,0x3a337639c762fb4fe8939da7f4491aad045d756fcd5cb86ff866df8572d87a2effd5fd5fd598ab3570974df321d79abeacda5f98794b24c7299caff2bf30f579,0x7b87b2e19a9d1a299736a89b3f9933efc761ad0ee70959e974cc5a87b4dfb17a5f50caf64a245e895576bfa1fafbb1bf209776fb37db9eaf3d5efabdb8d5fd5f,0x67f32419c33e4260812c73399ba3b0a1bab191f10cdd17f4d2b7a842e85f9f1ff347c2db456cadcd2b7a842e85f8171ff347c2db7e6e6fd9b9b9b8fd1dc3dc7,0xa5a21e5f63fbda6831a0d7fcd1863d3c7b699a6a3d040e23dbb8866e8e897d34adea6ef9a3e16d342e9b353f3737e4be51fa218f0f70f6bc3353a34538624b1,0xeaffda48e5afb37acdeb9eaf7d5ed3e82f6cfbfd81da7f44e7f69fd13044a061767d727db5d7fcd0daeacec1ec1e4fbb53e3f469bcaad87c23e16c58f2cd3e,0x9a3c5e6b977b35b75830928f6394b2be24af45567973fa1fee267df93efc552aab428688c5d76ec3d1e95fecf1e6895576bfaccafd24f24d05eabfaf543aa10,0x1be3fb2f0eacda2e1ed9bcdf63fc5afb37acdeb33cf6efab83a3d5fd5fd30fb5505f6fb59bccebab51eddecd5f1fa2eb42c9669877fea11f0b977b3566b36a87,0x6adbdfbfdc4fba6bf0ff7e66f7fd810e4a602281437f697487f69f0f75a5bef9fde0deaadfeef713048a1de4210efa490dc9b766f077be7f333fa26a3ed7c7f6,0x70ed558773fbcbfb7cfe89e37d9b7fbb79a13ee9a7f85c7fefbff7fc5ef23bde9fbfb4f5c92f7cfeffb7cfefde9934492e1de733dee93b24e64f7bf0c37cfe89,0xe8bfaffd05cfc0b899a3e16dad1e8bdff3c34784dcdfb5df57bdfde0c7780fee3f70f6be778765cfebe553c1eaa587aaaa82e7e1551f27e155293eaa439f509,0x739aec3f3b9c2567d941558356df382c0fc1fa1e7ee65795f3ee7eeaf6ef5de09ffc1c1af99f952f304ca06960fb1bc60d3cfdce0e0cfd46aa9fed7c7e8793ee,0x7edfa3de477bd3f7f69e5fdeef713050a1df8c5877904fc4940a05c3f133f5c3f43feb86b847cd6daed0ea10ba6cdfa6fd1fb87be82e6fd0f74e8d14ea89b99c,0x122690978bbe13f7f697092d9769b887f71fb87b23bdb6fb2eccb89656f7fc4adeef7125a6527e05d0ed08276db24a050555475933faf76f3427dcfc3fe6bf0ff,0x123bdfdebbeae13f780fee3f70f64778779ff2abe9fd0ff7133efc9f7e104aa8a1deff8be3e24be07caa6821e4fbaffe2ffe02e0ba68f85b112a411bc8db6cd08,0x1783d6ed61f877054a071611f0ef4bbae611d6ecb4c30ec8e18776f861de1dc882c30ef0eea3ac793eed77d05cfcf8ffd7ddd3316a11f0ce46f235df539a4e44d,0x5ffdfff0ef0c1be3f91e9e3f9ddb7bb6e3a672e528147ed37177d068db92d061bc8c353cb47868f061bd05a73df3da7a7bcc188fdc7ef0ef0ec17e1cdffc3b,0x10b899a3e16dacde6f59bdf9b7868f3373737aefabdefef063bc07f71fb87b5f3bc3baa27f58c5553c1eaa783d55545513f0dadcfaaab44faab0ed55876aa7ff,0xcfd46aa9fed7c7e8793eed15b2b7095bd05cfc])) (by decide +kernel)) (f8 n43d8_2 (Y n43h 433 2048 [0x13c7bda7f38ef9a3dea69def3927b89713776c970725c71222749b1c971313ddb4e7ebbfddbf9c1ec33aedfa3c5ddbb6448ddd0f78dd76faaec77713aeee25db,0x19f63fe74ef79e79c939279e79f13cf3cf3ced9e13a2a7817781579e78fd75679f53a73cf3cf3eeebaedcf3873a73b7b3a74fb3a76bf769e2fbef4eee09d34e7,0x14f37227eb9c4889d26c72160a4c603da69f5da69efe707b0cefef09f2fdebb22448f43de29f56fa8e3e3bb89fdfc976c84ba7bae9f73cf3ce1ce9e7ff67555,0x150f7cde9e79fdf4a17f78f9ad59cb37e7a7ed34d3de0e4ce4fb73b7b3bb84fb8c1123dd91da7cbf7a7770269a69e37b4cb0538e4cd1ef534f77226426f644f57,0x57f5fde9fc20befd4013f507d6a02fffad46dfff5ffef5c24b920fbc941dfef96a093d8ab4ff79289bcbeb5be75e9fa7fdeffbdff5fdff7fd7a7c9ebce0b31f3,0xfd3fea0fea0fd02a69a85ba81ba10ba8cba84bb158ba83ff4ff441fa20fd10282bfffa83fffaa67e8813c53c5445f15177c7f8ea0c56ac5435f1a20c7f8ae10,0x3209524a46f29496b9290bfdf293feb94beb9be54a49fef27131c4c9071aca564a6c97bd7092e41c91fef94b96527bf1ca4b5e7d2a59bf527a47ba69a8abea0,0x1a631494e3be54a6529b26c9b26c951f794df2ac9954c99c4d9364c8249ca720e7120e712479933f2090721c825f9ffe719754f54b19ba7f3f9ba652904a57ca,0x4e99999b26c9899790729c839c4839c48390e41c8720e7e1ce320e7aa58cdd21cfe4399052414904a412a6258c4a4129948271299627f2094c825f9904824120,0x42477d23fa3beabca48f998f78f9971bd1f5fd23bcea1d43a4748ec4833a52994872990721ca641ca285451450a8a3438ea48e3a53294d9364d9274a92bca43,0x1b91d91dbe2fd1dae65ad1e088211e08821e8ef4747822085a3a3b2e0882108dd4a5fe8ffa295bd11ffc2a80bfef11788fb285fbdff47fb7d97082d6bfbd1c2e5,0xc11045e21b186e17854747a6314fb410cd22159b0ca4ee8ec8e8ed46a37dbedcb047564e080dbe8ed112e8e8e8e1b068e8fd5b140db14476c51d1dba91f1665,0x56f38e250a71d0a40e3a1038e840e84e74ef7b1c733ce39e99c742523b33a19bce83d1d1da084764782208476822088211d1d1db148228d8a530c8f447a3285,0x4e86117022ae79d7f9ce9d4b5e13a39d3fe7c13a2cff9fe8ebc1dd5699c1ad1ce0d619dd578823ae4100d78c11d7d50c5774e8ebfcf72d99ef38e38e4783ce47,0x1f35fbc3fe67778bfe69f78957b41ff31ebd623f9ffca147f3ff9b95ffff7fef5a3c0e475ad1c2391d671285391ce39788430bc071d82071d05c20bc1c722c0e,0x6223d8545d8a105337f43da0d07a2f298bc48b9c3331f38b3d07bd9ff5e82847b4a11efebdef7bd9a847bfaf29abc1f0fbfef89fa0fcbfefbf37e6fffdf9aa1f,0x48f7b83b82a21ad4435c77a1ab6230600d7aac617bd5d0d615154628bbd8a14d888a158228bbd88358b322a891ec05bd47bd23dccef41060ee023dcc23dc6035,0x55558f363cd35615571ec7b09e29f0e3e13e5134e9af6bc4a252d34d6c9e1b0b4f14fd166f84f15f8a0a1049e13a519325376a3dc60a8e06c460ef7076a3dc11,0x7ab98f31c7976b1e7f58f30af15579ce2b85719b1b1e6aaab581808299345602b8af9a6699a555c01a62d55574570ace35425655567a95556b9574c9eaaaf7bd,0x1c731c63e66981c571e638f34cc799e3cf585cf868f39cc79a5554f4eb0bac6999b1e98c79eb9cc63cd699ae26ae3c4d5c798c71e66638f3f9e3c0f3c798e63c,0x1ef79dc1d03b8e7336363cfbd381785334f7121ae271dc6791451775dec4fc6fd7f37eb77ad83b83b247bde873deaef6667b14a6aaa9b1e6c79b1e6c79f15e2bc,0x2063c4c0e631e771e67ccf98e7398f3516a2d77b142b3638531e7ae722e6b5c4c0c789818f31dc79d5dc79fcf1e079e3cc731e75731e638f2ed63cfeb1e547bc,0xfdf9bf37ffefcd50ff9b05e1ff336bc5ff350bc4abd91ff56233ff9467ff5dff7fcdcaffffaef7fefbbccbffbffee81d4d8f363cd8f363cf80700e779de31f33,0xf410005740288f6223d7a178bb1420a86fe87b41a0f45e54178917386663e7167a0f7b3febd0508f69423dfd7bdef7b3508f7f5e545783e1f7fdf13f1f97bfe,0x1ee0ebf2bb80c3ef43c01f700cc28053f2802b1de8052460c00158ef4029222488a2ef625417488a51c1145dec401512444fca23d80d77e577a47a1f7b8c600c3,0x739985cdffcff9bc0ce59e9eabf4fd3fef7fdefd3e4fcdfa7fd5fbd3faafffdf0feff7fdff7c99ffbdfcbf9279bf3fbdff7fdefebf2bb894702460547748c1d,0x138fcd7b5e543778ab4d35b4830d85c818b20f45abe2401afd4a04127c2f4536903d1bb4815564120fc3effbe4ac95c519628c951df145ff904bf2fbc0cd5ccc7,0x2aca66525425429004b57ef5aaa859ab9870827aaf5aaaac2542556b955590d554254256550a7aaabdef55564120d0fd0f4d58555c7b1ec0540a863b171c38f8,0xcbef0b357331f30d85cdf9e6f03396613d57e9fa7fdeffbdfa7c9f9bf4f902bf786ab15f80bef0c2fbfff7e24c57872fbf1cfefeacf17dcffbfefb9e12ab5c95,0x1ecbb38c13d8771296304f7ef9ef7b831f3ee71451774febdf85fafeafd6ef5a66651ef7a1cf43ef785ee6767b1484aaa148027abf784f09f2564acb12c3e412,0x2f45ce1998f9f737e79bf19cb3d3e0fd3faffbdff7bf4f93f37e9f0aef0fbd1e1f7e3bf787d0dfffbf1262bc3906fc73fbfab3c5f73feffbee7e054d766c765d,0xd96caf59e0ec0fccad2feb3d8b191facf62c558f2a55e54abd854caacf2ab3ca957952af755cabde55ebbd855eec3b89460f87df8c0fefdf284b12ecbafc4a5f,0x17fa525ab3949428966a98f94bfa93fef9061f3b6b8641bfc922f13458688ec88ec6b2236bf94c8efe532368a26b22388ecb3d679957b0de55679559eb3d67bd8,0x3263594a5a097a5e559794a511c4729323b1560b25e0e567ac92ab159de4acb0d295e3ec9bde911f4bd894b92cce68966a0f29341bc2529465f7c9507d90192a,0x552abbcd9aed86ea952af6d4a9b40abcc76ec8d52a55e50a152a55e65b9579579b9dd52af5de5b37faa92af3b7bb02baa92af249baadbc47288e4d288dbac7,0x10e8abca9be3b23f8ec8da289a9a0f7991d154decf58abccabcac6ede55ef2af7ac55ef8f67955de4abef25557692b0bc4d2d07bcaa2f26472f8f20c3b33566a,0x658b2cf11f59672ccce2aaee217635d0ddb62f6ab3fab02c80acd596394beacb0ca32acd32cf66bfab27faec0dbe77576d81afc92af1344abaedeeb1e9a0f503,0x38e5191d39803980398c5313cae62795cc73ab8a3ab1ce631cc5398a7125dd595d8616cacab2cb2cb2c646af95f2ab154decb2cb2c56052b65807bcddeb4b468,0xb28e7e72455f5c9d265f1403149e50007445313caa01c0394c7318e6672795c031cb6501ca07c0e9ce88c727958e11c7191d00a5294a32364746473caa72999c,0xc80000e302f39ce744738af39c038dceb4b9a398e73c47dce738c8d91b23e73d67a8157ce2607170ae3173e73946c7ce7398f39c51ce7315f03e79f45f9cc57e,0x3a241e257217a22e42f4453060a4b46894ba23468c4aca594b29651565e5a03d12c4b42b7be89594b2818720c39603a0720e5ca187296039061c830e41d920ec,0x65eb3d649f10b94a1ede125ca32fbe52e5949ff5c8397a26de520d7e9496ace52bc7bc7966a98f94bfa93d26df0530629a25a25a3120f44b46256cad12d01c83,0x2c9e156c37569331866c044360221b18570036006c33619927dd5ade5256520f449a5d694956164c6b294b1465294bd89488cbd20252503797332599c97444ac,0x3808855556b76c04432b855352aab6314c2b864d4ad15c50055501b00630dc280110051352aae28acaecab33332aebaadbb2b6b8443628c9a956018d615b0af5,0x5badd6f79a5a1a9df07beaadf9b7ddb76c6e75bb4b1999bcde5637b199b1d666251928d9a365e355d9b6a6666fe99b20e66dedeadf4cca1c56665666fb330118,0xcbd855522af955555c42aaaaad80715e2a02b62be57d65962b0aaf3abd5befb550e7f7f953aad4daacfb52bf82aae458aaaaaa9e9555400aaacb3aaaff4acfd,0x87be91dfbb857bdeefbbef7001cef3a059eefa28a2ec99dee0295eb536f7bdec821ded233bbdded303bd8280ef41193bd91778ba4f793b5d5eb770ab2aae8968,0xaaf7acf59ed08d080c30fd1f6f1f2e1861fa510d9f75c30f407ee50c3d01fb1007e7ad76461861f94280c30fccb707e0fd232ea83f07e66023bdeb2ada25a25e,0x38b32dd86fb7c5fe1ae64a1789a256d76d01e80da2d0de413297c7ea061d03f06c1fb4783d0eca646eca646d144c1e8d01d2f8fde6474b3d679bcde0d558abde,0x68ad005550180c370a0028c0a2aad15e5d956666657775757657d7051b51956019305622470af564f0a86d8c33ebbff180db943c63ed85436c2bd5b103a9ba80,0x7cdbdf74dceb7756333379bcb0af63337faccc4a368d776c3336f6dfd33641ccdbde99c56c3337d99928df186c2b86051aaaabdbb630cae15b652aab628ae195,0xf77b03a0749d889ef4eaf679e5a27fceafe7f4f3cf3f159e054f3cfe9fd3cf3cf89e79e79e782d79e2fde784f64ed9f53813cf3cf3f5badef34b4353aab7d55b,0x629fb3ccb77ad83b83b89ef48f7b29f7af52fdccecf629eaa0477bdeabdd12d124f7d4f7eea6deb7bbdf60073bce8167bbe8a28bb8ef70af5a9b7bdeef7d874e,0x19f185e3bd569f435fc20d6185f5fa3c2c9bf5a35a6017bd578ac8bf52fa87118aee9febfcf72d9b189ecf7bdef706313dc2e408ef7a177077bdc63bdc45145d,0xb7c5f86c1b2f18ee16b082585dee05805c6002f70b023bd023bde85dc0b38571c42f1dee0710104730b8ef70b9e75c53f6758f70f3acab853c53f671c44e388,0xf44360c0dc2e8d01d3468a446d11b3608566c32cebc46c1e8688db43446d11b3ecb87d5930c36f86c4430f406c187a036c680db1a036c430dba83c5996e0d83,0x15ce88688483468d1a21a34421a213e89e661a21a1fa343e65294f468cf44339d1094a77c0d830da03d01b603c01e80db45345183a680db468d1a3642f446c85,0xae239e239d67de139f2b44f11cfa2788e788e7ffd788755c60bc035ff406b0f431578d0d1ad3d01af18752faa18aee9febfcf72def86899d183468d1a3f09d1f,0x3c96889581c5f0d1e1a3c63e66b5f39ce11e727d7275c20b5fc2d1f5e847d781f2b44178868c2f460d18241a341f2b4685c20bc22e045868d10c68d08ab9e7,0xd89933333c9ae3934789ca7cea9c7039c70d1962f0390f9f9c719c79d53d5cc66e9fcfe6e95af8b4afce01ce700e538b4efc71339626731e2f98caf9c688688,0x1e754b1781c87cfce38ce3cea9eae63374fe7f3749a34028688001a34c62868f27868ce393cc4f27920700e5398e4e3e5899c9c79cc64d1902693496886889688,0x67d6a7c500a68980008a34c62940bc9e6271c9e62793c903807298e631c9c7cd133938f398c8e3902693491c638e471e89933333c9cc9a05e2729f3138e0738,0x34345b1c7a9bab18b5cdf6fb5ccb5a12bad4be38a78f389e38e2be8e2cbbc463382e34c56ade98e346b46b8b51ab2c0016b5e6c6c79bd7bf3868f31c790563d1,0xa69de21b186c513a36294c331698a278a78b638e316e1719c171a638a51ab26ccccd46b46ad46b382b51a8d8b7459458aeac9a7d4d8e2dfc06c1e3ed8a06d8,0x1013011420800000005cf3af139e39cf1879cf1853e270270274e7c715a60755a60752fe106b0c2fad301a35a606178809ad30315dd3fd7f9ee5f470c9e1a705,0x2d46a362d98cf62f8eac9a786c716fe0360f1f6c5036c53a988e38c7a9bab18c5ae6fb7dae65a600185ac2096122848ab4c0030b0300600082455e20018ad3,0xad303a978809ad30315dd3fd7f9ee5a54be193c308989a7d10d8c36289d1b14a6198b4c513c53c5b18e38c62dc2e2226634c714646c9b3333323646cc8c44c,0x425848a122ad3000c2c0c01800209157880062b4c04c0450820000000173cebc4eae3ceae3879d5c70a7c4e04e04e9cf8e2b4c0eab4c0c2fe106b0c2fad301a3,0x199999ced19fea60f83e9f7ad7bfdff9fbda57e59bf37ffef639787e73543f2c6eec6affa2a96cf76a57fd3f3988fcc4173fca8cff2deafffcffef5a600185ac2,0x19fbe7ef99999ce752f4ef0fca70fcfc5c7e81c98ac7e9f9ffdf8fce39fe7ab3c67ff94ab784292994aa8bca64b5af28b9c33a6768e739ca7fa984844ea4227fa,0x67f33a9d4b47f5e29d578a7d7f08358617d6d1fe71d7d7d5ac57ffce210a41f07a2befc8453e5329c4a6589fbe722528b9c33a67d59bf3cdf39ca75309d627fa,0x3ef7a7d3fdc73efae7d17a2f05edc7ef7b71fb71a7ef3f11ef2e9b8d6b082585a0b4b9b1764d93a90a57adc6ba6bab5a082d4eac95ccebd627fa9fea7e14cee3,0x65b13869da92276a4899c5d389ba52252262c4fa38a5530738c525e7de298b1374872cb8c4cc2a298b12471333e8a669e8bdaf22bd3ef4ebdb8fdef7a2f7bde,0x1f4fa7def45ef7bdef347ef7bed9fee39f45e8bdb8fd0f7bdb8fc07bd1344c6ca48365243451345314aa54d14c5302642a04c85345134e39c66ca4898a2948948,0x315371d115a45688c5e9f6229a5228bab516b53a9ef628ba4e91e95e2f07b94f7efc53135bb8e2dee281c740848b71c4077b3317bd4457bdaf4fa667d1757bda,0x6948a2]) (by decide +kernel)))) (A (A (f8 n43d8_3 (Y n43h 433 2048 [0x1fe3a8ad22b5aef748aef75da769fc77bfeffb8ef7b8ef6cee804cd0099ad77baa77bad6b5aa77ba91d78b517f447ffd77fdfeb1fa77fdfebfad6bfac7ecd6b5a,0x17c0881ed843fecfd3e4fcf087ff4f83e0ffb7de507ff27c9f9bf37ffef633785cf6c5787de9cafb30cbc953f412fbd1479fdea33fbdbfdfff7ffefed3b4ed3b4,0x3f7c28ff3b13bb12bfff73db45daadffffbd85dd855ff2fbf35683f2fbd825ef1ff9fdea147f3fbdc05fff7ffef4ad76834a12a3524c8b9c336cf086a672cffa,0x7f9e2bffdf3c213cf094f2427792e2bcf9c2731f3e2b3e2b3967f9df3971bf45c6ffe9fa7c9f9f14ffe9ff9fef2c7fc03fdeb96e1df2fbd725e4fbc7cdf9fdff,0x193d79c1663e66566fc8cf3fbccace59adf3af45c6ffe9ff7bfef7e9f27e6fd3ff8febf8b8fffaacc518afffebffdeefaf8fc98ab2247f2faddddf1fe7f5a8ea,0x1e50fe107f0be15815816be128d05f0bf04ff0083fe0ea6e1e1ffc2cfc2055904f50d7e0185f872fffa097082d7f7e404b0befc809eb84972429792e3bfdf2c8,0xa8ff15fe5fff97ff0a100b202f859017c2c80bf0c80bf00a100ac42b7b1795ff0c80b202fc028402e2b5c56bf0c80b202fc38ad59afe3f85354709bede6a17c2,0x1553742d75f575e77e294714a38a51c528e294714a1959595775cfbdfee12ebe6ff5d97faf6bff8a51f51c57d785d78dfe58e58ff5df7faf8bfd76dfebd6ff,0xc82195810d819b4142190843648320c8320fde1c80ce404373e5efcc320bc21786419064194cfe4f0fe5e1906410b4a0852bdcf15d7e5d7bdfb11d885f775e97,0xce6a9306bcb01bc954b56bc982de7ff95aa5b8f2a251ca9ba7f3f9ba4320c827d6f277970cb41f96803f90c832b416d050e834010c8320c83284bef9487ef9,0x7ef0fd9e1087e1a07850fca0084210f460f7a489a165845e532994878e547283d23951caa4ca52bb6f64d99889b33112c26f64fe67f3366622639564b03bc9a3,0x1fbc7b96202d63b58e184021c21c3ffbc3f67ca5f0869f087e1c300bdff7872021c8086e7856ddc320e615010e1087ff0842d6384210fc25005ff085e10e10ff,0x21d05182dc33c79e3a80a89e3cf1c2bbee1c21d3941fb27282dc2edbeff60d0340fd39419e3fc3f0b2a72ae0f2b6ebfc370421c21f842ffef1ee1fb07e1a07e1,0x2ffc1e1fade1806010860180601826108421cf1dd988dd87dd83d1875e8aaaed46217a3079e3cf1c3b4f1e78ed45aa78f45d570f705b1dc3b0db87ff65b97a2a,0x60f26e18210060142083ccbe7283fc7fc610fe0f0fe778601840218402183df00c03f7872021c8086e7860190730c03f0821087e10ff184210a28610bc3fc61,0x43a08306b850820a02a2084015e175e37fce1fcf0a30fe14616e37f87e1f85161461420f8797f8fe1b83f0b2c28ee09b4bfe0f32e1fce13ed783cbb86015357,0xd3ef7d37fbff2c5791fca6e962fde47ff7fe737e6fffdf3c213cf084eaaee85eec5aec56f3c213a1022a1022ad48a8408bffceb86f0b82d62f061b70ad8bc1a3,0x194c98fde567de1f9cd50fcacebc46aa5acde23fce47e51738674ce20b9ce729fcc4173519fe7fa984844ea4227fa99999fcfee96f57ffe6e9ce4227fa983e0f,0x735ab35e57dab060c1328e0946521234cb81ffc1a7ed50a791736b77f775c776ef5a6648f523b8948c487fd7c2cbf43f97c2b85cc8560c0962f085253295597,0x160b79fc4ce6f17e6150a8542a5194651944ecde51643768a267415925e41b23bc9505d2229898fdd2243c201e52fbe2c80ce4062fbe430e1528ca30a6c4428c7,0x189a6151450a9dc798544a22854af3bed53b56d52db54b75bb4ed533b54cfe5976aba5bdddba5ff374ed5b54c2b6a962b7367764575c5768a26953178a25ad79,0x19d3f4f0fa62d55574bc61e9332aab38587eabe16dd50fd6f0f38c3801051344d13a0b2c9af14aa6552c96fa0a2c7bc574e6a89905e552a654aa6150a85429a2,0xcfc3b3ab87fc87d303e98a8150070eccaf3870f3d11fdc3d25084b4121e65257570ed02e1fef0f9019c8087fbe610d30387d303e6b5661041dbbdc29540107,0x346417968da399f4cd327a699a652741a09dc79d334c51a66992bd2f3cce80b3440596f17a4ccccfe6e9fcdd280a80b3a6202cce1c3cf43e770f49d007960d7,0x327be410c96a0873b021b03e69410f82f0bc210d81906419065ef60210b17cffc9e1907810a59bcf4669766779da39da39cd5a0d052692d1b473abbbd2e96b57,0x1f7fd77bfef7fdeb284cf172acf3c9b86415c979064196833101d007fe695f90641934a69410c8320c8320c021c28dee166f7b9fec8087203efbc3097dfe0fbef,0x9d0b87d07b350755e47178b41e67178bd750ba0d0783fa2f45fff839728b941eb951445ca5ab41b8fed078b95a0d07bda05eb7b3d65099eb284cf379bd9effae,0xfde8a3cd467f7d33967fd3e0440f62207fd9ff7b2fee7b7fbffefb9fa7c9f99103ffa7c1f07fdbef315ffbee7ffef65ffdff7c9f27e6fcdfffbe23c97883b47e,0xbffa7fe7fbd3fc1e1fef88170efb9fffbd97ff7fdf2fbf1464f4f37e7f7ffef4b57683296bc2e7b64bc3efc8fb4a12a3524ca9ea4af2d04bef45ce19b668a36,0xdcf6b97ffdf3c253c90c5e4c86ff7a8fbcb412fbe7ce1398f9de3e7f7a82bfef1f351f519fdeb5672cff3be72e37e8b8dffd3feffdcf7017ffdf73f4f93f32e3,0x10f40e7fee1f3501d4664a0e1c941041dbe5f4ca1dff0fa784cf1420ec1c94b0e1d6c1050ed8587e1df18ee1c3f5bd9a9200f40fc2874c20a78427c8fcea4eff,0x42f0c217843f3821094010843f087087c0421fedfffbc210f43f0fc3b1c210f0833cb870f084e1c3cec902e1db2183f0efc80e1fb3d56dd9ede48bef20ea86f4,0xeded2b61fc9f8a4b778f7297bd2f7a5c9667344830087841ef087087c8086e0bf2021f85e1f91e1ffdeafee19042cbae1659794a2087e638439fc21f87084a0,0x154300c030086509074b7767b790711ca23964483ff3f23c1fc9f11909294a52647797a5e928ce59ca2388e5616569f279c74bd8825678b2ac795792b2c482c5,0x79a24f7a72b842cfaf9010dc17e4043f0bc3f6bc3f83c300c2410e6a8043045087380430f842f0ff185ff804210fc212c70842145fe30843f6bff07860180421,0x64f835b288e511ca5294a129324bfa5e922e72ce511c472fcb4f92a649f084d6c979f8e567a6b63cdbc82c5f3d3f07f27c1ad9625d97bcef6f297a41e94b9245,0x1822e70ce08a8b0fc34f832c1f081c71c4a4674d49354579d7807fb7a7b0fe0f835b078d7c4371c6fb84084c77b00208b038e9413cde5267f7c8907fe7e4783f,0x1624648d89448da70e1e763e970ecc36edf0ed52e1fed453370f40e4a0e4a78af143c2100f08419e5f2201f91f9040fe0f835b0a46424250966a8332bc16a162,0x33aaebb51a2de8ca99185e9a0a320bb4e4a254ec4a25328640374017251294129412894d42512a8bdef3b4e48d9891b382bb37d99491dcce1eee06ff6b9a8d4,0x3f2140171977077f90310620fcb101c05f85e5dc21c2b96e1de3dd394178f70fc8507feef2e1882b5eff0fc3f280a00dd3dccd1aed12ed0ef75d3dd734f46857,0xc41d60dd605f4112a0e802cc2ecbeecb6f12b0bc446d372441f0170143a8c05c050a80e02e02e0290980ab5451602af8b870872c407e165282e0f2941f0dc1,0x1f388b93def7bd61657b51d9e62d7935bbc98a5e5ff683df9310bd08da6e494bde96a396a39620c4165c13d970ed96e16a770e43cd73cb76d57207ffc911f05,0x1816396386ef1eebd341ecd544b972508d16f454a89ea7a8a957957951192df414d47a8f51ea3514dc7f683da8e9421294f7a8beaf67ac2caf7fd77bfebbc42ca,0x5a1f20a8b90545482a2e41517957f5fe1b83f0b2e72ae0963963fda1fb73941fe7282e26ff0fc3f0a2e7283905f85e65e146179970fda58ff806018060180601,0xca29308bcbda0f491648b27e37e3b3ff6a73ba74bdc16cb70b48bb49b876b43e81625da30e8039a99adc3b5a1d57dd0cddaddd915d422e4142a03905450ed,0x189422ee3fb41e88845456b516b951448a905f79157edf41ff5deff997417797dddbe6e28fd6628fce2af67bdef7acc51fa222cf317bcbfed07bf2835b261d7,0xc1408c8c62f0f91b2dc9f841ad8311bb0fb91b55c9060f7845045822c291d239ab46d1b53d5e2bbda0f34bbc5135ad0aed1b47e68fcd1b73568341a0f45e64d7,0x2a89a0266a8a281856b59a5d99de22122508b05114120a45456b5160a2111520b1448abfeec02ff25c4f919411dc45f97691a08c840464717721222444450464,0x9d9077f4a34a34a3477ced2838ed7f5907641dfd0085d59a9137febffd72fffa3833bfac7fe77cefebffd62cd59fd6b5ad5d736eb89712e6b46bb44bb43be822,0x16df7fb8cbb83bfd84dfede6ff51f51f473be737ebfce3cf739be5fe501d9077f59077f5f0cef9dcbf0cef9d9077cec83be7598416377bd871d65871d83fac8,0xfdc35dc2dd2edcf45dc5ddc15d959597083081c55dbc5d615fff6ed75637435771176eb750a142850a3ea3ea142850a142850a1b8dfee26ffe5fff97ff6e17,0x2423498210871204e922258a201bdd942311acd59ab2cb2cc59644e2eacd69b4ddf77d658f16f613af993f13f6344d6d9ef4b468959ef59cb22e77a7deff3db7,0x3f27bfaf7f5ef63dff7b5ed7aef7f49fbfabbc1931ef93fe0f41fbfabbc1fb1effb1f7f5d5ec75fff998842361914426ac21294a12271484d1188db26c8425c4,0xe404d6ad7a6d8d8153b5bf6b67996d8db1b636cfd8b6fe56db1b635a45ad25094456915a45109af53d455e27b14f59ed6a3d6a3d5084d6b5ad53ded6bdaf131e,0x2b5ff4d6e404d6adebb6c6e9a65359676b7ed6cecd75cb6dccb6cd5b356fdb46fdbf6b411b5ab5d8e4ee104d96cb6c5d97b1ad6b5bfb1b6356d6aec6d8dfe9ad,0x181491a65daa7fba2bea7856d532ddeb3bfbe0c0b8ef897277e91eb95bcdd2dff570bafd6fe570acccc856d4e92eb5841359acd6ffed5dd79ab5ad6ffed5b5ab,0xb472b591556bb96bfad6456bfad602eb8d73ae8615cbdec54e5af624242dad5d966820b4a9542a146568cad10c2cba4bced4e8eebceebcafb56d5b52440a74b7,0xb6c6e86c9a36b5bff2f71d8b6d8de35ab73775ad762d6af2eb7417584b096d5af86157a3296b95ae774d75e970a79e79d55b2ae7fae75813ad745c21bac2584b,0xc50bad772d7d56b655afeb584b09745a6a5a6be8ae75adad5b51cddae72ed09ba5aec72b70825acca6b74df37cdb17b5ec6b5ad814d9fed6ced6fd56d8df79bd,0x56d39b356f5bf6fdbb1dad5ad6e76eb5b56b0825ab2bb9ebad18dec5aef82ad015d7a3296652d6cb5ceea2eb655cff5ceb5ef70a79e79dd3dd39d6bb996b8a77,0x1f62c6f5dac8edbfb174deec968d12b3deb39666715556d6ad6b5ac26b74105635ae6ae6535ba691a46b2b67fb5b3b5bffb57cde6ad6b5bffb484b9ad6f5dafff,0x16d8beef06b5ad56c6b46d6fbcdeb6c6e86c9bef58db1bc6b56d6ad2f5dcf5ec541682d596596396bd8656acd2be57da814acff575396558beaf659658aab601e,0x29b5ba6a6d4db3fdad9da4691aeaaebf2f06b5ad5406dcd6908ddef0d39b06f5bb8da9b406b5ad4f776b5cfdc26b74b5adabb2c72f74dadd3536cff6b676f9be,0x5d2de052b62bafc0a540555d7f11afe235ad6b5afaaaa7a015574fc47fffd7f5ad6b5267ffa57eaff58fd8afd5feb5ad69ad5ad6d5b9db84d6eac6b7710d7377,0xeb5a9c46acd32ffff17ffd6bfafeb1ffebfffebfad6bfac59ab3fad6b5a4bf755574f7452aae915a456954feafd5faaaa3abffeaffeae95fe9555556052b0295,0x56d5b56d5b57a4ffffebff4c173d3775577517fb2fd15a456b5fd6bfa456915ab10616c74d781566bfab2c4377b1d1df5659a9c46a711ad7f5a4f5388d4e235a,0x3ec75fffbe9ce9def3b7ed9d6d6ae7fb5bf9d6d6ac280508153b7ed9d6d6ad5439755d25d509584ff6b539d6d6ad3d27a8041400555d72fff3a7f5b56d5b56d,0x7d67b49b5ba38fa8b5ad6b468fbda6a7efb7dac51fbfaf2fdbfffaf7f5ff788fbfef7f5ed27ebbdf6a7efb6ef7f5192fefebfe0f41fbfabbdff11f7fd8fbfaea,0x3ffe89fd7c9a0464fe89fd134992e2756a64fb6e275202327c9f207a0c9fd2a27f4449fd624feba898ebff244d6bb1ba29add22b48ad79be2247d179d85e2,0x3021084e804b8842348d26f6421c4813a48889900dec8d23b3ba29add22884d58d6bb2bd84245ab2cd26d6ea0a2135ad6b468eacd35327da4202327c845ff7,0x6c9b2595a9ca6dba7160738b2e976b7fb476073ca1b4767e7ff9c6cea9eab319bbaa7f3267da39ba48d2108469114426ac21226c49909a4f64fec842377b6017,0x19c6c553d5663374872aa6e9c35b488dadb223b223b1a3b25ad1ce2c9b3136644e4593d4d6b44531d54b22388ec9b2c96cb66c68e7164b4764b4764fe7aa71f99,0x623b223212cb26c955649154d9364f50e3ea1c742129644711d93659364d924553824aab255592aa6554cd9364bb9bd8aa53b2e9c1039c12e9fd81c8762a9faa,0x3d41e98eaa482194ca5364d936627164e62033682867f33f99b26c9771792729cb13890738962597f808721e0374fff38cbaa7aa58cdd21cfe6e92509488ec,0xbfef7fdefd3e4fcdfa7e437ef0db73f202fbd1c2b9fffbf224c57e44befc73fbf233c5e1bfeffbee787a628190641c4b0194b12ef6f2994ca7f894e03f90f1ca,0x93ef0c973fff7e4498af0e4a9f8e7f7e4678bc37fdff7dcf09ad0b2027b7ef09e13e4d685243b793bfbbe52784d6e663e66566fcf379959cb36bdafd6a63ffa,0x375cdd5be2dd735cc481319107c3efc8453c9f7ca12c488489f91297de8b9c3331c84cdf9e6f7173967a7c1e4715ff23fef7fdefd3e4fcdfa7e443ef4785cfc8,0xb4d69914715ada356c38ad35e17226b4c38b46b35ae6b9b17335d356ba6ad46a35cd7332b7ab26db9bf73390bfee9a86dca1dd35b9b140db14b9b1bae6eabb16,0x1b9fffbc37f287f7fdff088bfe1346fc42ea7fc2c5ed4dff6bf5a98ffe9edaefffbdff7fdfa54c7ff4ffe9fa4dfffbeeb99b734d5ad9ae434d72321b0d6d1a94,0x1b9a415d1eed5cdfd5cdfd5cdfd5cdfd5cdd7ab04d6859013dbf784f09e135a15887af63c2bbc209e135a15446aa234f08279a3ab35f6a6f0db73fe11f8bbd1c2,0xe914d635b46a58dab2cd26d6e9b4e2b6b5ad53566bedb9bedb9bed737dae65cd7fdda0db943bb5737f5737f57363ab9bfac5bedb9bedb9bed737dae66d97fdda,0xea8426b5ad6a7564ff4aa7faba7e4553f25d3fd0721e954fe6e9fcaa9c74aa7fac67fa9d2a922a9f9255683990f70d56a7f332aa74aa7fa90c39eacd64535ba6,0x2fe50feffbffa22f0f4a9f8eba9ffd62fd102bffa790a07fc8f6db7ffdeffbfefd5e37ff4ffe9fa2057ffef25094456915a45109ab26c90ec922a9d4d93d5aea,0x493523c4be4229e8afbf2114f27df64d6c7877b08489f91659f79446a6ba2882134fd69eb56acd7f49bd1f573fe4e57864b9fffbc3]) (by decide +kernel)) (f8 n43d8_4 (Y n43h 433 2048 [0x217d678dc55b8a4263e105f71628b1fb9782755a64b97f08358615cbc4572c8c572f1bae5f55d8aee592e9d64b89f1484b8392e089112225c4b89d57712e25cb,0x127c9713e4b89fd0640f5713fab89fd5c4c75713fac49f9c93dc425c4f90976ae2488ba3dda2689a26ae27f44ebd48bbae25cb58412c2213ebc622c2e22122882,0x10e10e1fb38a1c7d829ca085ac708681a07e1f8430b8b707971f0dc127524f3e9153a2884d4fb54764f610916acb353e8ca9cca2135ad6b4656acd7e7b89f9ee,0x87c33c6be1821c21c38fff01fb07a62986a628df08681e78ee2876c38adc2843fa61c5a391b87ea14c3e03ffb32ff010c21e03707140c38a6038e3a83d4e2e21,0x85082065229948bffaf10eab8db78616cbf851843587fc61b978834a5c82185e30ea5f54315fd61fcebfc28c3226ff0c28c21fe3087e1f85143f086bb83f0dcb,0xebd0f69423dfd7beff7dfef7bdecfdaf317c1fbfebbcb8416b3b57f85fc61fac2906f0fe30c17082d59dd0fdde55de45d515e01fe30c17082cca45329161fc61,0x1f450863220f87de8a7a29fe87b0ad2fe8bcf3ef17b225efbd17386663e7166fcf37f57bd9e443fec887fd908aff83452af7fefc8f317c1faef639ffd919e3e,0xbf5a791f7b5fd27efe9a3f7f47e6fe0f4abdffbc3f7287f7ffdff72f83f5dec75d5efeb1f6a41efebda508f7f5e6e57ffdfefbffef34af7fde62ebda62f98ac5,0x2ab1f2af2af2a655ec2a6f2a55e54abdef7bcabcabc1f955de22a957aef453589e8df2114f457de8a7a29fe9af8891f45e7a178bcc5b3df7d623535d1c7d45a,0x1c3647f23f90d16444dea7a9e554f2a6f53d4ea647d4c8d991c5161b85e1723f4f7a8b7eeabaf9354abdf54cb76ff54a83f7286a952af63c1fb1ebbd8aa55eea,0x1f7d95796cdfeab41fb94355a55eff957bfebbd8e957bfac7dfd2af7f4abdf655efb2af373bfd5683f48cb86ab4abdff2af7fcabdfd2af7f4abc187e4c3789a2,0xafebf7e75c4d1fa475e2f3461fcd185ef6e3f3f11ef7fdff7d777bfeb971344c8ad22b4da4537a9ea7a9e6f59ed38ba7174da89b5ad6a9ef6bfabbdfd2af7dae,0x6e9fce32bdc712d6104b0a20beb68f71f9a35fa2f45e0bdf5ee3dc6bea8a2c7c20bfd5ef63ff5e22eab8df78952fe106b0c2faf1e68d69fae5e3b8fa97d5b8f1,0x19c5774fe715a6c0331e6c79b66c6dc9e4b4f2793c9038071b1e6316cf99f279c94c0c6530319c62dfcf190f3c6718ce38f353a96969856730a6399999e4ea719,0xce64e2661532ba00b5e6c6b63cd8f35cf17c9e4f2792be00ba731e67ccf93ce4a78af14c578a62bfe78ac3cf159a38ce38f1733af53a9d3339d318e6666793a,0x34c4e26a21ad4435a6035c62938c35913035ea9c06b8eac4d4713e8ea338a07301ef8c52410627189ea90e54631324701ac2a6a3349a4c2a1530a91326666435,0x1e26063cc638f3ab1c79fcf1e079e3ceae63c23cc798e3cd01a55a55a54c8f363646c79eb9c558f156b3358f31e5dafeb1e62951a489951a8820a6314c4d46718,0xe153d5baa63b75a837ad70d561511558aaccc530004d8f363cd8f363cf80700e07cc718f99a6063c4c0c798c71e66638f16acf1e079e3ce95cc784798f13031,0xe398ad05df1c78b69d6cccc4acd894c6da6e371b4d8aee6fb62b4c574d3c06986b50778c3c114d3c061e30c50c3c278a78e31ccc56ac43c7a5624717297549aa,0x1c79a03576aed5c78f3633c6c79eb9cbb1e6ba3ae63cbb5fd63c5b00b5e6c6b6cd8d974e2da9c6e31f335f005b7316cf99f39ce713c578c5bf9e2b0f3c578e62b,0x3fd63cea0009b1e6c79b1e6c79f00e01c4417e3dabf18f99a60700c798e3ce8e3ccf1e23e7ce739c4c0c789818f3ab1c79d1c71e7f3c781e78f31cc784798f31,0xe6638c7ccc0e01cc71e6663ccf99f31ce731e26063c4c0c79d58e3c238e3cfe78f03cf1e6398f3ab98f31c79a034ab4ab4a871e6c638d8f3d738ab9ad731e5da,0x71ce26063c4c0c79d54c798a63cfe78f03cf1e75731e6398f31c79aa6a9aa6a9a8f363d46c79eb9ca735ae63cbb5fd63c4c001363cd8f363cd8f3e01c003e07c,0xe25695fa47af76f268c9a38f570d6fd7c77c6570a38778542a150ad4fa9e1530a94e80518f363cd8f363cf94e531ca7314e31f3303807298f318f33e67ce63c,0x2aad7d4b5e2b5915af15ad55cf3ae79d6b99d751a8f331ef5f80140816000be7336363cf333330e1de15981a86bd5ceae66666196a5faff2fd7b976041830020,0xaf9c579ce739ce01c5ab7e7792e68e1a3ce731f2f1e2f9c888888d4fc9f9eb3cb016b5f16b01602f35b1ac05ad6b0178af8a1602d6ba2e115d612c259a32b591,0xad79b1ac00168cafc5ad6b4d78af8a169ad6bc32d7156f146eb5f52d78ad6a16bc56b09612e8b4d4b4d6b9e75cf3ada75ac0e2f88f2fc7c57e31f335af8f76eb,0x1d47a8f9eb3cb0005ad6b5b1e6c79f0d1e3e1ba21bbdcbe38a78e3cc79ce278e3a38f471daf1c57e261c762b4efdee273af8e3a9f53c15056248288b5ad35ac0,0x1c79a03576aed5d46b9b1d1ab1e7ae72ee6b5cc7976bfac78b038b000e6631f399f39ce3debf39c579ce7380731ce63b591df31e2e9bdf25cd1ce7bdce7353f27,0x1c7976bfac79d4001363cd8f363cd8f3e01c0398e638c7ccc0c78981cc63cc71e67ccf868f39cc789818f13031e631c79d58e3cfe78f03cf1e1a3cc784798f31,0x3ccc0c78981cc71e44463ccf99f398f08f389818f13031e631c791c2f8e3cfe78f03cf1e75731e11e63cc71e680d27adc7d6e3c4466c7110c79eb9cdc7e6b5c,0xe3c82b1c79fcf1e079e3c34798f08f31e638f340693d5015aa02a0acd8e0a63cf5ce5015cd6b98f2ed7f58f130004d8f363cd8f363cf8070023c23c7cb723c63,0xe7d59e33a984b4b4fdf3f7cccccfe6e9fcdd39cea530004d8f363cd8f363cf80700e222bf1f35f8c7ccc0c78981cc71e4158f33e67ce739c4c0c789818f3ab1,0x39a8ff5678ad733af53a9fbe7ef99999faee9fcdcbce75381a0d07c1edf7e303e53296994be652b46f0eb29c3f2186dffbc30e5173866d9e067e79be7394fe71,0x3349a4b1fba44ca38266667132ffef32912912b8416b784b0befc04f5cc972994fdf38949f2bebc53aaf14fafff7c83f2bce0ba678cdf9e6f9ce53f5a9fbff1,0xb70530530246048a6306305304e090c3a6300721e304e0c4fa3c121d039c629328e300721cf2e31327214101c850414c182938f060489c182641060c18948948,0xe0dee1de9c722e70ce0022c3530984d6049a9267068d14d0fd0f7be1a2532999d183468d1a0f95a3468fb67f09d10d10d1a346845cf4670d1a21a9d130d106e8,0x1cd8afc672cfefc730f3c5fa7c1fa7e9ff786f0dea9fa7c9ff786f0df73f37e9f084304210a687e87f7a46129962130a60c1d38eead0bc3407b94f7a3f09835b0,0xfc386170d531557d8b8210c07a3ef0f47de1e8fbc3d1f7ca12c4b04b0315e1c8397de1e8fbc3d1f787a3ef0f47de186f0e4c57872fbd17386663e7833fbc3cc3,0x10f2fbee14ccccfd774fe6e58b8f22e3ca63bc824182320906030f180fe1fc3f87f0d8a1ff318b2062e18b98c5c3148b17e186c5faafaafaafaafaafaa5b37,0x199c4ce16d8c2d6104b6c04cbc4fa3c2f0d38a4e242900b85e30df08358617d78c4ace25c5c75b630dc28416cc2ce313d4b53b7c638518eac62b5cceb69696417,0x1cc040d8804063e6b566c86f28ae3bcbf4bca42469fa7f67b2d2d3d9eccf665a7b321cc91999ecf65a7b3d9ba66667bd9eccf7b2e8af2d2dd2f826666713333f9,0x2fcaed289dbbc2c2c02bc83803792a3ba4628ca291dc290bc918017ecae105ca5f7aa6b85ca14a2ffafa8e8f313ef0e2fdfae430e51041c2a84ba83b82085020,0x166eccb77ad4eb07b923becb6f7ded3add654cccdd6eb6f6ddeb377b46ef59d1dd999a5a5badf033363accdf6666c33603b779470242bca38306194a5faff6fd,0xca3d9ee2402f7aca7dc4861b7fa1c87dfc861ce642b3214ddeb70b8304a3247bdc4f54e3deaee33b54ed52d2d3b54a3328e09c4c9199fcdd3f9ba76a9daa7add,0xaa9090b32f3f7ab67edee2799dad9d55608a454152acc856642aa351b15a32b4e92fb53a4bced53b56d49091a9f53f5bad8251c128b77addc491ec86c1ce31d,0x1c1d0fb247bd9c5467b3def7bdc0017bdef56ce313def70761dee677af92fda8d8aef408a7b314517626f5b33d6eb6036b7c0fcefdc2449148ecd46a2aaa8097,0x33b54b377bd6c360ef7060ef43dc91df67151ef7bddefbdc0b36fdef7ab59b8c377bd3bb0def33bd7cd7c77b51b15de8114f662ec5145d889d24cf5baccd83bd,0x651959578ae9d0889f7de430da5188390e2946430e6150a85429a289a51c1825198545142a7a54c2a251142a76a9daa5a5a651daa51daa676a99fcdd3f9ba76a,0xc2a150a6ef592306048923dec2a67bd974b748948daa5a5a76a489dab04e313374cdd29129131344d8251c128b451345950b3026f1486c1cc08bdf1d2518a62,0x78538eb9856ef59cb5da025db04d91db36f6cc96ec8eed022e7333336c76cc6eb75b02460486ef5ba74af247b2caa48f648f67affaf3d9ecaa54dd9ecaa5530a,0x3518a2ef6264d764978a04df045177b1546288445bc508ee9b6db061ece3b973a00dce23bde0e6dedbadd60c30fa186dd6eb661c6be63debd08ef78a61b799b6,0x1ef7b51ee3011ef601df060a8e08057c1dee022b2efd00bda8f7d1e0891ef707705448f7af96f51a8d46a351c77b5188460c151d71fbda8bb0bc5d23d89cbde2,0xf5eb398726f98f7ef4ef6938f0605c1712a6efdccee27aa71ef577197317981b79a4f65945d93de6075f04e26e982179ba7f374fe6e94889cc9c62a29f2fde91,0x165370e0adc3bb1740fbdc9117665dda76980efdf040cbd3bda0a8fb89f47dc486187d0e718ee25525fa1c87dc4805ea729f712187d0e64cc63b89ff4390fbf9,0xcfe6e9b26c9ebd60a5f019e0b87046e1a43b8785937c7a3c06187e8f1854b70c3c661cabe63e0be0fddf33198186b82e14e5f330e66f7413bdd8ba095ee6557,0x19bc7299073894fe532fcde3923ca72c48720e712c4fe41c872fc861ce6423cc8474ef692c1825378e52c4f54e32ea963364d9364f6595de5328d93f99fccfe6e,0x1e6243e0738e6258bc0e43e7e71c640e01ca73bc9c7cc1c9c79cc67aa71e75731985481349ecc2a1530ac1389938f33f9ba7f374f27327b4ed304b04a92eca58,0x5a9d60f73fdf77beebadd654ccdbdb75badbdb77addd377ad633334b4b76bd8ccdfeb337d999b0cdda769800001053bda71394f93c0e71c962f2798938fc4e53,0xcac6bf6e94fb890d839c3627fd0e43efe430e7aa15d50a6ef5ac88e23b2615dee27aa71ef57719b26c96969daac9daac9fccfe67f374fe6e9b26c9eb75a65bbd,0x33ae79d733ad6f9d73aab99d6acab2acab3333ccccccf2acab2acab374ccccaaaccaaacad732b5ccfd73385cf5bad11d911d8ddeb771306efd960e71d9ff67bf,0x758a32e0f5d6b584912e12d745c23bad55ad6b92aaae40b922b556b5abdbae1e5d7f7ad7ca12d6c55ac35af956bfad705ae36142016a16eb034c5d71ad79ad4b,0x2aab3ad6b95ccf3cf3cf3ad5557decc8578c2a7684a3eab2acf7ab0eecaf5daffb570cb6dedb471daa5280571d29a7174e9af4a5293496f176ef7a5294a7e9a6,0xabdeabbde15395835a02aa8002aa8002aa80ecaf2acb9bbaaad199de125f7191524cceaab3ceaceaab3cf2accf3ceab473cf3ceaceaceaceaced9e75559e7567,0xa6a81de814ef6998281800a77b4a2aad22ef694ef68cd2eccaf484b7c14a77b4a2aad00a660b45555ad335d7d5574095560fdf02aac1ebab2acf536aadedb295,0x1540104a826f8ef8e7a54e99a628d334c99e679a4d2550202879999fcdd3f9ba501650165335f1dc1dee0a77b4c77b8ef7bdef7b4ed162df0ae15ef714568ad13,0x679e79d33de7a425bc24bcf3aa0082541384a802a3473b473a117c77c749a4aa090a5a368e757d7a0731eef47df795401072184a825a368e67d334c9e9a66994,0x7adc2bdeef7de9dd86f6077a074003bd0229ecc5145d889d24cceaab3ceaab3cff9e7f3ab3ced1cf3cf3cf3ab3ab3ab3ab3b679d55679d55679e79e6799e79e7,0xe3b86cc62c818addeb70b830317a9b1ef57716a77b4fb7d999999b5fed28e06fb5cdf6b9a8dd662b7dbaaf7bdeabdc1dee0e87b94f7d4dbd6f77bec08f7bdead,0x38f7abb8b53bda429936c334299a14b5342b037dae6fb5cd46eb62d98dd903483ad83f83edfef7ec017bd593ee1830dbfd0d83efdbb4ed036ee3adda7681b07d,0x1d4fdf3f7cfe439fcdd333339cea7a9b27d6c09e05a9af1f7b8600bdeac9f70d8e2dfe86c1f7edda7681b771d6ed3b40d83ee3b864f14f16c7bdc5b85c1831ea6,0x3085343f43f47df91a1f91a3f391a3f21e855391a3f2c562be5329232993febcb15f39129ba439c89fca2e70ce99e0cdf9e6ffce39e4678cce729fea612113a9,0xe0]) (by decide +kernel))) (A (f8 n43d8_5 (G 1167 n43g (Y n43j 433 2048 [0x856767ac14b7449448adca8928bff2205218d125659c5b3321d3afa57a5b3751a2321914a20a2a63a345ab23a64b9ab23a4ccde88015abccd52d96f199a4723,0x13306fc50df8bb8966876cd808645214385422c5d0b65bc1b5483e196fc36c42dd64b759c78cb65b6cbebd7a23511a88531a3cd47e6ad185e56aa2b5ab44cd87,0x11188d0c8a420854c735ab23a7c3260e6a3337b2bec8e040d52d96f199a47232c965b01b03712c95b867c9f42668763f0ad6a840b158da8825ba3a3a3399c66,0xf00e14c72ad5e49caad92474b564702d52d96f199a47232c9654b4a94d1371f8706ac30c8ad492b55e8d5856b5425b747420ba3a3a5659c5b3321d2874ee259,0xef8ba1babfcc0d774e4bc8e46552ab95cbccae0caf2a5a54b4839c1abc9c6af1835782dabc2d6ae0b7c9382704e09c1382564b65b33732bcaf4a1d22311a1914,0x30ce721cde3ec6ba4d9a9e43b0ba44d2010d2b1b77495e8863c3dc3dc32b0cd95a29d14f4bfda97b956d668ec976aaf99645f54dd7606c95943c66a97a0625dd,0x7b6b3e675143435e6d28e2029a91021eaa697d53d743757a0ce60f85e6d55e170d37694e2dd0f1366f10d14e8a608735a4b549ce1a142b1fa435e31789bbe68f,0x14d4b95ecfe637d9a60d2cfdd3a29dededecf7adb34f34c1f54f54dd0776912894a4f32b3cccfd86bf990a5df19e3cd3c798f85d4e9ea5e9b04ba55b45a65a60,0xce0fa8fd67349db878d38f9fb1fd87c7b07b368f1878c1f3434783cd27ebe6771a1a263d35e75f81fc4e0fa8fd67349db878d38f9eb1f5a738f626cd2e96f61,0xbc4c2dfd67d7b9a8fd40d078710aa6af3550620f54f5be33b9b87f307de07c2d5ef06abdbb4a716eda3cd193b078c3c61e4fb9e0f34ef39a6f4c7a6bcebc23e1,0xac710aa6ab6aa0c5ea9eadcee6e1fcc1f583e1561961aaf6ed29c5b87ce3efbc1e30f0a3c2bc1e33c1e1561e1561e15e0f0b5189674efa63d36c25d2e1c6593,0xf43a017983e156182d5edda538b70f9c796b0f187851e1561e32c3c2ac3c2ac3f0e32c3c2c384b3a65ac98f4d66c32d7a170e32c9ac98507d67d7b9a8fd40d0,0x6af6ed29c5b87b07b078c3c6605311e33c1f57988f0ab32af31605be89674dca3d360974b871964cc530a0facfab351ec681c42a9a98eaa0cbea9ea06e9cba86,0xd11a8852e88cf2885fa8855a8ac317442e1f0e259d35d64c7a6c3c3894bd2ac32c99698507d67d57d47ead0388553543d54197d53d5b9dcdc3c60bcc1f0b5785,0x53d269189386e57bc5e8dc4c1a5cf4f4b45352a49c29faaf6f7b27000bb004ba5c3eb34c1a4c83d53d48bd51249baf90e9d6876912894a4f32b30f8f9c7af446,0x1bfa0686cfd5fd7678ced158a291765bb4ff6cfec0ed7f4ad4a1d16919927af55fd2ec0fb2657e90416b5ff9aff9abff694516bef2eb37ae7b0dd5c1ccf3da7,0xc3a24d6bde2f41a5cfbd12eeaa29977aaad1c253027a5f7a77b7b7b00493bdcd3cd3ff9aa7a917aa309377104f65da44a25293ccacf5da1c9769fb76be0db,0xf61e0bfe3ef802e7dffbfcc16ff8c68f1e3c78aad5f757d4d64e0e922327e440bff0a912841dcd7fe6b7fefaa348147fd41066e077f0ff35f7b077a9d3d2682,0x41e76e774faf9fbd7f69ce9f4af61d926151be89897bde8dcac6ded14e2e4e14fbebb27abd80457b9a79a60faa7a917bf26ec57260eed22512949e6567a8ed76,0x3ab73b9b9b82d5ef06abc2d5ef06abdbb4a716e8ed769f50e4af8546fa5f187f71f3dff791c69176f9fba73a6fae9e0f14ac3ea86707d67d6707223be9c8b167,0x1c0184fc73c793857938578f02bc781569c2bc9c2bc781567816a312ce99699699615e26f130b8719e26b26141f59f5ee6b9bd42bcd5e6a142a9abcd54189bd53,0x1e46e4b40cdcdc17983e156182d5edda538b7547f16f00f00f00f00b443465d9acc078f01a3d197f66fe03c78026fecdfc0c018030060b9881847327980300600,0x5bb98ec10a62ee528531528cb735798f215e296af315283982f33a7ca6890937e6401298e970e318a662985e759f9ee6bff0e263aea142a9a98eaa0c4dea9ea0,0x56a21592d10b87c389674cf89b64e01936c38946e6970e32c98dc4c283eb3ebdcd5b1c70faeb87182a9aa1eaa0c4dea9eadcee6e6e0bcc1f0b5785abdbb4a71,0x804b7ff4b871964ce26141f59f5ee6a3ce3f6ba850aa6a87aa83137aa7ab73b9b878c17983e16af0b57b7694e2dcda3a249510bf511a8851b94465a885fa885,0x134ef38f27ddbd31e9b69db43347c3383ea3f51f1c693b70f1a71f3f63fb1f38f89443c2fc3c61e16ff8f1961f3e37c3c2ac3e7c6bfe3c2df44b3a707c931e9b6,0x129729ca68c5a32c3c03cb0f9a0c1bd3af341a310c6507807a81f34197a4aa6077f2eae6e83d3982b7f2be87c28581dfcb19b9b87ce686939a0091bef777deb0f,0x4652981503e62230baad25520e46e4b40d03bf968e60ae00afa1f0a16077f2d0337370f60f63c1f8730f89c432c92f33d061e30f19814c478cb7305cf02c305,0x732e049866d72f3afd7f2b73873739e33ca6af812c6e4298a946528531528cb7305cf02c305e75e5725225229fa1540681812c60a518943734ebf9d569d56943,0x3f66f6f958828a544581bb1d41336eddb83daf4dae089be1336b9733d5dbcb36ede5803dbb58bec9529592f72cbe5e56dfb37b50494abcac0dd9aed99c7f32f4,0x399f85087a41645a9f112d0cb53543cdfe5fe61e679ccedc7f5863e92e8ffb0c05f7d8e572fcc3fecccfda25915089dbbc07b76836efb2543d92f72cbe5f0ed,0xb17f06752e0aff732bca342e3074783f73f73491e7ee7b667338383833fad57c5fd51ea7f55a9be9e97d8b6817d6be0ecbfda2e5e5b956d30d865ebd5375f5a3,0x6b67d3edc7bc256fe2e6f7bff5f8925453a29ebb2fa5d81972a5d4359979d51a2fed1e8f47a3777c2fe75d8933e6159959b4228e85b7967cce707ec30706bc1,0xd47bfbdffafc4a21ff0f87257e7bf38f9c7cec3f97857857e0be0bbfeffd1e8f47a346a37468db14b46bb3267cc73a4cf9e9cc542e4bee34176d0ca3a9154b9f,0x351ea8793ee66f63d07ee3bcb3bf6b0effdc47c2bfdbfe2eb4cd92c7a7c58a28734f979abf7bf6ef66ddad1099e1323b10f6394b2be3336cdbda7f44cfd6c9f,0xb0feb72b0e897952a96c39595b34ab0f861f0bf0b912a42f2a552c82d8716d91f5b217955dcf14a9565572a955a2933d25e3b97d6cab2ab90bc5b6bcfaaa7ea3,0x757fbcfaefda6fa607c57f4e35dfb17c6b8bfc4e47723ed57f4ec8d8fe5f6a79bce44a915f35f5707b73d568c53f31e0aff3b473c72473f73c7dc7d2a171766,0x1c1ad8fdf5afe0efaff5f2e5e5b956630d865e3f375efe8efb3e1421b14f90cb51943cdc0bfcc3bec619b76e0c078301b4726180befb1cae5c1e0ea3aea3a8ea3,0x178bfca7ca3d341b328c43620b22f412d0cb51943a8f145d461f959f3d36f976e0c078301f97cacf2bc6395caa3336cbfaad1b27efeabebe289fd54de6ecbedf,0xb0c017f8375f9672cc1e3fb70603c180cffb0c3fec31cae5c1e0e7f55a36547aad18a34163cf9e136d947cb78285b1f2d6798361fcb972f2dcab3186c31461d7,0xe0df7069fb07059cb39c1c1c1c1d568d93fceabee4513faae58639c7d862d8fb0b3183e57fb92e5e5b956630d865e3ebb0bf3a3e59f06ec43629f2186ea3287,0xe8f712ca1b14850e151943b66df2f35773e4cf99b76e0c078301b4b267e4c8f24d98e52cfccd966de67f9c7f9060e18383835e0b0c60cea5c15c1ccaf28b4b8,0x7b0778120270ecb4281684f65a169d9683fb8fdc3da9de6fb8755f1667e1d57d08a27f54dbe6d0ecb712cad8fc2b420dc578575997f965662d7fdffb8af0afa3,0xe8c9cde83eef87d082c3c04ed006947f7d080f87e861011ccd9c8768709aa3365c3be3f37c2668f85b7ca7ca218d7284a193a08d729bf41cd9a284dcd50b4efe,0xed1e13543c2e1571f8ae13347c2dafe8efa1bc509784a8f0b2bf7fcf0d1e13737ebfdb1d83bc09784e09fbfb69a4c76f07f71fb87b5f3b076aafb464979b27e,0x19c83075701f5cf541ac390738681c83969c53f20beff20e41c83f20e555f5fda177c978f1e137de009783ef8f87c57d61eaada3c3479bde0f87e86f9c78721,0x3dc3da9decf751ea7f53c5829f53fa9f9f3e72fb026e0d2da05f5af8357e7bf3ea3b4b68b9fd5397a5711312b8fd4a79bcfa8ed21e949d0e75359b07cd83cf37,0xc3f5fe70f90ed10c9d92e13e3f0e13b3347c2dbe53e510c6b94250c9d046b94dfa090668a555aab0dfea351dfdd83bc09013876d4141a827b6a083eda81fdc7,0x1f561d0d6509da28b17bf0eb1a2c5cdc383b0760ef69b4c13f7f6d4096ed61fdc7ee1ed7cec1daabed193546c93f68c92f41f77c3c83587809da00d15cde418f,0xb1cc7a2bfc97cb03e4099e7679557cb6d2a8da7abd5ea24b5b0e4ac3d61f0fca1c3f69b458d16deb0f87d57fe7ad9f0ed368b170c39f9b45a6ac3eff6dd10f87,0x1d5f48a57cbd5998197aa86acdf3032f4b43981d9981cdcbd9d1cd2d9d9d21e943f4487b2a68b3f85b25eccde921cb606c0cbd73d506b0e41ce1a2f98b65cb512,0x14165f2847c8d5348d4683cdc8208208f2eb9fbaa0d61c839c35e5e7cbcf958e7cb7f9f2f2472473f7351ea7f53f174a2e16a7f5519c1102fb4df4b6817d6be0,0x404e621a0cc4347e77f7ebe5079e83a9fd108dd4fea7c84697dbe9b936f4b6817d6be0d5f07be0fbe68846eaa1a46a34bd1089c887ec444dc1f5f2842354d7da,0x92c3877b803c0b0f013b400f58792b7bb35f35e1d9ed0b26decd9ad9adbecd0e63f35d0f1043c410d7509432542ae21bd8603402f7eb8283a0f3c09013850650,0x126681c99f4936628feadb08607284a192a01dab7be8f81ef8907368fba9261e60b5df17b0276987c4a0025e2d7260393477a1797cf8bcaaf97f8961a6b2257,0x31fb87b5f3b076aaf98f898c44c127ac8f514712258be92073cc3d1009803967b027696e0701e03be3bd92807c27b6e160e01c721da155260d101c5c2ae3f15c,0xbc1e4bcf743de1091c87687092e6ef9a3e1d7eabdec543d554250c952c5d577d8baf34d7eab36c5afbafb0778120270ec050013db8426fa447f5fd91f1e47fb,0x1df86ddecad2b4608f1fbec950f64bdcb2f876df769f129511606ecbeeddb8feddb6fb76ed70a583dae5554fd7f136f5aaab262994502a8fdddf5eb0f013b400f,0x572f3255c7e6ebebcbaae90f47c88f8129e523e543d554ccf9755c7e6e05fcbaaae0d63fd506b0c7d25d6ddae189bf11ff6187fef9ff6395cb83c1cfe8965f49,0x15192a0dd82311af49548396727ff1fc1e0f68a1c395f4d1038381950a0d068a8f53f998ce5198b53fad55bbd3b026e0d2da05f5af8358fdf66978ca5a5ba619c,0xef74aec04f7bcb26b4286fcdc410fed3e1ee7f9c31fe4ffb3964682600f558314734a97959902b5383952959cae572b5903022897952a1553cd21bf286c52981,0x4e439c39c1b29b34379b4d687617410d3b8db964a8f0950e70e6e288542a85f8b92b93c12badbf0de0de593bd7277fb89f751de992c5a4e7bcb3ff79febefa57,0xeff76f3427dcfc3fe6bf0ff3fc37df4e6f790027bdf6e4b1d51140a1bfb71643fb4f87b85703f30cf1fcc98d250ee3de329135a32fc7cda68a74539b348421,0x19a3e15fe53e510d7509432542aa9bd45f64d145e6af8877f760ef02404e09fbfbc4310ef101fdafdc3da9dec94193fbf0de0df6e4efc2bdf19ca33113bf7c542,0xf7f760ef02404e09fbfbb16c5eec51fdc7ee1ed4ef37daabe5fe25869b0895c961e83eef87c5db587809da00d09f742bc2bc3a1da16491b342b42b6f80e566,0x12362aa955154a289683eef87fa82b0f013b401a13ee87e861111c87687092e6a2b2deff0a68f85b7c73894b17e510c6b94250c9d046b94dfa0e6cd14cdcd52c5,0x24e7d9a8ad456df66868d1a347668fecd1f435d4250c950abbd7051a205e8d15d7fed7fec1de04809c13d6ef5bdb5925ffbdd547b5ffba3daffdaffdaaaa3f89,0x3b26842f3577405df1d83bc09013827efedad13402ee3d90fed7ee1ec8ef67b557cbfc4b0d36912b92c35b69441440b51c393b4051a20de01f457a2bc3a8ed0b,0x7821de1d22569e0ae33e33a79e39152aa7f8f892f855704b0ea3f74ac3c2587809da00d09f743c43c2d0ed0b24b9ab6f2e68f85722548435d4250c950abbd7,0xefdfc13be8ef4c793ee384e7bcb3fe69ffbcff237ba46f23bdf9f7bfb4fbfc39242bc05492f9e39efca782e09e092f85f8955b453a29952b3e7c67c4acac042,0x12789fdeb6ffb7964effa6f2f8242e])) (by decide +kernel)) (f8 n43d8_6 (Y n43h 433 2048 [0xf611dc8f43d91de3bd4597dedfedfbd3bb83a308fa308faba38efab78c23e8ef708fe71df5abbd847f27c9f25dbfeee212edeee235cbfc948ce2444e936393e4,0x2a80eaee9fdb737ed654ee6d1ab5a9b5b46ada356d1ac1b46b356ee36aad01a9b7aefaf54f7cb48faefaee2b5e295faf5d9df3be19dfd87bf9c77f7bf9dd8e35,0x16a6dc27d14da9b53e54c387da1b621dd3fc209b5b7888411071858115536a6dc2a71d56a6d555451755fbdd562ab04c0c5a9b71000c5adc404c04c08008b0015,0xb70aaad6aaaa29baafe2eaa3ab04c0c5a8edc4001ad013013020022c0055501d65d1fedb9a8ed6547b9ad6b5bf6fdad7af06a3cd5bb8daab406fdb8e2d509f5,0x5bf6b2a7735a21ad4dad6886b4435a220d6889ab771b55680d4da8ff6f2a3f5686dc23a3a3b51da8e8e1c3ab436c44ba3a3c11e08ed6a68f082208f022aa3b43,0x14da9f2a61c3ed0db11ae9fe104dad5aa10443a5408aa9b536e1522ab536aa45522ac05b91558aac130316a6dc400316b71013013020022c0055501d6dd3fb6e,0x180d722ab155826062d4db880035a026026040045800aaa03aeba7f6dcdfb5953b9ad6b5bf6fdad82f06df2a6addc6d55a037edc716a70ba7d5a9b709a69ba6d,0xb70d8d576b61bc1b1f2f356ee36aad01a9b58ac56a71ba7d5a1b709a6aba6d4da9a61c3ed0db2627f8270fb5a9fe10442f950e5553686dc2a4556a6d548aa455,0x30fb436fe01c13686d87b7841100e04554da9b70a915536a6dc2aa86ae150d5826062d4db8809809b536a6026026040045800aaa07db737edb9ae86edb9a9b6e,0x1c429871003b5a1d301302010c0055503953f86e08614ee0a7f687ed4c3f0fc39ca084b1c21dc61542007e1ebd5bd7af5ead4db262784faf5ebd7ab536a784c3,0x24fb49f6908421011c0808e6a4888a90027c9ffb53add3ea14c384c3b5a1d30c370430b2a7f0a61fb429fe0180604554c29870aaad6aaaa2abaafeeea84304c0,0x101a9b7af56f52752264c109d5a4c261c3e40c9f841ad841042408aaa889930aaa9b5b85552122551d582606244c9880035a026420100116002aa81f25c4f92e,0x7f0835b082208f022aa6d4db85554dadc2aae15c2a8eac130316a6dc400316b710134c08293020022c0055503edb9bf6dcd6b5adc360a6c1506c15356ee36aad,0x1c2aa9cae054e5609818b536e2000d68099c701038e800aaa07db737edb9ad6b5bf69cd6c97836919cddc6d55a037edc716f5ebd5a9b709f5ead6e130e1f686d,0x16809ef6040e3a0077a07c976ffbb88d23484dec808e04a46712227480113275eadea7756a6dc1c7756b7098677da1b7e71df6b7f038e38e22a86d4db85554dad,0x27400ef75ff93ed23532137b27e04f9c4d13a4d1344ebd5bd7aefaefab53c2619dfd87bf9c735b03b7b388f43da7bc77a9b5b857bbdf7a77609818ed3de2000d,0x6e4eec5d1b2f7366bb41b871f6e1dd8b88dc9dd9975d736ebb7b6ed30cefec3dfce39ad81dbd9c47a1effbc77ad6abddefbd3bb04f58effbc74035ba4f7bd40e,0x178a104f1684a2552769d9999bed737dae678a48c3d1a8c48d891b75ebd53c056034c388f70ef1878229a780c3c624018784d34d3c27989e6061a668a645375f7,0x1bae9eeb9a778a104f167678a1306cf1420c278ad3d23a5e756d76a477bd183646b7a5f1d1f7dd9e28415272512a762512994320dba0cb92894a094a0944a6,0x3ea061f83f0648117be3a7b47b46a3d47a8f51a8a74af5f1fb51d2842531068d18829ef52cf59effaef7fd7789e27b10682cf7bdeb3d67ae9ee68f178ed78eb7,0x6289d1cd74689a8f05f79d1ffd77bfebbcdf37d67acf3f1e82cf7bdeb3d67aef1efbd2f8fda1144dd725091def40c3268c41a31007a310783f620d1a0843bd4,0x5a9faf107ebe3f479bc5135b1d2e1e87e3f07e7e3d1a1ad9ae88b44d5a368fcd1f9a36e845f1df1df1fa2f409bc5ed1ed0a1d1f4af5f1fa221d1ba36b5d1cf05,0xc517542b5b096f092f110914471d3550e8e0a2282414e8dd1b5ae8e0a211d1cd4e3a6a3c16289d1fc9713e4b88d23484210948c11cd6224447464046468da3,0x1a36178a62985e020a8b69d64a6e8b333338abb10ac4a6c2c941d8941351a8d75cdbae25c4b9b1e2f1daf1d6e19d48c8192919c735b3538843af8e20c97c64d08,0xb8a9feefddfbbf72e7bfee907747bbf77eefddfb964ae8af0bc347fbe3186c37470b4177256318c32c2096170a1129b013616505097828585ae985e298a61a98,0x19157714e3b8b8f861fdc522e2e3eabeabeabea96d5fe1c8db86abeabeabeabeabaf54f08ff47fa3fd1ff35469a78c6318fa3a3fd34d34dc54dc54fe8e8ff7153,0x537df122ef80fe1fc3f87f2382380c3c63e187f714e7ddc5]) (by decide +kernel)))))
  have e8 : 404 = n43d8.length:=by decide +kernel
  have f9:=S n43cfg (nx:=n43x8) q8 e8 rfl
  have q9 : L n43T 9 n43d9:=(f9 n43d9 (G 1167 n43g (Y n43j 433 2048 [0x6440891c1c47074881191023220454910224542247e62e46fc8d8928c6c8e011b425315c573d4cfc1d8aa8b89bc238a1c37a4b8a844dc9296f2204542246dd4,0x416e036e5a337c583b478ae0ea3f83b15b5bd19bb237046d88e091ba2c3e1f0762a448fc47e3724a1136a4a1122a11c1ca60ec1ca136a11508e8e4408c8811,0xd577c0f819320c99064c9c72bee782fa9320c99064c83ecfcff98b11ce264a0638473c8e19033ce610171394470070e592e20c57e22023f62a0b701b3202ad2,0x33e47e36853f6f6e754b085f3ed0c95711df2c2de7ce2968ce6967e7e7e7fc730819e0cf06133a339247188e211d0239040f5678347a3aaefaabbe07d9e026fe,0x126fecdfc750b0fb02f03b4581d323a4581de27981781d62c3ec337833b23b85f30f23b245b06260a47609e67cfe7e79dd27870ca7d712ce4f9c2d719f5925f11,0x715cf533e9b78aa8b88b7c38a1cdf0f312844f59296f98d22a11236ea4fd46770be3b245bcf9e1d72787449e1750dd19766b37a9e3c2f47a32fecdfd9b78f3e,0x4da92847e506b86b86b88913d64a11529b6a1122a6f87a89423a3cc691cc691cc691234db234dbcc691df37ccc6a998d22a3212f8d8928cc8be3ce4a11224715,0x4f85afc25b3d6cf5992acb5c8fd116b04b648ac4764f312d6eb4f192cabc96dbac7a4b467b8a9b7a3c569b747e9b78aef9a33da5be1e82df0f6161f0f4dbc57e,0x270b5a1c70b3f4459c8717b26d8b64fc9167a0b64bd98720d967c2cfc12d4004b4b5a7f4969f723ec4b202259696b4e2d6a16ecad64047f097159713fe47cc96,0x80d6c06b6035b63a4c95928199932564a0cfcfcfcf64a05c24ae1c01c571928315a3e440468fe2a0b7032502b0205b80fa9168048b58e212c7ec963e84b1670b,0x2828819f9f9f9f9ec940ae1643ab882495c3e84ae2082067e7e7a072015751f2aea3e55d47caba8f833f3c041ab8ae51f01ad80d6c06b6035b40c57dcf05f55c,0xb3b245c48b097d93ccf9fcf78c967d7012df243c48748e4fae27118122123e653eb00b36467c8e6cf394fdbe0794a7d591616f3e8148e8920c241659f9e0cf,0x143848409e3c43659b36e59b43459b3d259b43259b78f28433683cb3686090b9608a8b042c582272c10a92142c11793cc109960888b02d30cde0c3c91292262,0x13e298ad55cf533eaa9c50e1f089c52defe1c508dfc38a4fd468b89161225244c4f0e293c4484f10293c446456cad95b456487c9101212242247d491692282,0x9f0f88f88e61f0f554e7ca7ca6f8a11508352aaa9556aad55387c508e8efe11bf846fe1120eaa91aab7f0e5fc397f14bf84545c7e38a3342f8e28bbc8f8a31e2,0x2700730ea5c0c3ae3ea398766a5ea39875dc47cc3b1f23e61f3ce033f3f3f15c39cc391c39cc3db80e61d5b100e61d07968d1f9555d19075555caaa419cd19c,0x1590817abd491cb3f3c1ea48c40cf06780e7abd470f87c48a4730f87c3e7e79c056bb0feac3ef987ad761c187cfc39cc39cc383d4052e0297014b92215f73c17d,0x1596a4c22d69f16bff5bb2b5715c4e1f1667a4cd88e1f165ae470b5a44b448e2d9eb67e79c58e2c7c2d5f12bd2387c58891387c5adedce2d38b344257047169c,0x9695c92a116b1c62592992cae2c59ca86967c2d6871c2ce167c8725222f64dc16ca5122f7cd92f661dd5c59c3e25022d2792d4ac4b4b5a95496a4e249a4b2582,0x82dedd38900bb7bedbdf50d0d0ce02dcb02182dd5c926d25c40b8a6f24d84056e459e32032222e17815a9033c19e04d640b7b72c8a191011432203e010912112,0xdb81549277238038a0893590089122022448833f3c084c8b4e0459880c406203101c2ce169308bb326e22c062620432286450c8a196031310219c432c16e0b7,0x39e639e6244041906448a75205b82dedc16f6ea48816f9f9e0cfcfcf05bdf526416e0b7b7220b756849ec8d99019b928924e84056649e499281919287285e0cf,0x12244891cfcfcf428474894592862cf3138e40cf3150a40cf3140c40cf3150840e07c0d451280249a47d8944127e248840cf31cf314fa4022448912244891220,0x4fb928e24fe44489122448912244891229d8adedededededededd4995bdbdbdbdbdbdbdbdb91b7b74f846c8947927324f44790946927224f048f4941926a2,0x105f6dc05803705bab1285f0bc0ce0a17c2f05bdb96aac819e0cf042f02a822ce00e170bc0443785e0221bc2f05bc2f021523a64a449461703e06a40940924e2,0x1011d548808eaa4416ea8c808588b52a459880c4062031079db2d4a11766b300c4c401b910dc886e44372c0626200dc886e582dc16e1b86e1bc2f05b976f7db7,0x82dedc16f6ea88816e9d893a95bdf6dc16f7db7b754240b7220d5416f6f6f6f6eab094c11e520324253a50bc0aa8819e0cf0274202a7252e4700714d926c2,0x48a8454b78fe11236ea21723a84a8094e11880c406203106ebb75ca7c94d124f23f04a7894c900c4c41aa91d548eaa4755220313106aa475523aaeabaaaa32,0x5422a063542259c50e11389a4be5c545c7e5764a26822cf3128cac8b5744a62b8ae7a99e18dc5542244b3e2847471fc2e3f844b224431a4431b1fc2cf85a91fc,0x13d7167ae225912298d2298d3d7167ae225a87ae22a42f52dcf5c448dba8860b4658637478a9747c31a59cd1969408bb32bc22f0f870c697f29f2859ea250891,0x976b7a32ecd66c3e1d31a5fca7ca112cf59284489122a263542d422a2672f8da128ce4be57e4a11225e2b8ae7a99e98dc5544c8459c50e16ae894227ac9423a3,0x39ea67f0862aa26324c4471438b1495d92844dc9284746c20458408b081123c20478418408b0811610518408a8454b76102246dd44325a32d31ba3c54ba3e98d,0x563170868f15e10a3fc218adade8d62125123f24b20961961f0fc218a91f8dc928448fc45422a1153841422a1150891f933126523ce4a32c258e4afc94c5715,0x96b30819e7019f9e5c36f1586de2a5e2b0db2c19f9e02cf8591062b8a9186de2b7d92e0497024b805a7d2bee782fa7005a6b205b8178902defb25c092e4345a3,0x970bcbb7f0d7992d42b72f8be1f17c343645ad022f3c19e02d039033f3c070b385a5222eccb388b380cf2f3f3f3d30926025c40b8acf259a404be45b25032d2,0x259fe23f445f14dd1715619167b0b8a5f161b86c75168f88f8af08b225a4324844478aae88b5325e1ad82f0cbf0d6b1169fc93f1436b6ca1bf0d37116716e11c,0xd32ab68708b5b445c36720a1b5aa45a08286cb395416b788e1670b3f445add2385a452385c36b388b4bc49749712d715b24b4c8b3e1692c925167979f0dacc2,0x699588459ed2a64ba650720e1b6cb3e1644b482490088d32aec8b5344ab6ba0956cb55b5ce45a812500483975920e55b2cf85a6c22edd56d7a12e52b72e9955b,0x6dc16e87c910116ba8974916838e4920e5cc45a09241c59f1712d713e59acc70b41c59c3e25922cf9916cb88b5a645a49249059e5e7a0e59a45ae2b8974c9bb2,0x40bc88f80cf0678178100f87c3e1f16e11c0189880e1f089122477cdf0891018988089f0070044e1f0f8a84816e0b7b705b82dedefb6f7d396e0380387cb7380,0x38a91410c5405906820580ba805d402ea016a10afb9f7d85e0b7030b205bdf52640580ba805d48888eb12f625ea46203101880c407007088f805c4f8040847c,0x12f3c19e0cf2d92833f3f3d1e123b2386406744be497b9033f3cbcf64a0c7b65af822ecd660179e0380470459c2d6610104315410c54bc55040b067e78088315,0x7fe62bff315067e7e7e2a022046a48d0b15c548e2a47fe62a020c83ff98a80b400b400b400b42852bee7df53a102dc0c30816f7d49901680168016844645afa2,0x1cfcfcfcf41440cfcf067e7e7a3a24724c940cc498112f720679cc203eb9f5cc0c973125323f64c0496a92462067e7e780e011b9236238bfc966903fe62bff315,0x12fca0bc17936cb47e5e52d4e11ff62047fcb3fec388b85e5db9ff64e4c34adcb5184a18817b3e205e7fcb3febd48bf29fff29ff448475c98213002cfcf39840,0x417979e5a0e241a59e0bd7b9175416c448b4a8566628566385a0322ce16b4c8b48e4582f2fca6f8bcab188b3dc5e52c8967c88f891f023de445a1111f2abf2,0x105b82dede17db821782dededededd4992922b7bedb82dc09c4816e0b7b705b82dd12922623b245b1526264c489149225244c476c8ec9160bce6902f60045a0b2,0x80c419e064a0cf02fd201880c40420420ca497391c4b4478c80700b90971925523fa4ca096b100c4c404489122448910110112244891220313101122448aa22,0x12cf85a9e210d65e421aa588b3e1f2decc21aca08b51c4a20b7533f2dd421a59f0bc404371010d3ca403c2478099e101931325244e4768995130e2b7b7b731,0x16604c508b387f88bdd4740b753012cf2cf99fba97f15995cdd459c2ce167c2ce1670b5ba470b385eea2f103825882c822259f0f8b08acdbe6205e21bab7545db,0xa00265e4b60806262023f11011011fb47a323f11f806262026fe23f2a32b702a3205bfd6f6f6e0b705bdbdf6dc17db705b82dc1f1f0f11167c5c4b45a48a08b,0x2371a010dcc103e1f3ec108aefadedfe46248c8a17819e1018c131924545a362059e036640cf0307201880c406203101c4b64b880e01715d85ec6e8d7412562,0x11b8be08f87c3e7cb89f0f87c5bc473d5ea1b8708fc73e39f2ca2fb47a3df3e8aefa2bbe1b9f137f1cf95211f3e39f5b9c53e5a3c105285820ca4b04148128a2,0x123ea80b4647d4a911f654447d48928b2bfed04aff91f4e0447d7b111ff88fd8bf1c5c7e46647cf8e7cc688e22b2d1b112cf1b873ecff98411c1b9a360643715c,0x2712e12e3f1cf9715da58c5c62e8d7512e924ae480499812da2f57aaffad0223f1b12f88fcb2cbed1e8ec5fac5fac5fafffc4dfd62fca9495315bfccf0beb7,0x4891b7b7b7b7b7b7b7b7cfb7cfb7b7b7b7b7b7b7b73b8476cbe45c48a4916122e24584770be62a4c4c989167dff64bf67fcc2498515ffd1b042bfe830affafa2,0x145e47789a0933e2cfcfcfcfcfcfcfcfd2ed2e6804bac92c1202267e4b6cb3f3f3f3c891224489122473f3f3f3c891])) (by decide +kernel))
  have e9 : 31 = n43d9.length:=by decide +kernel
  have f10:=S n43cfg (nx:=n43x9) q9 e9 rfl
  have q10 : L n43T 10 n43d10:=(f10 n43d10 (U 512 56 [0x7f201fb607f1c4e27e6f1775b5e5f13720f07f0c31b10c70831b40c704300f07c8831b80c7037e16e605b7c16e505b7bbc07f3c1e16dd85b8c160c0583016,0x36fb3e77241fb2]) (by decide +kernel))
  exact hh5 n43B q10 (by decide +kernel)
def U0:=0x50f00880c0ceccc
theorem B0 : baseOK U0 n43R [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,6,22),(5,2,34)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n43R U0 11 :=
  hh60 (show hh23 true n43R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xca8753) n43B n43L (by decide +kernel))

def raw : Nat:=18082233394551526195
def wit : Circuit:=⟨[⟨.not,[5]⟩,⟨.and,[5,4]⟩,⟨.and,[3,0]⟩,⟨.or,[6,0]⟩,⟨.and,[8,5]⟩,⟨.and,[4,2]⟩,⟨.or,[11,10]⟩,⟨.and,[9,1]⟩,⟨.or,[13,7]⟩,⟨.and,[8,2]⟩,⟨.or,[15,14]⟩,⟨.not,[16]⟩,⟨.or,[17,12]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=2) (p2:=34) (p3:=35)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128307__k13

theorem PEqualNP.Outside.V_meta_128307__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082233394551526195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082233394551526195 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128307__k13.upper, PEqualNP.Outside.V_meta_128307__k13.lower⟩
