import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128316__k13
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
def hh4 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,hh4 u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ hh4 u bank a ∧
      hh4 u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : hh4 u bank a) (hb : hh4 u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : hh4 u bank a)
      (hb : hh4 u bank b),motive p bank h →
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
theorem hh13 {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : hh4 u bank a) : hh4 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (hh18 h))
  · exact Or.inl h
theorem hh51 {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem hh53 {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : hh4 u bank a) (hb : hh4 u bank b) : hh4 u bank (combine op a b):=by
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
theorem hhc {R u} {bank v} (w : Wire R) (h : hh4 u bank v) : hh4 u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem hh75 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : hh4 u bank a) (hb : hh4 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh4 u next (combine op a b) ∧
      (∀ v,hh4 u bank v → hh4 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem hh52 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : hh4 u bank a) (hb : hh4 u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ hh4 u bank x ∧ hh4 u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases hh8 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,hh13 hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,hh13 hu ha,hb,cost_inv a,rfl⟩
theorem hh6e {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : hh4 u bank a) (hb : hh4 u bank b) :
    ∃ q next,Reach u roots q next ∧ hh4 u next (comb d a b) ∧
      (∀ v,hh4 u bank v → hh4 u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=hh52 hd ha hb
  rw [e,← cx,← cy]
  exact hh75 roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem hh41 {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ hh4 u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem hh1d {u} {bank : List (Wire Row)} {a} (h : hh4 u bank a) :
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
    (h : Reach u (roots.map observe) p bank) (hit : hh4 u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → hh4 u bank (observe T) → L ≤ p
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
theorem hh3 {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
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
    (hl : ∀ q bs,Reach u roots q bs → hh4 u bs (hh5 rows goal) → L ≤ q) :
    L + mass (ws.map (hh5 rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=hh41 nc (hh61 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def hh23 (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,hh4 u (roots.map observe) (hh5 f (observe a))) ∧
    ¬Constant (hh5 f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → hh4 u bank (hh5 f (observe (W T))) → s.2.1 ≤ p) ∧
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
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,hh4 u bank (RF f v)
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
    (h : av u d P v = true) : hh4 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := hh13 hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : hh4 u bank (RF f a)) (hb : hh4 u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ hh4 u next (RF f (nb o a b)) ∧ ∀ v,hh4 u bank v → hh4 u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,hh31]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=hh52 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>hhc _ (hP v hv),?_,fun v hv=>hhc _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : hh4 u bank (RF f (P.getD i 0)):=by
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
    hh4 u bank (RF f v):=by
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
      (∀ v ∈ l,hh4 u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ∀ p bank,Reach u (roots.map observe) p bank → hh4 u bank (hh5 f (observe (W T))) → c.2.1 ≤ p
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ hh4 u bank' (RF f (nb o a b)) ∧
        (∀ v,hh4 u bank v → hh4 u bank' v) ∧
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
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),hh4 u bank' v:=by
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
  have hs : ∀ a ∈ rootsW R,hh4 true ((rootsW R').map observe) (hh5 f (observe a)):=by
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
      have av : hh4 true ((rootsW R').map observe) (observe (W (xN j))) :=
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
      change hh4 true bank (inv (observe (W G))) at ha
      have hh:=hh13 rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem hh60 {R T d k vs fl} (h : hh23 true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,hh4 true dst (hh5 f a)) {a}
      (ha : hh4 true src a) : hh4 true dst (hh5 f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=hh13 rfl (h (inv a) h1)
      change hh4 true dst (inv (inv (hh5 f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,hh4 true dst (hh5 f a):=by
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
def Wd : Index Nat:=(IB 174 (IB 87 (IB 43 (IB 21 (IB 10 (IB 5 (IL [0xff003300,0xff00ff00,0xa0a00000a0a,0xc0c00000c0c,0xf00ff00ff00]) (IL [0xaaaa0000aaaa,0xbbaa0000bbaa,0xcc00ff00ff00,0xcccc0000cccc,0xccccff00ffcc])) (IB 5 (IL [0xf0f00000f0f0,0xff000000ff00,0xff880000ff88,0xffaa0000ffaa,0xffcc0000ffcc]) (IL [0xfff00000fff0,0xffff00000000,0x22002200220022,0x30003000300030,0x32003200320032,0xa200a200a200a2]))) (IB 11 (IB 5 (IL [0xaa00aa00aa00aa,0xaa88aa00aa88aa,0xae00ae00ae00ae,0xcc00cc00cc00cc,0xcccccc00cccccc]) (IL [0xec00ec00ec00ec,0xee00ee00ee00ee,0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000])) (IB 5 (IL [0xff000a00ff000a,0xff003300000000,0xff00aa00ff00aa,0xff00f000ff00f0,0xff00ff00000000]) (IL [0xffccff00000000,0xffccff0000cccc,0x202020202020202,0x222022202220222,0x2a202a202a202a2,0x300030003000300])))) (IB 22 (IB 11 (IB 5 (IL [0x30c030c030c030c,0x808080808080808,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c]) (IL [0xc4c0c4c0c4c0c4c,0xc8c0c8c0c8c0c8c,0xcae0cae0cae0cae,0xccc0ccc0ccc0ccc,0xe0e0e0e0e0e0e0e,0xeee0eee0eee0eee])) (IB 5 (IL [0xf000f000f000f00,0xf000f00ff00ff00,0xf000f0c0f000f0c,0xf080f080f080f08,0xf0a0b0a0f0a0b0a]) (IL [0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f00000f0f0000,0xf0f030300000000,0xf0f0a0a0f0f0a0a]))) (IB 11 (IB 5 (IL [0xf0f0b0b0a0a0a0a,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0fcfcf00000000,0xf0fcfcf0000cccc]) (IL [0xf2a0f2a0f2a0f2a,0xf2e0f2e0f2e0f2e,0xf3c0f3c0f3c0f3c,0xf4c0f4c0f4c0f4c,0xfff0fff00000000,0x2222222222222222])) (IB 5 (IL [0x22aa22aa22aa22aa,0x22ee22ee22ee22ee,0x22f222f222f222f2,0x2a2a2a2a2a2a2a2a,0x2e2e2e2e2e2e2e2e]) (IL [0x2f222f222f222f22,0x3030303030303030,0x3032303230323032,0x30b030b030b030b0,0x30ba30ba30ba30ba,0x30c030c030c030c0]))))) (IB 43 (IB 21 (IB 10 (IB 5 (IL [0x30f030f030f030f0,0x30fc30fc30fc30fc,0x3232323232323232,0x32fa32fa32fa32fa,0x3300330033003300]) (IL [0x33003300ff00ff00,0x3320332033203320,0x3322332233223322,0x3330333033303330,0x3333000033330000])) (IB 5 (IL [0x33a233a233a233a2,0x33cc33cc33cc33cc,0x33ff33ff00000000,0x3c3c3c3c3c3c3c3c,0x3f0c3f0c3f0c3f0c]) (IL [0x3f2a3f2a3f2a3f2a,0x3f3f3f3f00000000,0x4444444444444444,0x44cc44cc44cc44cc,0x44f444f444f444f4,0x4c4c4c4c4c4c4c4c]))) (IB 11 (IB 5 (IL [0x4f444f444f444f44,0x5050505050505050,0x5444544454445444,0x5454545454545454,0x54fc54fc54fc54fc]) (IL [0x5500550055005500,0x5500dd005500dd00,0x5544554455445544,0x5550555055505550,0x5554555455545554,0x5555000055550000])) (IB 5 (IL [0x5555dddd00000000,0x5566556655665566,0x5d0c5d0c5d0c5d0c,0x5f005f0000000000,0x5f005f005f005f00]) (IL [0x5f4c5f4c5f4c5f4c,0x5f5f5f5f00000000,0x7474747474747474,0x7530753075307530,0x7744774477447744,0x7770777077707770])))) (IB 22 (IB 11 (IB 5 (IL [0x7777777700000000,0x8080808080808080,0x8888888888888888,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc]) (IL [0x88f888f888f888f8,0x8a8a8a8a8a8a8a8a,0x8f888f888f888f88,0xa000a000ff00ff00,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaaaaaaa])) (IB 5 (IL [0xa0a2a0a2a0a2a0a2,0xa0eca0eca0eca0ec,0xa0ffa0ff00000000,0xa222a222a222a222,0xa888a888a888a888]) (IL [0xa8a8a8a8a8a8a8a8,0xa8fca8fca8fca8fc,0xaa00aa00aa00aa00,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0]))) (IB 11 (IB 5 (IL [0xaaaa2222aaaa2222,0xaaaaaaaa00000000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffaabbaa,0xaaaaeeeeaaaaeeee]) (IL [0xaaeeaaeeaaeeaaee,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae,0xaeeeaeeeaeeeaeee,0xafaaafaaafaaafaa,0xafaeafaeafaeafae])) (IB 5 (IL [0xafafafafaaaaaaaa,0xb0b0b0b0b0b0b0b0,0xb3a0b3a0b3a0b3a0,0xba30ba30ba30ba30,0xbb00bb00bb00bb00]) (IL [0xbb88bb88bb88bb88,0xbbaabbaabbaabbaa,0xbbb0bbb0bbb0bbb0,0xbcbcbcbcbcbcbcbc,0xc0c0c0c0c0c0c0c0,0xc0c4c0c4c0c4c0c4])))))) (IB 87 (IB 43 (IB 21 (IB 10 (IB 5 (IL [0xc0c8c0c8c0c8c0c8,0xc0ccc0ccc0ccc0cc,0xc0eac0eac0eac0ea,0xc8c8c8c8c8c8c8c8,0xc8fac8fac8fac8fa]) (IL [0xcc00cc0000000000,0xcc00cc00cc00cc00,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0xcc88cc88cc88cc88])) (IB 5 (IL [0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000,0xcccccccc00000000,0xcccccccccccccccc,0xcceecceecceeccee]) (IL [0xccfcccfcccfcccfc,0xccfeccfeccfeccfe,0xcf8acf8acf8acf8a,0xcfc0cfc0cfc0cfc0,0xcfcccfcccfcccfcc,0xcfcecfcecfcecfce]))) (IB 11 (IB 5 (IL [0xd0d0d0d0d0d0d0d0,0xd5c0d5c0d5c0d5c0,0xddccddccddccddcc,0xddd0ddd0ddd0ddd0,0xddddccccddddcccc]) (IL [0xe0eee0eee0eee0ee,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0,0xecececececececec,0xee0eee0eee0eee0e])) (IB 5 (IL [0xee22ee22ee22ee22,0xeeaaeeaaeeaaeeaa,0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeeeeeeeeeeeeeee]) (IL [0xf000f00000000000,0xf000f000f000f000,0xf000f000ff00ff00,0xf030f030f030f030,0xf050f050f050f050,0xf080f080f080f080])))) (IB 22 (IB 11 (IB 5 (IL [0xf0a0b0a0ffaabbaa,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xf0c4f0c4f0c4f0c4,0xf0d0f0d0f0d0f0d0]) (IL [0xf0f03030f0f03030,0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xf0f0fcfcf0f0fcfc,0xf0f0fffff0f0f0f0,0xf0faf0faf0faf0fa])) (IB 5 (IL [0xf0fcf0fcf0fcf0fc,0xf0fff0fff0f0f0f0,0xf222f222f222f222,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300]) (IL [0xf3a2f3a2f3a2f3a2,0xf3c0f3c0f3c0f3c0,0xf3f3f3f300000000,0xf400f400f400f400,0xf444f444f444f444,0xf4f4f4f4f4f4f4f4]))) (IB 11 (IB 5 (IL [0xf500f500f500f500,0xf5f0f5f0f5f0f5f0,0xf5f5f0f0f5f5f0f0,0xf888f888f888f888,0xf8f8f8f8f8f8f8f8]) (IL [0xfa00fa00fa00fa00,0xfa32fa32fa32fa32,0xfac8fac8fac8fac8,0xfaeafaeafaeafaea,0xfafafafafafafafa,0xfc00fc00fc00fc00])) (IB 5 (IL [0xfc0cfc0cfc0cfc0c,0xfc30fc30fc30fc30,0xfc54fc54fc54fc54,0xfca8fca8fca8fca8,0xfcccfcccfcccfccc]) (IL [0xfcdcfcdcfcdcfcdc,0xfcecfcecfcecfcec,0xfcf0fcf0fcf0fcf0,0xfcf4fcf4fcf4fcf4,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfcfcfc]))))) (IB 43 (IB 21 (IB 10 (IB 5 (IL [0xfeaafeaafeaafeaa,0xfeaefeaefeaefeae,0xfeeefeeefeeefeee,0xfefefefefefefefe,0xff000000ff000000]) (IL [0xff000000ff00ff00,0xff00330000000000,0xff003300ff003300,0xff005500ff005500,0xff00ff0000000000])) (IB 5 (IL [0xff00ff00ff00ff00,0xff00ff0aff00ff0a,0xff00ffccff00ffcc,0xff00fff0ff00fff0,0xff0aff0aff0aff0a]) (IL [0xff0cff0cff0cff0c,0xff0eff0eff0eff0e,0xff0f3f0fff003300,0xff0fff0fff00ff00,0xff22ff22ff22ff22,0xff30ff30ff30ff30]))) (IB 11 (IB 5 (IL [0xff32ff32ff32ff32,0xff33ff3300000000,0xff44ff44ff44ff44,0xff4cff4cff4cff4c,0xff50ff50ff50ff50]) (IL [0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffa2ffa2ffa2ffa2,0xffaa0000ffaa0000,0xffaa3322ffaa3322,0xffaab0a0ffaab0a0])) (IB 5 (IL [0xffaabbaaffaabbaa,0xffaaffaaffaaffaa,0xffaeffaeffaeffae,0xffc0ffc0ffc0ffc0,0xffc4ffc4ffc4ffc4]) (IL [0xffc8ffc8ffc8ffc8,0xffccff00ffccff00,0xffccffccffccffcc,0xffecffecffecffec,0xffeeffeeffeeffee,0xfff0f0f0fff0f0f0])))) (IB 22 (IB 11 (IB 5 (IL [0xfff0f3f0fff0f3f0,0xfff0fff000000000,0xfff0fff0fff0fff0,0xfffaf0f0fffaf0f0,0xfffafffafffafffa]) (IL [0xfffcfffcfffcfffc,0xffff000000000000,0xffff0000ffff0000,0xffff00ccffff00cc,0xffff00ff00000000,0xffff00ffffff0000])) (IB 5 (IL [0xffff0a0affff0a0a,0xffff0c0cffff0c0c,0xffff0f0f00000000,0xffff0f0fffff0000,0xffff333300000000]) (IL [0xffff5500ffff5500,0xffff8888ffff8888,0xffffa0a0ffffa0a0,0xffffaaaaffffaaaa,0xffffbbbbaaaaaaaa,0xffffc0c0ffffc0c0]))) (IB 11 (IB 5 (IL [0xffffcc00ffffcc00,0xffffccccffff0000,0xffffccccffffcccc,0xfffff0f000000000,0xfffff0f000ffc0f0]) (IL [0xfffff0f0f0f0f0f0,0xfffff0f0ff003000,0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xfffff3f3f0f0f0f0,0xfffffcfc0000cccc])) (IB 5 (IL [0xffffff0000000000,0xffffff00ffff0000,0xffffff00ffffff00,0xffffff0affffff0a,0xffffff33ff00ff00]) (IL [0xffffff88ffffff88,0xfffffff0fffffff0,0xffffffff00000000,0xffffffff0000cccc,0xffffffffff003300,0xffffffffff00ff00])))))))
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
def n0w : Code:=(J (J (V 154) (J (J (V 210) (V 349)) (V 348))) (J (V 224) (J (J (V 364) (J (V 82) (V 104))) (J (J (V 164) (V 172)) (J (V 187) (V 202))))))
def n0d1:=F Wd 348 (Y n0w 364 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 348 (Y n0w 364 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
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
  exact hh3 n0B q3 (by decide +kernel)
def n1T:=0x2e2e2e2e2e2e2e2e
def n1R : List Nat:=[0,1,2]
def n1E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n1B : Bp n1T n1R n1E:=by decide +kernel
def n1Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : hh0 n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 4 4 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1d2:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 3:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact hh3 n1B q2 (by decide +kernel)
def n2T:=0x606060606060606
def n2R : List Nat:=[0,1,2]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 2 6 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (J (V 364) (V 45)) (J (V 154) (V 187))) (J (J (V 260) (V 348)) (J (J (V 47) (V 248)) (V 224))))
def n2d1:=F Wd 348 (Y n2w 364 512 [0x26e9c])
def n2x1:=(B n2d1)
def n2d2:=F Wd 348 (Y n2w 364 512 [0x27abf4])
def n2x2:=(B n2d2)
def n2d3:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f1:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 0) rfl rfl
  have q1 : L n2T 1 n2d1:=(f1 n2d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n2d1.length:=by decide +kernel
  have f2:=S n2cfg (nx:=n2x1) q1 e1 rfl
  have q2 : L n2T 2 n2d2:=(f2 n2d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n2d2.length:=by decide +kernel
  have f3:=S n2cfg (nx:=n2x2) q2 e2 rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh3 n2B q3 (by decide +kernel)
def n3T:=0x2e002e002e002e
def n3R : List Nat:=[0,1,2,3]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 4 12 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n3d3:=F Wd 348 (Y n3w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n3B q3 (by decide +kernel)
def n4T:=0x3ce03ce03ce03ce
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zNil)))
def n4C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 4 7 9 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n4d4:=F Wd 348 (Y n4w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh3 n4B q4 (by decide +kernel)
def n5T:=0x1a001a001a001a
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6402) n2B n2L (by decide +kernel)) (zNil))
def n5C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 5 3 13 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n5d4:=F Wd 348 (Y n5w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh3 n5B q4 (by decide +kernel)
def n6T:=0x1e1e1e1e1e1e1e1e
def n6R : List Nat:=[0,1,2]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 0 4 4 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=(J (J (V 210) (J (V 154) (V 187))) (J (J (V 348) (J (V 75) (V 364))) (V 224)))
def n6d1:=F Wd 348 ((U 256 64 [0xe0d2]).take 2)
def n6x1:=(B n6d1)
def n6d2:=F Wd 348 (Y n6w 364 512 [0x70e23e5])
def n6x2:=(B n6d2)
def n6d3:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1 : L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2 : L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh3 n6B q3 (by decide +kernel)
def n7T:=0x676067606760676
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n2B n2L (by decide +kernel)) (zNil))))))))
def n7C:=(BC (C 65536 8 4194304 23 [0x40000280000800003000004401148000000000180000]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 8 7 9 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 224) (V 271)) (J (J (V 154) (V 187)) (J (J (V 210) (V 248)) (J (V 350) (V 364)))))
def n7d4:=F Wd 348 (Y n7w 364 512 [0x6b1e0e9])
def n7x4:=(B n7d4)
def n7d5:=F Wd 348 (Y n7w 364 512 [0x629])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4 : 2 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5:=(f5 n7d5 (U 16 128 [0x70020262b2010151912181]) (by decide +kernel))
  exact hh3 n7B q5 (by decide +kernel)
def n8T:=0x2ee02ee02ee02ee
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 7 9 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n8d3:=F Wd 348 (Y n8w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n8B q3 (by decide +kernel)
def n9T:=0x246024602460246
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 5 4 12 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n9d4:=F Wd 348 (Y n9w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh3 n9B q4 (by decide +kernel)
def n10T:=0x1aa01aa01aa01aa
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n10C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 5 11 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n10d4:=F Wd 348 (Y n10w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh3 n10B q4 (by decide +kernel)
def n11T:=0x256025602560256
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 3 5 11 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n11d4:=F Wd 348 (Y n11w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh3 n11B q4 (by decide +kernel)
def n12T:=0x25e025e025e025e
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil))))))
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
def n12w : Code:=(J (J (V 271) (J (V 187) (V 260))) (J (J (J (V 45) (V 348)) (J (J (V 30) (V 248)) (J (V 349) (V 364)))) (J (V 154) (V 224))))
def n12d3:=F Wd 348 (Y n12w 364 512 [0x4cc67765])
def n12x3:=(B n12d3)
def n12d4:=F Wd 348 (Y n12w 364 512 [0x137695e9c9d31])
def n12x4:=(B n12d4)
def n12d5:=F Wd 348 (Y n12w 364 512 [0x9d3])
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
  exact hh3 n12B q5 (by decide +kernel)
def n13T:=0x7707200077072
def n13R : List Nat:=[0,1,2,3,4]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,0,16)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xaaaaaaaa,4,[3,2,4,1],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,3,4,0],false),(0xf0f0f0f,4,[4,0,1,3],false),(0xff00ff,6,[2,4,0,1],false),(0xffff,4,[1,0,3,2],false),(0x22222222,3,[3,2,4],false),(0xa5a5a5a5,5,[0,4,1,3],false)]
def n13z1 : List SliceD:=[(0xaaaa5555,5,[2,1,3,0],false),(0xcc00cc,4,[2,4,0],false),(0xf000f,3,[4,0,1],false),(0xff,3,[2,0,1],false)]
def n13Z : List SliceD:=(n13z0 ++ n13z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (zAppend (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x63481) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64218) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40286) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6935) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x48262) n9B n9L (by decide +kernel)) (zNil))))))))) (show hh0 n13R n13T n13z1 from zCons (mkMap (m:=0x86248) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x40216) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x20064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x264) n1B n1L (by decide +kernel)) (zNil))))))
def n13C:=(BC (C 65536 13 8388608 22 [0x58000042004280000200000280000900001400001c0000100000100000c00000c0000000000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,4,5,6,12,13,14,16,17,18],[0,2,3,7,8,9,10,11,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 13 10 22 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n13d6:=F Wd 348 (Y n13w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 7:=by
  have f6:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 5) rfl rfl
  have q6 : L n13T 6 n13d6:=(f6 n13d6 (U 16 128 [0x86c881b1761a61824862421241090807060501042032]) (by decide +kernel))
  exact hh3 n13B q6 (by decide +kernel)
def n14T:=0x2ce02ce02ce02ce
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zNil))
def n14C:=(BC (C 65536 1 2 512 [0x0]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 6 10 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n14d3:=F Wd 348 (Y n14w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n14B q3 (by decide +kernel)
def n15T:=0x2de02de02de02de
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zNil)))))
def n15C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 4 7 9 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (V 224) (V 271)) (J (J (V 45) (V 364)) (J (V 154) (V 187))))
def n15d4:=F Wd 348 (Y n15w 364 512 [0x31d9])
def n15x4:=(B n15d4)
def n15d5:=F Wd 348 (Y n15w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh3 n15B q5 (by decide +kernel)
def n16T:=0x24e024e024e024e
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x624) n1B n1L (by decide +kernel)) (zNil)))
def n16C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 2 5 11 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=(J (J (V 187) (V 224)) (J (J (V 24) (V 271)) (J (V 364) (V 154))))
def n16d3:=F Wd 348 ((U 256 64 [0xe0bb9a18]).take 4)
def n16x3:=(B n16d3)
def n16d4:=F Wd 348 (Y n16w 364 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh3 n16B q4 (by decide +kernel)
def n17T:=0xaee0aee0aee0aee
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  zNil
def n17C:=(BC [])
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 0 8 8 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n17d3:=F Wd 348 (Y n17w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n17B q3 (by decide +kernel)
def n18T:=0x1818181818181818
def n18R : List Nat:=[0,1,2]
def n18E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 0 2 6 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18w : Code:=(J (J (V 224) (J (J (J (V 248) (V 350)) (J (V 364) (V 45))) (J (J (V 132) (V 210)) (J (V 349) (J (V 75) (V 79)))))) (J (J (J (J (J (V 82) (V 89)) (J (V 109) (V 139))) (J (J (V 146) (V 164)) (J (V 204) (V 231)))) (V 154)) (J (V 348) (V 187))))
def n18d2:=F Wd 348 (Y n18w 364 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n18x2:=(B n18d2)
def n18d3:=F Wd 348 (Y n18w 364 512 [0x11122deb3dc59e999e82cf5e67ba])
def n18x3:=(B n18d3)
def n18d4:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5:=by
  have f2:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 1) rfl rfl
  have q2 : L n18T 2 n18d2:=(f2 n18d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n18d2.length:=by decide +kernel
  have f3:=S n18cfg (nx:=n18x2) q2 e2 rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n18d3.length:=by decide +kernel
  have f4:=S n18cfg (nx:=n18x3) q3 e3 rfl
  have q4 : L n18T 4 n18d4:=(f4 n18d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh3 n18B q4 (by decide +kernel)
def n19T:=0x3ca03ca03ca03ca
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[3,0,1],true)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n0B n0L (by decide +kernel)) (zNil)))))))
def n19C:=(BC (C 65536 10 4194304 23 [0x401141004204010680000040086000000000018000040000080000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 10 6 10 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n19d5:=F Wd 348 (Y n19w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6:=by
  have f5:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 4) rfl rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact hh3 n19B q5 (by decide +kernel)
def n20T:=0xef0ae000ef0ae
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,5,21)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0x22222222,3,[3,2,4],false),(0x33333333,5,[2,3,4,0],false),(0xcccccccc,5,[0,2,4,3],false),(0xff00ff,4,[0,1,4,2],false),(0xffff,5,[1,3,0,2],true),(0x88888888,3,[3,2,4],false),(0x3333,3,[0,3,2],true)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x84370) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x65209) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x68512) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x4836) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4603) n1B n1L (by decide +kernel)) (zNil)))))))))
def n20C:=(BC (C 65536 12 4194304 23 [0x44010990046a00001000006000029004500000010062e000030000080000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,2,3,5,7,12,13,14,15,17,18,19],[0,4,6,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 12 12 20 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 187) (J (V 154) (V 224))) (J (J (J (V 294) (V 306)) (V 271)) (J (J (J (V 28) (V 349)) (V 311)) (J (V 348) (J (J (V 15) (V 364)) (V 10))))))
def n20d3:=F Wd 348 ((U 512 56 [0x99499760a]).take 4)
def n20x3:=(B n20d3)
def n20d4:=F Wd 348 (Y n20w 364 512 [0x6e470f708f71b89cd14e887f])
def n20x4:=(B n20d4)
def n20d5:=F Wd 348 (Y n20w 364 512 [0xd8dc3dcdc27bb8437b85f])
def n20x5:=(B n20d5)
def n20d6:=F Wd 348 (Y n20w 364 512 [0xddc2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 7:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 16 128 [0xccc]) (by decide +kernel))
  have e4 : 5 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 32 102 [0x2e306000042013c6d00a0c0098d5a96a2388418d6a]) (by decide +kernel))
  have e5 : 4 = n20d5.length:=by decide +kernel
  have f6:=S n20cfg (nx:=n20x5) q5 e5 rfl
  have q6 : L n20T 6 n20d6:=(f6 n20d6 (U 16 128 [0x31913c99931de120201807212807200503155f010505500500]) (by decide +kernel))
  exact hh3 n20B q6 (by decide +kernel)
def n21T:=0x2fe02fe02fe02fe
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n21C:=(BC (C 65536 1 2 512 [0x0]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 1 8 8 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n21d3:=F Wd 348 (Y n21w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 4:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n21B q3 (by decide +kernel)
def n22T:=0x3e003e003e003e
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n2B n2L (by decide +kernel)) (zNil))
def n22C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 5 5 11 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n22d4:=F Wd 348 (Y n22w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh3 n22B q4 (by decide +kernel)
def n23T:=0x1616161616161616
def n23R : List Nat:=[0,1,2]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  zNil
def n23C:=(BC [])
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 0 3 5 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23w : Code:=(J (J (J (J (J (V 243) (J (V 44) (V 100))) (J (J (V 146) (V 204)) (J (V 351) (J (V 39) (V 52))))) (J (J (J (J (V 75) (V 109)) (J (V 131) (V 136))) (J (J (V 139) (V 159)) (J (V 171) (V 195)))) (V 350))) (J (V 154) (V 348))) (J (J (J (J (V 248) (J (J (V 264) (V 364)) (V 45))) (V 349)) (V 187)) (J (J (J (J (V 79) (V 132)) (V 260)) (J (J (V 172) (V 202)) (V 210))) (V 224))))
def n23d1:=F Wd 348 (Y n23w 364 512 [0xcebcd16c03])
def n23x1:=(B n23d1)
def n23d2:=F Wd 348 (Y n23w 364 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n23x2:=(B n23d2)
def n23d3:=F Wd 348 (Y n23w 364 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n23x3:=(B n23d3)
def n23d4:=F Wd 348 (Y n23w 364 512 [0x7eeadea8f7ab1])
def n23x4:=(B n23d4)
def n23d5:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6:=by
  have f1:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 0) rfl rfl
  have q1 : L n23T 1 n23d1:=(f1 n23d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n23d1.length:=by decide +kernel
  have f2:=S n23cfg (nx:=n23x1) q1 e1 rfl
  have q2 : L n23T 2 n23d2:=(f2 n23d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5:=(f5 n23d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh3 n23B q5 (by decide +kernel)
def n24T:=0x35a035a035a035a
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n23B n23L (by decide +kernel)) (zNil))))))
def n24C:=(BC (C 65536 7 4194304 23 [0x210047840114800008401040000040000180000]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 7 6 10 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n24d5:=F Wd 348 (Y n24w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 8 170 [0x30a092611092124d2090249]) (by decide +kernel))
  exact hh3 n24B q5 (by decide +kernel)
def n25T:=0x8e8e8e8e8e8e8e8e
def n25R : List Nat:=[0,1,2]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  zNil
def n25C:=(BC [])
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 0 4 4 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d3:=F Wd 348 ((U 256 64 [0xe0bb9a]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 4:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n25B q3 (by decide +kernel)
def n26T:=0x36e036e036e036e
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false)]
def n26z1 : List SliceD:=[(0xc3c3,4,[0,3,1],false)]
def n26Z : List SliceD:=(n26z0 ++ n26z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (zAppend (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n26R n26T n26z1 from zCons (mkMap (m:=0x4662) n6B n6L (by decide +kernel)) (zNil)))
def n26C:=(IC 32 (IC 16 (BC (C 65536 16 4194304 23 [0x4011c1004464011610046840117000006000019002384010a10041640086800008000000000040000080000])) (BC (C 65536 16 8388608 22 [0x72008ee98d15c8022b90042800000a401100801181002132008ce40089d3491290047720042098511c0000310041]))) (IC 16 (BC (C 65536 16 8388608 22 [0x34d246e91505d32a1b9004354d444a9891e08010b90046748244a40089122a0ba6542520040e40105880213a6147])) (BC (C 65536 8 8388608 22 [0x74ca80698519d3022b9004472008104008912321224145]))))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 56 7 9 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (J (J (J (V 352) (J (J (V 172) (V 188)) (J (J (V 28) (V 180)) (J (V 280) (V 287))))) (V 350)) (J (J (J (J (J (J (V 27) (V 30)) (J (V 50) (V 107))) (J (J (V 115) (V 181)) (J (V 204) (V 215)))) (J (J (J (V 233) (V 238)) (J (V 258) (V 276))) (V 353))) (V 351)) (V 348))) (J (V 187) (J (J (J (J (J (V 47) (V 82)) (J (V 296) (V 60))) (J (V 306) (J (V 75) (V 94)))) (J (J (J (V 104) (J (V 21) (V 54))) (J (J (V 98) (V 133)) (J (V 148) (V 169)))) (J (J (J (V 184) (V 189)) (V 91)) (J (V 139) (V 281))))) (V 154)))) (J (J (V 224) (J (V 364) (J (V 300) (J (J (J (V 218) (V 254)) (J (J (V 113) (V 248)) (V 132))) (V 260))))) (J (J (V 349) (J (V 294) (J (J (V 210) (V 219)) (J (J (V 182) (J (V 24) (V 59))) (J (J (V 95) (V 183)) (J (V 212) (V 288))))))) (V 271))))
def n26h : Code:=(J (J (J (V 1) (V 3)) (V 56)) (J (J (J (J (J (J (V 20) (J (J (J (V 31) (V 41)) (J (V 44) (J (V 42) (V 45)))) (J (J (J (V 51) (V 52)) (J (V 53) (V 55))) (V 29)))) (V 8)) (V 6)) (J (V 7) (J (V 11) (J (V 26) (J (V 35) (J (J (J (J (V 23) (V 33)) (J (V 39) (V 43))) (J (J (V 46) (V 48)) (V 16))) (V 18))))))) (J (V 9) (J (J (V 10) (J (J (J (V 38) (V 13)) (V 12)) (J (J (V 34) (V 37)) (J (J (J (V 19) (V 22)) (J (V 30) (V 40))) (V 27))))) (J (V 5) (J (J (J (V 28) (J (J (V 47) (V 50)) (V 49))) (J (V 14) (V 15))) (J (J (V 17) (V 24)) (J (V 25) (J (J (J (V 54) (V 36)) (V 21)) (V 32))))))))) (J (V 0) (J (V 2) (V 4)))))
def n26d2:=F Wd 348 ((U 512 56 [0x499b6b6ae43cbc49ae368bc1a]).take 11)
def n26x2:=(B n26d2)
def n26d3_0:=F Wd 348 (Y n26w 364 512 [0x4f66776d8d7631a76cb013166163a834b9c484d76d1f1de63e5086bf4c1778dea43f631edd038d2985db82bf547ec63db3b35ac63ea4827b83cd0b1a16ed7696,0x1cf41151717d12573ae242e75c475c5f4465c6c8551ae2b6364a5688cb5bbc6f284ce680c57398e3bcc305c5c5615ae77d2a14ae2c75195d68267ee9e0519e,0x56fc526bedc558d591b63564ef1652c173db4a25c6fefd3709d86bed49fb740dc2da3f6cefb3d8aab6728f0b96d715b394615c6f8f0051d3e709cd8b8ac565])
def n26d3_1:=F Wd 348 (Y n26w 364 512 [0xb7890e232fd3f0657d2a])
def n26d3:=(n26d3_0 ++ n26d3_1)
def n26x3:=(I 64 (B n26d3_0) (B n26d3_1))
def n26d4_0:=F Wd 348 (Y n26w 364 512 [0x27d6ecf94843e50c54dbcc2cd3f11031f2a087fda2ca303e5010ffa639a10980d02ca8e4ee39065da5b349ca0a2e72b826b9d76304973db5c7ca221f5d8c115,0x4f95443e52c54f94b053e52b94f9a11fda771ad1654727640fd8d3db5c7ca3d9f2b98f945953e51554fa8e8eca8a7ca29a9f342137a2ca8e4ee18da0ea3aec6,0x3ed446047141ec0d27a2fda77fad3bf14c341edc26fc48e66c8f94363e55ecdbcc75223b])
def n26d4_1:=F Wd 348 (Y n26w 364 512 [0x1f69df6a63962473368e684341edae3fef3b1f3c7b35f31cf7319eb6663683aec635f51d76ecd7c831aca8fef182ef394175c6ff49b79a07d491e490980d59496,0x55581b3ce9e142e2e8be51b40b2b8cae2e995d6d04c5ff51b7fb0e0571afadd98626034ae3e53b1f2b74caeb632bb2c04ce57069717fd26d5985f1d46be6f66d,0x795c355ce4dc72a05e3e7920a7cf330cd73947cae4262f985f1d4305c6af935f1d47caeb1b7db8e5a0b1cb1578f9])
def n26d4_2:=F Wd 348 (Y n26w 364 512 [0x5a05fa7b74e6d4355871f5c96536f48d53ebb74fae221f5c2c7d73363635745c4d7c2fb0951afa56a9afa206deb8d7d436ef3c3ae1cae7815c7cda763ebb0996,0x18e59ea8f95d63e68472770d361c7caab43672b8a2b9cae282e72b89cb9cae26ae7f4a3e54313173ce98f015a7b6b8fae2bab3637ae1eae340be8dbd2894e5ca0,0x7937c7cf0b1ef1abe4fd391d47cabd9b79e3e53b1f2b779b395c5d5ce527d4fc929fb07b01c0ae3e4deedb672b8b4b9cae2c2e736b8aeb9cae2aae265f])
def n26d4_3:=F Wd 348 (Y n26w 364 512 [0x13e2e72b8f2b9edae2262315c5dce571c173ce9e372e72b8d8b8be51b79ec2672b8d4b9fd3c695cf3a63db5c2d8be51f2b8ccb9cae32ae3405715b17ca36f3c7b,0x4ae49ae79d3c915ce57239717fd46dfec760aae76ce572257395c875cfe9e432e7f4a3e510ab67f49b3f3a63db5dbb9cae40ae72b900b9cae3fae72b8fcb9cae,0x18e4d8d8dbcdecdbc9d9b79a21b49b86db5607ca5929f2960a6dfec7f4dc73423b055103e52a94f94a853e52994f94a553e52797b25cbca3f6d725973d8ae6b67,0x79632c72c458ec058e57eb1caf951b79])
def n26d4_4:=F Wd 348 (Y n26w 364 512 [0x1efc5a77dad3bd969deab4ef25a776ad3ba969c494ee6530dedd589aa825ca06817edc7876c2c3817dc780ad3db371cb45639672c72cd58e596b1cb25639642ae,0xcec37ba949b7fb0df3b6cfce9367fd2d0536f2c43fe962a9b799b1b79a068c0fdff63be961be4908cba37f744de146fb51ae1496a8254a08ea8234be9dfab4,0xaf96129af95fa9af99b1af98e7894162f9436c6af9bde2f98e6823bc5f2a898be52b5717fd4433fa51f28875b1bca512e37949f5cf075])
def n26d4_5:=F Wd 348 (Y n26w 364 512 [0x5abfe9c4cda232e119745f8517ed45b8524ea05e93c2fc01617dfab0b0712136817ed9b57e17fd85f8028e9fec1e1c9b3fe967a9af9622])
def n26d4:=((n26d4_0 ++ (n26d4_1 ++ n26d4_2)) ++ (n26d4_3 ++ (n26d4_4 ++ n26d4_5)))
def n26x4:=(I 192 (I 64 (B n26d4_0) (I 64 (B n26d4_1) (B n26d4_2))) (I 64 (B n26d4_3) (I 64 (B n26d4_4) (B n26d4_5))))
def n26d5_0:=F Wd 348 (Y n26w 364 512 [0x5301a0583d3fb4f5da771a98e7891c9b8e6823e51d9f2881a6c8de0fe951ca21c7ca163e5472ba18f951cae063e5472b8c0f951cae5da5b1bcae092e3795c115,0x1edd3e570b1f2b998c3395c04c5f28ffa61a04d91b9179383fa0f5d077229a72d65a726d47293abc7cae4aa9f2b9d8caeb63e57431f2b998f9e063e57182ef174,0x3cae6b1f2b8ba7caeb63e57330367285cb9cae82672b83ab8be51ff68dc8be69c9b5c7ca])
def n26d5_1:=F Wd 348 (Y n26w 364 512 [0x151cab08e510e3e575b1f2ba199b1a0f46f2bb1b17e17ca3ebb779c9b51d10e3eb9d8f95dba7cae163e573365b398e570cd717ca36f30dc8be69df74e4dae06,0x18e510e3e573b1f2bb74f95c2d6d9cae2cae75c575c5f28d37a3722f9a726d472ac38f95cd63e576e9f2b8ba7cae163e575b43672898b8be51a6c8de0fe9a72fb,0xff4d397daeddc6f2b8899fd2a394438bb9caec2672b8d2b89b23783fa69cbed70b672b8f78be51f2bb9b3fa0f5d34e4da])
def n26d5_2:=F Wd 348 (Y n26w 364 512 [0xb41fd07ae9a726d581f2962a7ca57a9ff68dc8be69c9b443b1bcae4b2e7f4a8e510e6b62f98e4da3fed1bca8e55873b672b90cb9caab62f98e4da34d91bcaedd,0x14d91ab07ec1e008e283d80e00d27a3722ffb4f3b46fae98683d1bcdb84d91bc1fd34e5f66e39682c72c48e58ab1cb056399b473411f286c7cabd9f28ecf95443,0x3ca50ae7293eb8dfec79d27e02b1e491355c89b24b9723408c0])
def n26d5_3:=F Wd 348 (Y n26w 364 512 [0x5301a05f85ff49afc2f91d3e59eab17cabde2f9443395d6])
def n26d5:=((n26d5_0 ++ n26d5_1) ++ (n26d5_2 ++ n26d5_3))
def n26x5:=(I 128 (I 64 (B n26d5_0) (B n26d5_1)) (I 64 (B n26d5_2) (B n26d5_3)))
def n26d6:=F Wd 348 (Y n26w 364 512 [0x2be56260340bf4fed3d74c72fb8e4da3e5581f2887672b9ad9cae76ce576ee72b8bb9cae16ce575b672ba1b395ccd9caecb672b81b395c619cae5de728f95c96])
def n26x6:=(B n26d6)
def n26d7:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 8:=by
  have f2:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 1) rfl rfl
  have q2 : L n26T 2 n26d2:=(f2 n26d2 (U 64 85 [0x25]) (by decide +kernel))
  have e2 : 3 = n26d2.length:=by decide +kernel
  have f3:=S n26cfg (nx:=n26x2) q2 e2 rfl
  have q3 : L n26T 3 n26d3:=(A (f3 n26d3_0 (U 64 85 [0xae5ea54a348beb9e391b6965bd2186e06a944b0eb14ba]) (by decide +kernel)) (f3 n26d3_1 (U 64 85 [0x95a]) (by decide +kernel)))
  have e3 : 67 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4:=(A (A (f4 n26d4_0 (U 128 73 [0x420f103990468240001dfb910e4a067a1c3bd70983870000387b21c45a30083140e00031621013b6221c8400e1d020011e0062104470e38006120f0ed23bb560,0x31620003f88202800e1c07704083f70e2040582fa18f0a1c10a14fa2f4322038ae6bc132320b9870400041d9b9d8874082421000c881014c99c61f188]) (by decide +kernel)) (A (f4 n26d4_1 (U 128 73 [0x1406083d001380cda53e88a153c04d013024692002482a00000de077821325dba90e81b970e0a4a0b183462800008090c00279143870c6000004002827b04074,0x21e3da0e1c000021ec06015d0000a97d254001000040010a242f809161aa060404183041a9848c50484]) (by decide +kernel)) (f4 n26d4_2 (U 128 73 [0xa07bc26b1e000810248270002459ada241940a75e8722883060dca71112f4703162daf29c52ede6a2c19e4dd83070e156a6b81935b360c30f1c2414d003c19e,0x2803079c004919ebe61c543200002c060c00001ca0d000002800a002416b153c50102040823414c83]) (by decide +kernel)))) (A (f4 n26d4_3 (Y n26h 56 128 [0xb972e04eb3633d67b267a4ba6379ceae43c115b691aa859fcc79fcbcf19aed8c6f967f2689037559132dfeb58f90acafb5d775b71dddb4d5ac90]) (by decide +kernel)) (A (f4 n26d4_4 (Y n26h 56 128 [0xab972c9acacb4d537d8dd035cb91e67979e35f4081550206ade29ed0e178ce00db47162614dc4779237cabd658652ad80e2e1b0537abd8345ebabde12f5c0004,0x7a0b813ae33fa6b3524f6cce7acec5ff4bdbb1c737d13762e97cb73e69069df39525acacb59]) (by decide +kernel)) (f4 n26d4_5 (U 128 73 [0x1a0a083051008a870e183800d303000a0830600190000e1832a0c8257a521a486350445f0a142c9341428e01882e7461aa230c025a3cc1400da40468aa2040cc,0x2844a142f54a0811a0b6c2854a97c85]) (by decide +kernel)))))
  have e4 : 342 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(A (A (f5 n26d5_0 (Y n26h 56 512 [0x530c267a13650ba46a11eb48f5c8d3b6eb1c6fe42bffc8378fa225e41a14a61fff2043f8873722cfe409db708d81ac0ee5956a8757e1c43a8731aeab51ae0d7a,0xc30c294ba539fafd29455a172cce539fafdf2f4edbc7eb7e704aee48d4811f44b934f529f49ce4a530a624a893252e97594926c9254eda560758c3d2986123c9,0x25f8c742e659da5b9e671bac27c5d9bb73c4cd625f57a394d2dd37da7d23cbe9826edd6093c1e550f67598f616cf525b76d9a6b784a9269ea61ff8613bc74a1,0x65aedc0f22cfe14a6121c7c8ab18e77ba4f739edf3dbe77771fc698a517ef675bcb14257927b9268a177b84eef6f9edf3b98614a4c57c276a18614a5d3050986,0x298529498a89ca38494ba6fac7afda4b536669b6e94a47ae11ea5292b49499249868ba5d294bc26d92c7b0bb92686126471a175d2e974a5ee7322cfda5c2ddb,0x18526e8df43ffe41bfc971f63acedfcf11a63e44e9a5b1eb87c8d1e6f2dcd9aaf20478bdd8c5ee13dd274c2987fffe14a616dba52eeeee92449f23c94a4891f6,0xa1a01b356811f481bc015a0064568000500ff20208e962881b6db6db29c4a8e51826eddddddddd30a5294fa4b92526b885795248f52de2798db2483794228c9,0x4852881621245dfe083252f415bb50f0204e1876dfc002b7ffc2880070c246029d014c8302b42800568127900e000d15047cb1db88dc10d01ffe03eaf15a039a,0x2db69a9a666d64506b861b76458817a0e49c80bd1124aff4a5e8192b61e6dfd293b18bbff5be7fab4022495ab5153291ab521568ad085919780919f801130ad,0xfbaa08dadbc62ebb6e9dbacecf3fc9fa291e505256e8a142df6fb17d3f45825d57e8a46a36eedbcee6d5bac0b1682c0b0287a7a6e6ab6a352f2724c49b9916,0x44565512b2105db3f20edb72552bfffea94abbbb74ba52eeeef2286524a289129a52ca3a48240aa1db7918f5b6e372480794ce0db6ec7a46a14ecefc62ea02,0x42aa4bb71218054d176c42a]) (by decide +kernel)) (f5 n26d5_1 (Y n26h 56 512 [0x1575190631c0d82a2db8c7e385a318bb10196555732c8125caeacd33ecb2cb2cc50cd26e0da28a4aa91061db8c8040aafb57da040aac035b962c182bd9203ebb,0x77b22f648c51b737b3d754debb122f058ec482c37ab1d9b1b94ad5ad5ffffff5adad5f1e145685a416b0f1e14568ff0b396d083c2880070c12a4c55b440a06,0x18b4b6d41718a7688b579462be9c5d89b62ddb68dde88b5052f616b274db6db72492491b6da5ef8ab9a71371dab991cb9deef564935359649bd79deae6debcae2,0x47133a644519a32d0e65ccb2c799f01424cd80812844f9a133202c498732a63524924924920ee8cb996559678369993a6db62d41cc285ad4162d8b068afe8b02,0x1f7c3ceec62edb79bd21ac39a93359acdfaaccdbeef9719ab16735a5ebbfa04b14da3c6b4e6acee79007d4346bf74ccd66bf4d6b1c66a164240408142c0593316,0xb314a727cbb349b576de2cb6366bb6f4b1af38aa74b21f8f4eb238d00fab1d6b0d9ac864b1bb386f755162fffff8f0d783620eeeddddddc3b86edced61f2037,0x26b875216a6dc6df8f2a8de248d86df8f1fffffe1a73960aaaa1542aaa94e85793aeb8e8c83176ed36efbb889d75d8c62811fa549c74d68beb2456f5162fd5a,0xa227acde57be1ef763175b43cf18b736f09b6ef81afeb22b61df36db50deb22ac66295ae95cdfbb4c5ee89db35dc5a4d13ad57bae8aedfe451a1d13b92420bb2,0x86c08001200c0f02033fb863c2880070c3da125840b1893fe06b925c1ad437c9f560804ed628a541133e290b93e67b4f782af89248ed9acb736f49bce6dbca,0x18950c801119dc5ea8a5c18b4261ccdd457c7671ac8ad60a3f08839b41d5c4a2072801e0938703c54a]) (by decide +kernel))) (A (f5 n26d5_2 (Y n26h 56 512 [0x158ec3cea1e0456f61b8f0a2001863fffffffdbb2a28a5139dddbbbbbb9a6bbb76ddf36fef899dd8c5db4ccdd101129817aa5a0d60087c20fabcb18d44235c3a,0x290f39842de38dbcbaf09bb1a9bfb9b5db824f789d734b535371b968ed6ef7b9b6e047945519a3f6fb1a9c8efa3b6fb5ca5f40922c66770b8daa4ff58a07586,0x5b3076278a9c20800334c30d8f0228f104007f876239129a015dbdb00062ad909457d1144a67e4cc57ec18facc609bb7944db806451f8d904e0f48eb20358a,0x580c301b0c097cdf8786154090001ee107003870c01512e9401e20550200019eb741c3b0c326965e1bd07d4fb8000096c039a595ad8af339e0c2c772d9cb4fe,0x64d49ff231335bfc814454755f95554d95d666b7f6c2c8a8dabd38293c69af74a7f5cd06b77734d7778e44ca020f0a20120001aeb9426307604c2f0e144001aa,0x5c6f1651371db12a2b5bcd56d58e96bb63dac8bfeaaac51a6bf835b9afe96aa97b11a3eb0caa69af788470d7347bac8bfea9ac137edb61bf8a3d64920935ff24,0xa32732c95759284c3aa8947e37d8095555ca2ea1ce5555555c9ba2ed7fa853955557fcd4a7d44265cb45a2aeb2ccfb8e7b272f7bd319bb2a9f4cd6e9bbe5b37,0xbbc34dce76168b15497c548ccca68dd4251df14e538b78c6a83e2ffb42c555ffff555f6b3ed65557fd9adf60ac026b563a2331e4e9b454648ba33665ce5cb9,0x1022c5f1e006e759b6d9d66d9ad5608aab040eaaad56d6b76e778e917ac451e8d362c54f5409861d35566e1e1e6eeef879efeb9ae049240324807c7803db1b8f6,0x3ee2dcf3035bb32a14bdb82f1a617b76e789dde638d5bcaaaabba15483aeac4b5c9c6336b8eee6d78c5ef701177458b41957555ef1e006e6bc4cddddf133bdea,0x5b0d85524cda5167c4a22c57c53299c646a6e695c1675449e339040466d162d0e5fff1e19659adffc073162aab9555f1e005659aecddbc223b58bb1556671bc5,0x3ecb2cffb2cb365994fccb2c9f6c6ccc6667ffd955f657dacab2abffffff0694f59e8e4bb0596556493fc7f8820ffffff9240d5a7f09247642b5082067a9b6db,0x6493fffe491bb6db6db6db7248ed85a21040cfd36db6d86c246ad6595]) (by decide +kernel)) (f5 n26d5_3 (Y n26h 56 512 [0x5db6db6fc787142f3061866a9b794db692ae33795ef89bdd8c5d6cc142be9d72ebb18db27f4dbbfeebb8bb153aebaec63fffffffee19595aeb54ddb6db6db6db,0x1534a5a31ff8c6fb2828c6295b1b45d8c636c98f5b505bcba6d75e936db7949d7e9e5d57d7c9d70a82e2db7974daeb8c5cdaeb6f39baadafb3aeac2c24effffb,0x174f3263189b631ff8be68c6e57e3271d16ef13252f3c5ed09a345d8dfec04eb0abf5f8cbfdeb5c6f4a5ffeaeb1b376db6dc5d8badb7fffeec62e9ca4c5bc1d1,0x2e2cdb1]) (by decide +kernel))))
  have e5 : 202 = n26d5.length:=by decide +kernel
  have f6:=S n26cfg (nx:=n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6:=(f6 n26d6 (Y n26h 56 512 [0x1ff1dc51bc830fe274479ff14e2844b9c993922724cfe3c88d7f8ea22de4087d11221ded94e284dbb8f5bb9366ee429bb92a6eedb578f1ddda33bbb52777777,0xc91555a12aab56555756ad5d7ca9192ff2c5e658c7782bc55819a3043c770ea33c62bf76eed2fc59815a2e41dd19631ca5da085e947f872d4c32dce3c7b14a,0xc924879a1d62ac0f91ee13db2480ed0fe1f47d8f51de9240748f10f9039690491603ebc8c3da7241f248abe548dd7aac37d17c7b0f23846dbd645354698d91ae,0x52523e4647492323a6ee949bced6eddcd6db77f7735cd3b9aaf0d8ee6b6dddfe4924ffff9244253fffffe49107440c8090b20a59248caa48d6a487d791c7bce4,0x7d7e7cf5f775febc9ffdfbe27feff1553f454b45793d26e9ed922aa6220c409412764d4b3b64554bc8c939266f55573caaaaab24756ad5d5011a649c9091b15a,0xb6dff36d031aa584ad947057c12f0574190a6db6db35b6d8f6c3a26c1f55b61e546d8761b7ffffe58bffffd2d1d654ca6bfffffc411055129651c8d94f292ff,0x16daca7776c4eef244146b9732da52417104cc16f06eebb9bb76ec3baea6fddc3a6770af04770d8777ffffffff4c4769692cef6db6db6db6ddb56dc6daf66db5e,0x108e98d061d5ab8ffffffff4d47798930e6ddfdb6eddbb76dabc78eeeb19dddb33bb93e77741d162aa962ccbf97d2ac60515bbb0a6edc91b6eec19bfbbbbaa777,0xb3ef4dc19d0fff50cbff03ce9fea0c378ffffff9833059b2fa08f9990612b7bfbeef7ee109458aaa683220ab0464d3d543b6550aab2059c478873e663cc39645,0xab8a555ffffff518322ab539caea7d56aeaad92136a5b4858d93766d4d9a26dfb6e36d5a9e2e4dc9992723c4db98d376c9536db6db066db6db5d4dfffffff8f,0x93a224fe9c731272471e4923028ae92336e5bcd9c66dfb92471aa22fce199b28a6db6cb9c92326cdb6db6db8db6dc8abf2491557fffd4f348aaaa7f94fd2bd2,0x50d38db6cfad5f9b6765eaa9b6db4a7e629d77a763d4e398f36db29c509bf6db36b6d8536d2936d77390e5493e437d2492454c668c13d6724cea2c9248c9a2d2,0xae632c618c722a45d11328e68f19bf38256f5e6e9e17fffff99631decfbd3d1f23dcf59c93226b59c71377cec5bca3116804ebbf83c170cbf95f24a6e4b89bb,0x4a713e2848890f36fd9f979c280deab9b7d5e67a017a823ecfe9f345924924f9159492469d3cc93c2f4fd2491c91c79e5288d406765f248b0927376]) (by decide +kernel))
  have e6 : 24 = n26d6.length:=by decide +kernel
  have f7:=S n26cfg (nx:=n26x6) q6 e6 rfl
  have q7 : L n26T 7 n26d7:=(f7 n26d7 (U 128 73 [0x1ebb9d2603a9b1dfbc971a139713e645224654482fa443]) (by decide +kernel))
  exact hh3 n26B q7 (by decide +kernel)
def n27T:=0x1ac01ac01ac01ac
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x4620) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x427) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zNil))))))
def n27C:=(IC 16 (BC (C 65536 16 4194304 23 [0x915049002244008490043299d04900410401160000044011e10021240084800004000018000000000010041])) (BC (C 65536 5 1048576 25 [0x10046a6345900459004724145])))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 21 5 11 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27w : Code:=(J (J (J (J (J (J (J (V 54) (V 59)) (J (V 117) (V 161))) (J (J (V 261) (V 264)) (J (V 309) (V 364)))) (V 306)) (V 348)) (J (V 224) (J (V 349) (V 187)))) (J (J (V 260) (J (J (V 248) (J (V 30) (V 249))) (J (J (V 352) (V 116)) (J (V 294) (V 351))))) (J (J (J (J (J (V 29) (V 42)) (J (V 111) (V 113))) (J (J (V 151) (V 240)) (J (V 308) (V 350)))) (V 154)) (V 271))))
def n27h : Code:=(J (J (J (J (J (J (J (V 11) (V 13)) (J (V 14) (V 16))) (J (J (V 19) (V 20)) (V 5))) (J (V 9) (V 15))) (J (V 0) (V 7))) (J (V 1) (V 2))) (J (V 21) (J (J (J (J (V 10) (V 18)) (J (J (V 6) (V 8)) (J (V 12) (V 17)))) (V 4)) (V 3))))
def n27d2:=F Wd 348 (Y n27w 364 512 [0x275b61b55])
def n27x2:=(B n27d2)
def n27d3:=F Wd 348 (Y n27w 364 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n27x3:=(B n27d3)
def n27d4:=F Wd 348 (Y n27w 364 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n27x4:=(B n27d4)
def n27d5:=F Wd 348 (Y n27w 364 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n27x5:=(B n27d5)
def n27d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 7:=by
  have f2:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 1) rfl rfl
  have q2 : L n27T 2 n27d2:=(f2 n27d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n27d2.length:=by decide +kernel
  have f3:=S n27cfg (nx:=n27x2) q2 e2 rfl
  have q3 : L n27T 3 n27d3:=(f3 n27d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5 : L n27T 5 n27d5:=(f5 n27d5 (Y n27h 21 64 [0x14ff6df78ee3bfe87c6e2eadaa153ca423c4a4c3e17874c3b0e576cb254a83cab0bbc4a5853c2ff9df82a5eba499b4e5b62dbe81d799e5b7dbfa1b6faf73cb3ee,0x575666637ff43fdfed292a8ca9229fa4ef]) (by decide +kernel))
  have e5 : 6 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6 : L n27T 6 n27d6:=(f6 n27d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact hh3 n27B q6 (by decide +kernel)
def n28T:=0xf62ee000f62ee
def n28R : List Nat:=[0,1,2,3,4]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x55555555,5,[2,4,3,1],false),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff00,5,[0,2,1,4],false),(0xffff,5,[2,1,3,0],true),(0xa5a5a5a5,6,[0,1,4,3],false),(0xaa55aa55,6,[1,2,0,4],false),(0xc3c3c3c3,8,[0,1,3,4],false),(0xcc33cc33,7,[2,0,4,1],false)]
def n28z1 : List SliceD:=[(0xf000f000,4,[0,1,4],false),(0xf0f0,4,[0,3,1],true),(0xff00,4,[0,2,1],false),(0x44114411,5,[1,2,4],false)]
def n28Z : List SliceD:=(n28z0 ++ n28z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (zAppend (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x56390) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x83175) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x81562) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x7358) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x68242) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x68384) n27B n27L (by decide +kernel)) (zNil))))))))) (show hh0 n28R n28T n28z1 from zCons (mkMap (m:=0x61142) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x5163) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1562) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x62420) n18B n18L (by decide +kernel)) (zNil))))))
def n28C:=(IC 16 (BC (C 65536 16 8388608 22 [0x800000c4019988032d80000700000c000018803131006150000080000188011b1002100000040000040000180000])) (BC (C 65536 2 8388608 22 [0x280000480000])))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,5,6,7,9,13,14,16,17,18,19],[0,4,8,10,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 18 13 19 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n28h : Code:=(J (J (J (J (V 14) (J (V 4) (V 5))) (J (J (V 6) (V 7)) (J (V 9) (V 11)))) (J (J (J (V 12) (V 15)) (J (V 16) (V 17))) (V 3))) (J (J (V 0) (V 2)) (J (J (J (V 18) (V 8)) (J (V 10) (V 13))) (V 1))))
def n28d7:=F Wd 348 (Y n28w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 8:=by
  have f7:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 6) rfl rfl
  have q7 : L n28T 7 n28d7:=(f7 n28d7 (Y n28h 18 32 [0x6ea9eae7df2201bd915bc5feb2cd399a5b89fec646]) (by decide +kernel))
  exact hh3 n28B q7 (by decide +kernel)
def n29T:=0x7e607e607e607e6
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0x9999,5,[0,2,3],false),(0xf00f,4,[0,1,2],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n2B n2L (by decide +kernel)) (zNil)))))))))
def n29C:=(BC (C 65536 12 4194304 23 [0xa4008a10045c4010b00000a0000310021e00002000006000010000020000000000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 12 8 8 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (J (J (J (J (V 227) (V 243)) (J (V 277) (V 287))) (V 351)) (V 348)) (J (J (J (J (V 300) (V 306)) (V 275)) (J (J (V 364) (V 21)) (J (V 45) (V 59)))) (V 154))) (J (J (V 187) (V 224)) (J (J (J (J (V 132) (V 210)) (J (V 248) (V 294))) (J (J (V 350) (V 352)) (J (J (V 27) (V 29)) (J (V 52) (V 57))))) (V 271))))
def n29h : Code:=(J (J (V 12) (J (J (V 5) (V 2)) (J (J (V 8) (J (V 9) (J (V 11) (V 6)))) (V 7)))) (J (V 0) (J (J (J (V 3) (V 10)) (V 4)) (V 1))))
def n29d3:=F Wd 348 (Y n29w 364 512 [0x50a7491dd4e77b])
def n29x3:=(B n29d3)
def n29d4:=F Wd 348 (Y n29w 364 512 [0x194615cbc7823814e817b839e3d3ba9e9cee67e97ec65a9e9d6e7a71b9d3a6a])
def n29x4:=(B n29d4)
def n29d5:=F Wd 348 (Y n29w 364 512 [0x18abcfc74e97ec674f4e0e7a7353d3aa])
def n29x5:=(B n29d5)
def n29d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 2 512 []) (by decide +kernel))
  have e3 : 3 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4 : L n29T 4 n29d4:=(f4 n29d4 (U 16 128 [0xdac51a61ada05e4a709]) (by decide +kernel))
  have e4 : 14 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (Y n29h 12 64 [0xbd54ce91fdfb9cc7fd7fde503f88e71f947fd187ffb6f6fcd3f744f6e8353cfff4d4d28310a6a79606d587aadad40b553cee5645c5ed2357954c167b6aa348d5,0x2444445763a1d7]) (by decide +kernel))
  have e5 : 7 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (U 32 102 [0x392443cf07252e43b22723604421ee]) (by decide +kernel))
  exact hh3 n29B q6 (by decide +kernel)
def n30T:=0x3ee03ee03ee03ee
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil)))
def n30C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 4 8 8 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n30d4:=F Wd 348 (Y n30w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 5:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh3 n30B q4 (by decide +kernel)
def n31T:=0x3efe3e003efe3e
def n31R : List Nat:=[0,1,2,3,4]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14),(4,9,25)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,4,[2,3,1,4],true),(0x44444444,3,[2,3,4],false),(0x50505050,3,[1,3,4],false),(0xff,4,[2,0,1],true),(0xffff,5,[1,2,0,3],true),(0xffff0000,5,[0,1,2,3],false),(0x55550000,4,[1,2,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x86530) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64130) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x8436) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n2B n2L (by decide +kernel)) (zNil)))))))))
def n31C:=(BC (C 65536 9 4194304 23 [0x30000080000180000040083800000000028000040000080000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,4,5,9,10,11,12,13,14,15,17,18,19,20,21],[0,6,7,8,16,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 9 17 15 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n31h : Code:=(J (J (V 2) (J (J (V 4) (J (V 5) (V 8))) (V 6))) (J (V 1) (J (J (J (V 9) (V 3)) (V 7)) (V 0))))
def n31d6:=F Wd 348 (Y n31w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 7:=by
  have f6:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 5) rfl rfl
  have q6 : L n31T 6 n31d6:=(f6 n31d6 (Y n31h 9 16 [0x2680318d7ad11b6dcabbdef7933ef267d]) (by decide +kernel))
  exact hh3 n31B q6 (by decide +kernel)
def n32T:=0x7f807f807f807f8
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zNil))
def n32C:=(BC (C 65536 3 131072 30 [0x4008a00420000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 3 8 8 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n32d4:=F Wd 348 (Y n32w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 4 256 [0x24000]) (by decide +kernel))
  exact hh3 n32B q4 (by decide +kernel)
def n33T:=0x2affea002affea
def n33R : List Nat:=[0,1,2,3,4]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,6,22)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0xcccccccc,4,[0,2,3,4],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x86412) n21B n21L (by decide +kernel)) (zNil))
def n33C:=(BC (C 65536 1 2 512 [0x0]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21],[0,2,4,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 1 16 16 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n33d4:=F Wd 348 (Y n33w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n33B q4 (by decide +kernel)
def n34T:=0xafcfe000afcfe
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0xaaaaaaaa,4,[3,2,1,4],true)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x92461) n8B n8L (by decide +kernel)) (zNil))
def n34C:=(BC (C 65536 1 2 512 [0x0]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,4,5,6,7,10,11,12,13,14,15,17,19],[0,8,9,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 1 15 17 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n34d4:=F Wd 348 (Y n34w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n34B q4 (by decide +kernel)
def n35T:=0x3de03de03de03de
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[0,2,1],true)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n2B n2L (by decide +kernel)) (zNil))))))
def n35C:=(BC (C 65536 5 4194304 23 [0x1800004000000000080000080000]))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 5 8 8 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n35d5:=F Wd 348 (Y n35w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6:=by
  have f5:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 4) rfl rfl
  have q5 : L n35T 5 n35d5:=(f5 n35d5 (U 8 170 [0x92492648e40490441024c2]) (by decide +kernel))
  exact hh3 n35B q5 (by decide +kernel)
def n36T:=0x1ee01ee01ee01ee
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n36C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 5 7 9 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n36d4:=F Wd 348 (Y n36w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 5:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh3 n36B q4 (by decide +kernel)
def n37T:=0xef3fe000ef3fe
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,4,[0,2,3,4],false),(0x44444444,3,[3,2,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xff00ff,4,[0,2,1,4],true),(0xffff,5,[3,0,1,2],true),(0x5555,4,[1,3,2],true)]
def n37z1 : List SliceD:=[(0x3030303,3,[0,3,4],false)]
def n37Z : List SliceD:=(n37z0 ++ n37z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (zAppend (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x86420) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x90463) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x2874) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4630) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n37R n37T n37z1 from zCons (mkMap (m:=0x64002) n1B n1L (by decide +kernel)) (zNil)))
def n37C:=(BC (C 65536 9 8388608 22 [0x300000400000e000000000040000050000060000080000080000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,2,3,4,5,6,7,8,9,12,13,14,15,17,18,19],[0,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 9 16 16 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n37h : Code:=(J (J (J (J (V 6) (V 8)) (V 3)) (V 2)) (J (J (J (V 4) (J (V 9) (V 5))) (V 1)) (J (V 0) (V 7))))
def n37d6:=F Wd 348 (Y n37w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 7:=by
  have f6:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 5) rfl rfl
  have q6 : L n37T 6 n37d6:=(f6 n37d6 (Y n37h 9 16 [0x6244e3c7c1fe56b2d6f7d5ce6165c7eee6165d]) (by decide +kernel))
  exact hh3 n37B q6 (by decide +kernel)
def n38T:=0x35e035e035e035e
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xff,4,[2,1,0],true),(0x9999,6,[0,2,3],false),(0xa5a5,4,[1,3,0],false),(0xcc33,4,[0,2,1],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil))))))))
def n38C:=(IC 16 (BC (C 65536 16 4194304 23 [0x24008aa45410400862614684008e10021c401048000080000300000600002800000000010000044008d10021])) (BC (C 65536 9 4194304 23 [0x22624404008b10045a4010724145c9150490021a4011590021])))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[],[0,2]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 25 7 9 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (V 187) (J (J (J (V 309) (V 350)) (V 351)) (V 306))) (J (V 260) (J (V 349) (J (J (V 364) (V 21)) (J (V 29) (V 30)))))) (J (J (J (V 154) (J (J (V 352) (J (V 47) (V 94))) (J (J (V 95) (V 248)) (J (V 300) (V 308))))) (V 224)) (J (V 271) (J (V 294) (V 348)))))
def n38h : Code:=(J (J (V 2) (V 25)) (J (J (J (V 13) (V 16)) (J (J (V 4) (J (V 10) (V 23))) (J (J (J (V 11) (V 14)) (J (V 18) (V 22))) (J (J (J (V 7) (V 9)) (J (V 12) (V 17))) (J (J (V 19) (V 20)) (J (V 21) (V 24))))))) (J (J (V 3) (J (V 0) (J (V 6) (V 15)))) (J (V 5) (J (V 1) (V 8))))))
def n38d3:=F Wd 348 (Y n38w 364 512 [0xe3afc743eeab3d0d887ef7a1e])
def n38x3:=(B n38d3)
def n38d4:=F Wd 348 (Y n38w 364 512 [0xbb57f1a6109724bb55b1e9e5d03ee8133eee8d3ed591d03f7ba05ef6ab35433aa6e])
def n38x4:=(B n38d4)
def n38d5:=F Wd 348 (Y n38w 364 512 [0xb55b1d1aa3b340fba2e])
def n38x5:=(B n38d5)
def n38d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 7:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 32 102 [0x7027013a89]) (by decide +kernel))
  have e3 : 6 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 64 85 [0xd05c42200001e40048008259069054d4107907507c619f84274d34009d45214369c5826c26463010503c100d34d3413c13c05d75d83d7]) (by decide +kernel))
  have e4 : 15 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (Y n38h 25 64 [0x4100071c0826f0be134635f1618ddf59e29b76c2731be4fe4a40f9f06aca1a554c4f8aa2ee50ce528dfabf03ce294a5077bbdddddecddb7353dcdde66f333333,0x32f52d204d07c25b867a3a6e8551]) (by decide +kernel))
  have e5 : 5 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (U 64 85 [0x1427021487c509e21d6c21590e28050836822031c3]) (by decide +kernel))
  exact hh3 n38B q6 (by decide +kernel)
def n39T:=0x1ea01ea01ea01ea
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zNil))))))
def n39C:=(BC (C 65536 13 4194304 23 [0x10047800000267410401049004744011c90044298511800000400850000000000080000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 13 6 10 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=(J (J (V 271) (J (J (J (V 260) (V 349)) (J (V 350) (J (V 30) (V 42)))) (J (J (J (V 60) (V 184)) (J (V 193) (V 247))) (J (J (V 249) (V 261)) (J (V 309) (V 352)))))) (J (J (V 187) (V 224)) (J (J (V 348) (J (V 300) (V 306))) (J (J (V 351) (J (V 364) (V 54))) (V 154)))))
def n39h : Code:=(J (J (V 13) (V 0)) (J (J (J (J (V 10) (V 3)) (V 8)) (V 1)) (J (J (J (J (V 4) (V 6)) (V 9)) (J (V 12) (J (J (V 5) (V 11)) (V 7)))) (V 2))))
def n39d3:=F Wd 348 (Y n39w 364 512 [0x159b48ba9])
def n39x3:=(B n39d3)
def n39d4:=F Wd 348 (Y n39w 364 512 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n39x4:=(B n39d4)
def n39d5:=F Wd 348 (Y n39w 364 512 [0xac382a7cca7f7])
def n39x5:=(B n39d5)
def n39d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 7:=by
  have f3:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 2) rfl rfl
  have q3 : L n39T 3 n39d3:=(f3 n39d3 (U 8 170 [0x3d]) (by decide +kernel))
  have e3 : 2 = n39d3.length:=by decide +kernel
  have f4:=S n39cfg (nx:=n39x3) q3 e3 rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 32 102 [0x20e01182d420f03214a52008]) (by decide +kernel))
  have e4 : 11 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (Y n39h 13 64 [0x69112103ac778ed13455444c39d9ce99c1a2c2a75caa23deaa21c6f8d1fcf3ccf5ad7ff3c8e142ab5db]) (by decide +kernel))
  have e5 : 3 = n39d5.length:=by decide +kernel
  have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (Y n39h 13 32 [0x5a791e04f2f38adb6fb6fb5b6]) (by decide +kernel))
  exact hh3 n39B q6 (by decide +kernel)
def n40T:=0xf72fe000f72fe
def n40R : List Nat:=[0,1,2,3,4]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xff00ff,5,[4,0,1,2],true),(0xffff,5,[0,1,2,3],true),(0x11111111,4,[2,3,4],false),(0xa5a5a5a5,6,[0,1,4,3],false),(0x550055,4,[4,1,2],true),(0xc3c3c3c3,8,[0,1,3,4],false)]
def n40z1 : List SliceD:=[(0x330033,4,[4,0,2],true),(0xf00ff00f,7,[4,0,1,2],true),(0xf00f,5,[1,2,0],true)]
def n40Z : List SliceD:=(n40z0 ++ n40z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (zAppend (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x86420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x20964) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x9643) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68242) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x20740) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n26B n26L (by decide +kernel)) (zNil))))))))) (show hh0 n40R n40T n40z1 from zCons (mkMap (m:=0x20704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x29964) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x4427) n18B n18L (by decide +kernel)) (zNil)))))
def n40C:=(IC 16 (BC (C 65536 16 8388608 22 [0xa00001200001c8033390065800000e00001c8031390061600000a00001c8010a0000020000020000000000180000])) (BC (C 65536 1 4194304 23 [0x390069])))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,4,5,6,7,9,12,13,14,16,17,18,19],[0,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 17 15 17 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n40h : Code:=(J (J (J (J (V 13) (J (V 4) (V 5))) (J (J (V 6) (V 7)) (J (V 9) (V 11)))) (J (J (J (V 14) (V 15)) (J (V 16) (V 17))) (V 0))) (J (J (V 1) (V 3)) (J (J (V 12) (J (V 8) (V 10))) (V 2))))
def n40d7:=F Wd 348 (Y n40w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 8:=by
  have f7:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 6) rfl rfl
  have q7 : L n40T 7 n40d7:=(f7 n40d7 (Y n40h 17 32 [0xeaab80f590ae0e67efe7dfdfcc2b59a6948707947]) (by decide +kernel))
  exact hh3 n40B q7 (by decide +kernel)
def n41T:=0xaccee000accee
def n41R : List Nat:=[0,1,2,3,4]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x83641) n17B n17L (by decide +kernel)) (zNil))
def n41C:=(BC (C 65536 1 2 512 [0x0]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[1,2,3,5,6,7,10,11,14,15,17,19],[0,4,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 1 12 20 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n41d4:=F Wd 348 (Y n41w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 5:=by
  have f4:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 3) rfl rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n41B q4 (by decide +kernel)
def n42T:=0x1a3f3a001a3f3a
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x55555555,5,[2,3,1,4],false),(0x33333333,6,[0,3,2,4],true),(0xff00ff,5,[4,2,1,0],false),(0xffff0000,5,[0,1,2,3],false),(0xaaaa5555,6,[3,1,0,2],false),(0xcc33cc33,8,[0,2,4,1],false),(0x330033,4,[0,4,2],true),(0x33330000,4,[0,2,3],false)]
def n42z1 : List SliceD:=[(0xff0000,4,[0,1,2],false)]
def n42Z : List SliceD:=(n42z0 ++ n42z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (zAppend (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x84260) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x94603) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x30569) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x62846) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x68482) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x50603) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16402) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n42R n42T n42z1 from zCons (mkMap (m:=0x10642) n0B n0L (by decide +kernel)) (zNil)))
def n42C:=(BC (C 65536 16 8388608 22 [0x800000a4011d48022290065600000a40199000002900625200c2a4008d48010800000300000200001c0000100000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,3,4,5,8,9,10,11,12,13,17,19,20],[0,2,6,7,14,15,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 16 13 19 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n42d7:=F Wd 348 (Y n42w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 8:=by
  have f7:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 6) rfl rfl
  have q7 : L n42T 7 n42d7:=(f7 n42d7 (U 16 128 [0xf330e33d0ac0133101b0a21221933408477064541424]) (by decide +kernel))
  exact hh3 n42B q7 (by decide +kernel)
def n43T:=0x7f207f207f207f2
def n43R : List Nat:=[0,1,2,3]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n0B n0L (by decide +kernel)) (zNil))))))
def n43C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 10 8 8 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43w : Code:=(J (J (V 224) (J (J (J (V 306) (V 349)) (J (V 351) (V 364))) (V 348))) (J (J (V 154) (V 271)) (J (J (J (V 45) (V 239)) (J (J (V 54) (V 148)) (J (V 248) (V 275)))) (V 187))))
def n43d3:=F Wd 348 (Y n43w 364 512 [0x6673bb54ce3])
def n43x3:=(B n43d3)
def n43d4:=F Wd 348 (Y n43w 364 512 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n43x4:=(B n43d4)
def n43d5:=F Wd 348 (Y n43w 364 512 [0xd39])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 6:=by
  have f3:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3:=(f3 n43d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n43d3.length:=by decide +kernel
  have f4:=S n43cfg (nx:=n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4:=(f4 n43d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n43d4.length:=by decide +kernel
  have f5:=S n43cfg (nx:=n43x4) q4 e4 rfl
  have q5 : L n43T 5 n43d5:=(f5 n43d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh3 n43B q5 (by decide +kernel)
def n44T:=0x7e207e207e207e2
def n44R : List Nat:=[0,1,2,3]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,0,8)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0x5555,4,[3,1,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xff,3,[0,1,2],true),(0x9999,5,[0,2,3],false),(0xaa55,5,[1,2,0],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x2650) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x643) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n18B n18L (by decide +kernel)) (zNil)))))))))
def n44C:=(BC (C 65536 11 4194304 23 [0x39004604008c10044e0000300000600002800008000000000020000100000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,5,6,7,8,9,10],[0,2,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 11 7 9 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=(J (J (J (V 348) (J (J (V 294) (V 349)) (J (V 351) (J (V 364) (V 47))))) (J (V 224) (J (J (V 54) (V 352)) (J (J (V 59) (V 172)) (J (V 276) (V 306)))))) (J (J (V 154) (V 187)) (J (J (J (J (V 350) (J (V 24) (V 29))) (J (J (V 51) (V 109)) (J (V 180) (V 228)))) (J (J (J (V 248) (V 257)) (J (V 286) (V 296))) (J (V 28) (V 212)))) (V 271))))
def n44h : Code:=(J (J (V 1) (V 0)) (J (J (J (J (V 6) (J (J (V 8) (V 9)) (J (V 10) (V 7)))) (V 4)) (V 11)) (J (V 3) (J (V 5) (V 2)))))
def n44d3:=F Wd 348 (Y n44w 364 512 [0x5ea4c2939b])
def n44x3:=(B n44d3)
def n44d4:=F Wd 348 (Y n44w 364 512 [0x7eb6bb2bb3dd9e5b3f341917748ea9387b7130e8931fba69e93783aa71822a5b])
def n44x4:=(B n44d4)
def n44d5:=F Wd 348 (Y n44w 364 512 [0x1fac4ece2d07d7769d5674eadc4754d31d5261d53e0ea96c754a3])
def n44x5:=(B n44d5)
def n44d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 7:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3 : L n44T 3 n44d3:=(f3 n44d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 16 128 [0x35c2b25c5b2]) (by decide +kernel))
  have e4 : 14 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5 : L n44T 5 n44d5:=(f5 n44d5 (Y n44h 11 32 [0x2e76f4ca9eff8b1d4d33a96a3ca15d3a6bd9d4463ef0c4c092d4643812e5b6c2b78b34bde12daeb3baa79ab67abc296db15dc56dcdef07354f4679d3b57fc04a,0xb7332e5bcf1e79f1a0d7655c20093c3c6524f71c025e0033c6e5cb6dd5b7d]) (by decide +kernel))
  have e5 : 11 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6 : L n44T 6 n44d6:=(f6 n44d6 (U 32 102 [0x732b22acb12b4b038a8278a62308a2]) (by decide +kernel))
  exact hh3 n44B q6 (by decide +kernel)
def n45T:=0x3dc03dc03dc03dc
def n45R : List Nat:=[0,1,2,3]
def n45E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n45Z : List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n0B n0L (by decide +kernel)) (zNil)))))
def n45C:=(BC (C 65536 7 2097152 24 [0x24011f00000a6144480220000020000080000]))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 7 7 9 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (V 224) (V 271)) (J (J (V 187) (J (J (V 28) (V 54)) (J (V 212) (V 254)))) (J (V 154) (J (J (V 306) (V 350)) (J (V 364) (V 348))))))
def n45h : Code:=(J (V 0) (J (V 1) (J (J (J (V 3) (V 4)) (J (V 6) (V 5))) (J (V 2) (V 7)))))
def n45d3:=F Wd 348 ((U 512 56 [0x87bf9c09a]).take 4)
def n45x3:=(B n45d3)
def n45d4:=F Wd 348 (Y n45w 364 512 [0x278bc34bfc175fc165])
def n45x4:=(B n45d4)
def n45d5:=F Wd 348 (Y n45w 364 512 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 6:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (Y n45h 7 16 [0x31eff5f3eaaaaa700710]) (by decide +kernel))
  exact hh3 n45B q5 (by decide +kernel)
def n46T:=0x257cfc20257cfc2
def n46R : List Nat:=[0,1,2,3,4]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,5,[3,1,4,2],false),(0x33333333,6,[4,0,3,2],false),(0xcccccccc,5,[2,3,0,4],false),(0xf0f0f0f,6,[3,4,0,1],true),(0xf0f0f0f0,4,[0,4,3,1],false),(0xff00ff,7,[1,2,4,0],true),(0xff00ff00,4,[2,1,0,4],false)]
def n46z1 : List SliceD:=[(0xffff,5,[0,2,3,1],true),(0xffff0000,4,[1,0,2,3],false),(0x11111111,4,[4,2,3],false),(0x44444444,4,[4,2,3],true),(0x50505050,3,[1,4,3],false),(0xaa00aa,4,[1,4,2],false),(0xaa00aa00,3,[2,1,4],false),(0xaaaa5555,6,[3,1,2,0],false)]
def n46z2 : List SliceD:=[(0x5555,3,[3,2,1],false),(0xaaaa,4,[2,3,1],true),(0x3030303,4,[3,4,0],true),(0xc0c0c0c,4,[3,0,4],false),(0x330033,3,[4,0,2],false),(0xcc00cc,3,[2,4,0],false),(0xcccc3333,5,[1,0,3,2],false),(0x33330000,3,[3,0,2],true)]
def n46z3 : List SliceD:=[(0xf000f0,3,[1,4,0],false),(0xf0f0000,3,[3,0,1],true),(0xff,4,[2,0,1],false)]
def n46Z : List SliceD:=((n46z0 ++ n46z1) ++ (n46z2 ++ n46z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (zAppend (zAppend (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x68250) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x62851) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x26804) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x84216) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x52096) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x56193) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x60429) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x81347) n8B n8L (by decide +kernel)) (zNil))))))))) (show hh0 n46R n46T n46z1 from zCons (mkMap (m:=0x6483) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x18635) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x26400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x27410) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46120) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x61341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x82648) n19B n19L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n46R n46T n46z2 from zCons (mkMap (m:=0x2470) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x43006) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62014) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40216) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26824) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x12704) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n46R n46T n46z3 from zCons (mkMap (m:=0x40126) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x12074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x275) n0B n0L (by decide +kernel)) (zNil))))))
def n46C:=(IC 16 (BC (C 65536 16 16777216 21 [0x680000200000780000400000500000080000180000900000800000a80000a00000480000380000280000700000600000])) (IC 16 (BC (C 65536 16 16777216 21 [0xb00000310041980000490041310021590021510021c80000b80000300000c00000580000100000880000000000d00000])) (BC (C 65536 2 4194304 23 [0xc4011410041]))))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[]],[1,6,7,8,9,10,11,14,15,16,17,18,20,22,25],[0,2,3,4,5,12,13,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 34 15 17 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46w : Code:=(J (J (J (V 154) (J (J (V 241) (V 260)) (J (V 334) (V 351)))) (J (J (J (V 353) (J (V 62) (V 64))) (J (J (V 89) (V 96)) (J (V 118) (V 199)))) (J (J (J (V 210) (V 248)) (J (V 323) (V 328))) (V 348)))) (J (J (V 224) (J (J (J (V 349) (V 364)) (V 350)) (V 187))) (J (V 271) (V 311))))
def n46h : Code:=(J (J (J (J (V 12) (V 8)) (V 9)) (J (J (J (J (V 14) (J (V 29) (J (J (V 32) (V 3)) (J (V 13) (V 16))))) (V 23)) (J (V 21) (J (V 34) (J (V 18) (V 19))))) (V 2))) (J (J (V 1) (J (V 0) (V 10))) (J (J (J (J (V 15) (J (J (J (V 25) (V 26)) (J (V 28) (V 33))) (V 17))) (J (V 20) (V 11))) (V 6)) (J (V 7) (J (V 4) (J (V 24) (J (V 22) (J (V 5) (J (J (V 30) (V 31)) (V 27))))))))))
def n46d6:=F Wd 348 (Y n46w 364 512 [0xf67a159dd2bd92bd90e8eec82bbb3a32])
def n46x6:=(B n46d6)
def n46d7:=F Wd 348 (Y n46w 364 512 [0x582d84b77cee9cee635ec8da3bb3a1aeece8abbb3a12])
def n46x7:=(B n46d7)
def n46d8:=F Wd 348 (Y n46w 364 512 [0x1ece8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 9:=by
  have f6:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 5) rfl rfl
  have q6 : L n46T 6 n46d6:=(f6 n46d6 (Y n46h 34 32 [0x24aa47b08ca9521ae955d94a95cfcfac59ff067c72b6bd9fe47b08d54bb2aeca6cde8d18ebd2a53529ae955d965cbb26e6d6a4abf3aae7cfcffac5b67fd7972e,0x1365dc01ec9b792e3d93772e172e533a4972e5cbe92b6c1b6cfb6cfea351e9652a2f833e394e00ea]) (by decide +kernel))
  have e6 : 6 = n46d6.length:=by decide +kernel
  have f7:=S n46cfg (nx:=n46x6) q6 e6 rfl
  have q7 : L n46T 7 n46d7:=(f7 n46d7 (Y n46h 34 64 [0x5ddedd37874de4f6e11c3b8fe2b8f128e8a51e4bcde3ebc7753ee10f8607caca77df7542253fb3eeaeaa574abb2c2ba50070d41bc4a0c10687e68f86cd776a86,0x40bb80386486f98003a64e69e69e61afa75c8674938df4b9c6fa5c35c33a433a428ddd32b5235bba7d46ec33b53774ee97b93bca4f708aeff92971eeeeee5727,0x1cadcf2709c289546d6cddd37ad8d8da34a974a435d2bbababba354a95366dd43a8b26e1ce42121ccc39987390c4b972c9bb9724bd3a73d399d24e9d9a6197361,0x324e5ba74ebc35c924b972e5fff7ffb9a24c1268b9a2f444cd68d0affeb91ae24b9777725cb9a244d535b54d75669a157658b6a5455b9d6ee0ddc19dc19d1a31,0xbf1f1f0fbef7bf6fa2b92e5c78495dddda294b96c8f8fce03de179a76fe69bf29769cb5c4f0cebf5e192f7bc4d3ebf5f0eef7b864bf1f5f1f0ef9bdf9ba64c9f,0xc43f46a0f68f06a07bd4018343c21fcaca928d344a4f7c95245209fd335a5aae2dbb3507bd54ae954c5b04b2574b21e7fdc7c78760f7da2]) (by decide +kernel))
  have e7 : 9 = n46d7.length:=by decide +kernel
  have f8:=S n46cfg (nx:=n46x7) q7 e7 rfl
  have q8 : L n46T 8 n46d8:=(f8 n46d8 (U 64 85 [0x59659688ea8e58e58e8d3a535935933939ce911a1159159139198e4d1951]) (by decide +kernel))
  exact hh3 n46B q8 (by decide +kernel)
def n47T:=0x3ea03ea03ea03ea
def n47R : List Nat:=[0,1,2,3]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n47Z : List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n0B n0L (by decide +kernel)) (zNil))))))
def n47C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 10 7 9 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n47d5:=F Wd 348 (Y n47w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 6:=by
  have f5:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 4) rfl rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh3 n47B q5 (by decide +kernel)
def n48T:=0xbf44e000bf44e
def n48R : List Nat:=[0,1,2,3,4]
def n48E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,0,16)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x22222222,4,[2,4,3],false),(0xcccccccc,6,[2,0,3,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xff00ff,6,[1,0,4,2],false),(0xffff,6,[2,3,0,1],true),(0x11111111,5,[2,3,4],false),(0x5050505,4,[1,3,4],false)]
def n48z1 : List SliceD:=[(0xaaaa5555,6,[1,2,3,0],false),(0xc0c0c0c,3,[4,0,3],true),(0xcc00cc,3,[4,0,2],true),(0xcccc3333,5,[2,3,0,1],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[2,3,0],true),(0xf000f,4,[1,4,0],true),(0xf0f,3,[1,0,3],false)]
def n48z2 : List SliceD:=[(0xff,3,[1,0,2],false),(0xa500a5,4,[1,4,0],false)]
def n48Z : List SliceD:=(n48z0 ++ (n48z1 ++ n48z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (zAppend (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x86420) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x46301) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86315) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x60824) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x4287) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n48R n48T n48z1 from zCons (mkMap (m:=0x86428) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x27014) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20714) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84387) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x2705) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40036) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n48R n48T n48z2 from zCons (mkMap (m:=0x624) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40626) n2B n2L (by decide +kernel)) (zNil)))))
def n48C:=(IC 16 (BC (C 65536 16 16777216 21 [0x100000200000180000000000280000380000300000800000580000400000780000500000700000080000680000480000])) (BC (C 65536 11 16777216 21 [0x390047028b65880000600000010065028569026945110041290021010045310021])))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[[],[2]],[1,2,3,6,10,12,13,14,15,16,17,19],[0,4,5,7,8,9,11,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 27 12 20 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48w : Code:=(J (J (J (V 154) (V 187)) (J (V 224) (V 271))) (J (J (J (V 334) (V 343)) (J (J (V 35) (V 339)) (J (V 348) (V 351)))) (J (J (J (V 352) (V 353)) (J (V 364) (V 306))) (V 311))))
def n48h : Code:=(J (J (J (J (J (V 12) (V 15)) (V 2)) (J (V 10) (J (V 13) (J (V 6) (V 14))))) (J (J (V 9) (J (J (V 16) (V 17)) (V 8))) (J (J (J (V 18) (V 22)) (J (V 23) (J (V 4) (V 20)))) (J (J (J (V 21) (V 25)) (J (J (V 7) (V 19)) (J (V 24) (V 26)))) (V 0))))) (J (V 3) (J (J (V 1) (J (V 11) (V 27))) (V 5))))
def n48d6:=F Wd 348 (Y n48w 364 512 [0xd7efb3391f940df9405])
def n48x6:=(B n48d6)
def n48d7:=F Wd 348 (Y n48w 364 512 [0x11e3fbca0])
def n48x7:=(B n48d7)
def n48d8:=F Wd 348 (Y n48w 364 512 [0xfca0])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 9:=by
  have f6:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 5) rfl rfl
  have q6 : L n48T 6 n48d6:=(f6 n48d6 (U 32 102 [0x31940140ca328d001a00392114a0c652a10038042308d5a90652a0a529743ce48029465014a010005c1445]) (by decide +kernel))
  have e6 : 4 = n48d6.length:=by decide +kernel
  have f7:=S n48cfg (nx:=n48x6) q6 e6 rfl
  have q7 : L n48T 7 n48d7:=(f7 n48d7 (Y n48h 27 64 [0x7abe67cfbcdeb3c5b79f858ce3f33e6b1bd63f1dc48993f45f5267a27996398d0d57769aabdb55558b6aaaab1518aae18d84d55555192a4546155555a8a4a8a4,0x15edefabbb736f]) (by decide +kernel))
  have e7 : 2 = n48d7.length:=by decide +kernel
  have f8:=S n48cfg (nx:=n48x7) q7 e7 rfl
  have q8 : L n48T 8 n48d8:=(f8 n48d8 (U 32 102 [0x16ef2d6de2dcddb5697ade97a5e97a56962dc9625a9625894b129]) (by decide +kernel))
  exact hh3 n48B q8 (by decide +kernel)
def n49T:=0x7f7820007f782
def n49R : List Nat:=[0,1,2,3,4]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0x11111111,4,[3,2,4],false),(0xaaaaaaaa,6,[2,3,1,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,7,[2,3,0,4],false),(0xf0f0f0f,6,[3,4,0,1],false),(0xff00ff,7,[4,1,0,2],false),(0xffff,6,[1,0,2,3],true),(0x22222222,3,[2,3,4],false)]
def n49z1 : List SliceD:=[(0xaa00aa,4,[1,4,2],false),(0xaaaa5555,5,[3,1,2,0],false),(0xaaaa,4,[1,3,2],true),(0x3030303,4,[4,0,3],true),(0xc0c0c0c,4,[3,4,0],false),(0xcc00cc,5,[0,2,4],false),(0xcccc,3,[3,0,2],false),(0xf000f,3,[4,0,1],false)]
def n49z2 : List SliceD:=[(0xf0f,3,[3,0,1],false),(0xff,4,[1,2,0],false),(0xa0a0505,4,[3,1,0],false)]
def n49Z : List SliceD:=(n49z0 ++ (n49z1 ++ n49z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (zAppend (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x62400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84361) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84216) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x42086) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x20857) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x8625) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x64301) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n49R n49T n49z1 from zCons (mkMap (m:=0x40631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x82648) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x4621) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x42016) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60412) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2714) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20064) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z2 from zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x437) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62046) n0B n0L (by decide +kernel)) (zNil))))))
def n49C:=(IC 16 (BC (C 65536 16 16777216 21 [0x290044580000180000200000000000400000680000080000800000480000700000880000780000600000100000380000])) (IC 16 (BC (C 65536 16 16777216 21 [0x2a44431100622a446a4900645900218a47404100472a6a441100425000002a81440a8f45090045890040610041510021])) (BC (C 65536 14 16777216 21 [0x2900611900619000002900433000002800008900472100452a816a61004529006a8a40472a6144590023]))))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[]],[1,7,8,9,10,12,13,14,15,16,17,18],[0,2,3,4,5,6,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 46 12 20 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (J (V 348) (J (V 334) (J (V 321) (V 349)))) (J (V 271) (J (V 187) (J (J (V 2) (V 5)) (J (V 12) (V 45)))))) (J (J (J (J (J (V 272) (J (V 32) (V 306))) (J (J (V 340) (V 342)) (J (V 350) (V 351)))) (V 132)) (V 224)) (J (V 311) (J (J (V 287) (J (J (V 353) (V 364)) (V 315))) (V 154)))))
def n49h : Code:=(J (J (J (J (V 10) (J (J (V 23) (J (V 3) (V 5))) (J (J (V 13) (V 26)) (J (V 33) (V 39))))) (J (V 14) (V 0))) (J (J (J (J (J (J (V 17) (V 19)) (J (V 29) (V 36))) (J (J (J (V 20) (V 24)) (J (V 31) (V 32))) (J (J (V 34) (V 42)) (J (V 43) (V 44))))) (J (V 8) (V 16))) (V 4)) (J (J (J (V 28) (J (V 15) (V 25))) (J (J (V 41) (V 45)) (V 6))) (V 22)))) (J (V 11) (J (J (J (V 18) (J (J (V 30) (J (V 21) (V 27))) (J (J (V 35) (V 37)) (J (V 38) (V 40))))) (J (V 7) (V 1))) (J (J (V 46) (J (V 12) (V 9))) (V 2)))))
def n49d4:=F Wd 348 (Y n49w 364 512 [0x3bbc2b88c16245ab21ab28430f7de])
def n49x4:=(B n49d4)
def n49d5:=F Wd 348 (Y n49w 364 512 [0x1633de2306b78ddabca2cf7e433df97823564e])
def n49x5:=(B n49d5)
def n49d6:=F Wd 348 (Y n49w 364 512 [0x1ddaade19f8a176357e43567e0d59b82355bce])
def n49x6:=(B n49d6)
def n49d7:=F Wd 348 (Y n49w 364 512 [0x28d56f0d5f90d56ff8355bee])
def n49x7:=(B n49d7)
def n49d8:=F Wd 348 (Y n49w 364 512 [0x2d56f])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 9:=by
  have f4:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 3) rfl rfl
  have q4 : L n49T 4 n49d4:=(f4 n49d4 (U 32 102 [0xd641c]) (by decide +kernel))
  have e4 : 5 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5 : L n49T 5 n49d5:=(f5 n49d5 (U 64 85 [0x122ae40e38e40b4502cb2cb40b2d02d0c5c72fc1964a58a01a6966da6f214b2cb2cb2cb440494b8b01202201bc56]) (by decide +kernel))
  have e5 : 6 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6 : L n49T 6 n49d6:=(f6 n49d6 (Y n49h 46 64 [0x2a7bda3be0420eef4ef04f424f4848521487c85215c4eaac894148ff5206318c7dc31e89443463293464d49a4d260a346e4651b9189f8ca3785aee3e39d647e,0x144c91113160b1c582c71531def333ef037bdef1378ef3fdc0dc0c631f8fd1c6371d0ec7b9c727262622227fe6298d4c69e9e9d9ef8762af2f3c3d8f379bde67,0x3b6d66a2cd466cc1c0a33c68f1ce7e1cecf4668cc2c2c519fb2f2e275caf3e07cb2]) (by decide +kernel))
  have e6 : 7 = n49d6.length:=by decide +kernel
  have f7:=S n49cfg (nx:=n49x6) q6 e6 rfl
  have q7 : L n49T 7 n49d7:=(f7 n49d7 (Y n49h 46 64 [0x2fbfffeaa4aaa4befaffabff81d5a5743b4d2a66d20bb7ffff6fffd5555775538ac554b54b4abb6db2d552f34af2aab79d505aa76e6b6f5db9fdb6fedeef6aaa,0xa7afd3e97feb05b71c395afb9755ba96bf2fbc5ff91d3813072647e044c0179d48104ca4086075207b789f6983799d36d369bdf7780cc3bbd7ef05fccd7ff7df,0x1ff5d65d556ad4b5d52ea974bf5d7ae975d65d7ebda7fed6b]) (by decide +kernel))
  have e7 : 4 = n49d7.length:=by decide +kernel
  have f8:=S n49cfg (nx:=n49x7) q7 e7 rfl
  have q8 : L n49T 8 n49d8:=(f8 n49d8 (U 64 85 [0xa49a09a4cc4c24ca0c24d26924924930d24ca6e22926820932f20c20d249c0d]) (by decide +kernel))
  exact hh3 n49B q8 (by decide +kernel)
def n50T:=0x7f007f007f007f0
def n50R : List Nat:=[0,1,2,3]
def n50E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n50B : Bp n50T n50R n50E:=by decide +kernel
def n50z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n50Z : List SliceD:=n50z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok : hh0 n50R n50T n50Z :=
  (show hh0 n50R n50T n50z0 from zCons (mkMap (m:=0x6241) n0B n0L (by decide +kernel)) (zNil))
def n50C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n50X:=cutIndex n50Z n50C
def n50t : Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 5 7 9 n50X:=hh2 n50B n50tp (hh1 _ _) (by decide +kernel)
def n50w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n50d4:=F Wd 348 (Y n50w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 5:=by
  have f4:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 3) rfl rfl
  have q4 : L n50T 4 n50d4:=(f4 n50d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh3 n50B q4 (by decide +kernel)
def n51T:=0x778077807780778
def n51R : List Nat:=[0,1,2,3]
def n51E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n51B : Bp n51T n51R n51E:=by decide +kernel
def n51z0 : List SliceD:=[(0xaaaa,6,[1,2,3],false),(0xf0f,4,[0,1,3],true),(0xff,4,[0,1,2],true)]
def n51Z : List SliceD:=n51z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51Z_ok : hh0 n51R n51T n51Z :=
  (show hh0 n51R n51T n51z0 from zCons (mkMap (m:=0x6421) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x653) n6B n6L (by decide +kernel)) (zNil))))
def n51C:=(BC (C 65536 8 2097152 24 [0x8022840108200821002208010c000010000000000]))
def n51X:=cutIndex n51Z n51C
def n51t : Tabs:=((Index.flatten n51C).map (mkCut true n51Z),[],[],[3,4,5,6,8,9,10],[0,1,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51tp : TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51cfg : Cf n51R n51T n51E n51t 8 7 9 n51X:=hh2 n51B n51tp (hh1 _ _) (by decide +kernel)
def n51w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n51d6:=F Wd 348 (Y n51w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51L : Lo n51R n51T 7:=by
  have f6:=S n51cfg (nx:=B []) (nl:=0) (Z n51T 5) rfl rfl
  have q6 : L n51T 6 n51d6:=(f6 n51d6 (U 8 170 [0x23cad518ca011008000000]) (by decide +kernel))
  exact hh3 n51B q6 (by decide +kernel)
def n52T:=0x3f7f48003f7f48
def n52R : List Nat:=[0,1,2,3,4]
def n52E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,0,16)]
theorem n52B : Bp n52T n52R n52E:=by decide +kernel
def n52z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[3,4,1,2],false),(0xcccccccc,7,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,4,3],true),(0xf0f0f0f0,6,[3,0,4,1],false),(0xff00ff,6,[0,1,2,4],true),(0xffff,6,[2,1,0,3],true),(0x44444444,4,[2,3,4],false)]
def n52z1 : List SliceD:=[(0xa0a0a0a,4,[4,1,3],true),(0x50505050,4,[1,3,4],false),(0xa0a0a0a0,4,[3,4,1],false),(0xaa55aa55,7,[1,2,0,4],false),(0x550055,4,[1,2,4],true),(0xaa00aa,3,[4,1,2],false),(0xaaaa5555,5,[1,2,3,0],false),(0xaaaa,3,[3,1,2],false)]
def n52z2 : List SliceD:=[(0xc0c0c0c,4,[4,0,3],true),(0xcccc,4,[2,3,0],true),(0xf00ff00f,5,[0,1,4,2],false),(0xf000f0,4,[4,0,1],false),(0xf0f0,3,[3,1,0],false),(0xff,4,[0,2,1],false),(0x84848484,4,[3,4,0],false),(0x88448844,6,[0,2,4],false)]
def n52Z : List SliceD:=(n52z0 ++ (n52z1 ++ n52z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52Z_ok : hh0 n52R n52T n52Z :=
  (zAppend (show hh0 n52R n52T n52z0 from zCons (mkMap (m:=0x86420) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x42861) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x69042) n50B n50L (by decide +kernel)) (zCons (mkMap (m:=0x62184) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x80752) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x8257) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n6B n6L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n52R n52T n52z1 from zCons (mkMap (m:=0x27041) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64120) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x42161) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n51B n51L (by decide +kernel)) (zCons (mkMap (m:=0x60530) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x20641) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x2641) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n52R n52T n52z2 from zCons (mkMap (m:=0x27014) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4217) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x20164) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x472) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x42616) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x62412) n23B n23L (by decide +kernel)) (zNil)))))))))))
def n52C:=(IC 16 (BC (C 65536 16 16777216 21 [0x600000980000100000880000800000200000300000080000b80000a80000500000000000a00000180000780000680000])) (IC 16 (BC (C 65536 16 16777216 21 [0x110065b00000900000910042190041010046810023190042110062700000480000380000110061400000580000280000])) (BC (C 65536 1 1048576 25 [0x90021]))))
def n52X:=cutIndex n52Z n52C
def n52t : Tabs:=((Index.flatten n52C).map (mkCut true n52Z),[],[[]],[3,6,8,9,10,11,12,13,14,16,17,18,19,20,21],[0,1,2,4,5,7,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52tp : TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52cfg : Cf n52R n52T n52E n52t 33 15 17 n52X:=hh2 n52B n52tp (hh1 _ _) (by decide +kernel)
def n52w : Code:=(J (J (J (J (J (V 274) (V 323)) (J (V 339) (V 349))) (V 348)) (J (V 154) (J (J (V 364) (V 5)) (J (V 28) (J (V 10) (V 139)))))) (J (J (V 187) (V 224)) (J (V 271) (V 311))))
def n52h : Code:=(J (J (J (V 4) (J (V 11) (J (J (V 21) (J (V 17) (V 0))) (J (V 13) (J (V 7) (V 19)))))) (V 2)) (J (J (J (J (V 8) (J (J (J (V 32) (J (V 22) (V 26))) (J (J (V 27) (V 28)) (J (V 29) (V 30)))) (V 9))) (J (V 12) (J (V 24) (V 33)))) (J (V 3) (J (V 18) (J (J (V 25) (V 10)) (J (V 15) (V 20)))))) (J (V 6) (J (V 5) (J (J (J (V 23) (V 31)) (J (V 14) (V 16))) (V 1))))))
def n52d6:=F Wd 348 (Y n52w 364 512 [0x3c0e953ba5d6])
def n52x6:=(B n52d6)
def n52d7:=F Wd 348 (Y n52w 364 512 [0xc3ba623ba54ee95f4ee94e9dd29e9dd38ee956])
def n52x7:=(B n52d7)
def n52d8:=F Wd 348 (Y n52w 364 512 [0xf74a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52L : Lo n52R n52T 9:=by
  have f6:=S n52cfg (nx:=B []) (nl:=0) (Z n52T 5) rfl rfl
  have q6 : L n52T 6 n52d6:=(f6 n52d6 (U 32 102 [0x8c6018c620046318fc31accb1886300c0492f06e0c78ce03830463c6338ce365d633909038]) (by decide +kernel))
  have e6 : 2 = n52d6.length:=by decide +kernel
  have f7:=S n52cfg (nx:=n52x6) q6 e6 rfl
  have q7 : L n52T 7 n52d7:=(f7 n52d7 (Y n52h 33 64 [0x11e9691e62478f0842c3d060300ffa123c7dbffdaff76bbfa53f7f52dbf5dfeb5223e108f8fbf80f7e019f00cf81f7e027e038fbf80b3e05f01ff0fbf013e001f,0x5ad76ed7736a9aed746ba97d4f55254950a9ea56d5cb2cab57565445688e455a5c5ad7576bb9566bb5d1af2b5a8b95aa545a45a0b4eb4db6f131b87931b4a5b,0xa67af4cf9eec3761b6db6db622bd7bd9e2294cf7af57bd5f5553d222222224f540070000e0554270000f53d4f53d553d4f50a6dba97d346aa9a23688e4aa7879,0x10e210bbb6db777776bb76bb485dfe05a52dfc4b6fc77f8d6db6db6db6ee6ee6db6db6dcf68db6db6db]) (by decide +kernel))
  have e7 : 7 = n52d7.length:=by decide +kernel
  have f8:=S n52cfg (nx:=n52x7) q7 e7 rfl
  have q8 : L n52T 8 n52d8:=(f8 n52d8 (U 64 85 [0x25099026328942429024d1c940d1d01cd28a34d22286720945121020a2253481c834d]) (by decide +kernel))
  exact hh3 n52B q8 (by decide +kernel)
def n53T:=0x3da03da03da03da
def n53R : List Nat:=[0,1,2,3]
def n53E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n53B : Bp n53T n53R n53E:=by decide +kernel
def n53z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[0,1,2],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,4,[3,0,1],true),(0xcc33,4,[0,2,1],false)]
def n53Z : List SliceD:=n53z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53Z_ok : hh0 n53R n53T n53Z :=
  (show hh0 n53R n53T n53z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x643) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n2B n2L (by decide +kernel)) (zNil)))))))))
def n53C:=(IC 16 (BC (C 65536 16 4194304 23 [0x401139004184008210047840088100474400868000004008780000c00001000008000018000000000080000])) (BC (C 65536 2 4194304 23 [0xa4008510022])))
def n53X:=cutIndex n53Z n53C
def n53t : Tabs:=((Index.flatten n53C).map (mkCut true n53Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53tp : TabsP true n53R n53T n53t :=
  mkTabsP (cutsGood n53Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53cfg : Cf n53R n53T n53E n53t 18 7 9 n53X:=hh2 n53B n53tp (hh1 _ _) (by decide +kernel)
def n53w : Code:=(J (J (V 271) (J (J (J (V 306) (J (J (V 309) (V 364)) (V 82))) (V 294)) (V 187))) (J (J (J (J (V 350) (J (V 94) (V 248))) (J (V 260) (J (V 351) (V 352)))) (J (V 154) (J (V 349) (J (J (V 21) (V 28)) (J (V 30) (V 59)))))) (J (V 224) (J (J (J (J (V 281) (V 300)) (J (J (V 27) (V 29)) (J (V 52) (V 60)))) (J (J (J (V 89) (V 95)) (J (V 183) (V 184))) (J (J (V 189) (V 210)) (J (V 218) (V 280))))) (V 348)))))
def n53h : Code:=(J (J (J (J (V 4) (J (J (V 7) (V 11)) (V 12))) (V 2)) (V 0)) (J (J (J (J (J (J (V 14) (V 16)) (J (J (V 8) (V 13)) (J (V 15) (V 17)))) (V 6)) (J (J (V 5) (V 10)) (V 9))) (V 3)) (J (V 1) (V 18))))
def n53d3:=F Wd 348 (Y n53w 364 512 [0x341defaf768f8d1fbf4f3d])
def n53x3:=(B n53d3)
def n53d4:=F Wd 348 (Y n53w 364 512 [0x42271092e438c2337cd10f5d7c5c8c23cb2ff436d0f34611e547c7945fe879a21931cb978f2f3fd0f34797ef8f2b3f8f2bdf1e5a7f1396ef8f293f8979a3d91d,0x684b6d0ddf7d0d5fe3896d109])
def n53x4:=(B n53d4)
def n53d5:=F Wd 348 (Y n53w 364 512 [0x343de2e63f343225931611dbe5f1e5cbc796ef8f1d])
def n53x5:=(B n53d5)
def n53d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53L : Lo n53R n53T 7:=by
  have f3:=S n53cfg (nx:=B []) (nl:=0) (Z n53T 2) rfl rfl
  have q3 : L n53T 3 n53d3:=(f3 n53d3 (U 16 128 [0xe]) (by decide +kernel))
  have e3 : 4 = n53d3.length:=by decide +kernel
  have f4:=S n53cfg (nx:=n53x3) q3 e3 rfl
  have q4 : L n53T 4 n53d4:=(f4 n53d4 (U 32 102 [0x4869001e04b9a9488613b1956198c02a60025744a5630a80a02d4a02d41030752cc1200401]) (by decide +kernel))
  have e4 : 31 = n53d4.length:=by decide +kernel
  have f5:=S n53cfg (nx:=n53x4) q4 e4 rfl
  have q5 : L n53T 5 n53d5:=(f5 n53d5 (Y n53h 18 64 [0x92485be484c04fe1e73e1af9044b7acdff40e7afbaaa4e94f598f49b9d54e8efc6213225def1cf653e4811d4b248afb6c90251e3a96db6da97829f835b6db6db,0x5b6d7abfdb6c7e2f577cdcdb6bdf387cc96d964be6f278d5c27e0efb3ce76c62df957918c63685be73b66cfa90fa0f41066d4dce9ce738afeaf55f67]) (by decide +kernel))
  have e5 : 10 = n53d5.length:=by decide +kernel
  have f6:=S n53cfg (nx:=n53x5) q5 e5 rfl
  have q6 : L n53T 6 n53d6:=(f6 n53d6 (U 32 102 [0x73d0c64c8e84b90720ef01406c1206a1]) (by decide +kernel))
  exact hh3 n53B q6 (by decide +kernel)
def n54T:=0x2ef5ee002ef5ee
def n54R : List Nat:=[0,1,2,3,4]
def n54E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,0,8),(4,6,22)]
theorem n54B : Bp n54T n54R n54E:=by decide +kernel
def n54z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[4,2,1,3],true),(0x33333333,5,[2,3,4,0],false),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,5,[1,0,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[4,1,2,0],true),(0xffff,5,[0,3,1,2],true)]
def n54z1 : List SliceD:=[(0xffff0000,4,[0,1,2,3],false),(0x99999999,6,[3,2,0,4],false),(0x88888888,3,[3,2,4],false),(0xa5a5a5a5,6,[0,3,1,4],true),(0x5050505,3,[1,3,4],false),(0xaaaa5555,6,[2,3,1,0],true),(0x3030303,4,[0,4,3],false),(0x30303030,3,[0,3,4],false)]
def n54z2 : List SliceD:=[(0xcccc3333,7,[0,2,3,1],false),(0x3333,4,[0,2,3],true),(0xf000f0,3,[0,1,4],false),(0xf0f,4,[3,1,0],true),(0xff0000,3,[0,1,2],false)]
def n54Z : List SliceD:=(n54z0 ++ (n54z1 ++ n54z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54Z_ok : hh0 n54R n54T n54Z :=
  (zAppend (show hh0 n54R n54T n54z0 from zCons (mkMap (m:=0x84620) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x29571) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x65209) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x92417) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4863) n9B n9L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n54R n54T n54z1 from zCons (mkMap (m:=0x18642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x83477) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94363) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94369) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n54R n54T n54z2 from zCons (mkMap (m:=0x86482) n53B n53L (by decide +kernel)) (zCons (mkMap (m:=0x6403) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60142) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2047) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n1B n1L (by decide +kernel)) (zNil))))))))
def n54C:=(IC 16 (BC (C 65536 16 16777216 21 [0x480000380000200000390041880000a00000400000100000780000810069280000600000080000000000300000180000])) (BC (C 65536 13 16777216 21 [0x98000039004721006299002129004581006a390045210061700000680000900000580000500000])))
def n54X:=cutIndex n54Z n54C
def n54t : Tabs:=((Index.flatten n54C).map (mkCut true n54Z),[],[[]],[1,2,3,5,6,7,8,10,12,13,14,15,17,18,19,21],[0,4,9,11,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54tp : TabsP true n54R n54T n54t :=
  mkTabsP (cutsGood n54Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54cfg : Cf n54R n54T n54E n54t 29 16 16 n54X:=hh2 n54B n54tp (hh1 _ _) (by decide +kernel)
def n54w : Code:=(J (J (J (J (J (J (J (V 113) (V 193)) (J (V 197) (V 219))) (J (J (V 240) (V 248)) (J (V 323) (V 339)))) (V 300)) (V 348)) (J (V 154) (V 224))) (J (J (J (J (J (J (V 351) (V 353)) (V 24)) (V 349)) (J (J (V 306) (V 352)) (J (J (V 364) (V 14)) (J (V 21) (V 54))))) (V 271)) (J (V 311) (J (V 187) (J (J (J (V 148) (V 210)) (J (V 294) (V 350))) (J (J (J (V 11) (V 15)) (J (V 27) (V 52))) (J (J (V 60) (V 64)) (J (V 66) (V 91)))))))))
def n54h : Code:=(J (J (J (J (J (V 13) (V 14)) (J (V 24) (V 18))) (V 2)) (J (J (V 10) (J (J (J (V 6) (V 26)) (J (J (V 15) (V 20)) (J (V 25) (J (V 12) (V 17))))) (V 4))) (V 0))) (J (J (J (V 7) (V 29)) (V 3)) (J (J (J (V 8) (J (V 21) (J (J (J (V 19) (V 23)) (V 22)) (J (V 27) (J (V 28) (V 11)))))) (V 5)) (J (J (V 9) (V 16)) (V 1)))))
def n54d4:=F Wd 348 (Y n54w 364 512 [0x931959])
def n54x4:=(B n54d4)
def n54d5:=F Wd 348 (Y n54w 364 512 [0x5931a2e2e08bb9045dd022e90751dd3dc7c75d3fc75d5fc7177bae8fe38cbcc75d6fc773a5f8d7dca18e2e5177285ccb9d4fc8b959])
def n54x5:=(B n54d5)
def n54d6:=F Wd 348 (Y n54w 364 512 [0x2e2e8f082c1d2c9a5c52d7d02ed0dbddd3dd4773a1f1dce804773aff8ee75e63b9431dce9cc773a1f])
def n54x6:=(B n54d6)
def n54d7:=F Wd 348 (Y n54w 364 512 [0x1773a])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54L : Lo n54R n54T 8:=by
  have f4:=S n54cfg (nx:=B []) (nl:=0) (Z n54T 3) rfl rfl
  have q4 : L n54T 4 n54d4:=(f4 n54d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n54d4.length:=by decide +kernel
  have f5:=S n54cfg (nx:=n54x4) q4 e4 rfl
  have q5 : L n54T 5 n54d5:=(f5 n54d5 (U 32 102 [0x318ee71556318c57150001a04ab5802b008020000a50842380ce791e121c0652800038258c1c0502b38562b4c63070140008cf2028005740a]) (by decide +kernel))
  have e5 : 18 = n54d5.length:=by decide +kernel
  have f6:=S n54cfg (nx:=n54x5) q5 e5 rfl
  have q6 : L n54T 6 n54d6:=(f6 n54d6 (Y n54h 29 64 [0x4f7f77631bd5cebb96c2f2f12195f81f732273f7e619f942329cc48450c622223188c62fcc130be4935087966a5c19a487fff3e0f0ff3fffeaefc63f856ff96c,0xdfb1cdda0d5cea1eda93e76d3236db34ff93e4a64a1e59a970632156924fff965e953d901ab6a9bb477b6c9d6dbe3fb62c7dfb5af0ada5b2cbeeeffe49f1b12b,0x6ef4577777f7af088dd381b2cb06999f6843619675ec0da11c5acf6c31efdb193b2cbed7a7b092edd6b6f0cdcadb67cc5a7bababf20df5b7d5b6cb97b4f61629,0x12c2accbcbc631e0b09cd38dad94e49fc5d38fb95ecefb5fe09bfdf174ffce47f3fd127b3d80fac7c245659215bf3cdbb41747d6b6e57b6c3c2b7b6f49eee10,0x39d9]) (by decide +kernel))
  have e6 : 15 = n54d6.length:=by decide +kernel
  have f7:=S n54cfg (nx:=n54x6) q6 e6 rfl
  have q7 : L n54T 7 n54d7:=(f7 n54d7 (U 64 85 [0x39da8e38d70d80da0d3882ce85f22b9c834850d393a4e89e9a335194d20f908]) (by decide +kernel))
  exact hh3 n54B q7 (by decide +kernel)
def n55T:=0x8ae08ae08ae08ae
def n55R : List Nat:=[0,1,2,3]
def n55E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n55B : Bp n55T n55R n55E:=by decide +kernel
def n55z0 : List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n55Z : List SliceD:=n55z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55Z_ok : hh0 n55R n55T n55Z :=
  (show hh0 n55R n55T n55z0 from zCons (mkMap (m:=0x4216) n25B n25L (by decide +kernel)) (zNil))
def n55C:=(BC (C 65536 1 2 512 [0x0]))
def n55X:=cutIndex n55Z n55C
def n55t : Tabs:=((Index.flatten n55C).map (mkCut true n55Z),[],[],[1,2,3,5,7,11],[0,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55tp : TabsP true n55R n55T n55t :=
  mkTabsP (cutsGood n55Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55cfg : Cf n55R n55T n55E n55t 1 6 10 n55X:=hh2 n55B n55tp (hh1 _ _) (by decide +kernel)
def n55w : Code:=(J (J (V 224) (V 271)) (J (V 364) (J (V 154) (V 187))))
def n55d4:=F Wd 348 (Y n55w 364 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55L : Lo n55R n55T 5:=by
  have f4:=S n55cfg (nx:=B []) (nl:=0) (Z n55T 3) rfl rfl
  have q4 : L n55T 4 n55d4:=(f4 n55d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n55B q4 (by decide +kernel)
def n56T:=0x2e7f2e002e7f2e
def n56R : List Nat:=[0,1,2,3,4]
def n56E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem n56B : Bp n56T n56R n56E:=by decide +kernel
def n56z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,4,[4,3,0,2],false),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,5,[0,3,1,4],false),(0xff,3,[0,1,2],false),(0xffff,5,[0,1,3,2],true),(0xffff0000,4,[0,1,2,3],false)]
def n56z1 : List SliceD:=[(0x5050505,3,[1,3,4],false),(0x30303030,3,[0,3,4],false)]
def n56Z : List SliceD:=(n56z0 ++ n56z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56Z_ok : hh0 n56R n56T n56Z :=
  (zAppend (show hh0 n56R n56T n56z0 from zCons (mkMap (m:=0x84620) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x35816) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x642) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6943) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n56R n56T n56z1 from zCons (mkMap (m:=0x64020) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n1B n1L (by decide +kernel)) (zNil))))
def n56C:=(BC (C 65536 13 8388608 22 [0x2100666000012000010000031006462008260000200000080000000000e0000140000100000]))
def n56X:=cutIndex n56Z n56C
def n56t : Tabs:=((Index.flatten n56C).map (mkCut true n56Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,14,17,18,19,21],[0,4,6,7,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56tp : TabsP true n56R n56T n56t :=
  mkTabsP (cutsGood n56Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56cfg : Cf n56R n56T n56E n56t 13 15 17 n56X:=hh2 n56B n56tp (hh1 _ _) (by decide +kernel)
def n56w : Code:=(J (J (V 271) (J (V 224) (V 311))) (J (J (V 154) (J (V 11) (V 172))) (J (J (J (V 294) (V 348)) (J (V 349) (V 364))) (V 187))))
def n56d4:=F Wd 348 (Y n56w 364 512 [0x13e95])
def n56x4:=(B n56d4)
def n56d5:=F Wd 348 (Y n56w 364 512 [0x1c3175e3e998b95])
def n56x5:=(B n56d5)
def n56d6:=F Wd 348 (Y n56w 364 512 [0x70b9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56L : Lo n56R n56T 7:=by
  have f4:=S n56cfg (nx:=B []) (nl:=0) (Z n56T 3) rfl rfl
  have q4 : L n56T 4 n56d4:=(f4 n56d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n56d4.length:=by decide +kernel
  have f5:=S n56cfg (nx:=n56x4) q4 e4 rfl
  have q5 : L n56T 5 n56d5:=(f5 n56d5 (U 16 128 [0x217d8400640cd12]) (by decide +kernel))
  have e5 : 3 = n56d5.length:=by decide +kernel
  have f6:=S n56cfg (nx:=n56x5) q5 e5 rfl
  have q6 : L n56T 6 n56d6:=(f6 n56d6 (U 16 128 [0x1d22b1162616a6020404040940e6132313f363534303]) (by decide +kernel))
  exact hh3 n56B q6 (by decide +kernel)
def n57T:=0xef1ee000ef1ee
def n57R : List Nat:=[0,1,2,3,4]
def n57E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,0,8),(4,5,21)]
theorem n57B : Bp n57T n57R n57E:=by decide +kernel
def n57z0 : List SliceD:=[(0x55555555,6,[3,2,1,4],false),(0x22222222,3,[3,2,4],false),(0x44444444,3,[3,2,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xffff,5,[3,0,1,2],true),(0x5050505,4,[1,4,3],false),(0x3030303,4,[0,4,3],false)]
def n57Z : List SliceD:=n57z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57Z_ok : hh0 n57R n57T n57Z :=
  (show hh0 n57R n57T n57z0 from zCons (mkMap (m:=0x83470) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x3864) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zNil))))))))
def n57C:=(BC (C 65536 7 4194304 23 [0x2000006000010000000000300000a0000080000]))
def n57X:=cutIndex n57Z n57C
def n57t : Tabs:=((Index.flatten n57C).map (mkCut true n57Z),[],[],[1,2,3,5,6,7,8,12,13,14,15,17,18,19],[0,4,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57tp : TabsP true n57R n57T n57t :=
  mkTabsP (cutsGood n57Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57cfg : Cf n57R n57T n57E n57t 7 14 18 n57X:=hh2 n57B n57tp (hh1 _ _) (by decide +kernel)
def n57w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n57d6:=F Wd 348 (Y n57w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57L : Lo n57R n57T 7:=by
  have f6:=S n57cfg (nx:=B []) (nl:=0) (Z n57T 5) rfl rfl
  have q6 : L n57T 6 n57d6:=(f6 n57d6 (U 8 170 [0x6db5b6db6c104104100820820821043440]) (by decide +kernel))
  exact hh3 n57B q6 (by decide +kernel)
def n58T:=0x6f206f206f206f2
def n58R : List Nat:=[0,1,2,3]
def n58E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n58B : Bp n58T n58R n58E:=by decide +kernel
def n58z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false),(0xff00,4,[0,1,2],false),(0xc3c3,3,[0,1,3],false)]
def n58Z : List SliceD:=n58z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58Z_ok : hh0 n58R n58T n58Z :=
  (show hh0 n58R n58T n58z0 from zCons (mkMap (m:=0x6250) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n1B n1L (by decide +kernel)) (zNil))))))))
def n58C:=(IC 16 (BC (C 65536 16 4194304 23 [0x4008e1002364008d90021a401041004709a08410021600002800008000000000040000290045a4010880000])) (BC (C 65536 4 4194304 23 [0x84011010044a4011b00000])))
def n58X:=cutIndex n58Z n58C
def n58t : Tabs:=((Index.flatten n58C).map (mkCut true n58Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58tp : TabsP true n58R n58T n58t :=
  mkTabsP (cutsGood n58Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58cfg : Cf n58R n58T n58E n58t 20 7 9 n58X:=hh2 n58B n58tp (hh1 _ _) (by decide +kernel)
def n58w : Code:=(J (J (V 271) (J (V 348) (J (J (V 349) (V 351)) (J (J (V 45) (V 232)) (J (V 240) (V 244)))))) (J (J (V 187) (J (J (J (V 257) (V 260)) (J (V 350) (J (V 54) (V 104)))) (J (J (J (V 159) (V 167)) (J (V 177) (V 236))) (J (J (V 238) (V 364)) (V 47))))) (J (V 224) (J (V 154) (J (V 248) (J (V 113) (V 180)))))))
def n58h : Code:=(J (J (J (V 7) (J (J (V 17) (V 1)) (J (V 2) (J (V 12) (J (J (V 9) (V 10)) (J (V 14) (V 16))))))) (J (V 20) (V 4))) (J (J (V 3) (V 5)) (J (J (V 6) (J (J (V 15) (J (J (V 18) (V 19)) (V 13))) (J (V 8) (V 11)))) (V 0))))
def n58d3:=F Wd 348 (Y n58w 364 512 [0x20af2b6b2e879fd])
def n58x3:=(B n58d3)
def n58d4:=F Wd 348 (Y n58w 364 512 [0x8ff9943d9fd0f656a05b1f587ac1db17326199ae895bbe8b9aa31ae61bbfea19fce])
def n58x4:=(B n58d4)
def n58d5:=F Wd 348 (Y n58w 364 512 [0x47b2895987b2619fdd0cbbe865faa1976a86a8cbfa864e])
def n58x5:=(B n58d5)
def n58d6:=F Wd 348 ((U 512 56 [0x87b81769a]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58L : Lo n58R n58T 7:=by
  have f3:=S n58cfg (nx:=B []) (nl:=0) (Z n58T 2) rfl rfl
  have q3 : L n58T 3 n58d3:=(f3 n58d3 (U 16 128 [0x9]) (by decide +kernel))
  have e3 : 3 = n58d3.length:=by decide +kernel
  have f4:=S n58cfg (nx:=n58x3) q3 e3 rfl
  have q4 : L n58T 4 n58d4:=(f4 n58d4 (U 32 102 [0xb6388760128101aa2184081a8b4]) (by decide +kernel))
  have e4 : 14 = n58d4.length:=by decide +kernel
  have f5:=S n58cfg (nx:=n58x4) q4 e4 rfl
  have q5 : L n58T 5 n58d5:=(f5 n58d5 (Y n58h 20 64 [0x13f7b8b9e3fe46f8ffd95cfdedae7fe6676db4e99900eff5212aa8842ed2ed2d7448400595910487f0804da4b05a44c824efcda52eba5145aedbaeed4d4d76db6,0x7f7e157beeed9cefb8139fbe9cb6b9406300ac65143098c6c361bb5bb5be7dd5f0fcdbfbfbffb7dfef8eac932419a5e44951408acfdc9be2a9847ffdf7]) (by decide +kernel))
  have e5 : 10 = n58d5.length:=by decide +kernel
  have f6:=S n58cfg (nx:=n58x5) q5 e5 rfl
  have q6 : L n58T 6 n58d6:=(f6 n58d6 (U 32 102 [0xb98c5398da3dabc39726310b427764c10e4]) (by decide +kernel))
  exact hh3 n58B q6 (by decide +kernel)
def n59T:=0x2eff0e002eff0e
def n59R : List Nat:=[0,1,2,3,4]
def n59E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,5,21)]
theorem n59B : Bp n59T n59R n59E:=by decide +kernel
def n59z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,5,[1,3,2,4],true),(0x33333333,5,[2,3,0,4],false),(0x44444444,3,[2,3,4],false),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff,4,[0,1,4,2],false),(0xffff0000,4,[0,1,2,3],false)]
def n59z1 : List SliceD:=[(0x88888888,3,[2,3,4],false),(0xa5a5a5a5,7,[1,0,3,4],false),(0x3030303,3,[0,3,4],false),(0xff0000,3,[0,1,2],false)]
def n59Z : List SliceD:=(n59z0 ++ n59z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59Z_ok : hh0 n59R n59T n59Z :=
  (zAppend (show hh0 n59R n59T n59z0 from zCons (mkMap (m:=0x84620) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x94721) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84307) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x82165) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x70842) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n59R n59T n59z1 from zCons (mkMap (m:=0x64311) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n58B n58L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n1B n1L (by decide +kernel)) (zNil))))))
def n59C:=(BC (C 65536 13 8388608 22 [0x5800005000012401068000038000092008d00000080000080000400000c0000000000180000]))
def n59X:=cutIndex n59Z n59C
def n59t : Tabs:=((Index.flatten n59C).map (mkCut true n59Z),[],[],[1,2,3,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,5,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59tp : TabsP true n59R n59T n59t :=
  mkTabsP (cutsGood n59Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59cfg : Cf n59R n59T n59E n59t 13 15 17 n59X:=hh2 n59B n59tp (hh1 _ _) (by decide +kernel)
def n59w : Code:=(J (J (V 311) (V 364)) (J (J (V 154) (V 187)) (J (V 224) (V 271))))
def n59d6:=F Wd 348 (Y n59w 364 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n59L : Lo n59R n59T 7:=by
  have f6:=S n59cfg (nx:=B []) (nl:=0) (Z n59T 5) rfl rfl
  have q6 : L n59T 6 n59d6:=(f6 n59d6 (U 16 128 [0xc282b383273bb30889259a02390361812714613161051401]) (by decide +kernel))
  exact hh3 n59B q6 (by decide +kernel)
def n60T:=0x2fee2a002fee2a
def n60R : List Nat:=[0,1,2,3,4]
def n60E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,2,10),(4,0,16)]
theorem n60B : Bp n60T n60R n60E:=by decide +kernel
def n60z0 : List SliceD:=[(0x55555555,5,[3,4,1,2],false),(0xaaaaaaaa,4,[2,3,1,4],true),(0x33333333,4,[3,4,2,0],false),(0xcccccccc,5,[0,3,2,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff,4,[0,4,1,2],false),(0xffff,4,[3,1,2,0],true)]
def n60z1 : List SliceD:=[(0x44444444,4,[3,2,4],false),(0x88888888,3,[2,3,4],false),(0xa5a5a5a5,7,[0,1,3,4],false),(0x5050505,4,[4,1,3],false),(0xa0a0a0a0,3,[1,3,4],false),(0x3030303,3,[0,4,3],false),(0xf0f0,3,[0,1,3],true),(0xa0a05050,5,[1,3,0],false)]
def n60Z : List SliceD:=(n60z0 ++ n60z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60Z_ok : hh0 n60R n60T n60Z :=
  (zAppend (show hh0 n60R n60T n60z0 from zCons (mkMap (m:=0x42870) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x53609) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x49036) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84137) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x3758) n8B n8L (by decide +kernel)) (zNil))))))))) (show hh0 n60R n60T n60z1 from zCons (mkMap (m:=0x62410) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86242) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x26050) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64131) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64126) n18B n18L (by decide +kernel)) (zNil))))))))))
def n60C:=(IC 16 (BC (C 65536 16 8388608 22 [0x5200cdc00002c00004000003000014401a500000680000500000e000000000060000090000020000080000300000])) (BC (C 65536 8 8388608 22 [0xf2008c64011c080319900450200c204011c08020780000])))
def n60X:=cutIndex n60Z n60C
def n60t : Tabs:=((Index.flatten n60C).map (mkCut true n60Z),[],[[]],[1,3,5,9,10,11,13,14,15,16,17,18,19,21],[0,2,4,6,7,8,12,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60tp : TabsP true n60R n60T n60t :=
  mkTabsP (cutsGood n60Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60cfg : Cf n60R n60T n60E n60t 24 14 18 n60X:=hh2 n60B n60tp (hh1 _ _) (by decide +kernel)
def n60w : Code:=(J (J (J (J (J (J (J (V 113) (V 183)) (J (V 185) (V 207))) (J (J (V 273) (V 294)) (J (V 299) (V 312)))) (J (V 349) (J (J (V 320) (V 326)) (V 11)))) (V 154)) (J (V 224) (V 187))) (J (J (V 271) (J (J (J (V 265) (V 323)) (J (V 339) (V 351))) (J (J (V 352) (V 353)) (J (J (V 364) (V 8)) (V 31))))) (J (V 311) (J (V 348) (J (J (V 306) (J (V 24) (V 28))) (J (J (V 34) (V 180)) (J (V 350) (J (V 13) (V 25)))))))))
def n60h : Code:=(J (J (J (J (V 9) (J (V 14) (V 11))) (V 24)) (J (J (V 6) (V 5)) (J (J (J (J (V 16) (V 20)) (J (V 19) (V 22))) (V 7)) (V 8)))) (J (J (V 2) (J (V 4) (J (V 3) (J (J (J (V 10) (J (V 12) (V 17))) (V 13)) (J (V 21) (J (J (V 18) (V 23)) (V 15))))))) (J (V 1) (V 0))))
def n60d4:=F Wd 348 ((U 256 64 [0xe0bb9a220b]).take 5)
def n60x4:=(B n60d4)
def n60d5:=F Wd 348 (Y n60w 364 512 [0xb2b067559e5fd8b4c5bc19ad81ac81d6522ac865408ecad0fbb5afcf5d5674433a7bbdd953fdd9e7562ad10d69eaf76568fef295a70ecf3a5d])
def n60x5:=(B n60d5)
def n60d6:=F Wd 348 (Y n60w 364 512 [0x2cf2fd5b6566ba075645590cac810cad7e3b2b400ecad3d7674deecad17bb2b4e1d95a5d])
def n60x6:=(B n60d6)
def n60d7:=F Wd 348 (Y n60w 364 512 [0xb2b4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60L : Lo n60R n60T 8:=by
  have f4:=S n60cfg (nx:=B []) (nl:=0) (Z n60T 3) rfl rfl
  have q4 : L n60T 4 n60d4:=(f4 n60d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n60d4.length:=by decide +kernel
  have f5:=S n60cfg (nx:=n60x4) q4 e4 rfl
  have q5 : L n60T 5 n60d5:=(f5 n60d5 (U 32 102 [0x806110803221ce2a081160a4400031e1e5]) (by decide +kernel))
  have e5 : 20 = n60d5.length:=by decide +kernel
  have f6:=S n60cfg (nx:=n60x5) q5 e5 rfl
  have q6 : L n60T 6 n60d6:=(f6 n60d6 (Y n60h 24 64 [0x39bdd7b75ef7b77f3dcdc01c01d600eeee7bc1cdc7273b1e3b6de09cf1b5f356dd12cbfffbfbfdf5983bff0efecbfbed744fe62136de399f5b5f72c7cd5b744b,0x1a0dcfe4364c9f7347cd5b669d0665c33fedf7cc9d31f61cdd95b6f3acd3aae32ffe4923443c8293652596924b977e21b90cfc74b8949935d124fcf04f9bb377e,0x1ea99537e445cbaf2f412a8d6d668d1a8a13d9924b15240add5692c9248d12ad25a848d292b75705a4c70ba2493cb4fe5cbfe48ff87eb75ee4fde9de3b59490d7,0x550a847aa70004312322d1956d6eec8dd532a15557a65]) (by decide +kernel))
  have e6 : 13 = n60d6.length:=by decide +kernel
  have f7:=S n60cfg (nx:=n60x6) q6 e6 rfl
  have q7 : L n60T 7 n60d7:=(f7 n60d7 (U 64 85 [0x7198e01c91c91db2641c92d82df2da2de2c72c94058857458452451c53052c5]) (by decide +kernel))
  exact hh3 n60B q7 (by decide +kernel)
def n61T:=0xaf83a3ffaab3a2
def n61R : List Nat:=[0,1,2,3,4,5]
def n61E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,3,19),(5,0,32)]
theorem n61B : Bp n61T n61R n61E:=by decide +kernel
def n61z0 : List SliceD:=[(0x5555555555555555,7,[4,1,5,2,3],false),(0x3333333333333333,7,[2,4,3,5,0],true),(0xcccccccccccccccc,8,[5,3,2,0,4],false),(0xf0f0f0f0f0f0f0f,7,[0,3,5,4,1],false),(0xf0f0f0f0f0f0f0f0,5,[5,1,4,3,0],true),(0xff00ff00ff00ff,5,[1,5,2,4,0],true),(0xff00ff00ff00ff00,7,[0,2,4,1,5],true),(0xffff0000ffff,8,[5,3,2,0,1],false)]
def n61z1 : List SliceD:=[(0x3333000033330000,5,[2,3,0,5],true),(0xffffffff,5,[1,3,2,4,0],true),(0xffffffff00000000,8,[1,0,2,4,3],false),(0x9999999999999999,9,[4,3,5,2,0],true),(0x1111111111111111,5,[4,5,2,3],false),(0x4444444444444444,5,[3,2,5,4],false),(0x8888888888888888,4,[5,4,3,2],true),(0xa5a5a5a5a5a5a5a5,9,[4,1,3,5,0],true)]
def n61z2 : List SliceD:=[(0x505050505050505,6,[3,5,4,1],false),(0xa0a0a0a0a0a0a0a,4,[5,4,3,1],true),(0xaa55aa55aa55aa55,9,[4,1,2,5,0],false),(0x5500550055005500,4,[1,4,2,5],false),(0xaa00aa00aa00aa00,6,[1,4,2,5],true),(0x555500005555,4,[3,5,2,1],false),(0xaaaa0000aaaa,5,[1,3,5,2],true),(0x1111000011110000,4,[3,2,5],false)]
def n61z3 : List SliceD:=[(0xaaaaaaaa55555555,9,[2,4,1,3,0],false),(0x5555555500000000,4,[1,4,3,2],false),(0xaaaaaaaa00000000,6,[1,4,2,3],true),(0x303030303030303,5,[3,5,0,4],true),(0xc0c0c0c0c0c0c0c,5,[0,3,5,4],false),(0x303000003030,3,[0,3,5],false),(0xc0c0c0c0c0c0c0c0,4,[5,3,4,0],true),(0xcc33cc33cc33cc33,8,[5,4,2,1,0],true)]
def n61z4 : List SliceD:=[(0xcc00cc00cc00cc,4,[4,2,5,0],false),(0xcc00cc00cc00cc00,4,[2,4,0,5],false),(0xcccc3333cccc3333,7,[2,1,3,5,0],true),(0x333300003333,5,[3,5,0,2],true),(0xcccc0000cccc0000,5,[2,3,0,5],true),(0xcccccccc,4,[0,2,3,4],true),(0x3333333300000000,4,[2,0,4,3],false),(0xcccccccc00000000,5,[2,4,0,3],false)]
def n61z5 : List SliceD:=[(0x500050005000500,3,[1,4,5],false),(0xf000f000f000f000,4,[0,1,4,5],false),(0xf0f00f0ff0f00f0f,7,[5,3,0,2,1],false),(0xf0f00000f0f0,4,[5,1,3,0],true),(0x303000003030000,4,[5,0,3],true),(0x3030000030300000,3,[0,3,5],false),(0xf0f0f0f00f0f0f0f,7,[1,4,3,2,0],false),(0x505050500000000,3,[1,4,3],false)]
def n61z6 : List SliceD:=[(0xff0000ffff0000ff,7,[1,2,0,3,5],false),(0xff000000ff,4,[1,2,5,0],false),(0xff000000ff00,5,[5,2,0,1],false),(0xff00ff00000000,4,[1,2,4,0],true),(0xff00ff0000000000,5,[1,0,2,4],false),(0xffff00000000ffff,8,[0,2,1,4,3],false),(0xffff,4,[0,3,2,1],false),(0xffff00000000,5,[3,2,0,1],false)]
def n61z7 : List SliceD:=[(0x101010101010101,4,[3,4,5],true),(0x404040404040404,4,[3,5,4],false),(0x8800880088008800,3,[2,4,5],false),(0x111100001111,3,[3,5,2],false),(0x4444000044440000,4,[3,2,5],false),(0x8888888800000000,3,[2,4,3],false),(0xa000a000a000a00,3,[1,4,5],false),(0xa0a0a0a00000000,3,[1,4,3],false)]
def n61z8 : List SliceD:=[(0xaa000000aa00,4,[1,5,2],true),(0xaa00aa0000000000,4,[1,2,4],false),(0xaaaa00000000,4,[1,3,2],true),(0xc000c000c000c000,3,[0,4,5],false),(0xc0c00000c0c0000,4,[5,0,3],true),(0xc0c00000c0c00000,3,[0,3,5],false),(0xcc00cc00000000,3,[4,2,0],false),(0xf0000000f000,3,[5,1,0],true)]
def n61z9 : List SliceD:=[(0xff00000000,3,[1,2,0],true),(0xff0000000000,4,[1,0,2],false),(0x99009900990099,5,[5,2,4,0],true),(0x999900009999,6,[5,3,0,2],true),(0xa500a500a500a500,6,[1,4,0,5],true),(0xa5a50000a5a5,7,[1,3,5,0],true),(0x2211221122112211,5,[4,5,2,0],false),(0x8844884488448844,7,[2,5,4,0],false)]
def n61z10 : List SliceD:=[(0xa050a050a050a05,6,[0,5,4,1],false),(0x2222111122221111,6,[2,3,0,5],true),(0xa0a05050a0a0505,6,[1,3,5,0],true),(0x8888888844444444,6,[3,2,0,4],false),(0xa0a0a0a05050505,6,[0,3,4,1],false),(0xa0a0a0a050505050,5,[1,4,3,0],true),(0xaaaa00005555,7,[2,3,1,0],false),(0xcc330000cc33,4,[1,2,5,0],false)]
def n61z11 : List SliceD:=[(0xc0c03030c0c0303,5,[3,5,0,1],true),(0xc00cc00cc00cc00c,8,[5,2,0,4],false),(0xf00f0000f00f,8,[5,2,0,1],false),(0xf00ff00f,5,[0,1,4,2],true),(0xf00ff00f00000000,5,[1,4,0,2],false),(0xf0000f00f0000f,4,[1,2,5,0],false),(0xa0a0a0a00a0a0a0a,5,[2,1,4,3],true),(0xc0c0c0c00c0c0c0c,6,[2,3,4,0],false)]
def n61z12 : List SliceD:=[(0xf000f0000f000f00,5,[1,4,0,2],false),(0xf0f000000f0f,6,[2,3,1,0],false),(0x5500005555000055,5,[3,1,2,5],false),(0xcc0000cccc0000cc,4,[2,3,0,5],false),(0x3300330000330033,4,[2,3,4,0],false),(0xf000f00000f000f,5,[3,4,0,1],false),(0x5555000000005555,5,[3,4,1,2],false)]
def n61Z : List SliceD:=(((n61z0 ++ (n61z1 ++ n61z2)) ++ (n61z3 ++ (n61z4 ++ n61z5))) ++ ((n61z6 ++ (n61z7 ++ n61z8)) ++ ((n61z9 ++ n61z10) ++ (n61z11 ++ n61z12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61Z_ok : hh0 n61R n61T n61Z :=
  (zAppend (zAppend (zAppend (show hh0 n61R n61T n61z0 from zCons (mkMap (m:=0x73b840) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x94720a) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x3b5719) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x6940a2) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x27914a) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x58062a) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0xb61593) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x3057a9) n40B n40L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n61R n61T n61z1 from zCons (mkMap (m:=0x914206) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x8562a) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x18a635) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x7258aa) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x539600) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x692410) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x257811) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x927a4a) n48B n48L (by decide +kernel)) (zNil))))))))) (show hh0 n61R n61T n61z2 from zCons (mkMap (m:=0x573080) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x257091) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x93b64b) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x841630) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x941621) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x402680) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x705821) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x612400) n0B n0L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n61R n61T n61z3 from zCons (mkMap (m:=0xb5936b) n52B n52L (by decide +kernel)) (zCons (mkMap (m:=0x146830) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x149621) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x493006) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x694012) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x604102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x275118) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x25969a) n54B n54L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n61R n61T n61z4 from zCons (mkMap (m:=0x720419) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x841217) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x94724a) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x403906) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x914216) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x86513) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x168304) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x148217) n16B n16L (by decide +kernel)) (zNil))))))))) (show hh0 n61R n61T n61z5 from zCons (mkMap (m:=0x641030) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x861152) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x3959a7) n56B n56L (by decide +kernel)) (zCons (mkMap (m:=0x207148) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x217004) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x614102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84783b) n57B n57L (by decide +kernel)) (zCons (mkMap (m:=0x146030) n1B n1L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n61R n61T n61z6 from zCons (mkMap (m:=0xa88437) n59B n59L (by decide +kernel)) (zCons (mkMap (m:=0x700439) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x301587) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x160428) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x181635) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x88a562) n60B n60L (by decide +kernel)) (zCons (mkMap (m:=0x4782) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x103587) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n61R n61T n61z7 from zCons (mkMap (m:=0x653000) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x472010) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x641211) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x402600) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x612410) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x146211) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x641031) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x146031) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n61R n61T n61z8 from zCons (mkMap (m:=0x501621) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x161431) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x105621) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x641112) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x217014) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x614112) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x120417) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x201146) n1B n1L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n61R n61T n61z9 from zCons (mkMap (m:=0x100426) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x101635) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x360488) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x304866) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x941626) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x705828) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x539609) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x579219) n27B n27L (by decide +kernel)) (zNil))))))))) (show hh0 n61R n61T n61z10 from zCons (mkMap (m:=0x573083) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x964206) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x785028) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x793517) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x375083) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x857128) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x905369) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x703439) n8B n8L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n61R n61T n61z11 from zCons (mkMap (m:=0x493096) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x395517) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x305587) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x68843) n55B n55L (by decide +kernel)) (zCons (mkMap (m:=0x148837) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x740439) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x369351) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x375319) n12B n12L (by decide +kernel)) (zNil))))))))) (show hh0 n61R n61T n61z12 from zCons (mkMap (m:=0x841837) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x305369) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x822640) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x844217) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x565309) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x353087) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x442860) n9B n9L (by decide +kernel)) (zNil))))))))))))
def n61C:=(IC 160 (IC 80 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x20000278000068000019000002c00000c8000036000013000001a00000480000260000028000008000008800002a00000700000])) (BC (C 65536 16 67108864 19 [0x3a00001d000007a0000009008964401a05000009a00002c8000034000003800000c0000080000028000000000001000000180000]))) (IC 16 (BC (C 65536 16 67108864 19 [0x500000031006006400852800001c401014800006600001b00000b600001780000a60000170000040000000900685a00001180000])) (IC 16 (BC (C 65536 16 67108864 19 [0xc40080580000820000011002062000027900640040220810020064011250000004000004100456840080d900414200002180000])) (BC (C 65536 16 67108864 19 [0x6a00001a9006a8000002d100442c401106000008a000021000000a4018a38000076000024000008c00002d10046b240119f00000]))))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x1a401106900471498511b800003800000510044a400001a100445240119b900443840084b8000012401895800003c00001f80000])) (BC (C 65536 16 67108864 19 [0x7200003300000a0000000a6863009aa20090063bc0000001006acc4011da100622e4011ef10046184011a0900421491189a10061]))) (IC 16 (BC (C 65536 16 67108864 19 [0x4800000b100436440189e00000844008cb10023b24011cd10042684019878000082401160a454282909142100468240105c00000])) (IC 16 (BC (C 65536 16 67108864 19 [0x2401aec900214e00000510040be0000052ad403000002910044ac00000900000a800001600000b240116d100476440184b28823])) (BC (C 65536 16 67108864 19 [0x9200002c9002014402001100229c00000a1004200a21a91900641040180610044304010c510042b24008e20000014ab50b200000])))))) (IC 80 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0xe402181100849e401a0d900434840116ca89640e4021452a9620e40226a800009a401130800009a401aa9100613040114510061])) (BC (C 65536 16 67108864 19 [0x8ab91ab10046b299194c2ae47104011c0a896b02a25a00a89630eab61ad2896614ac98ad22066b299590f100441840106c90064]))) (IC 16 (BC (C 65536 16 67108864 19 [0x4400000c10047164020c3aa6829ea3110d900459e40112010023b24018039008230ac91c510062564011e7a4168c04008ab28c46])) (IC 16 (BC (C 65536 16 67108864 19 [0x64401ae580000184008cd9006636a0998628e2394401ac5a4483184018cd900626640108d90064149a588c22147b240196c00000])) (BC (C 65536 16 67108864 19 [0xb24019d810061b499d9839008aa44018852aa62b440192a90022ac91906aa8a22b4999943a86895840115c900403690580da6041]))))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x2c4011cda8662b64011a010044249048ed1006624ac88c3aae86244008f110023a240116b800002c40086d26667c600002d10067])) (BC (C 65536 16 67108864 19 [0x689a589710022b400002ca8660b4a1189aa8d6ab2a158092ae23b44018aca8e23ac401ac39008114989a6c90063b499880690060]))) (IC 16 (BC (C 65536 16 67108864 19 [0x14401a49100410440114390044b44008ac900221440222c900623e4019ed10021b240198390040ac40181c10044b44008ed10020])) (IC 16 (BC (C 65536 16 67108864 19 [0x9800000190041144022ee8000068401aa090046304008950000014401a8c2b02106401a1a10069064019801006100401a0c10021])) (BC (C 65536 11 67108864 19 [0x19006a1e401a059004460000007a688ec40000079008eca00002e00000bc40180190042])))))))
def n61X:=cutIndex n61Z n61C
def n61t : Tabs:=((Index.flatten n61C).map (mkCut true n61Z),[],[[]],[1,5,7,8,9,12,13,15,17,19,21,23,24,25,26,27,28,29,30,31,32,33,37,39,40,41,47,48,49,50,51,53,55],[0,2,3,4,6,10,11,14,16,18,20,22,34,35,36,38,42,43,44,45,46,52,54,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61tp : TabsP true n61R n61T n61t :=
  mkTabsP (cutsGood n61Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61cfg : Cf n61R n61T n61E n61t 315 33 31 n61X:=hh2 n61B n61tp (hh1 _ _) (by decide +kernel)
def n61w : Code:=(J (J (J (V 271) (J (J (J (J (V 273) (V 328)) (J (J (V 36) (V 37)) (J (V 69) (J (V 125) (V 163))))) (V 270)) (J (V 350) (J (J (V 8) (J (J (V 266) (V 291)) (J (V 313) (V 47)))) (J (V 329) (V 294)))))) (J (V 311) (J (J (V 352) (V 351)) (V 154)))) (J (J (J (J (J (J (J (V 139) (V 322)) (J (J (V 172) (V 213)) (J (V 248) (V 346)))) (V 319)) (J (V 353) (J (V 354) (J (V 278) (J (V 38) (V 63)))))) (J (V 268) (J (J (J (J (V 222) (V 223)) (J (V 335) (J (V 7) (V 10)))) (J (J (J (V 22) (V 33)) (J (V 58) (V 68))) (J (J (V 140) (V 155)) (J (V 316) (V 321))))) (V 293)))) (V 344)) (J (J (J (V 348) (V 349)) (V 224)) (J (J (V 364) (J (J (J (J (J (V 325) (V 330)) (J (V 341) (V 345))) (J (V 11) (J (V 347) (V 16)))) (V 225)) (J (V 67) (V 267)))) (J (V 187) (V 334))))))
def n61h : Code:=(J (J (J (J (V 12) (J (V 7) (J (J (V 83) (J (V 80) (J (V 214) (V 34)))) (V 13)))) (J (J (J (J (V 49) (V 2)) (V 41)) (J (V 84) (J (J (J (V 52) (V 191)) (J (J (V 64) (J (J (J (J (V 305) (V 306)) (J (V 307) (V 308))) (J (J (V 309) (V 310)) (J (V 311) (V 312)))) (V 79))) (V 53))) (J (V 30) (J (V 89) (V 26)))))) (J (V 4) (J (J (J (J (V 102) (V 139)) (J (J (V 75) (V 220)) (J (J (V 88) (V 158)) (J (V 197) (V 276))))) (V 61)) (J (J (V 19) (V 20)) (V 48)))))) (J (J (J (V 59) (J (V 16) (J (V 213) (J (J (J (V 28) (V 60)) (J (V 101) (V 211))) (V 25))))) (J (J (V 87) (J (J (J (J (J (V 105) (V 156)) (J (V 198) (V 215))) (J (J (J (V 51) (V 96)) (J (V 147) (V 148))) (J (J (V 154) (V 182)) (J (V 188) (V 222))))) (V 125)) (V 21))) (V 42))) (J (J (J (J (V 114) (V 38)) (J (J (J (J (J (J (V 235) (V 243)) (J (V 259) (V 281))) (V 57)) (J (V 78) (V 106))) (J (V 98) (V 212))) (V 159))) (J (J (V 15) (V 91)) (J (J (J (V 36) (V 196)) (V 29)) (V 18)))) (J (V 6) (V 33))))) (J (J (J (J (J (J (J (V 112) (V 111)) (J (J (J (J (V 160) (J (V 295) (V 56))) (V 172)) (J (V 200) (V 269))) (J (J (J (V 27) (V 104)) (J (V 128) (V 174))) (J (J (V 199) (V 293)) (J (J (V 63) (V 108)) (J (V 113) (V 116))))))) (V 35)) (J (J (V 71) (J (J (J (J (J (V 117) (V 169)) (J (V 183) (V 192))) (J (J (V 209) (V 290)) (J (V 291) (V 301)))) (J (J (J (J (V 39) (V 46)) (J (V 100) (V 118))) (J (J (V 150) (V 153)) (J (V 157) (V 167)))) (J (J (J (V 185) (V 186)) (J (V 187) (V 190))) (J (J (V 228) (V 239)) (J (V 247) (V 248)))))) (J (V 195) (V 73)))) (V 74))) (J (V 8) (J (V 1) (V 81)))) (J (J (J (J (J (V 127) (V 132)) (J (J (J (V 141) (J (J (J (V 252) (V 261)) (J (V 278) (V 285))) (V 94))) (V 22)) (V 23))) (V 82)) (V 40)) (J (V 17) (J (J (J (J (V 24) (J (J (J (J (V 288) (V 314)) (V 54)) (V 151)) (J (V 175) (J (V 120) (V 129))))) (V 77)) (V 92)) (V 11))))) (J (J (V 9) (J (V 31) (J (V 70) (J (V 0) (V 5))))) (J (J (V 315) (J (V 3) (J (J (J (V 178) (V 122)) (V 47)) (J (J (J (J (J (V 142) (V 144)) (J (V 223) (V 250))) (J (V 45) (V 143))) (V 164)) (V 10))))) (J (J (V 44) (J (J (J (J (J (V 241) (V 287)) (J (J (J (J (V 313) (V 62)) (V 43)) (V 173)) (V 181))) (V 177)) (V 72)) (V 69))) (J (J (J (J (V 67) (V 14)) (V 32)) (J (J (J (V 123) (V 126)) (J (J (J (V 176) (V 221)) (J (V 227) (V 246))) (J (J (V 272) (J (V 86) (V 99))) (J (J (V 103) (V 119)) (J (V 124) (V 140)))))) (J (J (J (J (J (V 152) (V 193)) (J (V 202) (V 204))) (J (J (V 206) (V 210)) (J (V 234) (V 263)))) (J (J (J (V 270) (V 273)) (J (V 302) (V 303))) (J (J (V 304) (J (V 65) (V 66))) (J (J (V 76) (V 90)) (J (V 121) (V 130)))))) (J (J (J (J (J (V 131) (V 134)) (J (V 137) (V 146))) (J (J (V 149) (V 161)) (J (V 163) (V 165)))) (J (J (J (V 166) (V 168)) (J (V 170) (V 171))) (J (J (V 180) (V 184)) (J (V 194) (V 201))))) (J (J (J (J (V 217) (V 219)) (J (V 230) (V 232))) (J (J (V 236) (V 238)) (J (V 244) (V 249)))) (J (J (J (V 251) (V 253)) (J (V 256) (V 258))) (J (J (V 260) (V 265)) (J (V 271) (V 277))))))))) (J (J (J (J (J (J (J (J (V 280) (V 282)) (J (V 284) (V 292))) (J (J (V 299) (J (V 37) (V 58))) (J (J (V 85) (V 93)) (J (V 95) (V 97))))) (J (J (J (J (V 107) (V 109)) (J (V 110) (V 115))) (J (J (V 133) (V 135)) (J (V 136) (V 138)))) (J (J (J (V 145) (V 155)) (J (V 162) (V 179))) (J (J (V 189) (V 203)) (J (V 205) (V 207)))))) (J (J (J (J (J (V 208) (V 216)) (J (V 218) (V 224))) (J (J (V 225) (V 226)) (J (V 229) (V 231)))) (J (J (J (V 233) (V 237)) (J (V 240) (V 242))) (J (J (V 245) (V 254)) (J (V 255) (V 257))))) (J (J (J (J (V 262) (V 264)) (J (V 266) (V 267))) (J (J (V 268) (V 274)) (J (V 275) (V 279)))) (J (J (J (V 283) (V 286)) (J (V 289) (V 294))) (J (J (V 296) (V 297)) (J (V 298) (V 300))))))) (V 55)) (V 50)) (V 68))))))))
def n61j : Code:=(J (J (J (J (V 315) (J (V 9) (J (J (V 91) (J (J (V 548) (V 553)) (J (V 557) (V 559)))) (V 82)))) (J (J (J (J (V 47) (V 10)) (V 74)) (V 12)) (J (J (J (J (J (J (V 45) (V 143)) (J (V 241) (V 287))) (V 164)) (J (V 501) (V 177))) (J (J (V 495) (J (V 505) (V 536))) (V 72))) (J (J (V 483) (J (J (V 555) (J (J (J (J (V 313) (V 62)) (V 43)) (V 173)) (V 181))) (V 67))) (J (V 32) (V 484)))))) (J (J (J (J (J (J (V 14) (J (V 123) (V 126))) (J (J (V 535) (V 561)) (J (V 565) (V 570)))) (J (J (J (V 573) (J (V 510) (V 538))) (J (J (V 552) (V 566)) (J (J (V 176) (V 221)) (J (V 227) (V 246))))) (J (J (J (J (V 272) (J (V 86) (V 99))) (J (J (V 103) (V 119)) (J (V 124) (V 140)))) (J (J (J (V 152) (V 193)) (J (V 202) (V 204))) (J (J (V 206) (V 210)) (J (V 234) (V 263))))) (J (J (J (J (V 270) (V 273)) (J (V 302) (V 303))) (J (J (V 304) (J (V 65) (V 66))) (J (J (V 76) (V 90)) (J (V 121) (V 130))))) (J (J (J (J (V 131) (V 134)) (J (V 137) (V 146))) (J (J (V 149) (V 161)) (J (V 163) (V 165)))) (J (J (J (V 166) (V 168)) (J (V 170) (V 171))) (J (J (V 180) (V 184)) (J (V 194) (V 201))))))))) (V 17)) (J (J (J (J (J (J (J (J (J (V 217) (V 219)) (J (V 230) (V 232))) (J (J (V 236) (V 238)) (J (V 244) (V 249)))) (J (J (J (V 251) (V 253)) (J (V 256) (V 258))) (J (J (V 260) (V 265)) (J (V 271) (V 277))))) (J (J (J (J (V 280) (V 282)) (J (V 284) (V 292))) (J (J (V 299) (J (V 37) (V 58))) (J (J (V 85) (V 93)) (J (V 95) (V 97))))) (J (J (J (J (V 107) (V 109)) (J (V 110) (V 115))) (J (J (V 133) (V 135)) (J (V 136) (V 138)))) (J (J (J (V 145) (V 155)) (J (V 162) (V 179))) (J (J (V 189) (V 203)) (J (V 205) (V 207))))))) (V 55)) (V 83)) (V 1)) (J (J (J (J (J (J (J (J (J (V 208) (V 216)) (J (V 218) (V 224))) (J (J (V 225) (V 226)) (J (V 229) (V 231)))) (J (J (J (V 233) (V 237)) (J (V 240) (V 242))) (J (J (V 245) (V 254)) (J (V 255) (V 257))))) (J (J (J (J (V 262) (V 264)) (J (V 266) (V 267))) (J (J (V 268) (V 274)) (J (V 275) (V 279)))) (J (J (J (V 283) (V 286)) (J (V 289) (V 294))) (J (J (V 296) (V 297)) (J (V 298) (V 300)))))) (V 214)) (V 80)) (J (J (V 513) (V 568)) (V 496))) (V 4)))) (J (J (J (V 44) (V 33)) (J (J (V 49) (J (V 506) (J (V 34) (V 52)))) (J (J (J (V 191) (V 508)) (J (V 514) (V 525))) (V 2)))) (J (J (V 6) (J (J (J (V 545) (V 547)) (J (J (V 64) (J (J (J (J (V 305) (V 306)) (J (V 307) (V 308))) (J (J (V 309) (V 310)) (J (V 311) (V 312)))) (V 79))) (V 53))) (V 481))) (J (V 84) (J (J (V 30) (V 50)) (J (V 502) (J (V 89) (V 26))))))))) (J (J (J (J (J (J (J (V 497) (J (V 102) (V 139))) (J (J (V 519) (V 521)) (J (V 534) (V 541)))) (V 42)) (J (J (J (J (J (V 75) (V 220)) (J (V 537) (V 540))) (V 19)) (V 61)) (J (V 16) (J (J (J (J (V 88) (V 158)) (J (V 197) (V 276))) (V 500)) (J (V 522) (V 542)))))) (J (J (J (J (J (V 558) (V 562)) (V 20)) (J (V 489) (J (V 529) (J (V 28) (V 60))))) (V 31)) (J (J (V 48) (V 87)) (V 59)))) (J (J (J (J (J (J (J (V 101) (V 211)) (J (V 530) (V 554))) (J (J (V 571) (J (V 105) (V 156))) (V 507))) (V 92)) (J (J (V 25) (V 492)) (J (V 493) (J (V 518) (V 523))))) (J (V 8) (J (J (J (J (J (V 198) (V 215)) (J (J (V 51) (V 96)) (J (V 147) (V 148)))) (J (J (J (V 154) (V 182)) (J (V 188) (V 222))) (J (J (V 235) (V 243)) (J (V 259) (V 281))))) (V 491)) (J (V 125) (V 488))))) (J (J (J (J (J (V 528) (V 539)) (J (J (V 57) (V 78)) (J (V 106) (V 516)))) (V 38)) (V 7)) (J (J (V 0) (V 159)) (J (J (J (V 98) (V 212)) (J (V 520) (V 36))) (J (V 213) (V 494))))))) (J (J (J (J (V 40) (J (V 480) (J (J (V 515) (J (V 543) (V 563))) (V 487)))) (J (J (J (J (J (V 574) (J (V 160) (V 564))) (V 196)) (V 29)) (J (V 21) (V 112))) (J (J (J (V 512) (J (V 572) (J (J (V 295) (V 56)) (V 27)))) (V 114)) (J (V 485) (V 18))))) (J (J (V 11) (J (J (V 111) (V 490)) (J (J (V 517) (V 526)) (J (J (V 172) (V 200)) (J (V 269) (V 532)))))) (J (J (J (J (J (V 567) (J (V 104) (V 128))) (J (J (V 174) (V 199)) (J (V 293) (J (V 63) (V 108))))) (J (J (J (J (V 113) (V 116)) (J (V 117) (V 169))) (J (J (V 183) (V 192)) (J (V 209) (V 290)))) (J (J (J (V 291) (V 301)) (J (J (V 39) (V 46)) (J (V 100) (V 118)))) (J (J (J (V 150) (V 153)) (J (V 157) (V 167))) (J (J (V 185) (V 186)) (J (V 187) (V 190))))))) (V 3)) (J (V 13) (V 41))))) (J (J (J (J (V 81) (V 479)) (J (J (J (V 195) (J (J (J (J (V 228) (V 239)) (J (V 247) (V 248))) (J (J (V 252) (V 261)) (J (V 278) (V 285)))) (V 141))) (J (V 73) (J (V 531) (V 533)))) (J (J (V 509) (J (V 551) (V 511))) (V 127)))) (J (J (V 69) (J (V 132) (J (V 499) (J (V 524) (V 546))))) (J (V 70) (J (J (J (V 556) (J (V 94) (J (J (V 288) (V 314)) (V 54)))) (V 503)) (V 15))))) (J (J (J (V 68) (J (V 71) (V 23))) (J (V 35) (J (J (J (V 549) (V 550)) (V 22)) (J (V 24) (J (V 569) (V 527)))))) (J (J (J (V 77) (V 482)) (J (V 486) (J (V 498) (J (J (V 151) (V 175)) (J (V 560) (J (V 120) (V 129))))))) (J (J (J (V 178) (V 504)) (J (J (J (J (V 142) (V 144)) (J (V 223) (V 250))) (V 544)) (V 122))) (V 5))))))))
def n61g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(9,9),(8,8),(42,42),(33,33),(31,9),(31,31)]) (IL [(9,31),(40,40),(6,6),(12,12),(4,4),(3,3)])) (IB 6 (IL [(44,44),(87,87),(70,70),(17,17),(33,17),(70,12)]) (IL [(9,16),(81,81),(40,9),(16,16),(59,59),(9,15)]))) (IB 12 (IB 6 (IL [(40,6),(35,35),(12,70),(7,18),(6,9),(17,33)]) (IL [(4,59),(9,40),(9,91),(59,68),(9,6),(31,81)])) (IB 6 (IL [(81,31),(59,4),(12,21),(11,11),(1,1),(71,71)]) (IL [(82,82),(42,3),(8,9),(74,74),(74,9),(69,74)])))) (IB 24 (IB 12 (IB 6 (IL [(7,7),(82,33),(40,12),(16,9),(8,31),(12,40)]) (IL [(21,12),(33,9),(35,4),(9,17),(9,33),(9,8)])) (IB 6 (IL [(1,7),(3,42),(0x72,0x72),(13,13),(9,74),(6,12)]) (IL [(91,9),(6,42),(0xd5,0xd5),(31,40),(9,3),(9,81)]))) (IB 12 (IB 6 (IL [(12,59),(9,82),(82,9),(4,9),(0,0),(12,6)]) (IL [(33,82),(41,41),(50,50),(12,33),(33,12),(92,92)])) (IB 6 (IL [(6,7),(18,18),(40,17),(42,6),(8,44),(1,9)]) (IL [(6,40),(44,6),(31,8),(4,35),(59,12),(9,4)])))))
def n61d4:=F Wd 348 (Y n61w 364 512 [0xf2cbcc90e99dff3deb8efd35ed91d85d35e7f71eefe1ff9eef6e35cf76fdc1dff35e907f1cc93fa79b824e3fb8d19f71efd3ff3ddbcde73748706b9eedc067,0x36967b5999ed65e7])
def n61x4:=(B n61d4)
def n61d5:=F Wd 348 (Y n61w 364 512 [0x1b6408a5bf44dbe9efcde6f05f3c677fcdb1e26fa926f137c48707f1cdd9f1df138cc8efd35fa7f1cc8cf8ed659f4f37380138efd35fa7f4bf9bcfe9e6e70007,0x37fcdbe77e9afd483bf4df024e3af39b5e64874b2ff9ef73a936d93cefd376ccefdc432fdc52c4e34b5a61cd617332e8f05e26c9c7bdf4fe29cc93bfe52c5cf7,0xbc7526bddb23e0dfdafe8965fa7bd79da81de2590aae77b9dfb8a596174d938f7b7f0ff08e641dff2962e7bdbe7f4f77f371d5ca6bab23fc22f9e23ab9af73,0x6fed54c0fcb2ff909ae3b363f36bcc88e9655cf765e53093d7b1dff3dee7526db27])
def n61x5:=(B n61d5)
def n61d6_0:=F Wd 348 (Y n61w 364 512 [0x5fdf19dfa3f845f310be6ec42fbe2c845f25ce3323bca6ce018e3af05f1c021c7526bdb2fd36fe9df8af6bf4ddafc0678e004e3a935ed97e9b7f4efd37c70007,0x1429c02de70a1c413cff08ef8ceae536accefc5f3c675736cbf06bf4df524de23f841afd376bf019e249fe117d2ccef29be5e7794db211def92e70685bf9bcd0b,0x9afe89b42be1afd1fc28a65035fa7bdaa4b96c65efc5afc5033d38577be389e77e2c852f99277e3b599d5ca6d97e12d604df845be296bf35f84d9512649ef7cc,0x6a7116b028fe114b32ec7837e6af0d5b86a9c4d5e0])
def n61d6_1:=F Wd 348 (Y n61w 364 512 [0x3388853805b8e141fc4138eae536f56470a17cf11d5cdbe7526bdb2fd36fea41d411362c8ec0fc0cbfe6d7fc84b2ae7bdcefc52bb2bc096b503bc322ff845f1c,0x5fe41dfdafc26bce155c0cbf0896706a35544daa4f7af73e0df9aa7135fd136857c3265035fa7bdbf870a16c4296fe641d5ca6df3814296bf4d9512649ef6fe,0x35736ab909af63bfe6d7fc84b2ae7bdbc6a9741])
def n61d6:=(n61d6_0 ++ n61d6_1)
def n61x6:=(I 64 (B n61d6_0) (B n61d6_1))
def n61d7_0:=F Wd 348 (Y n61w 364 512 [0x10cf124e142fa599d42d51aa09b1667421aa3426fb979d097c0e3ce8be069e7421b1746b1841aa3426f9945f374b9c1d630a16fe9d630a17c71991d7885bf8087,0x19d42f8e479d42f992750bed6677e2d50435fa30a064286a91a826ed7e0c852dfcca8700b79c285f7c67504be1c1e750be78cea06a937d493bf46140d526ed50b,0x35726bf06aa89b5630a06a93ded4172d4388f6a852bdb2fc46597e2d50a586595e235b80d7e286a0b96fe9d4297c983ceaf82d950a5f00cea17ce49d42f8ee7])
def n61d7_1:=F Wd 348 (Y n61w 364 512 [0x475736ab909b9df860b2fc5765f84b62ff35a69cd51bf786b026ac7f09ace8e6adc354ca28bb14cb1a21e146bf4615f0d5570d7e105afd1850a5afcd57c4df1c,0xf4d0a5bcd99d888590a3f805b8e142dfdf11a147f37ee0ea16fe788ea06a936fea41bc630a06a936fe241c285bfa591d46a826de2c8efc3f9ba5c6851fcdf99,0x11a14b7f19ce34296fe319c6852dfc4a38ea16fe641a14b7f927110a5b282e8d8146bb285be852d5043544ec6148a8d9c1945cf43548d4137654ba0bd8851e41,0x2852dfce41d54b7f1ece3a85bf8f47])
def n61d7_2:=F Wd 348 (Y n61w 364 512 [0xc2c67a7635d94296bf355f0d5726bf06aa89b5630a06a93ded50a57b7f0ea16fe479c750ba0bcd91d88be0b9d88852f804750b7f228e34296fe411c762217ce4,0x36051becaf8195736ab909b78ea17417f9075044b2a354135ee75328a2ec532c6887851a15f0d55705a82ec6c0b1becb1])
def n61d7:=(n61d7_0 ++ (n61d7_1 ++ n61d7_2))
def n61x7:=(I 64 (B n61d7_0) (I 64 (B n61d7_1) (B n61d7_2)))
def n61d8_0:=F Wd 348 (Y n61w 364 512 [0x28d5f01aa14b7b2a169c3f4ea17c993cea17c983cea17c943cea17c033a85daa16fe6f3a85daa16fe249d176a2dfdcbce8bb516fe4b9c1d5f05be750a5bf80a7,0x10c1c750b7f034e3bf16fe9d42dfcdd2e3a852dfd3a83f9bcea16fe24e647504b5f9b1746b1851aaf86a820b54296a8d504daa0c1b542bdb2a17196542c32cbf,0x8b7ad0eca83c83d3a85bcd99d41fc02dc750b7f0ece3a85bf86e71d5f01aa14bb54232fe9d40d50b7f37ee0ec442d97e85bd950b7907a750b7f77090750b7f37,0x6a16fe251c750b7f92762216cbf42d6a67637e91aa64746a8b9c190a5daa17417b2a])
def n61d8_1:=F Wd 348 (Y n61w 364 512 [0x9078762217c9938ec442f92871d5f05be762216ca852dfc023abe0b7cea14b7f210e3a85bf90471d42dfce41d42dfc7b38ea16fe339c750b7f18ce3a85bf8b87,0x135faf86aa36716bf4296a8434f6a8d504daa05cb542067b541d67b541ca7b541c47b542bdb2fd08cb2a14b6a1d950a5b4cef9d4296f5a1e750a5bd6679d4296f,0xc4428cb11060dcec442e333bf4182ca825ad48e8da89d1b4d3a358dfbc46d1ce8da31d1a0ba36051beca358c28d9f1d1b3d3a35d946ce8e8d6e23670746aa627,0xd88be065])
def n61d8:=(n61d8_0 ++ n61d8_1)
def n61x8:=(I 64 (B n61d8_0) (B n61d8_1))
def n61d9:=F Wd 348 (Y n61w 364 512 [0xf0ea16fe4c9c750b7f250e3a85bf804750b7f210e3a85bf9b8ea16feee0ea16fe241d42dfc1838ea16fee5c750b7f25c750b7f7323a85b2a16fe383a85bf80a7,0x1b110b9da99d1bf46d0ce8d54c8e6abe0b54296a8306d950b8cb2a16d43be750b7ae8f3a85bd6879d42de41])
def n61x9:=(B n61d9)
def n61d10:=F Wd 348 (Y n61w 364 512 [0x6a16fe])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61L : Lo n61R n61T 11:=by
  have f4:=S n61cfg (nx:=B []) (nl:=0) (Z n61T 3) rfl rfl
  have q4 : L n61T 4 n61d4:=(f4 n61d4 (U 256 64 [0xe08080c84b8080]) (by decide +kernel))
  have e4 : 18 = n61d4.length:=by decide +kernel
  have f5:=S n61cfg (nx:=n61x4) q4 e4 rfl
  have q5 : L n61T 5 n61d5:=(f5 n61d5 (U 512 56 [0x58267c7a9f92d83469f200ae099e9ea7a809d918964804cfc9a9f9ecf812c04fb54e4579e356853c23bf08ec8642fe824da05197e095fac68e7b609ed8340,0x560c9bedf195329748713843d4aa251d7e095fd2162e64c11413453d3068a800f87e887aa250d0144a28258034a150a80bf9e11c8e3ba491e7b4823d1c513f,0xd29342a40d068b1]) (by decide +kernel))
  have e5 : 60 = n61d5.length:=by decide +kernel
  have f6:=S n61cfg (nx:=n61x5) q5 e5 rfl
  have q6 : L n61T 6 n61d6:=(A (f6 n61d6_0 (Y n61h 315 512 [0x13044c15413b47cd1f86ef98dc6e5504e6188cf8f4139bbeb59aeb679f9cd73d3b47c6d1368e36d3cf0f6638dcc6eb1bcbdddf233b3cf4f513acd72fab1eb67,0x557c8919d2234c54a098306038a0a82468675863f0c618b1fd08f98fd66ba19d41a11d41aa31542f8bebefafbe341a0d26ea68261a2afcdc68211122349bc337,0x128c51ce639beb5d6b5f3d10f3ac992cca28a31cdf5d6b5f3ffff2bffc42fe34224469fc69fff8d068abf0ff644757c8b22268fc891224489155f1a32228ee34,0x15b20cb0c75f39457ffffc5f17ffffa31c4264cbfef9a8ff0f87e6a35e3a3bff30c832c3568a7a31d93259d70e608982224528886698305180c18c2544c07e887,0x6ab957ac03554f3a5524f5e7533cee66e907a59e9c73c51cd782dd28e4e2529507cb5ad6b4a5694a575a11eabad6b5aaad648b2fd6ab5aec87aac682b01e8e7,0x1ad6aab5922cbf5aad6bad6c87aaca28aad79451405145147528a2a749c2a9272ab98aa69d6b9d9e9075ca98735ac4baa1d6bda8cdd6b5cd268514b5cf8f493dd,0xb66daeb3f3d6b55d4a2abed56b5865d2cf4c38d05573cdeddf28a28a28a328a28a28a2a76098a5aca594bafa51db6cfdef7befbdef7bdef7975a19eabad6b5,0x2448d20e6bac1e5fb51cd6a39822c889122448c7be448ad42275f2245ac88811235ef916b61567535a54cb5d00f4d3d56baad6b59452fdb21eab5d56b0c1a9a7,0x122448b2b47eb64c9935903264db6d9f854e3aea87df37a21ea072244c5d22474d3efa95f988915d24e6bafcd6b3ac1df683870311a98697fa60c54d72f922e6,0x7966a675a6aa767d2246947af67d3060a28d79978ef503b25994ba91e9e764b3b61d6ba29e9e722456b12f4de8fd4514ad1f4da6d369ad270fe6d369b4c44891,0x35]) (by decide +kernel)) (f6 n61d6_1 (Y n61h 315 512 [0x676e87fe2583fc5f17f111222f8a967fe2ac1c6a3fe1844a61a8dc4e5186b59ca28a2b36628a28a514d369b4da6cda60da65837f4c60c5a4ebbf7d31fdfbeb3,0xd7b245922cb2ddfdfdfdfb77eddfb634ad1c69593d18f5838d08d178d08cbe41a61efc42bf9bdfd955fdfdfdf8d219dbfbfbfbb1efefc891224641bf9dbfb2a,0xfc744a8294a56b5983094b2655af9ffd5252caa79ffd320bffeba7fe1f9a887d8c937d70f5e3b47d5d38dcff89410c1848888888ef1094011838ff1622c5b6db,0x6c87aad6694b6ab3cc2d3ee36ac47b19eddfb71e6f4a3b64e0dc6f3c3d84f349a2c6eb958ce6371b8dc6f6738dc6fb519b8dfe36b071a76c27bc1b11eca73c51,0x25112252ca328a9a14054d0ca5274caf346d87f345a36b38dda26d1b51cda3713e3c8fc6e67653d9cfbe6ff06e37583bec2731bac6f6f3cbdddf3063d54a6b5,0x197dd8ea4bce693432a8272ad672a693428a28a5cd0a280a9a14665145285152f52e8752a9293d4f55555a0f5555bf1aa53197eaaaafe5fdfbefefcaccd9a1534,0xdfac192460becb11e415bce2858c1a8c35d39ce754f3cfd46917c8be68d9a36b879e9ed87b51db349a366873439a4d269349a1984d0d3df97a92f6cd268d514,0x6bc7b89d57ee07c641bfbf86fefd1defefeec71a5fd80f7f7f753dfdfaafdc0e8ef7f743d74f6f39683497c83633df8857f37bfb2abf1a5febbf7f7f3b135df,0x155fb99d57ee47]) (by decide +kernel)))
  have e6 : 106 = n61d6.length:=by decide +kernel
  have f7:=S n61cfg (nx:=n61x6) q6 e6 rfl
  have q7 : L n61T 7 n61d7:=(A (f7 n61d7_0 (Y n61h 315 512 [0x18614a4d294a529065296892c89269952ca7d65294a5294c3ba53453e37e8c74e37e907505294e37d294a533f54a5be4a6a934ad3bd32fa5294a5ce650ceed7b,0x2e63194b3a530a82937319ed8c658118c6445d7642c76cf6c76c743ba5d4a3a5294e37d414a5354f92e71a56949e7a77a65f4a5291252448d1ce91524ea0a529,0x1f48b2233e448811224504489106b2023e0220448b6db644881106db65e65ef2e4d8f11f36459325357fde9df7de306259430600de23e68623ef7bdef7bdef73e,0x3743b222c9a467c0891022d23e69185f11022045ad64d65e000f37d0bef6aff9be6910f6c106f88b222c88b222c88912245b1e2245b1e224400891508eafce91,0x38a94aaaac54d8f79b093557aa9be9f6d579be85f7aabd55eccd6b5be6d57bdef79be6f9bef37de6445911f3264d822d8f1151932d5f22a6afd34ea116c7bcd8,0x1f5566aaccd916c8f9b1e6c79b1e6c298a94c55eeaffbabe9318aaf5534c780c3645b418235ab61597b3326f99326b4f6d5514f554c3f9b1e6c79b1e6c298a94,0xb417f83c0bd93264cb379932856c326c799299932c54cbc77c759363de6c6664c993595d6b2f35942f9978eb2f1d6599ad6b2f37c7597bdef37cdf35979be65e,0xb43c0dfbdef7bdf7be47bc1ef02f005e1e6c79b1e05e0bdb53070398a801782f06c7bcd806c17b6d05e000bfcd05e1e05ed82f6c17b5be6873c0d0f7bde6f9be,0x3e6c037e6dbe006fcdf07bcdf9bf35be6873db041a1ef7bcdf37c0df360d87839e85f37e6fd0e073d06db0f7def41bf36df037e6c3de6f83de6fcdf9adf3439e,0x14fa9cf7ff539efffe57d4fffd4fe75fafffeff10ad6723ffdfda47d748ff31fd044c37fb7fff4e6fed4ff06c2c3fdb06c3cd8f363cdf9b53070398a81b6c1b1e,0xf92df27fa53ffc94d39ea73dfd44a657ffa92bf4e3a9fe9cf7a9c9f6ffd83ffdfdbef37d0bef7ff7ff35296a5399adf3530be4b52d4b7c96f93fd29fe6129309,0x8b116fc45e8b1c7fc3089bdfc19c5888430710104a439e4a69cf539ea714c94cafa980257e9cf7a9c000ccdf037de6fa17de6f9be6a52d4a7335be4f92d4b52d,0xefc45bf1de21cb1c641df8efc71df8ffdea63bf067c719071de0320efdfbf7effe2fe2fe21282222fa8888ff17f13281111795324442128290404429040458ff,0xb38b2ce2cb38899c460b320b38b38e3bf1ffbd08df88b7e2304520ef9077b3bf7b2a7f17ffa88bf8bf884a085f51100ffff20808a41516a221482022c71df8ff,0x61dd35aaad69e7506aab59fad6adad6a949d575df597eb5f1d3cfcef55873d73ba9fd9ffe54cff17f132a085e54c80ffff2080b320a8b51645208c11638b38ff,0x3beb2fd6bfcf3f3bd556a9c39eb9dd3fffa44913265fea27fffe77fba3f10a7c4cbcdf321253fd6b3de1ff7e77fe1f0fb6db6d827fa6a072a152fdfeaba98309,0x1a9451454e95f825662b4128a0cd0c514514500628319454bcaf4aa91f342a09513955039452eae728c1848922aaad6a47506aaa249a6b59fad6adad6a949d575,0x1965ab35fecd7f9e7ffcd54ff4fffe91244c997faa1ffffab1ff8be214f89979be6424a7fad67be6fff7e77fe1f0fffcd9df0a704ff4982aa673055d28a28a28a,0x7fb265feae7fe02fe934ffa832cbc8f3264c5fdb4a53fe594d9f7fb3873d73bffa87c3ffdb06c1b6eb5306122489932ad54ffc5f108196556d593262ad5294ff,0x98acfd4c1c1ad55529c77d6ae725fad6ab3cf5ad29c89eabf2fcb5994536b5acd799295adab2960b29b5ad78ef5ae760996b5ad6bd47edad6b5a569fffd30ee9,0x40e77187d3b8d4fdd903ae55f5f5b3ae55fb5f5afb6da527eb11fc72ca669514a8ed7fdf7daf35319e45c8a666694999831463d7d54ad35ad6b27aad675ad5b5,0x3e5ddaf32d78e7280d7b442580852de8f2e33adb7cf3f3e72be6bc860dcf2572b5f3cacf9e79e7e721b90dcf34dff795af9e71a7f8b5af9979e795fc3dbbc1,0x1ad6749ca9e7d74edd73377835b31fcbc5f5c3f9695a56b5d7ceb59ac06c87599ac4d5ad73e258977338929c77ad6e55375ad6b5adb5e4cd14b452b4ad38beba7,0x35ad6c27aad675aa4d35ad5b53159fa983835aaaa538efad5ce4bf5ad5679eb5a535aa7227aad2dd4c186ea556c07a9556eb5af6dbad9cc18ad41bad6a75ab75,0xadb5a52b4ad21830b7cc0628a0c51860c750c1830628314618319860cd0c1830060c506283060ca4bc306a6ffa1832d6b0cb2961832c32d618c18a39ebeaa569,0x34dff6ef5e1ac27aad09aed561832ebe7af1cab19ca5ae4b5c97770cbb39d61bcb6dbf2d2b4aca5d8ceb296daccd6b6aca582ca6d6dad29c77ad73b04cb5ad6b,0x6b565b5315064c0aad8972a52cd7d66ab3cf5ad29952b486bbdd0d77a95b95d2ac07a94183155bb76ab9060cb9579452e4675dc83060c018a00c0506bbae5e86,0x2db38ff86116224fa9f2d9bf663f96b5ad7673ad6b3aad2695d596ad6b065625b625dd95694a595face44f55aeab5ad72a654cb29830cdfafaabad6b653d56b3,0xd419302ab6239535c59ad53566a679e67549a4c18afaa95aa8cb2cb2cd6ac8aad88e596acd52cd713cfc71aa7d4ff17f11122251966a94899109965939651322,0x16db6dbaf6db6596efca2a595b6f0476efdbbf109bbfbfbff9f2fdbbf6efdbbfbf3afb35b3ced7b3ed7f8af27100990e3260c57d54a9d6a7566acb2cb2da98,0x6d83e07d7987e1f30f2be570e54e7c27c30c31efc3cf30b2843e0a46186184891770a21764616c2d447f087bf0c2d687e16c212111d7d9aff100990e32a36b5f,0xf3c8298e4f3f93061d9e83dd983f4c7e98fd31fa63d4d31e7e98fd31f6da6d31f58618618610f9fcf20a6213cf84c18767a0f7660f0f9ec8f6cf6b4f3da787cf,0x2b6adb503cf8f6a3da4ed5adb653acd666d35accc166a4bd4978132d6d525ea4bccd7eacccd666b5ad6b33599accd66b35f97693d7f8a7211ac5cf27fc861e79,0x15860cb516a2fd2d5b14329ca2bf1f327adda3b5addbb585a3b47616ee75ba6667503ad6edda81301351d81018101813a9fa753a999d4ccccccccccea66753333,0x3748c2b615aa07bea6695fcafe01bf86bbfee8628342957437f0d769c0c50629ad0d77fffbbfca2bfdd0c1aed381835390b75777fae17f950a52eb2c35d0cb,0x18459b30b3763307bac88b2ba46eb222c808b5a46eb265748c2804291ba46e876e91bac995d22a0028448ddba454ca299449aeb2bac9b6b3910cc046e916f63f,0x1adb8f535d6aa0da0f703d71aef739597eb5fe79fd8ec66ae6fe2125222247f884d11114f888a535c3ff15b0e2358b147f8857f3885f1622dee5429b8bb1fe1,0x1861109398599220ec664e60c0929111235132811110324529aff15bcf29ca2aff10be2c44cfa2f59aff8611661070c18aa53554c3d6b5ab6a62b3f53094d6da7,0x197a92ff54525e3efe00fecbcd433328a84a5e6ce51aca28cace9ca3fe2fe213444453e22224a44448a529310855d3ff15c4e2358a77f8b7cdc42157889cec7f,0x6ff19bdfe38cdf1c52095341362038dfcdefdb723d44f3f3ddcf713b5ab22b15f691aa9eeddb79da80c4436c16915aebc7310966678ee0b30c6664a38ee18d4,0x1526f374a45f137d37f4f8a6e2f8bea4df7ef9ba8b359cdffffc45379b88421638ef16f]) (by decide +kernel)) (A (f7 n61d7_1 (G 479 n61g (Y n61j 315 1024 [0xbd98f664be49e7b318107b31071e738ee670e1cd67c66c239c38cf047f870e3dea8d05c96509e2ce82413d42e5e8f39b9faa63af56feaec3af475d5a2acacbd8,0x65068dbdd0d7d5f286bec2941bc0e5230db86bc006717c11d9b032f825f1f6ad6babeadd0eeab2a654aea1255013b05d816c0fdf846e4af852723eb3e47cbf73,0x50cd859452b9d9952acc26caf696ecacd3ece388624f84ac001d28699eb66870522eb82acd03e3fb3617985e644dc4daf0177c95eb885d5bc29bb4ad20bf04a,0xd45cbf619c0d923af491964562b194bbe2efacddb316cddb32b3b366efb34b76cddb32b34b127b34b4a8a5b3452d2cd9d2a29696694ba5cc7a973116511cb59,0x10dd5d570075752e5dd5ea4e6db04eaeaeb82752eea5fb081fdf75919c0759157543aab23af61e64a30eab6679efd5ebb3d4bd4ab7db2cef1445150457d516e5,0x704ac4ac48d1a3c12a8d1d9d9662d9d96656766cc96cd2eca50f159a5a5d3a5b3452d2cd9d2d2d2976695cb64ba579e78ebd4b4bd65eb3d879d4346be58eb33c,0x57b0c1232e8d1a375551a3910a8de2a1a3754746d55b42669c34642fcc1232e8d1a369d1a347256646f150d1baa3bad5badec12b40ab4f91645827950d5465e4,0x655253ee4efb297407d6fb4faaecb27a43d92a8f22468cc2bc54ad15a956547c835547c2bc704ba95a91a346df468d1c95991bc54355186aa375757569f2275,0x2cafa3d9f7984fb27d0d92fb6be8727d9b69f669f9b4da6d4952a92ea4a954975254a57972bcaa4a7d0bf7d94facafb2a5d2a54ba53eb2be8f595ea3653edd7d,0x2b7048e2b20e6e6723fb139cbe49ecc7b31ecc7b31071e7338e7f1cd63c7733871cfe1c3927d97525d2e97525d47d0e5c1b25f64fa1beb799f43972fcb837d,0x1b6ce559d1b294a9040b02af012a3765490b2b782c201b9b9a44bf181d9a2cdaf1eebd98f6617985e621e3902c54398d1511e3fefca365fbf28dc94f052017b0,0x19a8da87f60faf2154a7cdc552c4133063d6a660d488a225d45d4412097254c1017522b45cd547445835a9ad9aa8e88b058288cfd69112f54a5532a68d952f92,0x19eafa1767b3d9ecf67af4f5e9eca559c5959f0651696efe862b31c564314607c10d7d93668b34244af77014f3dfaf19ae61798f3d2fd9e8d3d9532a7f7f4b2a,0xc58162ca94c6aa185d8e32838a54f6058b2a92a7b02c0b2a4153dbb3d686a5458162ca94f6c95b1ed8f4f5ea86a7b46ca9eb9ac59546ca9ee4ebe04a5d41720,0x138f39b9ac738e7f23b99c38e7f0e1c612fc0abf095f94f8625f6086d799821ccc16bc257e7c378ade2b60a22d7445aed79ad9838e88b067e7d82c1fd94a984a,0xc7a229516694af663d992a593d4b991ecbd6511dcce1cb28b34b3611ce59459a4e1c9532a60595d84ddfdf9a0a940b49c8facf91eeb9bd9917325f24f663d988,0xf06cc659a2ce3d2cf828e0a2cd2cece02b31ecc97064f52e647b32ecd11dcce4a9e09c67819d08f651650e670e1c9599595f42566ed9bb6654b127b2b1859459,0x189bb37acc4dd989bb3c1b25d99767a65d2cf82f70696696765cae572f05e72d29688ef3d4bd9857ce0d2f3d65eb34bd4d997674974974d9cace565400b2bf059,0xefef87c7c7ef9c9be6903b0331fe4663d314d0e53f929be53e4e77fc8cc7a601729fc97ca7bae9898c00737c3e997d26bcb923e7fcb0287f91f4c4bf725a30b3,0x5ba9c0331e537cefc78f4172a206ff7e537caac0331ebf82655c4c29be6475d6401e3ef8a6f9be6043adcab017dbfbee6fa4d79725c91ee48fbeab8e4f59c9be,0x275e9a484d3e353321331109264e933ffd48be4f7d1793a2fa921ddbb74c3370eeddb87cbddbb8f90ee9a686bf35341fd6103ec912faf8f95c1ee5f6f14de283,0x7a3399f4c1275e9f275bcf9b339d7a642f6bcbafb5bcbccf22f6625e42b5e9af2eebfb93d97e4b97e5c975ceb2f6b2f3f2fefaf7d19ccfefa89d7fe35278d7ba,0xf1973b04744ea27464c8fdc04b7dc04d1f67dd71b37be51fba7df967eafba7b2e745f9dc7771aeb75e3781f1b0b8d53b0b49686e3e71b8cb9d823867ef9f7d7b,0x2c307b4175c6cdef947ee9f7e59fabef7fecb9dd1dd2a6018d6a52787ab72e3e37bfd7ab3839ca14ee8ee8ebb8d75ba9dd1d85e378f7ddf8d53b0b4f0b8f9c6,0xee7ba75ee22227b3aa98e9d82fbfffd5ebb55f6a8ef677cbeff973f9dd1dd0637b4124d477b3b05e3fe775daaf8471d3bf9c74e57a57a1ec200fdc04c19b809,0x68c55152838e93aeef7ddc6b573e37bdefa3673a9ca9686e3e71b8ed7c69c705c6a8cded617df86d6d6d6d616e35ac234339b846b506fdabecc99048fdc04b7,0x39c5fcee32e2e3f5e8d1393ba3631409dd188c999393f93edf742909dce9677649c9c488ad83141350e7c3341c438c531c11515f1f1b8add366f69a1851f513e,0xcd38ccdb6a7e1bcd9aea9a24db9b6e41f0fd7e3bb8d6b0cd9bebd443bfafc6cf84d3951bc6c68a3235ac33534662ad7b0c646b586efebfaf771ad42aedd39be3,0x3771ad66ee9a1ddea2e3e3a8b847163b38bff1d19bc7ae31604290a3fa58d0a47e8f9f14ec689d513aba6c78399ce7e19e96583a551cfd5b5fc535dffcd718c0,0x1ff0f196e3a27c72961c7d8ebbbdf771ad69c2f1e178def7be8d9cea72bc2e3e71b8ed7c69c704754577f5fb1d771ad6143dfc785e3feaf08ee3a27d515dfd7,0x4384cac001995f86737b21ddbb75376e64c3b87c118776e561561a61ddf3723850121a61a777fff0aa8cb16564ffba89f43fe1e3ec75de10c6b5868f1e178def,0x133318edb7d8d31b7e2444076fb7dbf1224db2244d8c704db11ac413f3f6e24488cac19f9f9f72cd12255b2f0af0ab1bc2bc2aa7a6244ac5068341843877070ee,0xf075042ff2e7f86efebf63aee35acddd45ef7bd9f0878e8fafc7c69c5c75170b84751e106646b55f18cdaec32658a018b50b5a96316a646b51f3e1a2440ea99,0x293c6a6699a496e924e49b7ae3f5fdf493dbae353387a493926deb8fd7f76b35900f8b631affce15e0859a7531111293aab7e1db61faffffaeceedd36fb2b55b,0x1e3e3fe771dbc75171fb3bff515efb71abcaef7d7f494989d24da929327c6af3baaba33a4f6abe9333bd5bfd24ef56def54eed77b53a6a6b8ff9dc785e3f5cfb9,0x188776bb8d353477f])) (by decide +kernel)) (f7 n61d7_2 (Y n61h 315 512 [0x2285ccf6c658263191175d90b1db3db1db1977bbaa79ee917c8bddedce73bdb9ce439ced3a43eb5e799e7b27b2cb27bb767b27d598420484f9e5da193ddbb3d9,0x176ef6e76e73b52aebbbdfdb99f6995d7f6bafa6fe73ae571b51bdebdfc6d6bff3e57b2cfc307fcf3f3e36dfc4430bb778a3ced7b3e9e1f8421664a997304c646,0x1c5dbfddf74bee6312c91826098c662cf20b24761ad82858c61b2105642cec438a32319a03b05f662cdf45ec9bb1da5cd76098ca9ec632e91cc77b6445d771ee,0x619d919be6ec632e32d98c731cc65826318e91788bb050b0d90b1db1d2305f6219efd63b639ceaa73aaeab92e764cee35b9cea9ee371e0ae3dce506e1fe50ee,0x36ff16bf86210dfe7cd87ff06ff0ce27c88514372960a50dd666b2a528a53e7c97a9a139fc91826098c67bb18c61b18cc61e41654ec35b050b19082b216319d8,0x16c018c463ee6feefefefefe6e948be2f7842f8bfbf7cdd459ace6f378530a66ea6c4066f24988a6f371318cc71decdf7f8cdefefe186ffe504ff32a7f8371bfc,0x46e63758dd63731bb46e371b9ac146eb1b98dcc6e37525ea4bda371bb54525fa23a92f331ba837358dc6eb04a45f17bc217c5fdfbfe7c59acc0214c2906db,0x13dce3c15c7b9ce95f5eedf2fb9ce77b738dce756339da74473aa7b8f73a2c2c4acf325f370f606ed1bb70879e1f2e7c91da371bb71a71b98dccda6371b999c3f,0x38803b304b6ed96db6db0065ffbf7d77ef7efbfbfbff7dbf5b3967c87b0cb3ccf338e3de4f5ecfacb1db21ec5b32edce77b739c6e73aaeab92e769c6b739d5,0xa37d1bee4a5d56faabd3f5aaaaca1f7ef59acea83955540b547a4f3aa4e32fd555554bf55beab7dfdfdfdfa80ef7f773b77e642bf7fb67b3c59f3e2f11788f5f,0xb9c97552d2933d27a5294d54be94ef4a5694d6a9293829c99dce725cb3d27a5294ae5f4a77a53e4a6b5494a8295071274ad293499e93d294a65f739c976fc65f,0xf9b5aca6e129a2db60db45b336db6ca6f3a76ca68b6d16cdb6db6db016dbc4074676cd788bae6e5e55d7653af6baec5d772ebaeed75f94f2ed75fda53e4a6ae,0x169b45a2d1330689b44da266d1368e78ed368b45a266c8fda2666d101c407168fbcd10101c748701c4da2d133c5a2d133856dba11dbcc9da30be6fc75168b7cfc,0x2201008ccdbfed9809bcd9db14a3f6db06db11b62537fff8880040db602c19f19d5308db6ce17cd1f1d45a3853cf4f9a3e60ed185f78ea2d1689b44cda26d1,0x33ac858cf590b1db07285dacf9ddad4bad46d2ebbae46d69dad7b52aebc45d788dfcd4677a76bd46d4677a771b37f17f0137fdb016c1006c1b017f17f1082bdf,0x45883dfcdefd97eaefb219210fc2395fd17c2286fe1bf60e50cec2c8472bfa2f86fe4648c1304cc5937648c918260988c58c60b42765fceb19115df60a16321,0x14eeee244897f7f823b77edb6efdbb76eddba5b318ed97711dbb76ec72182eddbbfe29053792417c5379b8b0c79192680ec1304cc71c71e7924bf45115fe88e34,0x8d1b8911b6db6dbaf658cb1b6d965b]) (by decide +kernel))))
  have e7 : 164 = n61d7.length:=by decide +kernel
  have f8:=S n61cfg (nx:=n61x7) q7 e7 rfl
  have q8 : L n61T 8 n61d8:=(A (f8 n61d8_0 (Y n61h 315 512 [0x6e7adfd6f3b3bd1f747c4e1382687f13089c0af0273d45d7fdfb75ff7dceb89c938909c75c89abd84e07004e33d67a8e3df1c7a867b9fc4d3b3f9d86189842,0x36eddbb76f6fefddbdbfbf76e8bafa068d80021b47bf608f7ec2ddb6edfdf775ff61e807bec3dfbf61efdb7f76e9dfdfa8f68edefdfbfbfbf7ed9f799f7f7c41,0x2d867db0f9b0c2fa10863e86c28085b084210b5be687fcd843c0d087cdf42fbc01e6f9be4421ed40df420d837ec3d807b6fd8361ec3dd787b6fdb6847b6eddb,0x2146383615b0ad51aa363ed0da0343f087e1f07fcd885b1e841616f81616f8161084216c20b0b7c0b0b7ca07c3f8aa10085b1ef361be05841616fada70fc21f,0x13dad4b5a9f27c96b52d4b5283f84e2b5be3c33066a01e17342ffbe010b3aa4ea93a00a42a93aa61ce0d0499be5e4001d68741a0d06d0cf443b68a7ccda11e827,0x69c053da7829ed3c14f6a414f6a414f6a414f6a4f4a4f5257d495fa73dea71a9053c14f6a67da7daced3dad3fcd3e17c7b4f8fa1a7a1a7b4f69ed3da7f09e1a9,0xc2e685afbb754af52bd48552bd49b24d76e87badba9336ea4cdb99eeb6eb6eb5269b366d75b4a3d24eda59f33615b0ad51aa363ed6cd9ad3d293cf4a4ff539e,0x1587fcdf07d6949ad6669fe1d1a82f47f9a6bbc3ddf9b3bb3bc9c4999c102668f2677f61ec24b7d6adeb5f6e8e9ec1c072273e7933b9b939aeddcd36bb761403f,0x3eff0ad48f5ff9bfd42150544ffdb06ffd40edb79de754ca69d0a9ffab1ff9d4f3d30ee900f87fe7caffff5a84854012bfdb6ffc2a6dbcef3a0a69d534ee609f,0x135a76875acd74e6ad6a15ba1fc1b0ad41b6c2b5fedd42add4cedd5b6db6ebfffd6a0159dfed837fd4cdb73b982be40150ae20e0150a80366d85548ad9d71fe15,0xa65c996959afa3d159ad6d5f2b9f5f21d582d2934ac157282ad669971deb5937fd5af56772d78b196ee79d41f4e75eb5a7d2d6bc9974ae92d32cb196b0b1b2eb,0x937fdbbd7e32d7cf55cdaed6391c5d74f5c3aec276d6bc9a59726580ac0577794d7643ace53cf9b568fe5a5695f2bad9d7cd57d1acbcc717ccbd15f456bc9a5,0xfbd7796e99dd94eb7796ef2d88f77b01e59656e56eb76ed65f7a5af6db013677e596b27333a84a93345bf2b65f2016fca1d6c2506eef2ddbb2f9637701f65,0x99b27e9d9ce66cdd3367c80d936716769b26cedbe66c819b266789b267bccf7a11bccf799ef33de67bcd9de7bd9364f79ef3666d596b7796b36badd78f596807,0x4019c71df8ffde846fc45bf10163bf1decefdece2c9efc779b2a28ca9e4cced7ceda0eca8a29e4cd64e666666c999b26667ee2cf83ff59659659f7166d27f593,0x9eff779b3efbbd4fecff9d67f8bf89950429d6407fff8101660545191000bd67fb2cb2cb3e88190f43d67d6677fe2cddff8b20cb596b20cfbe88f1c5901c4d9,0x2602c9a8d6404c04fd67d6596b2d659f59f593367d366cc7c7166ee38b20cb596b20cd94f883218e2c99e2c80e26c99b38e3bf1c77a11bf1c77e38ef3de7bfd,0xfacfbed4196b2d6419afc4190c7164f1c5901c4d9c71671aefc71aa11bf1c77e38efc77e3bd9dfbd9c593df8ef36546b2df2a6676be76d476546b7ca9901301,0x3e9ef33df8e3bf1c77fb8efc71df8e3bcf79eff71dfeef3dfe9ef52acd6bd9addbb5654514d5ecd6edda80b302a28c80c0a9a07dae2cddf7d659659f59f59f59,0x6e44ca7bbfdf77a994ca6536f53df7dde026a63f779a9eef013531fbee3bfdf71de1bfddfeef0dfefa1bc3dc7799e3bfdf4f7fbbfddfbfddfeefdfeeff7799ef,0x22001028ba261c482873a2624ce5d89cbb13b3b5f5feeff77a9a11fa9bb1cd3bbb12712667430f18ecec0701999c53b3b07c278e331b133fec708f3f10a2691d,0x35f8db716d8e2eddf44e189bb483b0304f24e18fb0f601135a88db7efd777eefb7bbf3cf04a42184016df43e9f5c294d68f9b35b0eb359d7fffa8a19cb3422,0xf27c9accd66b35a80094d7adbe0f4fac02bc037eff9f166b37af870398b6ee3e0edb050e89b6906fa260906db0016dbc4003d0de1befeffdbff7df472bff7a47,0x82f26b05e4d608fd1c9f31f6a393e41793582f26b3e4f93e4f9525ea4bdbcf2d53e7c9799f2a7266b05e41793599accd69246be51c9af947e39ccd67f0d666b,0x159999ac07101c57ef2c07101c4f15accccf15fab3333599aeb1accd666b3359acd666b359adbcb79b71dbf372f96c3fc6f3c877e56cfc9f266d3e793f84a3cfc,0x6a75333ad6333333333333333a99999d4ccce17cbf17beba81d9becdfb79d70bef17beb59accd66bb81da6b5acd67633acceeaccfc80d66bda34d66b147eb330,0x9acd70b5ad66d5addbb5ac2c2c2f9ca9d4cee999d4cee278533a9999ddcebe40753ae38ed3a9d65be675033a999d6eddad409a16a03020302602666675c4fd33,0x40e53963ed394e50eca6d84a6dca7299ca72e44ed396595b95b339407101c65f7a5016dbc4cf197d94ccf19653333599ae14d7d83f5ce66b36cd666b359ca66b,0x16fdc65f7df7d97de97d6dbf4ccccfd94fd30101580a997ec0ac0405602dac05672fb29ad72cabf57eae17d2fbaa32b72efb7723cb0bef75465bbca6776533f2,0x1fe5bf9b1d2cd033ec9c0b0188000cb1f5ce6789e275fe97decada99b534b3bef7b2fb2ddf7d9407d097d97d9425f6506c25016e5394fd97d97247f40659656e5,0x228fb76089a2f2063a2331570ffff9b1d11de4ed10af88cf1dc0c41d1198771dcc53bfffe226b45def8b10bd9c3117a2a71e987c717a8e4cfecee223c404cb16,0x34d3e3943de8f89e202658b1962c6c74b37b272c58cb1f60e6789e27493ff17f63a2a89ffe2f162fff7838a7c5423b68271344c767d8e8aaa7ff74577fddce20,0x441980577388c39983862b79fb1723f62d475329bb14a3b67dac767ea87c5f8beea79fd82d6b1d9fae9cf179b1d9f3be1da62be78ee6e558e2fc67dadc7bdf,0x16e61345e4198576e8abc7affcdfeb9859afc7cc21000aee230e660e18a76bfe77fd453aa6157882bc05e8b10e7a1cc44a6e77d4d683df4f5ff9bfd734e59af07,0x136eea2d9b60d9b6a60e07316c01bf401b06f109d006c1bc40db6ccb663cc1c302c00583b2702c06d8199b6d9e2789e6a8ab98415ba2ba1fc59842cc200a80926,0x81b60d985ece0d836002db78fbefbe8e5ee606c01b06ee80379801bda00360df900360de6006f3003746380360dc28803666db66d9836ddfcedb6a8fdb36c1b,0x401b06fc801b06c1baf06c1b6c1b006db0e36020db7823b6dfdbed9b60d9b6db6db7e87039eb60000d87a0000d87a1efadb7693fb813d7872bc398847c3007,0x67e8676b5154fd60e78439a2a9f3c49da6704f9be6e731c19f19f6b718c7f8e04f89e2027362c5915166962c658b19999e2789d783600d8377401baf006e8e7,0x145553c51db5382798dce5714cd938d7dae29f538d6ad6d6bf1afc4f1013ba699b5d2c934ddba945459a58b24b6649a4d38a714a4cd9f6a2a9fa79e787c29eec7,0x9632d98ccccf13c4ccd2934d9b59f4b528aa6d3f58fa4cda825a99b4d82b523d66c99b26fa7a8567a74826ee7ad68876b51556be7a9a66c93addea69c31d275,0x1bc9cf207bf9cee0733c89ccd4350e6cdbad9b5dcd76ee6bb453b5a7efdd9b4d8eecd8cfdfba78f3b4f7df3cc75f8ddc6eb5b8d7e35f89e2027362c582096696,0xe30f533ee5b95f8fa0875ad0ee83623d80e7b95c4e7e5e50a4a24a27a0e8274df53725146b541f7d4c11d4f2353247013c49f1473c79d098f68d38fb4ef87,0x188a459253744a59da0d85100cc1982907008510b09cf31c2881e40ed3ab9cc0e7719dc41ad09d00c4f10132c58cb6638512cdec9cb163333c4f13499bb9371a7,0xae54973065f4a97aea52c6b7b7b7ad6bad56deddb6edededede7f6f2dbfa5b7b78812d6538955dbf4576f1225bba491dad49efdc95ab61025bfbb7b7f60e94e4,0x6346ca9eb2fbd2d571ab2ddd7775cbd15f45758d1ab2fbd2ac46588cb8cb0b33a84b2ca12c6094234ab9572de46f65bc7fedde34b2f1ee25addd2965f4bec9a5,0x117e3f9f88025320fe26620fe5899b37457d159685a2c2c44b7896f3f7c7fcc3b9b93891b7669fb00197764a7c44e3894d91042ec430cfe269fdc9fd65acb5441,0x7daa01fdef7bdef2e4ca3e17bc2679b64927a187ca1569ef4efbef3bd19dad4b2f975fcbe795c6f2c7817f37cc0f79abb2de346b7b7b797de96346ca9eadb75,0xe8341ad7cf7cf79bad37df35af7b5af28a28a375a6a9ad28a328e94d328fbe7cf37e6fc9241ed068fde4d6cc3da0d1f8fdef1f9bf37e6db975a964f49ed7b2c7,0x1f7bdef7bc71e837ef7cd836d87bef7bee8f47c0df1e06dbe00f0368f0361e3f37c1e3f1f91e478fc86fdf0368f69ba6eb36b33435a0d375963e994750aca201a,0x1d5c74d7bd51ddad62c6d3a5d2f5cf3a5d7d2f51b4b1a1b2f09ebd877509afedbe6fc0db60d8037e0f37ee3d0a1ef37def37e6fa3ee8fbd473837c1e0f747dd1,0xbaba6f5af7ef41025bebde9d3df6352ebda4a74bafa34eb9adce93bf4655a35f55b4eadad1aeed693a4e97a5af5cf3a4a7476fa5e97a87dfb85294c30a71f7a,0x279f9dfe04d6823a491d5b7f9593dfb90204d6adededfddbfb9fdbaedfcb4a6273cc44f3ca4e2481cb81df990e23ade244b74e93a3cf6fe6b5a08134655a76a4,0x176b56f775ad7bd7bd6b5aaeb5ad575ad04d04f9533b7f3e7c74f7af73ba051d66d683ad02ee6afa0d3bca5d69bed6b5ad02fa5c35a5f3cea9475ee930ee9b7,0x4ff81027cab7f2bf0204f8787dd0f740811d2a0e959d7408011d1d3e3a4ee603e7c22022020040a8040a80400095be004077f958221d0027ae8808ee24d6b387,0x9f2baf5b95d7c77aeb93bf02baf59cbaf5a32ebcabcabe97d2ebafcaf197585d0bae6baf5975cd75c21e10f3eb53e15005d00f80403c2040810207c254f0ffc,0x15e38e3abd63f85f8ac95e5c997d79e55f4be97492e660d65eb4c15d0bf0be2e2d65d7d692bae67aebcabcabe97d4bcf3a5f95d25f935d7335e55e55f4be975d7,0x52693499999a6b1a4cd27a5279fa5494e80e7ebda9793f93f9c9931ce531ce53ce4c93d293e5f7a571dd6b6be9e794999f2af2afa5f4be4dca17447395e39b5f,0x6476e44c7a5279e949e0dfa3b4741bf9319e6799e6799e79e79e79a6b1e9ac7a4f34a0f3d079e7a527bd1e9474aa302551812a89e667a4f3d279a6b24f334d63,0x177ebbd7bd253ad6a5f7a54a74073f5a3d735cfb1394e5d8e53ca67f0c33f32a32a71d71d987fbccab7ba491c2ec72ce260032b32b1f0bd6e2b1b178619fcfe26,0x145bfacf6dd0cd252e3baf6a5d38eeb5a815f4be9bf95b5ca793d275a88eddc46dbd63ad6b7eb5f3e40eadb4de9bd56d68ddaf59de8f4bebdfbd3b7712276f7a,0x1130ededcd90c9087e196f9a954226430b21386dcb4924b715b9682640dbdbc0b2dedededcb4861b7e519386048366009ac6881866c3b749816e6c3850c4426c,0x1f622feae9de244e622ca1fc4e17e220d97088d5db101738885c2224b802e7110ba221ae84ef13d5cf3d3c8885ff8a41728c8c9394582609892522525b8add2,0x18d91631cc1f7f631e7b8b1bdd2b91bd2fa5d2c6b8d7b52e2af117bc88bc45e22e1101789caf95f3f6fadedfe65e75cae22ebc4896f12de25bc49626a25ba77,0xe8cf914f229e453f7983ef8befeeb1eeb1eeb1307df1563dd63dd63dfdf8f7e3dfdd24bdf6074bdd2f74bdf26c8bef9152f798297b99c68c0aa302a8c0aa302a,0x18d1a60aebcc18cbe7959b7cdbeebbcaa2ea4a365f807d0d97d6fe86cbde0d97c7942e8e715cf2f06d1972f7f7afb98befefa23dcb8b95cafc8befee7916b273,0x3ca39473ca422f3791b98e46e5d2d5cebb7e36b48776bda941502a8c365cdbee5ef25bbaf2afa5f4e3f9773775c739979d72be638baf79cba34674bef4a0ab5a,0x1745acf4a4f3febe94e94e7afde5f27f27f3932639ca794f29e784f1c9fca49d89f94f29e539325c9e949ebf796b119623279e529983cf2924ccf5f2be63731b9,0x751a1875c03c6d6bb478dad7cf895a56b5ad7ceb5ce4da4e92e5c674ab5cbcf2b5d75eb4b35c65859ac4b589810231294c30a4d8b1b045c1dc22cd8be3bd6b3c,0x2939dc71a3dc7bb487c41b8e3cb9b33dc73b5a63bb5a964d6b51b4baeec58dad1bb5af6a55d7d2ebe9bf9a8dceb95ea346d6a346d0b51b495a697d0d98beb41a,0x3ad6b4ee0f8e346e3ebc7ad1f6473ea7e8ff8e3cf71fa03e8fd29fe57106e5716e6b17571dc70e9fd569ad688f3fb879f8835755da63e81da83527d38dc0e4b8,0x1d49ddad4abaf1b5ad46d2fa5f4baedfce75caf51a36b51b51adf51b51b584dad683daf15a697d6a30409ad6ffbd6ae46d7bd37aad5d5762e2f1aca9dbd71f55,0x1975a5f5c2ebaf2aebaebafa5e5e795d7e57e56175e32e95baf2af2af8abae0bae0bae365d70ee975c3daebaebf2bf2bde7b5d7b8e8baeec58dad24ed6bda95da,0x294abcabafa5f5caebf3603cbcf3cf2bafcac2ebc64975d235f1575dabafc2eb82ebf94abaed9575f4be975d7e57e575294575c23beaebaf8b1975c6ce5d7957,0x1d7fd6b4be97d7b5ceb95fbdaf2c6b51b572df5a0eb41ed70f7a1b69716bdad7bf7ad6bc102694f7ad5c74d7b5f1632eb8d9cbaf2eb5a5d7d6b492eba555d75d7,0x575bb76ab94c15d7982b94bef4b5fad2e4be795a49571617e2aebf0b82e177957bbca0be8170d2fcafcaf775cbd5c23beddebd7762c6d6b58776b5ed6b5ad6a5,0x790f91ce6edde7c911c81f79a77fd8e57a395f8bbdde17bbd6b2d654929750beeeb5c7ae975f5acb1fdabbcbcaf9af3932ebe4dcf3623ddeb675ddf9bbcbceb9,0xec8e7af9e572fbd2ddad5aef358f8e73cf31ce79bbcb77e65e7e73f0fbb74f5f3cae5f7a5aff9f206b33bfcf3a33d6ad58f9fe51ca399fe4256f2d94390efc0,0xaf1ce5d1a33a5f7a58dad5c8d8abaf8b197cf2b56fab7ddeca365eef2fabf68fab8bdcd0d97b97178e72365e39c8d97ed78368dc9fc9e7cb53e397759e106efc,0x2d901d84da070686ce3d24ee346e33d0e41e6e449ebbd910e74b573b1636b66776bda941502a8d71756fb97bbcb775e55f4be9c7f2ee6eeb8e732f3ae57cc717,0x5d248e761349ada9dda935238e4d1bb51b55d6b5a71e7b8f1c7e701f9f53f47c87e8f8ce92475632c564d6a48dad46583cf8c66e091ae]) (by decide +kernel)) (f8 n61d8_1 (Y n61h 315 512 [0x5a261f0c86486da12c622c2261c309b21384eda492d84db61338b665b636c76d0c36c22c9c302443004d63440c3361988ac0e88a6c3850c4426c45b7acf6d90c,0x4224225c94baad74ac810248e9f1d0d210224cdc096b9a90747c20380221c691b381dd26e308872021b909f5dea50efe290422c8c904564f89829f608b248623,0x1e5266e04b5cd48383a90702638e3e52771ca1c7ca1c8e4dc84faef52873a7d299f739aa2909b63b82481247252ea9fcac810248e33c21b82164c2a0890810204,0x588f66cec8edefd601e0fb431d3e94cfb9df5f4a76e7757a3f2ae34f26ee63735e637319c67f26ee4b2639ca794f29e79e797252eac658aac46588d1b9e63279,0x1130fdfb36432421f876df35b7e1133dfb64270db969ee4f62f65a7b67647b3c1f6865bfbb7f65a7b87df04fef8671ef707607b6b1bec188430fda4c0f66c3f68,0xac7bac7bc6f78deeb1ee7fba10e0f76b9bee0ede9fdc1c1efb83b8fdd2771ee6e3f74391ee6eec8edefebb8c5f743bf8a411e7b67bdc9d9ed9ed894925b8add2,0x23675e7b9b8dda1c8766e43bf5dc3b439defeee762fbfbee8eeaa972ae3f7f7375632554a32519defeee3ece73dd9cfa9e6799e67c677647be2fba1d5f758f7,0x356ba55defeeeac66d42a319d2338fddd9b9d964a83f769769769769769723ddda1cefdddfbbbf777eeefdddfbbb76edda10e0f76b9bee0e8ffb8383de3ee3f7,0x8955b3b40957b3c12a77ee47618626de1dce927123a38513738e2d07ecb60e02d991f63b471ef8e1da19ee7f13620cfe476476185d3fefef3ee762fbfbef0ee,0xa1dbb77edd8477f1ddbbbf6efdbbedefba777ee2a3d9dc545dfb77dbda7777edda77f7efaefdfbfbfbf7ed9f799f7f7c41b8bb75dbf62727697697474b612ac5,0x16449fcffb10c33f89a7e34b6b6182eed9ddb3b182ec60c547ddb7bc512af6307d8c1423dfcb7b6b7f96ff2dedddbbb7b7f7eeddddb3bb676395fc7dddfa1dbb,0x19fc49fc4b41f7c746f46f2d0ce1e19c2d160ce6299c58888339ee21f99c89ee7f3f9fc4dba3ba7f27124fdc29ff3ce2dc9d93f0e027ecdc1d93f471138e27e8,0xa19decef6596596508677e743284219ac846ece84337508651bd0ca37a190650cb59432b6fa10c8210cd64210867dfbfbfbf7ed9487f719f7f7d11ee4fe7f3f,0xac446d3bc4ef1d3bc43c14ef10f07dc4f69de27bec41c9113e277888de8dea32a3283df3b5f3bbe3ef4237b2a28ce8cf58eb563de846f64eb3358eb1a10cd83f,0xac37131560f0622c446e236783ed63de299cf6dfb6d08f78ba89a4ef135135113bc4889de244d44f713e2c2c5ffcb49eff7e7f8dfc8913e7cf7efe44d6a22c44,0x1133021f0fc0ef861decc0c0b30ba3a42e8cba32e8cc2cb2cb2ca2143208747465d199d7443375d10ca214328850c832865aca19f510d67443302e88650865458,0x507a19ba8b6dec9ecb2cb2cdb336ccdb336ccfa83d07a1941e86419432d650cd7db2190b64335ad90cc0db2194219877c3bffb21f6518ef7485d21861861661,0x3d0389800c8e3393e2271c726c890c3d89f9685a2c2c44b7896f23b135c9f9e79e79ecd59463bcfb6b63f79e7ef6547c164fb6b63f79e7ef660605981818181,0x161b21e190ed8ee60982608ac6218c9fb2ce32163a4670cdfc319135c65ba536f6f6ebf79694e94e7fcf87f313989d89cb94f29867f3f876e777c93893e3853f,0x44c1318cf9230d6c142c632161b21e190b3b10ed8ee6338918c1304c6310c61b19c3186c64fd967190b1d24670cdee8c644d718c6398e609826318e9186b60a1,0x2c142c86163218585a48c5865bc463226b8c631cc7304c1318c748c3644e19c6d4ee609826728b1836633860a16430b190c2c748c5865bc463226b8c6312c08c,0x6a675addbb57a3d1e947571fc0d5e9476b5f035f03ed52f52a9d6ac6c66a919a609826319ad318ce186c89c334cda9dcc671231826098c60d98c36338630d8c0,0x1c4cd0bfaba0cf15d7335f3caebc5de28ed6b5ad4cceb76ed6168ed1d85ac2d1da3be72b774ab752482b5a85520a8255a9d6ad633ac675b89e14ce16b1d6b1d63,0x1d754651b2e67c2e660b9ca85ce50eae7a05cf4b9ae6b9cad5e55f4be8cd7e57caf935c2f32e3bfceb9359a3935d0b9633e4f935d733e45dfc407197de94075a,0x15db2b57957d2fa6b57e57caf9b99eec2aeef3765e75cad1c9ae85cf9e575f9bbfffdd97de97feb5ffdba85fd5d17623abaf11d5f3cafd2fa5d4bbfae11f50be,0x1d73223935d0b9f3caebf25a4925bcb6fe964d6a4f6dd0bfaba2dedd75edd7cf2bf4be975ff5ff5ed4a0b9ffe17bbfc176cbc2e72dd5c340bc2eaeaffd7bb11d,0xc0e359c84fa9438eb56349e7a7d2c92eb549ad526a4d4a365ce4e17e5190176cad5c254970d02e7a1b2f22fca36ebcabcab86817d002fcc9caf9522ac1df9979,0x5d3e94cfb9c94baad6d4cdc09ace6a6b394a9359c09aceace4d64baa75ab58eb1a1c69ac93738cf3cdc7e3be9ac7a4f49e9438cf41e6e3d27a5c94baad6d6071,0x2b9cad5ce511573d02e7a1157b65ccd7957957d2fa335f95f2be4d622f32f3ae568e4d742e7cf26bae7cdb5b5b5b4bef4b6dad07ced90bfaba2dad975cd7cf2b,0x1ba6c864843f0dd0f76d676dd86e88159082c2c430e14426c85b0b6ec925d135a262800a33d622efb750cb8a5c52476185be97d2eadb41fd7b52a173b6e173b60,0xe226b4545ecc439270c59eb3b65ce8c4f3b67f6750c3c404ce184ff8a415d91925d609ac6899764e181203005c31a20635acbb249744d68990a010acbac3ba1d,0x59c49c53b004863440c33669cf2486c7447c73b442bec3315f0360758661d15f36432421f84b1b1d8440ac038760802c26c430b163841109b212c7b06139d924,0xb4c57cc57cc14c14da58d8eb4c14b1ec105332c7b04cdcab1c5f8cfb5b8d17e60f8f70fc83e2788099e389ff1482cd1e4c5ecc5f2718ec9f1358d14fb33c7938,0xfbefb0890cf68f6c430fda3d9b216c36fefb93d8bdfbed808f61ed0cf59dbd47b00f6865bfbb7f68f70fb6cfb67f3a7c5f8bf8679f6b67f5073c5e6c767cf947,0x15cecedc89ae44d5f5fed28fb4a20a20a3fc520a77db3dd7b3dfacf7db2bfdf0ce3dfac0f7eb3df60c42195f2496e2b7f44c7a7bf6f467ac3f779ecd90c9087e1,0x309e370d30c2974923a7f3fd5dbba06033366d6b8cdc357670bf1670d7d92fbd2ddbbae3d75aa88429f8a7e00ba581f9e6c0fd7387b10f62fc7cd6c3e6cdcaf9,0xa5aee120e07420975610850ee21087876a8ee4f09754db51b38d3c24dd09842e33e137439939a14a1c70a2137430c30c2985371c9e12eab5b5f5c84f0943a100,0xeb5a6fb5af2975aaf0d7bd7b077f5ad6b5ad57eb5a88dc45c35a0d2fad69de9dfcc11dbf9f3e73ae57ee9dfb77db5edb6f5eeb5af7dd7bad7cf8e04a41c66e0,0x13e38e0ddc0070e3cf71f9b3663ea8719e83cdc781fc1f670f9fdc771c70eadcb95f5c8e38e10ee00389fdcb93fb879f7356daaf891357755e1a76d5f40bbbf2,0x184b01ac21358430c210c2b85773787f782d10fb0a16bf7970ef6e135af7ae1856ead5c00e0ab5dc541c0ee001d500a9bb8e003870d9dc71c3ab9a7f9b3546ce,0x191c0e449ec8875402b236dc971b6d469e7b5b082f88417e5f9666b0fc21f8421085108420b843d0ac3eb3059c2d84d60b5b56b85b5c30ae15a2103863e0884e1,0x1f341c0e90247038240901ce092407038240901d591b91d0b2490ae071c80ef21baadb7591b6e40571e0a7b90e33d079b8fc39c2da7003c2a787cf90f6cf6ba4,0x192409024090240ac81e92b24950a9c8d90ea15f37d591bf495924aa2a722243ad710706f83c1593dd193def7ab24950aa24f64456bef5646db92e7bca7ba3d1,0xcadcadf457d15a25ac6b8fd642ce594b34d759672d6e8afa2d5d65cb2d65c0ef81dfeca8f56f22597de96077b7bce5977af7ef5b64093890246d64902a015924,0x194f5ba34677ae446f6321d2c658956232c468d2cb19679ebadee25ade9f97d2fa53395b187edf2ce12d6f56f4fcb2fbd2ebcf29cb58eb4a72a25396b4b2d6965,0x31971961666e6ba56d5cd704ad941ce4418d1b987703b418c11aeee95b6e571c694dc938e5e25374b2cb2cb1a58d59c7d63dc8719e83cdc7ddd7773e53d67acf,0x196b1a354256f83d77965f7a59634b58594e5e2539616595b2cb2c69635571aa894d6859cb2b56d5cbd15f456b9655d6346afb2a3def912cbef4ab11962346965,0x67c7ea9f8879f6b67f4273ea1ce7cda6704ce09829639b029b4b1a2a698298299999b9cc7a67c67dadc7ddfc7a47c4f10133c7133a84bc55295b596b7795ad,0x293754db50a89e630575d33e6d7414f3721c58b19f75079b8f2c94547a4f49e93d27a5ce3b14cd938bbd7213ea50eab5b5afc6bf13c404d279e96cfb67f327,0x177ebb43b76865da1977d99ee9ddb2ed976cfaeddfaedd99b9ae9f4b533ee43812d483b36774d93364f34ee074fce904f14eeab5b5d59dc699b24dc3671a7ac7,0x2ee7d9f33e650865d2d9d39c7065aec1dcfb2cfbccaed9673ec9bb6bb36595ad95ba2cddaddad0efd3771f6a1d9bb7659a6b6bb365daddaddaddaddb2ed90768,0x9f923064fc978d964fde367c7e3e8fba3e4327e478d96716769f9be367a3ee8fbdef7bd67d6419433eb28659432ca19f7b33de3facfa6cfbe67ccef65aef8678,0x1e4b34d6de4d7caf95f2972973ca9bd4def45a39f7942d7ef2d4dff379f3cef5f3cadbee19e3dad196f99f793284333b5f3bcf3832df078edf6596fbde4cec0fe,0x3ef08410209d16bdeb08116de785f1ccfafcbf2ccd7f3a1ffce81c16de4399f5adbef4faf627e4f948c394729727cf26be4d7cfce7e72be568e5a7cc7da8e4f9,0x8410410044040093e102344127c4bfeb39f118468431096b1082041045845a0201848fb5010c2042cd35b4218820040081023560a116e9bdd37fa2404f422042,0x1a9adab3ad56baacd61fab560b6d5455a6b8fb50b3ad4b34d6d59d6d976cb5ad6baefb6afb547bdf22b5f7ab6dbedb7db2d7bd7bf7ada138170127c5e1784662,0x355d7ad6a155cd74aa75b835b830b9b9e4f69ede57caf1876b5ad177d451ad51e94a3ed28a8a22a15e2b3f56d6b59fa99d6b6d6d50ab7c1e9fad7dead6d9759f,0x7ce1fe72a7b4f69ed3ee0ee3f75d85f75cf47214f6bd0eab5b5af52bd4b82a57dc169e7b5ae5eeb5abaebf0dbbef5c1b83e97d2eb599ad35fd4b7f46bedf3977,0x16b9aeab6ae370552a83b38775d85f75c0e52a9d9c3359c755ada8d9d70617dd7038ee0c2f85e6eadc16d42a370735c10571e0a7b90e33d079b8fc69fce5b8ed,0x10f1afd6adf7bce56a7ea854fc978eb53f78ebe3f1d7dd1aa2a7e478eb5c71da7e6f8ebd1f747def7bd5bb76af4aa3def915abd3de81aa902a409fbc7ee8f47cd,0x26e135a21000815c7f07b90e33d079b8fccdcc788f03c47b4f6dc77fe3fbbd7238e384384d6884002b972e5c69e7b5b50af1585f56d6b585f533ad6edda855be,0x9f91e3109be6f842f7445ef7bd5fffebe891ee3c810bde10800573deb9ee8f47c00e6b85c55cd700b810381c20fee077020170e10842d61ddff8fee1b38f8e38,0x40b1c28b4f502986a33333b9c718835a1a80313c6e19e38985405c57817151578170d1545fc402e0402e042e042e055ffeac288fdc78c42f78420f0abee8d502,0x10f655c340beb95f2be575f9e7247f545fbcfb2f3ae57caebf3efbefbefa85d7511ecbef4beeb5efbefabe795b43800e0380d401a835a73e0c0da7a8c0c14f83,0xd63eb5633eedd3eb1e7d6aac3f81ac0c0c0c09c0d6ad58eb1e8aded641eb828aea7a5f4a97b2e814740a3a5d7d694f6bd97d5fd5ebfd05d0bafd94f5705fd957,0x176e95ab3baced1cd6420f3cf3cfad4f3333eedd3eb1e7d6ac2c2d6b1f58eed6ad5ab1e7d63ad6385ad5ac758e3958fac7a0f41f58f0ad63db5ac7a9556ac7856,0xdb3a3e0addbb5cbef4bebbbb6debb81b6f5da1da1dcfbb077ecbebb097d760e80ee05d39b6e6b72eddf3cfb2fbccbcba73f108e5ddb3bb676eddbb77e772bb74,0x13c3f983e7ce50c3390b366142010c721ad2559a4aab433a787e743e7be0c30ce429d7c1157c215e10fb0a24abd92a442f83cefbe0ef8eed6ed7e97d2c0fab74,0x5ddb3bb6f5dbb771f76ec100edb0f5d83b404043a7aefe3bdf9d109f09e78aa7ce59b301f761ba01f86186114228400f9f8510a219f8404d85a2086edd87647,0x1776ceed82dad9b8f8003bbb6c0eebed81da1da1dcfbb0760d83b06c025b04af008edd8408d846d0809f2dada07e3b77f3e37f1b7b7fe56760eeb7cf81027c]) (by decide +kernel)))
  have e8 : 120 = n61d8.length:=by decide +kernel
  have f9:=S n61cfg (nx:=n61x8) q8 e8 rfl
  have q9 : L n61T 9 n61d9:=(f9 n61d9 (Y n61h 315 512 [0xb51456d151ea1a86a1a87a7a8f50f47a3d3b7bd91ef644f0fea1e88f508421150ffdec8c5f7b20f3b7b963fbd91abdec849e9d9178f4490591d911f476476ec8,0xe88e58b163fa62962c58e3e59b953e50e58b6a3d69f5162c58d232c78e39a4658b1f6c4b19e63d8dbeb7d9daf9d9d9fd6b7dbc7a57bd3d7a35e978f49d7a21a8,0x4e6c7459f3a61da61d30e9ed014b1cd814b1fc3f2cdda514b34b1ed014b1ed014b1ed0cb1ed0cb1937f19b633ed6e31fc6967c4f10132c6f0ff1da6258f427,0x7c9ea2f51aa9e8c7f2f2a81e8a7ab1eae72d583cd8b5176945a91ea272d5a3d50e5a9a72d4f396a39cb524e5a7e76cfb68b3f413cda6d4a3cfcf4ed6d167e867,0x9ea492349232c691c7cd23ec9247789247403d166d36a2f9508f369b54cfe53e3d168b45f2a21e6d36a71e8be545ac9e8be41d0ee83a0937e6d36a41fca8b45,0xf935be55c3a46924678fd249249234923d0523ac758eb514e8b58eb1d633333bc81bc817a3d1b037903790291a578919d6ac79f3a491e2a491d1524b41492,0x16d1401401a0ad056cea93aa035a13a00a42a93aa341415b9c3862b71435a3756a0f2f204803ad0e824d2c11f6c7c0b37b01e34f03b35a882df2ad9d105106ba7,0x16e4cf7753755dd68d4aeeb46e3cf7526966c7db1f6966f6ba78d3cbbd9ad0680660ccd5a6a0d41e415e3c2e685a2836be7687fbe010a0ad05684f8f459e9db45,0x1bb8add697735dbb9aeb5b77e976ec2dd6b6e807f0b9a1415a0ad6d00f459f9db456d15a0ad05682b415b5f76ea975adbb5ea57a90aa57a8d05056fd35a5dc5c5,0x130369ea3032c7c18163da34f516d5a83519999dce38c41ad0d40189e370cf1c4f307e351e2f1a8fc8351e6ce1a8f56a048f51874d232da8fb63a8cf31ec78bf4,0x1855633dce38b813b700f3506a0d570f2e1e5c3cb879f4d5c7906a0ce9c3506ad4096ad41903ea480b6ad411fd5a83b6ad4079abb0343800e0380000b09cf8,0x27e558b1e78f58b1876b6a3d558b1c7cb1a491f6ac58cf2b763cc1c062eae3506ae00003e9c71f40ad9ec870d401abe9c71f40a11e827b29e1506a00d50aac47,0x1d2ad2ab49e7dad9fb39ecc73d2ab41ce7cda61d30e9d63ac758b1ed2b1ed2b1d62c691632c69193bf8e95633ed6e31fc6d47c4f18133ad58f227ac58f16b16,0x14b2b4bcbcb69d2c5bcc5bc4924bcaefad06da03ddfc86c1db89f50db55cce1d1b62e2e2968e47c6d1f8e161b6547b5b8f787836477cf2f27c5ec366cfb67ec47,0x6ef5e3dd8f771b24962e2a495deb874aee7ba9d280fd2ba1d28e62e2fd239443d0cf783c72ef1cb09e39703a5673d98f1cb79d2c5bcc5bcc5bcc5bcc5bcc5bc,0x1341f64764764351dbb23047ec83476476476416ec8c01fb76462f6ec8f26f6468cedec88ff6ec8d5dbb2123ec8bc34905bb23b7647d31716eff4fa62e2dc8ff4,0x29210845fce9248c54924792492348749245f8e9248d4924849232c84911f4248ec921b3ed9f3cc53cc09e7dad9fbc3bc39f369de1de1a0d0682c7b441a0d068,0x7b2482c8ec83c476476ec853154f23cc53cc19cf1453cada748d248d2348d2348d06834514e7843a0d068341a0fb7645dbfd90f4476476ec8c29fb2123490976,0x3790372067605481bcd5aa0518a314518f8e18e8c518a314628c7b23b23b23b23b76ec8d5dbb764764210841e76ec83cedd9079dbb20f3b7641e76ec976ec8bc,0xe28c518a31eddbb2317b76ec8ec8ec8ec8ec8ec8421083ceddb17b76462f6ec8c5edd91abb76425dbb22f3b2482c8ec8c5476476ec852e5c9dd57355cd4a6a9d,0x130ea491ea492349232c91de63798bd1e8dc6f31bcc4d248ceb56348fb25789246a5cb95f72e5cb9714b95f79037206be05481bc81b9028c518a2907c70e74628,0x713c404cf1c4cb1f6c4f31ec6d9f6cfd8cff5ffafe20f3ed6cfdbce91a491a4691a4691d63ac758b1ed2b1d63ac691a469163be9d248f15248fc9248f4a7492,0x3a9ad9fb81cdaa273e6d30e9ea32c658da58f68d32c5b51ea2da8cb1ed0cef872c58f14b163f26963d31da58e3e58b24658c3a691ead467989e633ed6e2798ea,0x1da34c453114cccce3e5845f26963d39da58ef6711751ea114b1a4658f247348cb163c5c445c67dadc7171c5c4f10133c7132c7db13cc7b1b67db3fa9aa3ab147,0xd63ac758ccccd232c71f348ef206f205e8f48581bcd5aa04d248d23ec95e24919d6ac6d9f6cffd045117e93ed6cffd0c4539f369874c3a658452c78a58456963,0xde409de24924691f64af1248ceb56385c268540ff56136ac61f542ea40fd2348d2348d24923d49257a3a491e2a491f92491e8292461d4924923ac758eb68261d,0x524923c54924923c69d2348d23fa249792491ea8e92476b3a491ea49234923ac758eb538e7af3d63ac758ced073348d232c71f348ef206f205e8f48581bc81,0x1b8976edda06e4080fb50380ec0f03ec0dc8101bc812de9e7a5a05281814bdedef6f7df7df7b7bd924bd4bdedd92ec97bdbded0b8b0bf4fa62e2fd3ce42c2f9c,0x1e3178b87973b7079c76b97022fb9833dcead2e604f5fedcf6e5cb973d9db9e9e7b790279ede409e7b79e9e7b79e9e7baa0757b79037895c4bdbc4b5c7bcf6f12,0x7e9c7d33574f973e6b39c718c3876ce25c07784b167fa71c7d3354cf4a3ec4f39669cb8e31478fce45b88ff05b1279cad279cb1073cb9c1e7172e4ecf73362dc,0x6f2d478fde7bc71d82787f4f3d0d479eeaf7b06aedd8f3dedee14fd8f3dedee08fdb371c66d5c62f18bab8e33719b56ae3cb8d699b587e3cb362e2f1723fd38,0x1bcb9795e1c06a0c5e35062f1a82c070d41e41a8380c5e00003b760c5e38bc0bccc9c2d87d4906a04b56a00d58bc718a1553d2cfb23c7c23fab506a02dab5006a,0x209241743f1c241a0a5a0e821a83bab56a483524969178e03a1a08743ba4508fead41a80b6ad401a920ee9152b9c7170276e01e6aec1a83b6ad401a92bcb895c,0x2d056c7da5bd3cf4b37da2b68adf415a0ad05682b7dedef63c3cf4f3dedef976f7d3cec79ef6f7b7bdbd05f5b98380d418bc6a0cd1f8d41a086a0f200e038000,0xb7b28a35aa4e3f5332753c92535c7bc49a0a0ad3cf716e1e7b8b71beb7deddbdb972e5cd570f3dd5e9e5cf5adf716e5c85f2854bd3cf5285f5adf4f2e5c8505,0x1af9dada2f95dcf753a50bf1a74bcbca17ca1524bc92489449452d07414815a0ad8fb4b363ed2cd6d64f45a61db456d15a0ad056a4d054823aa42f50f14ecd3c,0x81668515b456802803415a0adb9c7170f35760d41db5035a1a80355c52e28d05056eb46e2c2fc56ea4fa83b617b7c92492b21e17c2fcb9f56821d6ea687741f2,0xc7e3fb4f2a2d17ca3f1fd91f0c7f2f2d81f087d418bc6a0d59f868701aa8a01c071ab506a0d41e5a82ec7e3885d075241a812d40d686a00d40bc70d8fb7506a,0xc7c20c7f6945082107cb6945a2d94e10420ec4fb48fc7f69e545a2f95e0e10420ebcfb48fc7f69e545a2f90743a1d0ed3be10420e1cfb4]) (by decide +kernel))
  have e9 : 27 = n61d9.length:=by decide +kernel
  have f10:=S n61cfg (nx:=n61x9) q9 e9 rfl
  have q10 : L n61T 10 n61d10:=(f10 n61d10 (U 512 56 [0xd53c2d3faa05a881a0d5342d3ea98583018a8d306a1a0d52c2d3d9e5546a161ad046b4a1ad0c6b494486835480b4eea4164321aa1473b1da9d461f0f86b45,0x2801a0d05a841a]) (by decide +kernel))
  exact hh3 n61B q10 (by decide +kernel)
def U0:=0xaf2cacffaaeca8
theorem B0 : baseOK U0 n61R [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17),(5,2,34)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n61R U0 11 :=
  hh60 (show hh23 true n61R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8652) n61B n61L (by decide +kernel))

def raw : Nat:=18397436831249797975
def wit : Circuit:=⟨[⟨.not,[2]⟩,⟨.or,[4,2]⟩,⟨.or,[4,1]⟩,⟨.and,[8,3]⟩,⟨.and,[6,5]⟩,⟨.or,[10,0]⟩,⟨.and,[7,5]⟩,⟨.or,[8,7]⟩,⟨.and,[12,9]⟩,⟨.and,[13,11]⟩,⟨.or,[15,9]⟩,⟨.not,[16]⟩,⟨.or,[17,14]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=34) (p2:=38) (p3:=39)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128316__k13

theorem PEqualNP.Outside.V_meta_128316__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397436831249797975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18397436831249797975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128316__k13.upper, PEqualNP.Outside.V_meta_128316__k13.lower⟩
