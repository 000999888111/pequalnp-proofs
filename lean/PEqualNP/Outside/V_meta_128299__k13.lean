import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128299__k13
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
def Wd : Index Nat:=(IB 237 (IB 118 (IB 59 (IB 29 (IB 14 (IB 7 (IL [0x55000000,0x55005500,0x55550000,0xaaaaaaaa,0xbbaabbaa,0xeeeeeeee,0xff000000]) (IL [0xff00ff00,0xffaaaaaa,0xffff0000,0x222200002222,0x330000003300,0x444400004444,0xaaaa0000aaaa])) (IB 7 (IL [0xaaaaffaaaaaa,0xafaa0000afaa,0xcccc0000cccc,0xdd000000dd00,0xeeee0000eeee,0xf0f00000f0f0,0xf3f00000f3f0]) (IL [0xff000000ff00,0xff005500ff00,0xff00ff00ff00,0xff220000ff22,0xffaa0000ffaa,0xffc00000ffc0,0xffcc0000ffcc,0xfff00000fff0]))) (IB 15 (IB 7 (IL [0x22002200220022,0x54005400540054,0xaa00aa00aa00aa,0xaa00aaffaaaaaa,0xaaaaaa00aaaaaa,0xaaaaaaffaaaaaa,0xaaffaa00aaaaaa]) (IL [0xcc00cc00cc00cc,0xcc00ee00cc00ee,0xec00ec00ec00ec,0xee00ee00ee00ee,0xeeeeee00eeeeee,0xf000f000f000f0,0xf400f400f400f4,0xfa00fa00fa00fa])) (IB 7 (IL [0xfc00fc00fc00fc,0xfe00fe00fe00fe,0xff000000ff0000,0xff000055ff0000,0xff0000ffff0000,0xff002200ff0022,0xff00cc00ff00cc]) (IL [0xff00f000ff00f0,0xff00ffff000000,0xffffff00000000,0xffffff00aaaaaa,0xffffff00cccccc,0xffffff55aaaaaa,0x202020202020202,0x300030003000300])))) (IB 29 (IB 14 (IB 7 (IL [0x303030003030300,0x404040404040404,0x808080808080808,0x80a080a080a080a,0xa0a0a0a0a0a0a0a,0xa0a0a0a0f0a0a0a,0xa0e0a0e0a0e0a0e]) (IL [0xa2a0a2a0a2a0a2a,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xc0c0c0c0c0c0c0c,0xccc0ccc0ccc0ccc,0xe0a0e0a0e0a0e0a,0xe0e0e0e0e0e0e0e])) (IB 7 (IL [0xeee0eee0eee0eee,0xf0000000f000000,0xf000f000f000f00,0xf00ff0000000000,0xf00ff000f00ff00,0xf080f080f080f08,0xf0a0a0a0f0a0a0a]) (IL [0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0e0f0e0f0e0f0e,0xf0f00000f0f0000,0xf0f03000f0f0300,0xf0f0a0a0f0f0a0a,0xf0f0c0c0f0f0c0c,0xf0f0e0e0f0f0e0e]))) (IB 15 (IB 7 (IL [0xf0f0f000f0f0f00,0xf0f0f0f0f000000,0xfaaaaaa0faaaaaa,0xfff00000fff0000,0xfff0fff00000000,0xfffffff00000000,0x10f000f010f000f0]) (IL [0x10f010f010f010f0,0x1100110011001100,0x1100ff001100ff00,0x1111000011110000,0x11dd00cc11dd00cc,0x11ff000011ff0000,0x20f020f020f020f0,0x2200220022002200])) (IB 7 (IL [0x2222222222222222,0x2222ff222222ff22,0x22a222a222a222a2,0x22aa22aa22aa22aa,0x22f222f222f222f2,0x2a2a2a2a2a2a2a2a,0x2e2e2e2e2e2e2e2e]) (IL [0x2f222f222f222f22,0x3030303030303030,0x30ba30ba30ba30ba,0x30f030f030f030f0,0x3222322232223222,0x3232323232323232,0x3232ff323232ff32,0x32fa32fa32fa32fa]))))) (IB 59 (IB 29 (IB 14 (IB 7 (IL [0x3300000033000000,0x3300330000000000,0x3300330033003300,0x3322222233222222,0x3322332233223322,0x3330333033303330,0x3333000033330000]) (IL [0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333300000000,0x3333333311000000,0x3333333322222222,0x3333333330000000])) (IB 7 (IL [0x3333333330003000,0x3333333333000000,0x33ff000033ff0000,0x3700370037003700,0x3b0a3b0a3b0a3b0a,0x3c3c3c3c3c3c3c3c,0x3f003f003f003f00]) (IL [0x3f2a3f2a3f2a3f2a,0x3f3f00003f3f0000,0x3f3f2a2a3f3f2a2a,0x4444444444444444,0x44f444f444f444f4,0x4c4c4c4c4c4c4c4c,0x4f0000004f000000,0x4f444f444f444f44]))) (IB 15 (IB 7 (IL [0x4f4f00004f4f0000,0x5050505050505050,0x50dc50dc50dc50dc,0x50f050f050f050f0,0x5454545454545454,0x5500000055000000,0x55000000ff000000]) (IL [0x5500550055005500,0x55005500ff00ff00,0x5500ff005500ff00,0x5544444455444444,0x5544554444444444,0x5544554455445544,0x5550555055505550,0x5554555455545554])) (IB 7 (IL [0x5555000055550000,0x55550000ffff0000,0x5555444455554444,0x5555555500000000,0x5555555544444444,0x5555555555000000,0x5555ffff4444cccc]) (IL [0x5555ffff55000000,0x55ff000055ff0000,0x55ff55ff44cc44cc,0x55ffffff55000000,0x55ffffff55550000,0x5d0c5d0c5d0c5d0c,0x5f0000005f000000,0x5f4c5f4c5f4c5f4c])))) (IB 30 (IB 15 (IB 7 (IL [0x5f5f00005f5f0000,0x7070707070707070,0x7350735073507350,0x7700770077007700,0x7733333355000000,0x7770777077707770,0x7777333355550000]) (IL [0x7777777777000000,0x8080808080808080,0x8888888888888888,0x88888888aaaaaaaa,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0x88f888f888f888f8,0x8a8a8a8a8a8a8a8a])) (IB 7 (IL [0x8c8c8c8c8c8c8c8c,0x8f008f008f008f00,0x8f888f888f888f88,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0b0b0b0b0,0xa0a0a0a0f0a0a0a0,0xa0a0a0aaa0a0a0aa]) (IL [0xa0aaa0aaa0aaa0aa,0xa0eca0eca0eca0ec,0xa2a2a2a2a2a2a2a2,0xa8a8a8a8a8a8a8a8,0xa8fca8fca8fca8fc,0xaa000000aa000000,0xaa000000aaaaaaaa,0xaa00aa00aa00aa00]))) (IB 15 (IB 7 (IL [0xaa00aa00bb00bb00,0xaa00ff00aa00ff00,0xaa0aaa0aaa0aaa0a,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa0,0xaaaa0000aaaa0000]) (IL [0xaaaa00aaaaaa00aa,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaa00aaaaaa,0xaaaaaaaa88888888,0xaaaaaaaaaa000000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaaffaaaaaa])) (IB 7 (IL [0xaaaaeeeeaaaaeeee,0xaaaaffaaaaaaffaa,0xaaaaffff00000000,0xaaeeaaeeaaeeaaee,0xaafaaafaaafaaafa,0xaafeaafeaafeaafe,0xaaff0000aaff0000]) (IL [0xaaffaaaaaaffaaaa,0xaaffaaff00000000,0xaaffffff00000000,0xaaffffffaaeeeeee,0xabaaabaaabaaabaa,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae,0xaeeeaeeeaeeeaeee])))))) (IB 118 (IB 59 (IB 29 (IB 14 (IB 7 (IL [0xaf00af00af00af00,0xaf00ff00aa00aa00,0xaf8caf8caf8caf8c,0xafaaafaaafaaafaa,0xafafaaaaafafaaaa,0xafafafaaafafafaa,0xafffaaaaafffaaaa]) (IL [0xafffffffaaaaaaaa,0xb0b0b0b0b0b0b0b0,0xb3a0b3a0b3a0b3a0,0xb8b8b8b8b8b8b8b8,0xba30ba30ba30ba30,0xbabababababababa,0xbb000000bb000000])) (IB 7 (IL [0xbb00bb00bb00bb00,0xbbaabbaabbaabbaa,0xbbb0bbb0bbb0bbb0,0xbbbb0000bbbb0000,0xbbbbaaaabbbbaaaa,0xbbbbbbbbaaaaaaaa,0xbbbbbbbbbaaaaaaa]) (IL [0xbcbcbcbcbcbcbcbc,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0f0f0f0f0,0xc0ccc0ccc0ccc0cc,0xc0f0c0f0c0f0c0f0,0xc888c888c888c888,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00]))) (IB 15 (IB 7 (IL [0xcc00cc00ff00ff00,0xcc00ff00cc00ff00,0xcc0ccc0ccc0ccc0c,0xcc0cee0ecc0cee0e,0xcc44cc44cc44cc44,0xcc888888ffaaaaaa,0xcc88cc88cc88cc88]) (IL [0xccc0ccc0ccc0ccc0,0xcccc0000cccc0000,0xcccccccc44000000,0xcccccccccc000000,0xcccccccccccccccc,0xcccccccceeeeeeee,0xccccccccffccffcc,0xcccceeeecccceeee])) (IB 7 (IL [0xccccffccccccffcc,0xccccffeeccccffee,0xcceecceecceeccee,0xccfcccfcccfcccfc,0xccffccff00000000,0xccffccffcc000000,0xcfcccfcccfcccfcc]) (IL [0xcfcfcccccfcfcccc,0xd0d0d0d0d0d0d0d0,0xd5c0d5c0d5c0d5c0,0xdc50dc50dc50dc50,0xdd00dd00dd00dd00,0xddccddccddccddcc,0xddddccccddddcccc,0xdddddd00dddddd00])))) (IB 29 (IB 14 (IB 7 (IL [0xdddddddd00000000,0xddddddddcccccccc,0xe0eee0eee0eee0ee,0xe8e8e8e8e8e8e8e8,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea,0xecececececececec]) (IL [0xee000000ee000000,0xee00ee00ee00ee00,0xee00ff00ee00ff00,0xee0eee0eee0eee0e,0xee22ee22ee22ee22,0xeeaaeeaaeeaaeeaa,0xeec0eec0eec0eec0])) (IB 7 (IL [0xeecceecceecceecc,0xeee0eee0eee0eee0,0xeeee0000eeee0000,0xeeeeaaaaeeeeaaaa,0xeeeeeeee00000000,0xeeeeeeeecccccccc,0xeeeeeeeeeeeeeeee]) (IL [0xeeff0000eeff0000,0xf0000000f0000000,0xf0000000f0f0f0f0,0xf0000000ffff0000,0xf000f000f000f000,0xf000ff00f000ff00,0xf030f030f030f030,0xf0505050f0505050]))) (IB 15 (IB 7 (IL [0xf0a0a0a0f0a0a0a0,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000,0xf0f000f0f0f000f0,0xf0f0f0f0f0000000,0xf0f0f0f0f0f0f0f0]) (IL [0xf0f0fff0f0f0fff0,0xf0faf0faf0faf0fa,0xf0fcf0fcf0fcf0fc,0xf0ffa0aaf0ffa0aa,0xf0ffc0ccf0ffc0cc,0xf100f100f100f100,0xf1f10000f1f10000,0xf222f222f222f222])) (IB 7 (IL [0xf2f2f2f2f2f2f2f2,0xf3003300f0000000,0xf300f300f300f300,0xf3333333f0000000,0xf333f333f000f000,0xf3a2f3a2f3a2f3a2,0xf3f0f3f0f3f0f3f0]) (IL [0xf400f400f400f400,0xf444f444f444f444,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500,0xf5555555f4444444,0xf5c4f5c4f5c4f5c4,0xf5f0f5f0f5f0f5f0,0xf888f888f888f888]))))) (IB 59 (IB 29 (IB 14 (IB 7 (IL [0xf8f8f8f8f8f8f8f8,0xf8fcf8fcf8fcf8fc,0xfa00fa00fa00fa00,0xfa32fa32fa32fa32,0xfaaafaaafaaafaaa,0xfac8fac8fac8fac8,0xfafafafafafafafa]) (IL [0xfc00fc00fc00fc00,0xfc54fc54fc54fc54,0xfca8fca8fca8fca8,0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0,0xfcf8fcf8fcf8fcf8,0xfcfcfcfcfcfcfcfc])) (IB 7 (IL [0xfeaafeaafeaafeaa,0xfef0fef0fef0fef0,0xfef2fef2fef2fef2,0xfefefefefefefefe,0xff00000000000000,0xff000000aa000000,0xff000000ff000000]) (IL [0xff002200ff002200,0xff005500ff005500,0xff00aa00ff00aa00,0xff00cc00ff00cc00,0xff00dd00ff00dd00,0xff00ff0000000000,0xff00ff0000005500,0xff00ff000000ff00]))) (IB 15 (IB 7 (IL [0xff00ff0055000000,0xff00ff00aa00aa00,0xff00ff00aa00ff00,0xff00ff00cc00cc00,0xff00ff00f0000000,0xff00ff00ff000000,0xff00ff00ff00ff00]) (IL [0xff00ff22ff00ff22,0xff00ffaaff00ffaa,0xff00ffccff00ffcc,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0eff0eff0eff0e,0xff220000ff220000,0xff222222ff222222])) (IB 7 (IL [0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff333333ff000000,0xff44ff4444444444,0xff44ff44ff44ff44,0xff54ff54ff54ff54,0xff55ff0055550000]) (IL [0xff70ff70ff70ff70,0xff88ff88ff88ff88,0xffa0ffa0ffa0ffa0,0xffa8ffa8ffa8ffa8,0xffaa0000ffaa0000,0xffaaaaaa00000000,0xffaaaaaaff000000,0xffaaaaaaffaaaaaa])))) (IB 30 (IB 15 (IB 7 (IL [0xffaaffaaaaaaaaaa,0xffaaffaaffaaaaaa,0xffaaffaaffaaffaa,0xffc0ffc0ffc0ffc0,0xffccccccffcccccc,0xffccddccffccddcc,0xffccffcccc000000]) (IL [0xffccffcccccccccc,0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff0f0f0fff0f0f0,0xfff0fcf0fff0fcf0,0xfff0fff0fff0fff0,0xfffafffafffafffa,0xfffcfffcfffcfffc])) (IB 7 (IL [0xffff000000000000,0xffff000000ff0000,0xffff0000aaaa0000,0xffff0000aaff0000,0xffff0000f0000000,0xffff0000ffff0000,0xffff0022ffff0022]) (IL [0xffff00aaffff00aa,0xffff00ccffff00cc,0xffff00f0ffff00f0,0xffff00fcffff00fc,0xffff0300ffff0300,0xffff0f00ffff0f00,0xffff2200ffff2200,0xffff2222ffff2222]))) (IB 15 (IB 7 (IL [0xffff3300ffff3300,0xffffaa00ffffaa00,0xffffaaaaaaaaaaaa,0xffffaaaaffffaaaa,0xffffafaaffffafaa,0xffffc0c0ffffc0c0,0xffffcc00ffffcc00]) (IL [0xffffccccffffcccc,0xffffdd00ffffdd00,0xffffee00ffffee00,0xffffeeeeffffeeee,0xfffff0f0fffff0f0,0xfffff3f0fffff3f0,0xffffff00ffffff00,0xffffff22ffffff22])) (IB 7 (IL [0xffffffccffffffcc,0xffffffff00000000,0xffffffff22222222,0xffffffff33003300,0xffffffff55000000,0xffffffffaa00aa00,0xffffffffaaaa0000]) (IL [0xffffffffaaaaaaaa,0xffffffffcc000000,0xffffffffcccccccc,0xffffffffeeeeeeee,0xfffffffff0000000,0xfffffffff000f000,0xffffffffff000000,0xffffffffffaaaaaa])))))))
def n0T:=0x606060606060606
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 2 6 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d1:=F Wd 474 ((U 512 56 [0x170b4f688a3f]).take 5)
def n0x1:=(B n0d1)
def n0d2:=F Wd 474 ((U 512 56 [0x5c296dced52e2a3f]).take 7)
def n0x2:=(B n0d2)
def n0d3:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh3 n0B q3 (by decide +kernel)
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
def n1w : Code:=(J (J (V 220) (J (J (V 316) (V 475)) (V 474))) (J (V 331) (J (J (V 490) (J (V 111) (V 142))) (J (J (V 245) (V 259)) (J (V 277) (V 301))))))
def n1d1:=F Wd 474 ((U 512 56 [0x14b96f69eadc]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F Wd 474 (Y n1w 490 512 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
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
  exact hh3 n1B q3 (by decide +kernel)
def n2T:=0x1a001a001a001a
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 5 3 13 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh3 n2B q4 (by decide +kernel)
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
def n3d2:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 3:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  exact hh3 n3B q2 (by decide +kernel)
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
def n4w : Code:=(J (J (V 316) (J (V 220) (V 277))) (J (J (V 474) (J (V 103) (V 490))) (V 331)))
def n4d1:=F Wd 474 ((U 512 56 [0x2973c]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 474 (Y n4w 490 512 [0x70e23e5])
def n4x2:=(B n4d2)
def n4d3:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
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
  exact hh3 n4B q3 (by decide +kernel)
def n5T:=0x3ae03ae03ae03ae
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n0B n0L (by decide +kernel)) (zNil)))))
def n5C:=(BC (C 65536 5 2097152 24 [0x180000800004400850000000000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 5 7 9 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (V 277) (V 390)) (J (J (J (V 490) (V 474)) (V 220)) (J (V 331) (J (J (V 81) (V 120)) (J (V 416) (V 422))))))
def n5d3:=F Wd 474 ((U 512 56 [0xc3455b851]).take 4)
def n5x3:=(B n5d3)
def n5d4:=F Wd 474 (Y n5w 490 512 [0x5f327f32cccb7])
def n5x4:=(B n5d4)
def n5d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 6:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n5d3.length:=by decide +kernel
  have f4:=S n5cfg (nx:=n5x3) q3 e3 rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x12ac4]) (by decide +kernel))
  have e4 : 3 = n5d4.length:=by decide +kernel
  have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (U 8 170 [0x6dba716cb6401c0000201]) (by decide +kernel))
  exact hh3 n5B q5 (by decide +kernel)
def n6T:=0x2ae02ae02ae02ae
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0xf0f,3,[0,1,3],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zNil))
def n6C:=(BC (C 65536 1 2 512 [0x0]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 1 6 10 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n6B q4 (by decide +kernel)
def n7T:=0x2ee02ee02ee02ee
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 7 9 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7d3:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n7B q3 (by decide +kernel)
def n8T:=0x3ce03ce03ce03ce
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil)))
def n8C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 4 7 9 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f4:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 3) rfl rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh3 n8B q4 (by decide +kernel)
def n9T:=0x1aa01aa01aa01aa
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n9C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 5 5 11 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh3 n9B q4 (by decide +kernel)
def n10T:=0x1ee01ee01ee01ee
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n10C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 7 9 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact hh3 n10B q4 (by decide +kernel)
def n11T:=0x2ce02ce02ce02ce
def n11R : List Nat:=[0,1,2,3]
def n11E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n11Z : List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  (show hh0 n11R n11T n11z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zNil))
def n11C:=(BC (C 65536 1 2 512 [0x0]))
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 1 6 10 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11d3:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n11B q3 (by decide +kernel)
def n12T:=0x24e024e024e024e
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x624) n3B n3L (by decide +kernel)) (zNil)))
def n12C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 2 5 11 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d3:=F Wd 474 ((U 512 56 [0xa5c55b824]).take 4)
def n12x3:=(B n12d3)
def n12d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh3 n12B q4 (by decide +kernel)
def n13T:=0x246024602460246
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n13C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 5 4 12 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact hh3 n13B q4 (by decide +kernel)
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
def n14d3:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n14B q3 (by decide +kernel)
def n15T:=0xa30ba000a30ba
def n15R : List Nat:=[0,1,2,3,4]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,4,20)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0xaaaaaaaa,4,[4,2,1,3],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x38561) n7B n7L (by decide +kernel)) (zNil))
def n15C:=(BC (C 65536 1 2 512 [0x0]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,3,4,5,7,12,13,17,19],[0,2,6,8,9,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 1 9 23 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d4:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n15B q4 (by decide +kernel)
def n16T:=0x3ee03ee03ee03ee
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil)))
def n16C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 4 8 8 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 5:=by
  have f4:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 3) rfl rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh3 n16B q4 (by decide +kernel)
def n17T:=0x2fe02fe02fe02fe
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n17C:=(BC (C 65536 1 2 512 [0x0]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 1 8 8 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 [0x0]) (by decide +kernel))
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
def n18w : Code:=(J (J (V 331) (J (J (J (V 361) (V 476)) (J (V 490) (V 63))) (J (J (V 186) (V 316)) (J (V 475) (J (V 103) (V 108)))))) (J (J (J (J (J (V 111) (V 115)) (J (V 148) (V 195))) (J (J (V 202) (V 245)) (J (V 302) (V 340)))) (V 220)) (J (V 474) (V 277))))
def n18d2:=F Wd 474 (Y n18w 490 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n18x2:=(B n18d2)
def n18d3:=F Wd 474 (Y n18w 490 512 [0x11122deb3dc59e999e82cf5e67ba])
def n18x3:=(B n18d3)
def n18d4:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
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
def n19T:=0x39a039a039a039a
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[1,2,0],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,3,[0,3,1],false)]
def n19z1 : List SliceD:=[(0xcc33,4,[0,2,1],false)]
def n19Z : List SliceD:=(n19z0 ++ n19z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (zAppend (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x4260) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x526) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n19R n19T n19z1 from zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil)))
def n19C:=(IC 16 (BC (C 65536 16 8388608 22 [0x44828ca4008508020810046048c8404010888010b000008000004000010000028000030000004010400000080000])) (BC (C 65536 11 8388608 22 [0xe0000208022a1004642008a0915060802122454202008a84010888011290023])))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[[]],[1,3,4,7,8,9],[0,2,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 27 6 10 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19w : Code:=(J (J (V 390) (J (J (V 476) (J (V 400) (V 422))) (V 331))) (J (J (J (J (J (V 477) (V 478)) (J (J (V 39) (V 41)) (J (V 249) (V 284)))) (V 220)) (V 277)) (J (J (V 474) (J (J (J (V 316) (V 326)) (V 31)) (V 368))) (J (V 416) (J (V 475) (J (J (V 490) (V 122)) (V 111)))))))
def n19d3:=F Wd 474 ((U 512 56 [0xd06429715ed6832115ede830ddcc3370f46fed69ae01f]).take 20)
def n19x3:=(B n19d3)
def n19d4:=F Wd 474 (Y n19w 490 512 [0xb9b7b9a5d3d1b7b9b25188dc6c9b9abcd66f9b84e6af7854522b19fccd64899b2d6af0135feb])
def n19x4:=(B n19d4)
def n19d5:=F Wd 474 (Y n19w 490 512 [0x2e6a66cb50b988c2ec9809acfe66b344cd6b])
def n19x5:=(B n19d5)
def n19d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 7:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 16 128 [0xf9fb9b]) (by decide +kernel))
  have e3 : 5 = n19d3.length:=by decide +kernel
  have f4:=S n19cfg (nx:=n19x3) q3 e3 rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 32 102 [0x109ad4a52e4b539c0ef7bedd6759221971f10d89ea43c6040a575304a529879ad4b49fe192a29a1ec00318edd1929a2ab234dd23304e70846311492a52a12]) (by decide +kernel))
  have e4 : 18 = n19d4.length:=by decide +kernel
  have f5:=S n19cfg (nx:=n19x4) q4 e4 rfl
  have q5 : L n19T 5 n19d5:=(f5 n19d5 (U 64 85 [0x314514a0e00c50c50d01836850c50db8c32850c40e80c30c50c10000c50c30c31441050c30c60e70c10000d211210411174445c6d2792444041041041041041,0x61865ea5c60010017444c44c00450000e5000189262a400000410010000400400400407c01001400c618004100000000101018618619070a9222862862900e1,0x4104d000acd10d1260002442491092648cdb0d245145146186a8618518539e0aca421421421821821c71431431c71c7]) (by decide +kernel))
  have e5 : 9 = n19d5.length:=by decide +kernel
  have f6:=S n19cfg (nx:=n19x5) q5 e5 rfl
  have q6 : L n19T 6 n19d6:=(f6 n19d6 (U 64 85 [0x15c14410684679d16214611b0638012011411817c1]) (by decide +kernel))
  exact hh3 n19B q6 (by decide +kernel)
def n20T:=0x3dc03dc03dc03dc
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n20C:=(BC (C 65536 7 2097152 24 [0x24011f00000a6144480220000020000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 7 7 9 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 331) (V 390)) (J (J (V 277) (J (J (V 41) (V 75)) (J (V 321) (V 365)))) (J (V 220) (J (J (V 426) (V 476)) (J (V 490) (V 474))))))
def n20d3:=F Wd 474 ((U 512 56 [0xc35b696dc]).take 4)
def n20x3:=(B n20d3)
def n20d4:=F Wd 474 (Y n20w 490 512 [0x278bc34bfc175fc165])
def n20x4:=(B n20d4)
def n20d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact hh3 n20B q5 (by decide +kernel)
def n21T:=0x3c203c203c203c2
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xff,4,[2,0,1],false),(0xc3c3,4,[3,0,1],true)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x275) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zNil)))))
def n21C:=(BC (C 65536 6 2097152 24 [0x30000010021080104000000000080000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 6 5 11 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f5:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 4) rfl rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 8 170 [0x124924ad8c2000040001000]) (by decide +kernel))
  exact hh3 n21B q5 (by decide +kernel)
def n22T:=0xfa3aa000fa3aa
def n22R : List Nat:=[0,1,2,3,4]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8),(4,0,16)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x55555555,5,[4,1,3,2],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,5,[2,4,3,0],false),(0xf0f0f0f,5,[0,4,1,3],false),(0x330033,3,[0,4,2],false),(0xff00ff00,4,[1,2,0,4],false),(0xffff,4,[1,2,3,0],true)]
def n22z1 : List SliceD:=[(0x99999999,7,[0,2,3,4],false),(0x11111111,4,[3,4,2],false),(0x88888888,3,[3,2,4],false),(0x5050505,4,[4,1,3],false),(0x3030303,4,[4,0,3],true),(0xcc00cc,3,[0,4,2],false),(0xf0f00f0f,4,[0,3,1,2],false),(0xf0f,3,[0,3,1],false)]
def n22z2 : List SliceD:=[(0xff00,3,[1,2,0],true),(0x88448844,5,[0,2,4],false)]
def n22Z : List SliceD:=(n22z0 ++ (n22z1 ++ n22z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (zAppend (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x26840) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x56319) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x81437) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x7428) n17B n17L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n22R n22T n22z1 from zCons (mkMap (m:=0x86422) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x42600) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63411) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40612) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84862) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n22R n22T n22z2 from zCons (mkMap (m:=0x1426) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x62412) n18B n18L (by decide +kernel)) (zNil)))))
def n22C:=(IC 16 (BC (C 65536 16 16777216 21 [0x410061610021880000800000580000180000480000200000110061000000780000300000280000500000380000080000])) (IC 16 (BC (C 65536 16 8388608 22 [0x2004264010408023c900414200d6400003000006800000200cb64011cc80338100620200d40989a9c8023810069])) (BC (C 65536 6 8388608 22 [0x945b2910065e0000004018508030826169]))))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[[]],[1,3,5,7,8,9,13,15,16,17,18,19],[0,2,4,6,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 38 12 20 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22w : Code:=(J (J (V 434) (J (V 331) (V 390))) (J (J (J (J (J (V 83) (V 120)) (J (J (V 58) (V 441)) (J (V 457) (V 479)))) (V 220)) (J (V 277) (J (V 447) (J (V 75) (V 426))))) (J (J (J (J (V 477) (J (V 335) (V 368))) (J (J (V 451) (V 455)) (J (V 478) (J (V 13) (V 15))))) (J (J (J (J (V 20) (V 84)) (J (V 85) (V 86))) (J (J (V 240) (V 440)) (J (V 444) (J (V 21) (V 46))))) (J (J (J (J (V 59) (V 123)) (J (V 162) (V 198))) (J (J (V 229) (V 241)) (J (V 242) (V 375)))) (J (J (J (V 378) (V 379)) (J (V 416) (V 424))) (J (J (V 425) (V 448)) (J (V 456) (V 490))))))) (J (V 474) (J (V 475) (J (J (V 88) (V 346)) (V 476)))))))
def n22j : Code:=(J (J (J (J (V 24) (J (J (J (J (J (V 35) (V 36)) (V 13)) (V 21)) (J (J (V 14) (V 18)) (J (V 23) (V 26)))) (V 11))) (J (V 4) (J (J (V 27) (J (V 16) (V 19))) (V 74)))) (J (J (J (V 10) (V 73)) (J (V 8) (V 9))) (V 38))) (J (J (J (J (J (J (V 30) (J (V 29) (J (V 15) (V 20)))) (J (J (J (V 31) (V 33)) (J (V 37) (J (V 32) (V 34)))) (V 22))) (V 71)) (V 0)) (J (V 5) (J (V 6) (V 72)))) (J (J (J (J (V 17) (J (J (V 7) (V 28)) (V 25))) (V 12)) (V 2)) (J (V 3) (V 1)))))
def n22g : Index (Nat × Nat):=(IL [(3,3),(5,5),(12,12),(4,4)])
def n22d3:=F Wd 474 (Y n22w 490 512 [0x22350bb4bef262df5720bae23445db905be53ef505df3])
def n22x3:=(B n22d3)
def n22d4:=F Wd 474 (Y n22w 490 512 [0xd335f7bec0c3de52e656dbcd8e5e65cd9f73298b7bd8188d2bcbffb5b3ab14bda285e2c9f79396f68a96f14affa2b20bae693e1b768bf241748b99485b895df3,0xb4d7d3991a57])
def n22x4:=(B n22d4)
def n22d5:=F Wd 474 (Y n22w 490 512 [0x4d7d3e99efe6ef7f44c965cf54c6dda64f3d0e9994c2e60cc964fb994e5bb4c952dda06d3257894ade4c5f9e86c78d112cbc530bc5905d714ba45c9993cca173,0x169b1a769efed30ed2b992d6dcc94b6e4cf7f6b37e69dfec4d8ff])
def n22x5:=(B n22d5)
def n22d6:=F Wd 474 (Y n22w 490 512 [0x2d3257266fcd8d3cf4363c69f168ccf598bbc19bb6965cc96536e6530b992c82e33325975cc967d6e64b2eb732573])
def n22x6:=(B n22d6)
def n22d7:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 8:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3 : 8 = n22d3.length:=by decide +kernel
  have f4:=S n22cfg (nx:=n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 64 85 [0x28b2d5839eba56b030ebaeab2d1456186184a64a9b16aaba26]) (by decide +kernel))
  have e4 : 25 = n22d4.length:=by decide +kernel
  have f5:=S n22cfg (nx:=n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5:=(f5 n22d5 (U 64 85 [0x3530c316c03c830f36c31040c30c30c34512d1491451451451451ae864bb04be86d6a5b0c30c3c736c30c30c354130c04c14504514504231658c30c315556082,0x1316d151445145174d4532938cc0ef40089b210d80d89b56038430c34c30c3b981586114451430d860561860444360410c3033040c30c30ef1580ef46b603613,0x30c11830c30c11e6db08c082c0c08c3020be30c10330c30c11e6db3160fbf0444c30410c304bea977e6f125e03083180145b981456051420831430c2094b42,0x30c30c30f6ef230c3033033030c3303e8c303082678167ec371b0dbf330db6c30c35be0821450c530514514530c2c58051410431410436030c104310c083606,0x214508238208514215014c14514c14514c30514214504108c14204000014404110414204078530c145145618145]) (by decide +kernel))
  have e5 : 33 = n22d5.length:=by decide +kernel
  have f6:=S n22cfg (nx:=n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6:=(f6 n22d6 (G 71 n22g (Y n22j 38 128 [0x331f4e2a7ff3bffe9c5454d3f057c6b526169e7f3de6e0f10973fd5e7113c7519ccbfcbf1eb85fc617135fd693e91e9b4896b4bad624291b5ad9355ad56b5ad,0x1987a7fd4e5ea9431baec0e0a7503ae3631d8eec52b803ababcea5b94ea3471be363afd8757599e48ab722a20ab4638de218619f661fddd6f8f1c4f1d45ad7988,0x3f2f292b2b3a79915cc91cca3a3ccc6da6ab3a37c8f69b20b8d737e3da0da0cc4f0309f427304ef709ededfc11fea74d7bff2ee3f83fffefcf5fd3ff8affdadf,0x1e2c8497cd23b7c80798d28d4a94a4b71c59339f94c4cae127629b99d4bf3573999994996a7fa71fdd7d5eaef7afffc7f5ee2f7f70ff96fb623e7fbff735bf999,0x14125f348f2e421f69496cba8e8fffebebd79a6b7a5712dbf5b6c7d96cae17a1ecb5265f132b8c5ccbeaef5ab9996b67e6672d96cacdcda4d3d268bc923adc8a,0x36178c3bd502a940252af0d11b5adb4585ddddb45aa4d3aa579bab7294b8e8e0e02ae701e63a355294aee1645d85c7162ac52d1ac02b11f9cf46b91a6e291566,0x1f97b2d32bfdf6398658ba6b7337e47a60dfb8d73b23d591ea36b5168402bb7f83c27ecf0ac56bfdf5d8160e985dddfa7c2160dfdcec2c437d07d82f18856a2,0x5ad6ce6626])) (by decide +kernel))
  have e6 : 18 = n22d6.length:=by decide +kernel
  have f7:=S n22cfg (nx:=n22x6) q6 e6 rfl
  have q7 : L n22T 7 n22d7:=(f7 n22d7 (U 64 85 [0xa27ceeac8c88aa9234c0829a276289b0a24a68921a275288b661b7c46346bc62062c6246286]) (by decide +kernel))
  exact hh3 n22B q7 (by decide +kernel)
def n23T:=0x256025602560256
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 3 5 11 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh3 n23B q4 (by decide +kernel)
def n24T:=0x8e8e8e8e8e8e8e8e
def n24R : List Nat:=[0,1,2]
def n24E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  zNil
def n24C:=(BC [])
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 0 4 4 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d3:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 4:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n24B q3 (by decide +kernel)
def n25T:=0x22e022e022e022e
def n25R : List Nat:=[0,1,2,3]
def n25E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x4271) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n0B n0L (by decide +kernel)) (zNil)))))
def n25C:=(BC (C 65536 4 2097152 24 [0xc00004000010000000000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 4 5 11 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (J (V 103) (V 220)) (J (V 474) (J (V 44) (V 368)))) (J (J (V 277) (J (J (V 426) (V 477)) (J (V 490) (V 36)))) (J (V 390) (V 331))))
def n25d2:=F Wd 474 ((U 512 56 [0x52cce2c]).take 3)
def n25x2:=(B n25d2)
def n25d3:=F Wd 474 (Y n25w 490 512 [0x5f70b98c9f1d])
def n25x3:=(B n25d3)
def n25d4:=F Wd 474 (Y n25w 490 512 [0x12babee627c84f99d])
def n25x4:=(B n25d4)
def n25d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f2:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 1) rfl rfl
  have q2 : L n25T 2 n25d2:=(f2 n25d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n25d2.length:=by decide +kernel
  have f3:=S n25cfg (nx:=n25x2) q2 e2 rfl
  have q3 : L n25T 3 n25d3:=(f3 n25d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4:=(f4 n25d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n25d4.length:=by decide +kernel
  have f5:=S n25cfg (nx:=n25x4) q4 e4 rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact hh3 n25B q5 (by decide +kernel)
def n26T:=0xbe00be00be00be
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n26C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 6 10 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26d4:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5:=by
  have f4:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact hh3 n26B q4 (by decide +kernel)
def n27T:=0xeb0be000eb0be
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x22222222,3,[3,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xff00ff,6,[4,1,0,2],true),(0x330033,3,[0,2,4],false),(0xcccc,3,[3,2,0],true),(0xff,4,[1,2,0],true)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x86420) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68512) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x20946) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2416) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x436) n0B n0L (by decide +kernel)) (zNil)))))))))
def n27C:=(BC (C 65536 9 4194304 23 [0x2100638000038000020000000000c000028000040000180000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,4,5,7,12,13,15,17,18,19],[0,6,8,9,10,11,14,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 9 12 20 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d6:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 7:=by
  have f6:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 5) rfl rfl
  have q6 : L n27T 6 n27d6:=(f6 n27d6 (U 16 128 [0x3262386663626762010101010101545354525454410401]) (by decide +kernel))
  exact hh3 n27B q6 (by decide +kernel)
def n28T:=0x25e025e025e025e
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil))))))
def n28C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 6 6 10 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28w : Code:=(J (J (V 390) (J (V 277) (V 368))) (J (J (J (V 63) (V 474)) (J (J (V 44) (V 361)) (J (V 475) (V 490)))) (J (V 220) (V 331))))
def n28d3:=F Wd 474 ((U 512 56 [0x186b83707fdab852db82c]).take 9)
def n28x3:=(B n28d3)
def n28d4:=F Wd 474 (Y n28w 490 512 [0x137695e9c9d31])
def n28x4:=(B n28d4)
def n28d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3 : L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n28d3.length:=by decide +kernel
  have f4:=S n28cfg (nx:=n28x3) q3 e3 rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh3 n28B q5 (by decide +kernel)
def n29T:=0x1798179817981798
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,3,[3,2,1],false),(0xaaaa,4,[1,2,3],false),(0x3333,3,[3,2,0],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xf0f0,4,[0,3,1],false),(0xff,4,[1,2,0],false),(0xff00,4,[1,2,0],true)]
def n29z1 : List SliceD:=[(0x9999,4,[3,2,0],true),(0xa5a5,4,[3,1,0],false),(0xaa55,4,[0,2,1],false),(0xc3c3,4,[3,0,1],false),(0xcc33,4,[1,2,0],false)]
def n29Z : List SliceD:=(n29z0 ++ n29z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (zAppend (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x2460) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2406) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6053) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4163) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x527) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1427) n24B n24L (by decide +kernel)) (zNil))))))))) (show hh0 n29R n29T n29z1 from zCons (mkMap (m:=0x2477) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2656) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2462) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2665) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2426) n0B n0L (by decide +kernel)) (zNil)))))))
def n29C:=(IC 16 (BC (C 65536 16 8388608 22 [0x14d44624008e0000021002082008d098518c80108900216000008000014000018000070000040000040000000000])) (IC 16 (BC (C 65536 16 8388608 22 [0x54c48920000188011d8000062004269a88d88022e0000032008e6401110801150000012008e240110530a2190023])) (BC (C 65536 4 4194304 23 [0xa4008a90047a4008290044]))))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[],[0]],[3,4,7,8,9,10,12],[0,1,2,5,6,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 36 7 9 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29w : Code:=(J (J (J (V 474) (J (J (V 316) (J (J (J (J (V 189) (V 190)) (J (V 247) (V 261))) (V 103)) (J (V 193) (V 407)))) (V 475))) (J (V 220) (V 277))) (J (J (J (J (V 476) (J (J (J (J (V 272) (V 273)) (V 31)) (V 75)) (J (V 361) (V 406)))) (J (J (J (V 478) (J (V 41) (V 178))) (J (J (V 180) (V 206)) (J (V 368) (V 422)))) (V 490))) (V 331)) (J (J (J (J (V 477) (J (V 111) (V 321))) (J (J (V 426) (J (J (V 299) (V 63)) (V 120))) (V 355))) (J (J (V 186) (J (J (V 195) (V 416)) (J (J (V 67) (V 106)) (J (V 108) (V 112))))) (J (J (J (J (V 115) (V 202)) (J (V 210) (V 237))) (J (J (V 259) (V 264)) (J (V 265) (V 298)))) (J (J (J (V 311) (V 354)) (J (V 479) (J (V 68) (V 73)))) (J (J (J (V 107) (V 110)) (J (V 117) (V 135))) (J (J (V 136) (V 139)) (J (V 179) (V 182)))))))) (V 390))))
def n29h : Code:=(J (J (V 0) (J (V 4) (V 1))) (J (J (J (J (J (V 14) (V 12)) (J (J (J (J (V 13) (V 26)) (V 22)) (V 9)) (J (V 19) (J (J (V 34) (V 16)) (J (V 29) (J (V 10) (V 15))))))) (J (V 2) (J (J (J (J (J (V 25) (V 30)) (J (J (V 17) (V 21)) (J (V 27) (V 28)))) (V 18)) (J (V 23) (V 24))) (J (J (V 33) (V 20)) (J (J (J (J (V 31) (V 32)) (V 11)) (V 35)) (V 8)))))) (V 36)) (J (V 3) (J (J (V 6) (V 7)) (V 5)))))
def n29d2:=F Wd 474 ((U 512 56 [0x65ac73c]).take 3)
def n29x2:=(B n29d2)
def n29d3:=F Wd 474 (Y n29w 490 512 [0x1e9f3cf3ba41c73c8679341c6933d1de7cca79ef6f291a163e64ce24091a179232f5d1])
def n29x3:=(B n29d3)
def n29d4_0:=F Wd 474 (Y n29w 490 512 [0x8f8d06c7b97ac7a1159ea0a67cd168c7b94f62afdceb1ee43d8ec6ec2772b58f6221f728aa0b926f3d2179d168e88f72eec7b93763d26358f485a48c91d191,0x23e612627a70fe743ee32671b83ea5165c9a163dcbfb1f3cb3d216523dc9fb1d387f3cb387e903c720e4d0bcf914e48f72bec7b91f63dadadec7b5b5a63dc97b,0x1f66c87e761face43f53cd0fa3b0fb32c87d96643ef6f67b9fb9cf73e339ee7b673dcefce34ecde7b9d5943dc997915627339f746c7b932323dc98591ee514])
def n29d4_1:=F Wd 474 ((U 512 56 [0x197c358fb986b452e2adc]).take 9)
def n29d4:=(n29d4_0 ++ n29d4_1)
def n29x4:=(I 64 (B n29d4_0) (B n29d4_1))
def n29d5:=F Wd 474 (Y n29w 490 512 [0x8f72758f72b5827e87ee3c1f4b6aa0f49967b9179f2479ee55288f72358e9f707dcdb59ee5a7531e932cf722f3dcaa248ed3707dc5b59ee48f2e5473dc88b991,0x1b83ee6da2b1ee4bfc8f725e647a4cf9864d77d177c4fce87ee3cb3dc5658f722ca47cb389f722f2476372cf722bd31ea0d8ec43abf72cf72a9cf5179ee49aca3,0x3f30fa6e4390c87d3d8d0fa1e43d8e3093f43f719365d9b43dc9a991ee4d3c8f724d8f7268e41313da6e5523dd9ee51b1ee4c9c8f7263e474f])
def n29x5:=(B n29d5)
def n29d6:=F Wd 474 (Y n29w 490 512 [0x4989abe1f6343ee30fa4c87b9548f722b1ee458f72d31ee48c7b9541ee5447b954c7b9248f7291])
def n29x6:=(B n29d6)
def n29d7:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 8:=by
  have f2:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 1) rfl rfl
  have q2 : L n29T 2 n29d2:=(f2 n29d2 (U 16 128 [0xa]) (by decide +kernel))
  have e2 : 1 = n29d2.length:=by decide +kernel
  have f3:=S n29cfg (nx:=n29x2) q2 e2 rfl
  have q3 : L n29T 3 n29d3:=(f3 n29d3 (U 64 85 [0x1190c90b3cb90a90f]) (by decide +kernel))
  have e3 : 13 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4 : L n29T 4 n29d4:=(A (f4 n29d4_0 (U 64 85 [0x309c020006b33004d20c9d202fb06b8804c30ca06b430000c00809edb8920e02598e2c09ce327a2c04d9ae94c32d8014c59180031473887c24e9053383080324,0x88204030cbeb0e974351a39b6886820021c0008a80]) (by decide +kernel)) (f4 n29d4_1 (U 64 85 [0xc02]) (by decide +kernel)))
  have e4 : 66 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (Y n29h 36 256 [0x10026be31b0c0910147461924c50ffb21dd3ce4b57abcc969fc6a1419852f38a5a20ff7663fa494a125bb3fa0da8496f2c58b773727bcb6db6b3977967f48d34,0x1116d9da32ee44c7fb8c144b65f465252eec589555cb73bca6b5d2aaee7f4a31ea34595924af15929ab2db59595962c647d2904159f59bb3f965479952f379b87,0x8333419a34688347e68879d1ad9aadabb789feec4b5429b0c30820c30fff99d4924a765924d40826955ddca86b7218d3892e31184980b975b817d48861cf1260,0x139ce9b8dc520208083521ed10e8900fa9fd85309e2158530881442a2454aa938f47365edced9a344fe6365669fffe6f7f6db6d924924b6d8178829e320a41041,0x43a1512024e13aa3d18ee7f4db7043acb52701925c61ce1fe090124cea70eb44ca742a10c2974ff718a90c380480f300811681ed46aee29b8a410112021ce7,0x46ea5c6606c122030fd4639d576927e87005718738604880b8ed415c61ce1fe0918055496a754bbb6db6d0e45a26d106a0513ea65304719d4bad013ea446a32d,0x10e78930072c6718cb9848806739bb9c9cb85bb67387aa20fee357fffa492497a7ca29d219f3fc4217bdd15290cf87821171983fc12203fcf497198424c05c0ff,0x1064deccc8ccccd1a3333219b5faefe74eb3333725175da2a26b92e9ce72af4e4f73939bdef7bedb6db5cdcec33dbe8c663c48801bbd04c61cf12200aeb1a463,0x3ffff453453f45347d3f27c9ff27cf893e46db6dbffff63188c462311b6db6db4926db39c4e27492cdb25f3a96a76db6d2d3229914b6d9ce73a646452db1f99]) (by decide +kernel))
  have e5 : 64 = n29d5.length:=by decide +kernel
  have f6:=S n29cfg (nx:=n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6:=(f6 n29d6 (Y n29h 36 256 [0x58ffcdb495f42ff0fe3f6db6db67ff3b6d9ffced34a695d2aadbbb72f5b69b6af5b79b64b5b6db6d93524a5149ebb96db318c61b73f4edb18afb6c98ad89b2ec,0xadb645d31a41d23d236c9150fdb7ff765addee637ffffee4b5bbddc6fffffb8530a674cadffdb7237d7afff51bfbf7ffffff96564a5d4b6ffffe31fb6de6317f,0x4fea495d23a5b3e96cb6d36adb392d931be7f39d24bd249239a4d4f29dd39fcf6f9d248eaa9bb749a61ad248e92493aacb248c294d36a6b5249248d2ac6318,0x12e7633dcdb3c53a11ce7f8654aaa5546a92927552542d4e30f57191699284cab6ba256349b710e9d0aa0df18efa5d47a7364a45dbbbd96da492576eef34b2a05,0x7679ebedbf6c7c92492596db6db6db6db2655b5eed5abbddbb9dd6daab63eecc79e318c6d8f7f3ef71dedd0af71b3cfe73facf542a7d3ff9f18dbcfd9d2e322d,0x720568ac16569f5cb6db4a5d2771edfffffdb6db6db7edb6dfedbf7ffedbbb7739fe7af9d5dbedd5ef7bb7739fd7af9f5cbedf5ef775a6b572a3533a57576ae5,0xb6dfb6db7ed36db9aadb6e5abffffcdb6d6ab6db56affffdda9b55da955b7edb6cedb6d36db99adb6cf2b75a0b215e6db6f3db6db6d9e7afbfffd7afef]) (by decide +kernel))
  have e6 : 15 = n29d6.length:=by decide +kernel
  have f7:=S n29cfg (nx:=n29x6) q6 e6 rfl
  have q7 : L n29T 7 n29d7:=(f7 n29d7 (U 128 73 [0x4e9592f54ce03c52d5fbb72918ad709982c6ea172b]) (by decide +kernel))
  exact hh3 n29B q7 (by decide +kernel)
def n30T:=0x3ca03ca03ca03ca
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[3,0,1],true)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x463) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zNil)))))))
def n30C:=(BC (C 65536 10 4194304 23 [0x401141004204010680000040086000000000018000040000080000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 10 6 10 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f5:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 4) rfl rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact hh3 n30B q5 (by decide +kernel)
def n31T:=0x3da03da03da03da
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[0,1,2],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,4,[3,0,1],true),(0xcc33,4,[0,2,1],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x643) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n0B n0L (by decide +kernel)) (zNil)))))))))
def n31C:=(IC 16 (BC (C 65536 16 4194304 23 [0x401139004184008210047840088100474400868000004008780000c00001000008000018000000000080000])) (BC (C 65536 2 4194304 23 [0xa4008510022])))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 18 7 9 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31w : Code:=(J (J (V 390) (J (J (J (V 426) (J (J (V 428) (V 490)) (V 111))) (V 416)) (V 277))) (J (J (J (J (V 476) (J (V 122) (V 361))) (J (V 368) (J (V 477) (V 478)))) (J (V 220) (J (V 475) (J (J (V 31) (V 41)) (J (V 44) (V 80)))))) (J (V 331) (J (J (J (J (V 400) (V 422)) (J (J (V 39) (V 43)) (J (V 72) (V 81)))) (J (J (J (V 115) (V 123)) (J (V 272) (V 273))) (J (J (V 284) (V 316)) (J (V 326) (V 399))))) (V 474)))))
def n31d3:=F Wd 474 ((U 512 56 [0x683214b8af6b418fa59ebb586a59e8a1dad052e2a2c]).take 19)
def n31x3:=(B n31d3)
def n31d4:=F Wd 474 (Y n31w 490 512 [0x42271092e438c2337cd10f5d7c5c8c23cb2ff436d0f34611e547c7945fe879a21931cb978f2f3fd0f34797ef8f2b3f8f2bdf1e5a7f1396ef8f293f8979a3d91d,0x684b6d0ddf7d0d5fe3896d109])
def n31x4:=(B n31d4)
def n31d5:=F Wd 474 (Y n31w 490 512 [0x343de2e63f343225931611dbe5f1e5cbc796ef8f1d])
def n31x5:=(B n31d5)
def n31d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 7:=by
  have f3:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 2) rfl rfl
  have q3 : L n31T 3 n31d3:=(f3 n31d3 (U 16 128 [0xe]) (by decide +kernel))
  have e3 : 4 = n31d3.length:=by decide +kernel
  have f4:=S n31cfg (nx:=n31x3) q3 e3 rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 32 102 [0x4869001e04b9a9488613b1956198c02a60025744a5630a80a02d4a02d41030752cc1200401]) (by decide +kernel))
  have e4 : 31 = n31d4.length:=by decide +kernel
  have f5:=S n31cfg (nx:=n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5:=(f5 n31d5 (U 64 85 [0xc060008004100100000000100274c3021420927827030a90820840810000830820825430c30820840a80810000830c30c30c30d2413403041041041041041,0x10c3001640002840800004004243000001040040001001001001197a8356c14512d0820850844f000100146b1c70160030017c000472b040000000080040014,0x4105a000bc30c30e388002e2432430c30de2702420830c30830a59a41aa12711db000400430c619b0aa0861861830c4b40040]) (by decide +kernel))
  have e5 : 10 = n31d5.length:=by decide +kernel
  have f6:=S n31cfg (nx:=n31x5) q5 e5 rfl
  have q6 : L n31T 6 n31d6:=(f6 n31d6 (U 32 102 [0x73d0c64c8e84b90720ef01406c1206a1]) (by decide +kernel))
  exact hh3 n31B q6 (by decide +kernel)
def n32T:=0x1616161616161616
def n32R : List Nat:=[0,1,2]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  zNil
def n32C:=(BC [])
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 0 3 5 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32w : Code:=(J (J (J (J (J (V 355) (J (V 61) (V 137))) (J (J (V 202) (V 302)) (J (V 477) (J (V 57) (V 72))))) (J (J (J (J (V 103) (V 148)) (J (V 185) (V 191))) (J (J (V 195) (V 235)) (J (V 258) (V 289)))) (V 476))) (J (V 220) (V 474))) (J (J (J (J (V 361) (J (J (V 372) (V 490)) (V 63))) (V 475)) (V 277)) (J (J (J (J (V 108) (V 186)) (V 368)) (J (J (V 259) (V 301)) (V 316))) (V 331))))
def n32d1:=F Wd 474 ((U 512 56 [0xb84b7b5026e769126c]).take 8)
def n32x1:=(B n32d1)
def n32d2:=F Wd 474 (Y n32w 490 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n32x2:=(B n32d2)
def n32d3:=F Wd 474 (Y n32w 490 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n32x3:=(B n32d3)
def n32d4:=F Wd 474 ((U 512 56 [0x2973c8ab73b54b8ab7175daa5c55b83f]).take 14)
def n32x4:=(B n32d4)
def n32d5:=F Wd 474 ((U 512 56 [0x52e2adc]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 6:=by
  have f1:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 0) rfl rfl
  have q1 : L n32T 1 n32d1:=(f1 n32d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n32d1.length:=by decide +kernel
  have f2:=S n32cfg (nx:=n32x1) q1 e1 rfl
  have q2 : L n32T 2 n32d2:=(f2 n32d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n32d2.length:=by decide +kernel
  have f3:=S n32cfg (nx:=n32x2) q2 e2 rfl
  have q3 : L n32T 3 n32d3:=(f3 n32d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n32d3.length:=by decide +kernel
  have f4:=S n32cfg (nx:=n32x3) q3 e3 rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5 : L n32T 5 n32d5:=(f5 n32d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh3 n32B q5 (by decide +kernel)
def n33T:=0x12e012e012e012e
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x4620) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zNil))))))))
def n33C:=(IC 16 (BC (C 65536 16 4194304 23 [0x44008b100420401049004704010aa6345a4008f100414400869002180000100000c000018000020000000000])) (BC (C 65536 5 4194304 23 [0x1004604011690043a4010680000])))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 21 5 11 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (J (J (J (V 478) (J (V 154) (V 103))) (V 220)) (V 277)) (J (V 474) (J (V 422) (J (J (V 477) (J (V 39) (V 81))) (J (J (V 96) (V 120)) (J (V 122) (V 123))))))) (J (J (J (J (J (J (V 287) (V 293)) (J (V 304) (V 327))) (J (J (V 370) (V 416)) (J (V 423) (J (V 44) (V 72))))) (J (V 426) (J (J (J (V 82) (V 159)) (J (V 252) (V 346))) (V 476)))) (V 331)) (J (V 390) (J (J (V 475) (J (J (J (V 428) (V 490)) (V 75)) (V 368))) (V 316)))))
def n33d2:=F Wd 474 ((U 512 56 [0x69ae53c]).take 3)
def n33x2:=(B n33d2)
def n33d3:=F Wd 474 (Y n33w 490 512 [0x14b53b3c3e9afa14efc14ef814c8fc496de13bff93bef925ef827f06533fdc9afd74d7cf6207b0f2e])
def n33x3:=(B n33d3)
def n33d4:=F Wd 474 (Y n33w 490 512 [0x16385c0c59cf66f2cf0f2ec1e5d030eec5984ec8994efc413b23f27643e49b22f27bd3a5d98277e1e4c0673b237277e1dac83bb30ae9df9e29d90e29df877642e,0x2cefa4818828bbe777d0c4cf7a7677ce97bf29])
def n33x4:=(B n33d4)
def n33d5:=F Wd 474 (Y n33w 490 512 [0x177e248181459cf7bcbbf213b2104ec8bc9d98276457])
def n33x5:=(B n33d5)
def n33d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 7:=by
  have f2:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 1) rfl rfl
  have q2 : L n33T 2 n33d2:=(f2 n33d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n33d2.length:=by decide +kernel
  have f3:=S n33cfg (nx:=n33x2) q2 e2 rfl
  have q3 : L n33T 3 n33d3:=(f3 n33d3 (U 32 102 [0x3545507]) (by decide +kernel))
  have e3 : 16 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 64 85 [0x231d890001789d0641da1dc09c1df88100278708200279b05e90c28332328302132058516175c00f6ce2cd34d35b56164330c60c06010c60c1cb040557001585,0x1059207]) (by decide +kernel))
  have e4 : 34 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5 : L n33T 5 n33d5:=(f5 n33d5 (U 64 85 [0x9420840910810a90800828820420810420840ab0810800a70993e03c104104104184104000000000000000100008408209a30c50265b082102042a02002442,0x41d81c0001211112316c042082002000440cc25ed084bc30c1c430c30c104900602104d04d095b020c91840701c1000940cc01c0180140140000000080082,0x6c7d477d6d321d81870410760411c10410410000041020821021240ed062b84bd20110134c4460d4105d79c0ed12a11ab82082042041c6602c]) (by decide +kernel))
  have e5 : 10 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (U 32 102 [0x2a4e92e1e0481d0700d80808003607b20]) (by decide +kernel))
  exact hh3 n33B q6 (by decide +kernel)
def n34T:=0x12fee2e012fee2e
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x55555555,6,[4,3,1,2],false),(0xaaaaaaaa,4,[2,3,1,4],true),(0x33333333,5,[2,4,3,0],true),(0x44444444,3,[2,3,4],false),(0xf0f0f0f,5,[4,0,1,3],true),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff,4,[0,1,4,2],true),(0xff00ff00,5,[0,1,2,4],false)]
def n34z1 : List SliceD:=[(0xffff,4,[2,1,3,0],true),(0xffff0000,5,[2,0,1,3],false),(0x88888888,3,[2,3,4],false),(0xa5a5a5a5,8,[0,1,3,4],true),(0x5050505,4,[1,3,4],true),(0xa0a0a0a0,3,[1,3,4],false),(0xaa55aa55,5,[1,0,2,4],false),(0x55005500,4,[1,2,4],false)]
def n34z2 : List SliceD:=[(0xaaaa5555,6,[2,0,1,3],false),(0xc3c3c3c3,7,[0,3,4,1],false),(0x3030303,4,[0,3,4],true),(0xcc33cc33,5,[2,1,0,4],true),(0x33003300,4,[0,2,4],false),(0x33330000,3,[2,0,3],false),(0xf00ff00f,4,[0,4,1,2],true),(0xf000f00,4,[0,1,4],false)]
def n34z3 : List SliceD:=[(0xf0f00f0f,4,[0,1,3,2],false),(0xf0f0,3,[0,1,3],true),(0xff0000ff,7,[0,1,2,3],false),(0xff,3,[0,1,2],false),(0xa500a5,4,[1,4,0],true),(0xa5a5,4,[0,3,1],true),(0xa5a50000,4,[1,3,0],true),(0x41414141,4,[4,3,1],false)]
def n34z4 : List SliceD:=[(0x50055005,3,[1,4,2],false),(0x30033003,3,[0,4,2],false),(0x55000055,4,[1,3,2],false)]
def n34Z : List SliceD:=((n34z0 ++ n34z1) ++ (n34z2 ++ (n34z3 ++ n34z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (zAppend (zAppend (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x35870) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x94271) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x57208) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x39064) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x84137) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x60943) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z1 from zCons (mkMap (m:=0x6258) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x18364) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x87353) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x65030) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64131) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x61420) n1B n1L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n34R n34T n34z2 from zCons (mkMap (m:=0x48374) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x65882) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x65003) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94246) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x61402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16304) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x49963) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n4B n4L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n34R n34T n34z3 from zCons (mkMap (m:=0x86842) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6143) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x88642) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40727) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4363) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14727) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x25660) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n34R n34T n34z4 from zCons (mkMap (m:=0x46620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x44620) n0B n0L (by decide +kernel)) (zNil)))))))
def n34C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0x800000480000780000380000280000600000590021000000200000680000a80000400000300000100000180000080000])) (IC 16 (BC (C 65536 16 16777216 21 [0x110068700000024443d80000610022610020010044d22163210045d10021390021500000900000d00000590067a00000])) (BC (C 65536 16 16777216 21 [0x990045b90021a100473a216b890061228c45090040010043c800005a8c2101004011006b910020028d445a8821980000])))) (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x8a8b618a88619100228a8461d28c21a100233a8a21a10021f80000290043910044d2652112866b2260453a8921110062])) (BC (C 65536 16 33554432 20 [0x6000000e401ada200c6d285638800001600001a444d66100448000002e40088720044d1002210802334885ae100000d28e21]))) (IC 16 (BC (C 65536 16 16777216 21 [0x590061610047210062e80000590063b00000410042d10067910047d10065f00000b80000210060390047880000d10045])) (BC (C 65536 4 16777216 21 [0xe00000d1006b5a6168d2856b])))))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[1,2,3,5,9,10,11,13,14,15,16,17,18,19,21,24],[0,4,6,7,8,12,20,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 100 16 16 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=(J (J (J (V 277) (J (J (J (V 479) (J (J (V 308) (V 322)) (V 103))) (V 490)) (V 475))) (J (J (J (J (V 478) (J (V 370) (V 455))) (J (J (J (J (V 309) (V 18)) (V 162)) (V 312)) (J (J (V 310) (V 418)) (J (V 447) (J (V 75) (V 86)))))) (J (J (J (J (J (V 87) (V 95)) (J (V 109) (V 113))) (J (J (V 120) (V 154)) (J (V 164) (V 208)))) (J (J (J (V 222) (V 255)) (J (V 265) (V 305))) (J (J (V 313) (V 321)) (J (V 413) (V 454))))) (J (V 304) (J (J (V 36) (V 83)) (J (V 259) (V 288)))))) (V 390))) (J (J (V 331) (J (J (V 375) (J (J (J (V 294) (V 451)) (V 477)) (J (J (J (J (V 21) (V 94)) (V 39)) (V 40)) (J (V 98) (V 422))))) (V 316))) (J (V 434) (J (V 474) (J (V 220) (J (J (J (J (V 41) (V 99)) (J (V 100) (V 124))) (J (J (V 125) (V 126)) (J (V 303) (V 307)))) (V 476)))))))
def n34h : Code:=(J (J (J (V 0) (J (J (V 39) (J (J (J (J (J (J (V 51) (V 56)) (J (V 57) (V 58))) (J (J (V 59) (V 71)) (J (V 79) (V 82)))) (J (J (J (J (V 24) (V 44)) (J (V 48) (V 52))) (J (J (V 55) (V 60)) (J (V 62) (V 63)))) (J (J (J (V 64) (V 65)) (J (V 66) (V 70))) (J (J (V 73) (V 76)) (J (V 77) (V 78)))))) (V 8)) (J (V 23) (J (J (J (J (J (V 80) (V 86)) (J (V 87) (V 88))) (J (J (V 90) (V 91)) (J (V 92) (V 94)))) (V 22)) (V 53))))) (V 3))) (J (J (J (V 20) (V 10)) (V 2)) (V 5))) (J (J (V 1) (J (J (J (V 11) (V 14)) (J (J (J (J (J (J (J (V 95) (V 96)) (J (V 97) (V 98))) (V 30)) (V 89)) (V 15)) (J (V 31) (J (V 36) (V 42)))) (V 21))) (V 100))) (J (J (J (J (J (J (J (V 72) (V 25)) (J (V 67) (V 69))) (J (J (J (V 49) (V 85)) (J (J (V 27) (V 33)) (J (V 38) (V 74)))) (J (V 46) (J (J (V 75) (V 93)) (J (J (V 99) (V 17)) (V 9)))))) (V 19)) (V 4)) (J (V 7) (J (V 13) (V 16)))) (J (V 6) (J (V 12) (J (J (J (J (V 18) (V 35)) (J (V 84) (V 54))) (J (J (J (V 26) (V 41)) (J (V 45) (V 83))) (J (J (J (V 37) (V 47)) (J (V 61) (V 68))) (J (J (V 81) (J (V 29) (V 32))) (J (J (V 34) (V 40)) (J (V 43) (V 50))))))) (V 28)))))))
def n34d2:=F Wd 474 ((U 512 56 [0x52cc628]).take 3)
def n34x2:=(B n34d2)
def n34d3:=F Wd 474 ((U 512 56 [0x2ef4b9e18fb5b2a5ccc51daa59885024]).take 14)
def n34x3:=(B n34d3)
def n34d4:=F Wd 474 (Y n34w 490 512 [0x4efd3e29dafbe29d2fbb2d229de3b1f77a64d63d6f8c7a13f0a77baa11abe2e8053b2d0cc4496621d6d5da2d6b19d6fe33a9fc29d75c676d4e9f1d15cc77e835,0xbc8b4c9deb9d3f653bdf77ea8b71a2d32c67424d3e29d157c5])
def n34x4:=(B n34d4)
def n34d5_0:=F Wd 474 (Y n34w 490 512 [0xbbda33143f1e193e4f8a7463daf598a464ba7287dd07dde3a31e21f6aeced218cd20f9abb29dc78ed2c675ac78eba9d3bf5c7719d68632d07e33a3f643e6b12,0xbc74729f1487b29f14e892778ee6290fafbbc773148797dd943f14ef1d453e2c53fbc69064778efeceb413ef8a743abbc741868ec27b5a18c27ad07c29ded00a,0xfa8472c5aaf54a955ea8d0fef1a4fde33da6e309e3baac613c8aaf168c2653bfb3b4bf6491ac78efeceb4df0ef1da58ceb4f4ed135fe2915ff14fd0cc52254f7,0x17917f884])
def n34d5_1:=F Wd 474 (Y n34w 490 512 [0x1765bf7658a75dfae3b49de3bdf77ea77184f1d3269de3a2aef1dfa])
def n34d5:=(n34d5_0 ++ n34d5_1)
def n34x5:=(I 64 (B n34d5_0) (B n34d5_1))
def n34d6_0:=F Wd 474 (Y n34w 490 512 [0xbfe4ef1d198a47ef07a7e3c464ba778e8c957887e3c464793bc741228ec878ce8ec878ca8eca43f1e0fba0fbb3a319aace87cd5de3b8ca43ce9de3a31e3a1f12,0x8a53bc43d19477887a1a8ef10fafbbc43cbeef1d198a43f3ef89e21e4a778879da8ef07e29f1092af5578a463c467f23bc743abbc7463c43cc147788796e8ef0,0xb29b57ef14efef1357ef1aaf1da5fbc493f613c6ab11e3ad7ef115fde3f431e22174c6521558f112ac7887f531e2054f77887f29de21eca778e8cc521f24ef1d,0x32a23908ec846eac53fbc693f])
def n34d6_1:=F Wd 474 (Y n34w 490 512 [0x2fd71d7c427a849511c9eaaf14ee3c4d58f1da58f124c613c75a0ef1d7a778870d1de2054fb6a05b5a04ec826ead5716290f])
def n34d6:=(n34d6_0 ++ n34d6_1)
def n34x6:=(I 64 (B n34d6_0) (B n34d6_1))
def n34d7:=F Wd 474 (Y n34w 490 512 [0x1348a7ef1b57ef1d18f1112a63c42ab1e21e9eef10f9277887d29de21e8ea3bc43f3eef10f253bc46477887dd3bc43de4ef10f0fbbc43ce9de21e13a3bc43c214,0x178e87e4d04c424a88e4c27aaa04fd427a0a6aaf16abd70a1fde])
def n34x7:=(B n34d7)
def n34d8:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 9:=by
  have f2:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 1) rfl rfl
  have q2 : L n34T 2 n34d2:=(f2 n34d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n34d2.length:=by decide +kernel
  have f3:=S n34cfg (nx:=n34x2) q2 e2 rfl
  have q3 : L n34T 3 n34d3:=(f3 n34d3 (U 128 73 [0x3264]) (by decide +kernel))
  have e3 : 3 = n34d3.length:=by decide +kernel
  have f4:=S n34cfg (nx:=n34x3) q3 e3 rfl
  have q4 : L n34T 4 n34d4:=(f4 n34d4 (U 128 73 [0x62c5805cac98955454ab52a1952a0ca94953f98bb90b93233cd919e5]) (by decide +kernel))
  have e4 : 27 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5 : L n34T 5 n34d5:=(A (f5 n34d5_0 (U 128 73 [0x652a4286910e435b2d6cc8b34c285b34f5edcc540010bb020000002956a17385cda42856815905f814ae9d1a51ea4854f9f547cc9f02073af2bcce9d0000000,0x391418e03060c183348ce1a0618d9a0bb8000000028100043010ab4081020428102043010a142855ab53a70ab408502040816ad5697ee156860c183055818285,0x75000000002143010003a85061429c0a1429c0a18b850c1837420183295218a952e18ba902182c50ba0070d1af395f0140f0e2f5d1a348f923461832a54e91ae,0x1000c1970da4281e28c36dd27c0862e1832a52a55060c40081e818f9ff218183060c1a20c3139cf0d462739dcb860a0760d03e02f6020408102143010207b05,0x3060c198b10c183362bd8295ddd42f50a140860a07786000008600057812e197810a043230ce03060c8b57a705f57b63fb6806a7c085060c003]) (by decide +kernel)) (f5 n34d5_1 (U 128 73 [0x130204a992e5c9fd2e1428154040815ebbd812a0550103cbd15025409f2a7c08afc542e5f0000000054081025c3010003277261808102040812a040810c04081,0x85020409702040810a14afc0a14a952a54c93]) (by decide +kernel)))
  have e5 : 73 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6 : L n34T 6 n34d6:=(A (f6 n34d6_0 (Y n34h 100 256 [0x3aebaead5bac71c71d6d5b6b54d2b556a9daacff4db12de2766cdcded2ed0e9b5fd99b3be0332eb3e939a37a535efe02e9b5cd1df343d89c0326b36817bf3201,0x3a93ab55ca1b9432d52d52e5aa0820821b3d82f7bdef7bddded525aaf21e0864d0dba1c3970410410400d90436dc0c3675201d75d9b3758f68f5d75d5a7766bd,0x1200f5f200fd09a5daf935fccda2bfb8ec57f947fff915c8aff1ff2fd8a4b96efb7eb75beeb7c32e86ed0e1cb54b55865cf6d56db3df7af7deab7ddf5a87df6d5,0x4bb8af9e526db5c377cf9c8eeeeedf3a76f9e4cfc4b86ef70f3df9eeef97647438e38e111111112d9ec97bf3f3def7bf13888448471d8a90915c2747c27a6be4,0x2eeeefaeaeef9f61be768eeee03d672c32eefc75a7f0e514a298341cb3eefb29b67d0683c1e0f138e7e45e377701e36194a392ef9f9fd7cf3dafab80ef59cd4,0x171dfc8424c939fa7e457dcb5d3673fe739ae7324e71bb3415cafb14dbe51ddf39ee7db2c9c2884728e5b9079072cfed2cfbba0d0703b83c1e7f6c4e39f91994,0x651e664f6126f3d333204c92eceda438e38e111111112eba5df4923e715c57c4b9108aca3a6e7778ddddddde361bbb9ebe7cfb479dd7d5dddc07ace6934bbff3,0x25b2db7db7bbc49c71c71c4924924924651fb7000069d25c168626f66b40ef501c38029748d401a92e0ce68c2a1f61c3801b233301131840f038704019849fe4,0x56bd9bd83db6fedbfa0b767f6c8338e91c659f7739b383276f9ef76eba73e4c8a0c92713b12492492707b60f0783d9cb60b40603cfa0f3e83efbd8e39b6db6db,0x9271271389c71c71724024e9909b4f4e7df739ff39cea73993b9ce335f9de3e1c2679984c7c3840ceffcd09b9b6d9ab3fdbfce29c53355556ff6ff16bcd5596b,0x21c5000014201b2069e9e9ed39e4f669bcf4ccc813ccd3db3327b34de7a666409e87dc5c9311a4cce9e1d9a6e49201d0bb888830da44ce9e1d98b90082289dd9,0x73361c2064b15a4113046020820820009489dc0001b109c0888bd1a870e2800001014ba40fe64237fccce6dc4ece7fce737ce7324e3b5b9bc01a884e04d8c087,0x1ccc97321375fcccd9fe39b6668cd044c11808208226401a666064f669bcccccc024113184c3c6070e0810c251d8ec387020202798ede0070e2f679b005af3057,0x37291db3c678f38457256b3399fdc804428920834ba440ac6ec62cf19e3ce115c9c6733fb926730412693499e619e6ccc5af3057ccd870e6c08cd9fedb330e66,0x23040cd4307fcff305f7c9e6c016bcc15f33377f1570e666961c10ae1c1830d60c6fb0cda3f0e1de75de1b2e0b6410410400411032080d893bdb344104105b,0x133139813353131bed0c06ddff0008237c61304081e00e1e844010c3f10aea0600e1c00202717dffff3fc7ad17f23f5f0aa9fcb955cddf55819c04104110a994d,0x38bcc15f3331c04640ecee93084ccc7ccd9982e61309e9b080301fa4e57e06fd18dd189da0d0416c1130f181c390043098ec7e1c3800405370327fe126f3999e,0x17f6f7cbdf7b3b6ca424be9e939edb456cbdf6f79c3387b1080301c2ecbb4e64b741b3ef669e6655ecdb33193cccc79e6cc]) (by decide +kernel)) (f6 n34d6_1 (Y n34h 100 256 [0xbdef7edb56ad5ab37b36f7bdf21c86db7aaaab4f199d86538e4ae73ccc384841049acd24113206380e401098031c083c8f21084da732108487d26cce8482da2d,0x706c3de1b7870e285405deddbe78de378c585858584e2c3094763b0e1c50a809efda57cabd96b5ad6bdb67e7e5e5e96d27bdef5ad6bd29472cf7ed2be58f68e3,0x1798d69aea5ab7555a8dd4aab0fb6db35aea94da777b76e7af9da34768ed1f3c8ebf7dbc86f6d1ddf7ddf6daab6b59a5541ed53f67be78ddeef16161616138b0,0xea10a0278fbc7c33e895d0e1dff48a4bec96be6c7de675e3fdf7d9552ab5285cc86aac0e064b56aad3e955ec8a772daf1f78f8ef5ef5101bb49e811b47bd7a3d,0x17fc6131d8fc3879e14c58584e2d421404ee360ddb2ba03eeebac9eb47769b12d7b55ad2923a37c6f9c77f9b1f3ff9abe0c3f10aea253703871616cada8b04e2,0x4e389c483a8174d41ae0380050004c010da08005842702d76d75d7674da2df4f4768ed1fb6877b96d0e1a24f7bedb375dae35deacdabd3987db6dcf69cf3cde3,0x752c331beedf577ba3dd3516bbbbe70e1dddde235cb9a7d986eef86ec6a05d05d350ebc6870230e0018010da0e25c13bb3a93743deeddf4b93196808249249,0x2753aebaebad5530e361c7ab425a6baebaea5a34d569d49a84eba9a8d]) (by decide +kernel)))
  have e6 : 83 = n34d6.length:=by decide +kernel
  have f7:=S n34cfg (nx:=n34x6) q6 e6 rfl
  have q7 : L n34T 7 n34d7:=(f7 n34d7 (Y n34h 100 256 [0xcb0abc9f22f3c8bcb592b2f47ab488bd222f77b771ed1c71c71cb5ab56ad5ab5697697befbee4390e38f5555696b77559f55975585aad55aa4aaab54ec76d556,0x6b56acdecdbdef7b6f6db6dbad54cfb4dd60f87eb56a7d96b567d52eab0b55aab5495556aad6eaab13624ab22f2c845917b6d1e8f2f1313624a5292c845e94a3,0x56b7ad6b5ad71c71c6f7bdeb5ae35ae52949ef7bd6b5c96b94a51ca41f0fad6b5d46cab5ad6f5ad6b5d2d6b8d74b92d6b92d6b7bf666d7c7b46f7bdfb6cfaaaa,0x8b53938b301571664cff1c8e47ad6f75e12371d263df8b775bc9c98f7c7777770d9396bc93e4172520b8b5e3def428b89f16b24e2e27dc5c7bdef6cd7b5ead6b,0x195493726e55252a9297c3a952782bffeebb3956415d7376bd58affce3967fc69ffd62bbba6ae7279bc9ff7777773d93b6bc96b9cfefef9bff16628af428b393d,0xc705bfe3df868fefaa79ac3468444708b04444f67b27bfe5ceff81dcaac5c62e0bdaf1ef322f3b9d99637b7db7dd73d93fec9c364dc9f369fb6bba6ea551d54,0x1a1d9a0f3416680a68551f875284f1d3683d9cf6992327f2d694d4ce38e3a6453111111112f9a61349aa9c96e7cdfa0766bc2cc5cb9cb2991959c86994ffcff3f,0x8bb17f8f1609c52121fbe157bc4b03870d8a27409bfe50dff2a252c5b8a05758a13ce86c541ef0deddbe793c9e471c6b36748b9ac082082083523428c7e9a129,0x7a1d4aab4de53ffe2b67323cde4ffce514c4d8bf138a52b2b2b2a2566243f0e1c54145e814a5671bbfbc3ff950b7140aeb14295129a2a12ca8ff3fc793ff8f7c,0x1dfe76f7c0f236e36f55556aca952aaeda99daacef6edd357b2d6b5ad7b6d5ab55565d5446ead2eaddd567d565d555696d294a525ad725aeb5555ed4ab56a952a,0x7bfea6ffea6b254c5254eab4f69ffdf7fc64247aaaab54ea54aac36a736aa7dff9a4773fdbfc7bf36dab2b3eaab5687dd592eaceeb20357555877c5aaacaadfe,0x2d1adbc4c6cbecb6caeac0ae285b9a345ba6cd48b9954a462f454365a2a189d1d9ec54318a87e188cd50a152a48d48cf69cf6992327f53ad2d6ff56ac4d78753,0x3faf16b7ad6f1bfaf25fd782af16b5ff1c7fe3df8b5ad6bca5c6bacfe52ff1efc5ad6b5e49725af2529472937746e775e4f2793ca544ac9b289bd9ad79d0d3af,0x9113198c99fffcd7359255908b5a7c9f8ab9a7ff5cdffae6b59271c73fe38ff5c6422d6b9d2e35d4e7294ff94bf5908b5ce4b92d7394a51ca49fff3f9edcfd6b,0x336e8b659e3df92b926e976836587864237dbeeb763b3bad901d3b20a6320a6320a5e2bcc62b91c8f1ac575d539a2434696b2b34ebaa111111118c8a453222,0x89e271484849ed8787bdf27870e1b17604f9cb92bff7be72cb8ebb325269278d9af24f6e0b8b20a45e41ecfba3d9678cdaf7c8ee40ee5774db43b589f213b8ad,0x3549f8d3f18af59795bdef7bcd1a7f65e6a9f5468d0888b65e5e64444444445b2d9b6dedb25e257bc07def7bdef7bde4f215d61e16eef778bb177d8a83c5084f,0xb87150565a04f7948f70f908f7916b58ae474f91e2bbdd6b7ad648fb276fa77bd3def7bfb5b8aeb79391b77bbde4eef77b6ee2bbbb72ede4f32bde43ef7bdefa,0x26b4b58e38e3a334ca994c888888888888897ed367a4cacae7b728780fcadcbb516ca2bac0a16ef9e4f27942e8a84a2842c2c2c2c2716959512a2574b2909090,0x175c36ea715eb6db416e4fe5bbea74715c5793be723c9e4eeeeeffb2b5d7d559b7657f729790fca1f97b976a3d95df6516559149df9571cbb46e3b1f71cb78665,0xbf4affc5fd79f97fffb7ffbdfff7ab3f56db6ff3f77bbcdfefcfd2fffdbffdeffe4390db6f36df6de5af3768af14577b87c50f8a4976a4d20a2b8aebd2ac8eb,0x1eee9dd8ebb6c76bb1b96c7dc6f7acbb69b5faf5ad5bdf75bb59b1b7efc38e136acf6bb67dab6dee9f7e3a8eaf6aa54a8f973dffbff]) (by decide +kernel))
  have e7 : 28 = n34d7.length:=by decide +kernel
  have f8:=S n34cfg (nx:=n34x7) q7 e7 rfl
  have q8 : L n34T 8 n34d8:=(f8 n34d8 (U 128 73 [0x912fddf4e5fbd7467f5d3664f9cb5e6f3c68d1edc3788f623708f02250894236ea11ff988]) (by decide +kernel))
  exact hh3 n34B q8 (by decide +kernel)
def n35T:=0xaee0aee0aee0aee
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  zNil
def n35C:=(BC [])
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 0 8 8 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35d3:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 4:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  exact hh3 n35B q3 (by decide +kernel)
def n36T:=0x3d803d803d803d8
def n36R : List Nat:=[0,1,2,3]
def n36E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false)]
def n36Z : List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2065) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x274) n3B n3L (by decide +kernel)) (zNil))))))
def n36C:=(BC (C 65536 13 4194304 23 [0x9004704011c900210400859002344008d90021440085800004000008000000000200000]))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 13 6 10 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 390) (J (J (J (V 416) (V 477)) (V 368)) (V 277))) (J (J (J (J (V 478) (V 422)) (V 220)) (J (J (V 426) (V 476)) (J (J (V 31) (J (V 44) (V 75))) (J (J (V 81) (V 120)) (J (V 123) (V 151)))))) (J (V 331) (J (J (J (J (V 202) (V 287)) (J (V 346) (V 363))) (J (J (V 364) (V 428)) (J (V 475) (V 490)))) (V 474)))))
def n36d3:=F Wd 474 ((U 512 56 [0x61ad9dcc35ae9715]).take 7)
def n36x3:=(B n36d3)
def n36d4:=F Wd 474 (Y n36w 490 512 [0x4a1888a88a7be2536e52ab5c909dd471f4f94f07f29efbe3d2f7c7a4ef8f4adf286248a78d])
def n36x4:=(B n36d4)
def n36d5:=F Wd 474 (Y n36w 490 512 [0x887bca189229e9f1e9bbe3d3b7c78d])
def n36x5:=(B n36d5)
def n36d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 7:=by
  have f3:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 2) rfl rfl
  have q3 : L n36T 3 n36d3:=(f3 n36d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n36d3.length:=by decide +kernel
  have f4:=S n36cfg (nx:=n36x3) q3 e3 rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 16 128 [0x2e00212121d1]) (by decide +kernel))
  have e4 : 16 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 32 102 [0x2170130318f24190631b742988220d02a525201800002d600101600c01080021000020000031800100305401080021000043c003b8083b4e2084210842108421,0x2108842100dc00842108402ec062e8a420000200921dc64c08220bf831c4972000018063c88220bb60]) (by decide +kernel))
  have e5 : 7 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (U 32 102 [0x1c4911e388c8380c4d0cc411044110441]) (by decide +kernel))
  exact hh3 n36B q6 (by decide +kernel)
def n37T:=0xbf20bf20bf20bf2
def n37R : List Nat:=[0,1,2,3]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[3,1,2],true),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2751) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6215) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n24B n24L (by decide +kernel)) (zNil))))))
def n37C:=(BC (C 65536 13 4194304 23 [0x9004604008c900450400858000064008d10046640085100452000010000000000200000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,4,5,6,7,8,9,11],[0,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 13 8 8 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 390) (J (J (V 75) (V 426)) (J (J (V 63) (V 69)) (J (V 361) (V 368))))) (J (J (V 220) (V 277)) (J (J (J (V 475) (V 490)) (V 474)) (V 331))))
def n37d4:=F Wd 474 ((U 512 56 [0x1aac3455b84b]).take 5)
def n37x4:=(B n37d4)
def n37d5:=F Wd 474 (Y n37w 490 512 [0x11ded9ee3a3d367a4ace6d67a6])
def n37x5:=(B n37d5)
def n37d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 7:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5 : L n37T 5 n37d5:=(f5 n37d5 (U 16 128 [0x454333300000088880000200a9a9a9a900000000d0d00082820031310000d00000000d288213310000cbcb0000002222020bccb0000767600000011110101111,0x333300001005]) (by decide +kernel))
  have e5 : 6 = n37d5.length:=by decide +kernel
  have f6:=S n37cfg (nx:=n37x5) q5 e5 rfl
  have q6 : L n37T 6 n37d6:=(f6 n37d6 (U 32 102 [0x782004090203851400611840d0c86018461]) (by decide +kernel))
  exact hh3 n37B q6 (by decide +kernel)
def n38T:=0xfb3a2000fb3a2
def n38R : List Nat:=[0,1,2,3,4]
def n38E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x55555555,5,[3,4,1,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xcccccccc,5,[2,4,0,3],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xff00ff,5,[1,4,0,2],false),(0xffff,4,[0,3,2,1],false),(0x11111111,4,[3,2,4],false)]
def n38z1 : List SliceD:=[(0x88888888,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0xa0a0a0a,3,[1,4,3],false),(0xaa00aa,4,[4,1,2],true),(0x3030303,4,[4,0,3],true),(0x330033,3,[0,4,2],false),(0xcc00cc,4,[4,0,2],false),(0xf00ff00f,7,[0,1,4,2],false)]
def n38z2 : List SliceD:=[(0xf00f,4,[0,2,1],false)]
def n38Z : List SliceD:=(n38z0 ++ (n38z1 ++ n38z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (zAppend (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x42860) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x48217) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x40837) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4782) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n38R n38T n38z1 from zCons (mkMap (m:=0x64211) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46031) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20751) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x20615) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x68842) n37B n37L (by decide +kernel)) (zNil))))))))) (show hh0 n38R n38T n38z2 from zCons (mkMap (m:=0x4462) n24B n24L (by decide +kernel)) (zNil))))
def n38C:=(IC 16 (BC (C 65536 16 16777216 21 [0x800000580000010047090062400000110061190045280000200000180000100000080000000000500000680000300000])) (IC 16 (BC (C 65536 16 8388608 22 [0x42008f80000148010f0000042008a24018548023c80000420044e0000388011c9002102008a64011c88031290045])) (BC (C 65536 6 8388608 22 [0xc803309006b2200d604019bc8034f80000]))))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[1,5,7,8,9,12,13,15,16,17,18,19],[0,2,3,4,6,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 38 12 20 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (J (J (V 475) (J (V 13) (V 16))) (V 277)) (J (V 474) (J (J (J (V 46) (V 83)) (J (V 479) (V 490))) (J (V 447) (V 451))))) (J (J (J (J (V 455) (V 457)) (V 220)) (V 331)) (J (V 390) (V 434))))
def n38d5:=F Wd 474 (Y n38w 490 512 [0x85ddd883eeeca777423dd9c2f77423dd88])
def n38x5:=(B n38d5)
def n38d6:=F Wd 474 (Y n38w 490 512 [0x2eeec5eee84560f764aeec99977648cbbb385dd88])
def n38x6:=(B n38d6)
def n38d7:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 8:=by
  have f5:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 4) rfl rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 32 102 [0x28d0318052951002b2902809ce75]) (by decide +kernel))
  have e5 : 6 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (U 64 85 [0x1a0001f78004f78101636930004d30130d30d18514504114104504504d04c0406660005d800f3d85c05919d20124524524524440c30c30c30c30c30c30c30c3,0x604605ea820c20d8ac00800000238c00228800010210070050400061800030c00040800000400000259400249000080020210050400061800030c0004080000,0x908514518618601d70018618618601ba803cf71b6936930274cb6806936936936930410000010013c28423e1181181a1c08308398e0823c18410000020023e1,0x30c3102084010380102082102002ac03c238210208402928b24024a24a08a]) (by decide +kernel))
  have e6 : 8 = n38d6.length:=by decide +kernel
  have f7:=S n38cfg (nx:=n38x6) q6 e6 rfl
  have q7 : L n38T 7 n38d7:=(f7 n38d7 (U 64 85 [0xa08ac8a47a872078071a716c1851851851851851260ed103103103103103103103]) (by decide +kernel))
  exact hh3 n38B q7 (by decide +kernel)
def n39T:=0x676067606760676
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xc3c3,4,[0,3,1],false),(0xf00f,4,[0,1,2],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x427) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n0B n0L (by decide +kernel)) (zNil))))))))
def n39C:=(BC (C 65536 8 4194304 23 [0x40000280000800003000004401148000000000180000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 8 7 9 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d4:=F Wd 474 ((U 512 56 [0x186b4d2fb986a5cf22adc]).take 9)
def n39x4:=(B n39d4)
def n39d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 6:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4 : 2 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (U 16 128 [0x70020262b2010151912181]) (by decide +kernel))
  exact hh3 n39B q5 (by decide +kernel)
def n40T:=0x26e026e026e026e
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x4271) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n1B n1L (by decide +kernel)) (zNil))))))
def n40C:=(BC (C 65536 12 4194304 23 [0x440119900444401159002244010990020440106000006000010000000000080000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 12 6 10 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40w : Code:=(J (J (J (V 474) (J (V 475) (J (J (J (V 41) (V 144)) (J (V 176) (V 210))) (J (J (V 327) (V 408)) (J (J (V 66) (V 81)) (J (V 105) (V 108))))))) (J (J (J (J (J (J (V 111) (V 191)) (J (V 209) (V 211))) (J (J (V 259) (V 268)) (J (V 270) (V 283)))) (V 103)) (J (V 422) (J (J (J (V 284) (V 352)) (J (V 399) (V 400))) (V 36)))) (V 220))) (J (J (V 331) (V 277)) (J (J (J (J (V 63) (J (J (V 407) (V 417)) (V 31))) (V 195)) (J (J (V 478) (J (V 302) (V 477))) (J (V 476) (J (J (V 490) (V 38)) (V 186))))) (V 390))))
def n40d2:=F Wd 474 ((U 512 56 [0x6196067ed30cce26]).take 7)
def n40x2:=(B n40d2)
def n40d3:=F Wd 474 (Y n40w 490 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n40x3:=(B n40d3)
def n40d4:=F Wd 474 (Y n40w 490 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n40x4:=(B n40d4)
def n40d5:=F Wd 474 (Y n40w 490 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n40x5:=(B n40d5)
def n40d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 7:=by
  have f2:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 1) rfl rfl
  have q2 : L n40T 2 n40d2:=(f2 n40d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n40d2.length:=by decide +kernel
  have f3:=S n40cfg (nx:=n40x2) q2 e2 rfl
  have q3 : L n40T 3 n40d3:=(f3 n40d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3 : 15 = n40d3.length:=by decide +kernel
  have f4:=S n40cfg (nx:=n40x3) q3 e3 rfl
  have q4 : L n40T 4 n40d4:=(f4 n40d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4 : 38 = n40d4.length:=by decide +kernel
  have f5:=S n40cfg (nx:=n40x4) q4 e4 rfl
  have q5 : L n40T 5 n40d5:=(f5 n40d5 (U 64 85 [0x108208208208204204200000f0c008200200002602902300100f0c30d40cb2cc0d04d14835000820030e404110c0c10410cd1c10413810410020809c4a04043,0x740a8004049e0410570410c4bc30020800410570020020000800c0b800000807c004045a3810416580410415c312d0c00820010415c8415201341041041041,0x2bb000c30d40c324904406556269e0800000020c0c4000008008001b040193886041041059041041180840700800042042002000082000080040058043030000,0x140c2582002]) (by decide +kernel))
  have e5 : 11 = n40d5.length:=by decide +kernel
  have f6:=S n40cfg (nx:=n40x5) q5 e5 rfl
  have q6 : L n40T 6 n40d6:=(f6 n40d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact hh3 n40B q6 (by decide +kernel)
def n41T:=0x3ea03ea03ea03ea
def n41R : List Nat:=[0,1,2,3]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x6420) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n41C:=(BC (C 65536 10 4194304 23 [0x4011c1004504010c10041040086000004000018000020000000000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 10 7 9 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 6:=by
  have f5:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 4) rfl rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact hh3 n41B q5 (by decide +kernel)
def n42T:=0x2e7f6e002e7f6e
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,6,22)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,4,[2,0,3,4],false),(0xf0f0f0f,4,[0,3,1,4],true),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,5,[4,1,2,0],true),(0xffff,5,[0,1,3,2],true),(0xffff0000,4,[0,1,2,3],false)]
def n42z1 : List SliceD:=[(0xa5a5a5a5,6,[0,1,3,4],false),(0x5050505,3,[1,3,4],false),(0xaa55aa55,7,[1,0,2,4],false),(0xaaaa5555,6,[2,3,1,0],true),(0xc3c3c3c3,6,[0,3,1,4],false),(0x30303030,3,[0,3,4],false),(0xf00ff00f,6,[4,0,1,2],true),(0xf000f0,4,[0,4,1],false)]
def n42z2 : List SliceD:=[(0xf0f0,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0xff0000,3,[0,1,2],false),(0x88448844,4,[2,4,0],true),(0x44441111,4,[3,2,1],false),(0xf00f,5,[1,2,0],true)]
def n42Z : List SliceD:=(n42z0 ++ (n42z1 ++ n42z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (zAppend (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x84620) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86315) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x94063) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6943) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n14B n14L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n42R n42T n42z1 from zCons (mkMap (m:=0x86242) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84624) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x94369) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x84662) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x29964) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x40162) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n42R n42T n42z2 from zCons (mkMap (m:=0x4127) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x563) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x47217) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x62460) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4427) n18B n18L (by decide +kernel)) (zNil)))))))))
def n42C:=(IC 16 (BC (C 65536 16 16777216 21 [0x590069190041510020500000680000780000200000300000380000900000280000180000480000080000000000100000])) (IC 16 (BC (C 65536 16 16777216 21 [0x890044324564290044a9002021004571006b310064510040580000800000524022980000600000510022400000522240])) (BC (C 65536 4 16777216 21 [0x880000a00000310045700000]))))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[[]],[1,2,3,5,6,8,9,10,11,12,13,14,17,18,19,21],[0,4,7,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 36 16 16 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42w : Code:=(J (J (J (V 474) (J (J (J (V 142) (V 186)) (J (V 479) (J (V 16) (V 26)))) (J (J (J (V 27) (V 138)) (J (V 141) (V 164))) (J (J (V 393) (V 449)) (J (V 451) (V 477)))))) (J (V 220) (V 277))) (J (J (V 390) (J (J (V 447) (J (V 103) (V 417))) (J (J (V 422) (V 475)) (J (V 476) (V 478))))) (J (V 434) (J (J (V 259) (J (J (V 490) (V 36)) (V 316))) (V 331)))))
def n42d4:=F Wd 474 ((U 512 56 [0x6ff65869e40fb5b2c3455b88ded687bd868ac0db81a]).take 19)
def n42x4:=(B n42d4)
def n42d5:=F Wd 474 (Y n42w 490 512 [0x12b3fbe0ce7eb59a5d67775ebf2e2857ebd4e3a0cd3ea40cfe5b032742078ea602b3f950c9d5acfa56b83f90c])
def n42x5:=(B n42d5)
def n42d6:=F Wd 474 (Y n42w 490 512 [0x5e2857eb34fbacfefad671d067f29033f90819fc950cfe55c33f934])
def n42x6:=(B n42d6)
def n42d7:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 8:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 16 128 [0xe]) (by decide +kernel))
  have e4 : 4 = n42d4.length:=by decide +kernel
  have f5:=S n42cfg (nx:=n42x4) q4 e4 rfl
  have q5 : L n42T 5 n42d5:=(f5 n42d5 (U 64 85 [0x1e78008029d6d00100030c00c39c008e3a57026c471a1021020c311c9849e46420026da0820d508209408200008408309d11a0dd0820800020825020001c7,0x820a71c6082]) (by decide +kernel))
  have e5 : 16 = n42d5.length:=by decide +kernel
  have f6:=S n42cfg (nx:=n42x5) q5 e5 rfl
  have q6 : L n42T 6 n42d6:=(f6 n42d6 (U 64 85 [0x204004104804704604c05310104a0c10400410421860000820a60829422071c20001020840820425011c61c00070860820001461c7c861c7107084087047881,0x1d12fb0428a0990ed0d40d80e9080c000840c3102ac208134104004804704604c0440420420410420a90825120010012071c2182502102084041000940000067,0x2184008a00b00080010b2c600000000600003128048100102b00700801200600a2c0011100000c0300104fcc208008004005975f640080080982c4009912e128,0x71800062802c00130040000001c0180000a810010411871c61c62872c41d11c40070025ad1c81c11c11869f30241c0008200]) (by decide +kernel))
  have e6 : 10 = n42d6.length:=by decide +kernel
  have f7:=S n42cfg (nx:=n42x6) q6 e6 rfl
  have q7 : L n42T 7 n42d7:=(f7 n42d7 (U 64 85 [0x2058c8216288820285224b48165ac524928aa49217b0814c30544a2899e6aa8]) (by decide +kernel))
  exact hh3 n42B q7 (by decide +kernel)
def n43T:=0x3fcfe0003fcfe
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x22222222,3,[3,2,4],false),(0xa0a0a0a,3,[3,1,4],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x86420) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x83641) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x63041) n3B n3L (by decide +kernel)) (zNil)))))
def n43C:=(BC (C 65536 5 2097152 24 [0x10021000006000020000080000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,4,5,6,7,10,11,12,13,14,15,16,17],[0,8,9,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 5 15 17 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43d5:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 6:=by
  have f5:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 4) rfl rfl
  have q5 : L n43T 5 n43d5:=(f5 n43d5 (U 8 170 [0x2449311618408]) (by decide +kernel))
  exact hh3 n43B q5 (by decide +kernel)
def n44T:=0x2eeee0002eeee
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,17,25),(4,2,18)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x86042) n7B n7L (by decide +kernel)) (zNil))
def n44C:=(BC (C 65536 1 2 512 [0x0]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,17],[0,4,8,12,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 1 13 19 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44d4:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 5:=by
  have f4:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 3) rfl rfl
  have q4 : L n44T 4 n44d4:=(f4 n44d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh3 n44B q4 (by decide +kernel)
def n45T:=0x2de02de02de02de
def n45R : List Nat:=[0,1,2,3]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n45Z : List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x6341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x463) n0B n0L (by decide +kernel)) (zNil)))))
def n45C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 4 7 9 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45d4:=F Wd 474 ((U 512 56 [0x186a5c55b83f]).take 5)
def n45x4:=(B n45d4)
def n45d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 6:=by
  have f4:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 3) rfl rfl
  have q4 : L n45T 4 n45d4:=(f4 n45d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(f5 n45d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh3 n45B q5 (by decide +kernel)
def n46T:=0xaf3fe000af3fe
def n46R : List Nat:=[0,1,2,3,4]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[3,2,0,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xff00ff,4,[0,2,1,4],true),(0xffff,5,[3,0,1,2],true),(0x99999999,6,[0,2,3,4],false)]
def n46z1 : List SliceD:=[(0x88888888,3,[3,2,4],false),(0x5050505,4,[1,3,4],false),(0x5555,4,[1,3,2],true),(0x3030303,3,[0,3,4],false),(0x330033,3,[0,2,4],false),(0xcccc3333,4,[0,2,3,1],false),(0xf0f,4,[3,0,1],true),(0xa050a05,4,[0,1,4],false)]
def n46z2 : List SliceD:=[(0xaa0055,4,[2,1,0],true)]
def n46Z : List SliceD:=(n46z0 ++ (n46z1 ++ n46z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (zAppend (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x86240) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x83417) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x90463) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x2874) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86422) n45B n45L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n46R n46T n46z1 from zCons (mkMap (m:=0x63411) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4630) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62042) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n46R n46T n46z2 from zCons (mkMap (m:=0x70247) n1B n1L (by decide +kernel)) (zNil))))
def n46C:=(IC 16 (BC (C 65536 16 8388608 22 [0x200cbc4008700000400000400000e00002800003000004200c200000240000100000300000a00002c0000080000])) (BC (C 65536 14 16777216 21 [0x1006a490042680000700000490041110045210067780000210065310023800000010069310021010066])))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[]],[1,2,3,4,5,6,7,8,9,12,13,14,15,17,19],[0,10,11,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 30 15 17 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46w : Code:=(J (J (J (J (J (J (V 16) (V 36)) (J (V 265) (V 316))) (J (J (V 346) (V 457)) (J (V 478) (J (V 21) (V 31))))) (V 277)) (J (J (J (J (J (V 39) (V 50)) (J (V 62) (V 120))) (J (J (V 154) (V 222)) (J (V 223) (V 252)))) (J (J (J (V 379) (V 422)) (J (V 437) (V 444))) (V 416))) (J (J (V 476) (J (J (V 450) (V 490)) (V 479))) (V 220)))) (J (J (V 331) (J (J (V 475) (V 451)) (V 474))) (J (V 390) (V 434))))
def n46d4:=F Wd 474 ((U 512 56 [0x1b2c356a2a3e]).take 5)
def n46x4:=(B n46d4)
def n46d5:=F Wd 474 (Y n46w 490 512 [0xd7e99da3e999bd99cb7b3196d7b144bd9062db6ad9576616bd93767043b6bd93766742decce05b5ecf41bf4c97b348b56780])
def n46x5:=(B n46d5)
def n46d6:=F Wd 474 (Y n46w 490 512 [0x1fa666d7b25a36af63ca63e993767085ecc43b7b33896f66762decce837b33c6f66738dec9bb3380])
def n46x6:=(B n46d6)
def n46d7:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 8:=by
  have f4:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 3) rfl rfl
  have q4 : L n46T 4 n46d4:=(f4 n46d4 (U 2 512 []) (by decide +kernel))
  have e4 : 1 = n46d4.length:=by decide +kernel
  have f5:=S n46cfg (nx:=n46x4) q4 e4 rfl
  have q5 : L n46T 5 n46d5:=(f5 n46d5 (U 32 102 [0x1ee6398e7485668da3102c0159ac6b040002c01b1ecc5da31607868c42f318319083191ec3318318062835ce6b98c6b5ae085ad0858469081810216b02c19084,0xc6b18c]) (by decide +kernel))
  have e5 : 18 = n46d5.length:=by decide +kernel
  have f6:=S n46cfg (nx:=n46x5) q5 e5 rfl
  have q6 : L n46T 6 n46d6:=(f6 n46d6 (U 64 85 [0x1a34169a04840840d25080934125069c04878834434405a11a04425011f2440416c478810434434404404434d0411102440c4084344044044104186100280104,0x214514250934924d08d34214534514d1861861c618618614618634618634808208268d20d68909d08225a2020820426821030c4186080b0008220d20d201201,0x1c00025cd0c210310d0c209730c0c80e80c41050430ea5c30c30c630302d0030c104484210410404d341048127103101101104106000114242249094145505,0x1400490c39450c00c018600600000000400204498410210404812910310110110410208104494018418a10010214d30d302000006008009002001005004003,0xc3030cc0cd0cd1043430c13553430c30c408434300300c34c54c00900800614000114524c0c000414c00600600000618008000600600c00c145009008022002,0xc30f30f3093ef30f3093da30f08220820220268168169a0c40c420869a0060062494ae4896841230c309a0c305a6830c37881081038439836836400c0309309,0x4c04510ae0861864453911c70070051c21471c232036f30d30000c08d30230734730d7882240c3ac820821a68368364820821a69969a64c0c3]) (by decide +kernel))
  have e6 : 15 = n46d6.length:=by decide +kernel
  have f7:=S n46cfg (nx:=n46x6) q6 e6 rfl
  have q7 : L n46T 7 n46d7:=(f7 n46d7 (U 64 85 [0x220a882056882cb14b2c521f7aba488e2a2514b2cb2c52062469211ac9c614b18b146286986]) (by decide +kernel))
  exact hh3 n46B q7 (by decide +kernel)
def n47T:=0x6f606f606f606f6
def n47R : List Nat:=[0,1,2,3]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n47Z : List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x643) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n0B n0L (by decide +kernel)) (zNil)))))))
def n47C:=(BC (C 65536 13 4194304 23 [0x280000a4010a10042a9190a9004584011624542a91506000004000018000000000080000]))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 13 8 8 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (V 331) (V 390)) (J (J (V 368) (J (V 63) (V 220))) (J (J (V 277) (V 474)) (J (J (V 69) (V 361)) (J (V 475) (V 490))))))
def n47d3:=F Wd 474 (Y n47w 490 512 [0x31b9711f075])
def n47x3:=(B n47d3)
def n47d4:=F Wd 474 ((U 512 56 [0x186b852db9dac352e2a3f]).take 9)
def n47x4:=(B n47d4)
def n47d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 6:=by
  have f3:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 2) rfl rfl
  have q3 : L n47T 3 n47d3:=(f3 n47d3 (U 16 128 [0x569]) (by decide +kernel))
  have e3 : 3 = n47d3.length:=by decide +kernel
  have f4:=S n47cfg (nx:=n47x3) q3 e3 rfl
  have q4 : L n47T 4 n47d4:=(f4 n47d4 (U 16 128 [0x228733efbade1101]) (by decide +kernel))
  have e4 : 2 = n47d4.length:=by decide +kernel
  have f5:=S n47cfg (nx:=n47x4) q4 e4 rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (U 32 102 [0x8c2108410c4313c6e10c010040d0c00100401]) (by decide +kernel))
  exact hh3 n47B q5 (by decide +kernel)
def n48T:=0x256cf560256cf56
def n48R : List Nat:=[0,1,2,3,4]
def n48E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,8,24)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0x55555555,6,[4,2,1,3],true),(0xaaaaaaaa,4,[3,1,4,2],false),(0x33333333,6,[4,0,3,2],false),(0xc0c0c0c,3,[0,3,4],false),(0xf0f0f0f,6,[0,1,3,4],true),(0xf0f0f0f0,4,[1,3,4,0],false),(0xff,4,[1,2,0],false),(0xff00ff00,4,[2,1,0,4],false)]
def n48z1 : List SliceD:=[(0xffff,7,[2,3,0,1],true),(0xffff0000,5,[0,1,2,3],false),(0x11111111,4,[2,4,3],false),(0x5050505,3,[1,3,4],false),(0xaa00aa00,3,[2,1,4],false),(0x5555,4,[2,3,1],true),(0xaaaa,3,[2,1,3],true),(0xc0c0c0c0,3,[0,3,4],false)]
def n48z2 : List SliceD:=[(0xcc33cc33,6,[0,2,1,4],false),(0x3333,4,[0,3,2],false),(0x33330000,4,[0,3,2],false),(0xf0f,4,[0,1,3],true),(0xf0f0,3,[0,3,1],true),(0xf0f0000,4,[0,3,1],false),(0xff0000,4,[1,2,0],false),(0x90909090,4,[0,4,3],false)]
def n48z3 : List SliceD:=[(0xa050a05,4,[0,4,1],true),(0xaa55,4,[0,2,1],true),(0xaa005500,3,[2,1,0],true),(0xc030c03,3,[0,1,4],false),(0xcc33,4,[0,2,1],true),(0xcc330000,4,[0,2,1],false),(0xa00aa00a,4,[1,4,2],false),(0xf00f0000,4,[0,1,2],false)]
def n48z4 : List SliceD:=[(0x30300303,4,[0,3,2],false),(0xc0c00c0c,3,[0,3,2],false)]
def n48Z : List SliceD:=((n48z0 ++ n48z1) ++ (n48z2 ++ (n48z3 ++ n48z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (zAppend (zAppend (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x29460) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x62851) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x26804) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x64013) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x96052) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x65128) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x81347) n7B n7L (by decide +kernel)) (zNil))))))))) (show hh0 n48R n48T n48z1 from zCons (mkMap (m:=0x4287) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x46200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4360) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6241) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64113) n3B n3L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n48R n48T n48z2 from zCons (mkMap (m:=0x86462) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x14602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4162) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x14062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x10426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x46133) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n48R n48T n48z3 from zCons (mkMap (m:=0x53063) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x3463) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x71247) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6463) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16462) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46631) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16642) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n48R n48T n48z4 from zCons (mkMap (m:=0x64602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64613) n3B n3L (by decide +kernel)) (zNil))))))
def n48C:=(IC 48 (IC 16 (BC (C 65536 16 16777216 21 [0x400000100000300000000000200000680000480000700000800000980000500000080000580000380000180000280000])) (IC 16 (BC (C 65536 16 16777216 21 [0x490047428f41310021490045a00000810045a90021810041210041824145900000410069510047090042600000780000])) (BC (C 65536 16 16777216 21 [0x810046990041c000008800004a6145424561910047910021910044b100216a4146690041926144f00000a80000410041])))) (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0xaa6a23310023c90046c80000f80000e80000490061f10047010063410045b00000428f45690046c10022690042424562])) (BC (C 65536 16 33554432 20 [0x70802290a2d848200c211006b54802388401195200882100445530a242000004200464900632522b1a44008d92008aa90023]))) (IC 16 (BC (C 65536 16 33554432 20 [0x880351040084851e4211006970000010401946200444100622143b0c00000095188aea41450942b412a3d15b00000e90045])) (BC (C 65536 2 16777216 21 [0xd00000b80000])))))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[[]],[1,2,4,6,8,9,10,11,14,15,17,18,20,22,25],[0,3,5,7,12,13,16,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 98 15 17 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48w : Code:=(J (J (J (V 277) (J (V 475) (J (J (V 361) (J (V 362) (V 426))) (V 476)))) (J (J (J (V 478) (V 477)) (V 474)) (V 434))) (J (J (J (J (J (J (V 111) (V 115)) (J (J (V 25) (V 80)) (J (V 151) (V 422)))) (J (V 479) (J (J (V 428) (J (V 490) (V 30))) (V 122)))) (V 331)) (V 390)) (J (J (J (J (J (V 154) (V 372)) (J (V 364) (V 369))) (J (J (J (V 44) (V 120)) (J (V 123) (V 316))) (J (J (J (V 43) (V 45)) (J (V 75) (V 81))) (J (J (V 114) (V 116)) (J (V 160) (V 203)))))) (J (J (J (J (J (V 223) (V 227)) (J (V 240) (V 284))) (J (J (V 287) (V 293)) (J (J (V 27) (V 28)) (J (V 58) (V 159))))) (J (J (J (J (V 161) (V 214)) (J (V 233) (V 252))) (J (J (V 346) (V 353)) (J (V 375) (V 404)))) (J (J (J (V 410) (V 423)) (J (V 427) (V 439))) (V 21)))) (V 416))) (J (V 220) (V 368)))))
def n48h : Code:=(J (J (J (V 0) (J (J (V 6) (J (V 33) (J (V 26) (J (J (J (J (V 96) (V 97)) (V 22)) (V 62)) (V 25))))) (V 17))) (J (V 1) (J (V 5) (J (V 9) (V 19))))) (J (J (J (J (V 27) (J (V 3) (J (J (V 31) (J (V 68) (J (V 47) (V 53)))) (J (J (J (V 61) (V 76)) (J (V 77) (V 82))) (V 44))))) (V 2)) (J (J (V 21) (J (J (J (V 58) (V 59)) (V 36)) (J (V 45) (J (V 23) (J (V 35) (V 54)))))) (J (V 10) (J (J (V 11) (J (J (V 79) (V 80)) (V 41))) (V 18))))) (J (J (J (J (J (J (J (J (V 84) (V 38)) (V 34)) (V 15)) (J (J (V 64) (J (V 60) (V 74))) (J (J (J (V 42) (V 43)) (J (V 46) (V 48))) (J (J (V 52) (V 63)) (J (V 65) (V 67)))))) (J (J (J (J (J (V 69) (V 71)) (J (V 72) (V 73))) (J (J (V 75) (V 78)) (J (V 85) (V 87)))) (J (J (J (V 90) (V 94)) (J (V 95) (J (V 20) (V 24)))) (J (J (J (V 30) (V 32)) (J (V 37) (V 51))) (J (J (V 56) (V 70)) (J (V 83) (V 86)))))) (V 28))) (J (J (V 7) (J (V 55) (J (V 49) (J (J (J (V 88) (V 89)) (J (V 92) (V 93))) (V 50))))) (V 16))) (V 4)) (J (J (J (V 8) (V 13)) (J (V 29) (J (J (J (V 12) (V 40)) (J (V 66) (V 91))) (J (V 14) (J (J (V 57) (V 81)) (V 39)))))) (V 98)))))
def n48j : Code:=(J (J (J (J (J (V 16) (J (J (V 55) (J (V 49) (J (J (J (V 88) (V 89)) (J (V 92) (V 93))) (V 50)))) (V 167))) (J (V 8) (V 13))) (V 98)) (J (J (J (V 29) (J (J (J (V 12) (V 40)) (J (V 66) (V 91))) (J (V 14) (J (J (V 57) (V 81)) (V 39))))) (V 1)) (J (V 4) (J (V 6) (J (V 33) (J (V 26) (J (J (J (J (V 96) (V 97)) (V 22)) (V 62)) (V 25)))))))) (J (J (J (J (V 9) (V 2)) (J (V 19) (V 27))) (J (J (J (V 3) (J (J (V 31) (J (V 68) (J (V 47) (V 53)))) (J (J (J (V 61) (V 76)) (J (V 77) (V 82))) (V 44)))) (V 17)) (J (V 21) (J (V 164) (J (J (V 58) (V 59)) (V 36)))))) (J (J (J (J (J (V 45) (J (V 23) (J (V 35) (V 54)))) (J (V 11) (V 168))) (V 10)) (J (J (V 18) (V 163)) (J (J (J (J (V 79) (V 80)) (V 41)) (V 169)) (V 165)))) (J (J (V 5) (J (V 162) (J (J (J (J (V 84) (V 38)) (V 34)) (V 15)) (J (J (V 64) (J (V 60) (V 74))) (J (J (J (V 42) (V 43)) (J (V 46) (V 48))) (J (J (V 52) (V 63)) (J (V 65) (V 67)))))))) (J (J (J (J (J (J (J (V 69) (V 71)) (J (V 72) (V 73))) (J (J (V 75) (V 78)) (J (V 85) (V 87)))) (J (J (J (V 90) (V 94)) (J (V 95) (J (V 20) (V 24)))) (J (J (J (V 30) (V 32)) (J (V 37) (V 51))) (J (J (V 56) (V 70)) (J (V 83) (V 86)))))) (V 28)) (J (V 7) (V 166))) (V 0))))))
def n48g : Index (Nat × Nat):=(IL [(1,1),(0,0),(4,4),(2,2),(1,0),(17,17),(0,1),(5,5)])
def n48d3:=F Wd 474 ((U 512 56 [0xd052e2a74ed5d2d9dcb65a62bdbd05c0e7dbb8dc0e415]).take 20)
def n48x3:=(B n48d3)
def n48d4:=F Wd 474 (Y n48w 490 512 [0xd956afdf8d590f73adbbf06b5c7e73abefc486b70e58ff9bf3398fe4263f97a392391cf10b74f1487f9a5f7534d8afbf14dc8e5f7829e1e669f8b7134f0fb1eb,0x1d61a34d5198286b])
def n48x4:=(B n48d4)
def n48d5:=F Wd 474 (Y n48w 490 512 [0x3b3279b9d309b118a3b11dd1587f2f592be64b7e2f5921d3c5f21c1a5f0ec29643a9a6d1b21f8a590f05362dd0fc0e0c0a590fb34da3643d0a547c5e8c8713eb,0xbbceb5f753ac2dbbefc6b5f76193adbb2135f7835ad2dc0d6be1e675afe2f9b62daef874de1c1a6f79313ad7c38ceb5f0fb1addf0e9643f14dd0e052c87a121a,0x3b761f35c7e9b77cc4d71fc8ad7c969babb2d71ff35f47cdbf59cd51c84d7c22d35f095a6be216f5afcb590ff3ad7c38575af8])
def n48x5:=(B n48d5)
def n48d6:=F Wd 474 (Y n48w 490 512 [0x6b5f0eb3ad7c3b975afcb516bf21c4eb590e33ad88d90f65d70a36439975b46c8721ab201697e5b16c47851dd15f153265674c72c805ba59115a4870694381eb,0x64961359195a6b2116f5ac8779d6b21fcbad7e5afc87075afcb516bf21d86b590ea7591dbb21f8d6bfcd7e5e4eb590f06b6e874d4383035ac87d9d6476ec87a1,0x76e9929b7674c563116d82dbb2d61ff35f59cd7cce631165ac5a6bb2d61cb6efcb5f592d6ab96a55cf359a5f35])
def n48x6:=(B n48d6)
def n48d7:=F Wd 474 (Y n48w 490 512 [0x1d7f9b60b708b6ecb5f96a64f359d30f5ac87075ac8793ad4381ad643aceac87eb])
def n48x7:=(B n48d7)
def n48d8:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 9:=by
  have f3:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 2) rfl rfl
  have q3 : L n48T 3 n48d3:=(f3 n48d3 (U 128 73 [0x54]) (by decide +kernel))
  have e3 : 5 = n48d3.length:=by decide +kernel
  have f4:=S n48cfg (nx:=n48x3) q3 e3 rfl
  have q4 : L n48T 4 n48d4:=(f4 n48d4 (U 128 73 [0x32e4cd8cb624c591e5c7891c746911d4a9931c7ca8c9647efd2e3cd8ce50]) (by decide +kernel))
  have e4 : 26 = n48d4.length:=by decide +kernel
  have f5:=S n48cfg (nx:=n48x4) q4 e4 rfl
  have q5 : L n48T 5 n48d5:=(f5 n48d5 (U 128 73 [0x1f13dd913264c99926658b126a09a8506593126c89b227009c27b0988685009121408e9d524d09b96a539d538f16ca5494a9366e5ba52a41020408912524411b,0x69271b3933a4cea4c8772f352764a7a09ce9de4777a74e6d3d5aa9d38acbc496d3228913e20a4f0804f59d26761c38308d9381a89623ba4fe82448533ce0b2e6,0x5103440d13670d01c46ce1a03d0993364fa02624c912244890acc48cf12428c9224489922448993242890a264b16ed04cc933a4c9f3264d22456ac9a853a6b3b,0x1a020408103d3ce83417311ec20c65360fb00000409c3604d010001f3e02040817ab40810204080c804d9c34071810c85d9a52000a800154d136550c20a06951,0x1d4674e9d2c77ad35ab78fa0217b705a74d800070d8102040860000e1b029378135b809af6753810a9368009eb66b5ba9680d26c000026cd0100033f8020409c,0x1ccefb0bdb923]) (by decide +kernel))
  have e5 : 64 = n48d5.length:=by decide +kernel
  have f6:=S n48cfg (nx:=n48x5) q5 e5 rfl
  have q6 : L n48T 6 n48d6:=(f6 n48d6 (Y n48h 98 256 [0xfad21fbe9fbef67f54e7f486b121ac7cb15bac5436fb3fab16fab19e7f4be2f9a7ee9e6bf6aff7bdef284508550be228421085f1894a625f1894a624298a8531,0x54c26173d3e7b9f5cf7314c530b85ccc1fcec729e3b323a4acaa8a0a8a97c52f8a5f4f3b54e76a8d51be6f9ad739ce739ce7394dce69f21f9cbdc7fdeb7d6fad,0x5d3f1b8d53cebfe084ae2b8b8cb8f1e329726731ad9f99e51d7fdc7dfcf733309983a998e53326733d84f7b1bee3e7e7b9999ecc1fd98ef614adcf654e7dcc,0x664922b333e297267327c64b252e4cb37cc90e8e67d1b7e67d3ccf9abde3e7279f66714f14f1b2d91e7c1562f963f99e773f5d479f53de5ca422842f89e71f,0x71b3ffbefa377fbef9affd3cf7ee9fe9e7f7d536beffadf54daf9feb5ad6fa1efe87bf8f79b9eea6df7ebe9ef3332b33246ff99f28f3f9339924924854c9968f,0x1c294a5294b3e67d73314c530b859dce739ce2b9ce7394dce5d93d97debddbd75cbe297ca14ae5ebf9efde3fce1fe77ff7bdef7894a5c65c7ec78cb8f197d8ca5,0x5cb3cd39273b31d72fdf76a407ddfa7cfff03f777736a76a76db1e654e471ee566541599f14be297d73796db6db6dad1e65ce1dc3b8770ee70f6eb1e5731415c,0x37722400246606798c031a0332241339929730519e4ce6004ccf0ad0ccb9c10021cf370731d32a654a9994964ce364b339cca533e2a454b2671678b12f35d32e,0x8405d7665d1d511ed2ac17cafd562fdd999902654ce8738e4b479973a6405209899273245328ddcb1f8002d0c2526804ca640460feeda3ccb9d3376809272a51,0xae1900073cd7198404204c0000cc09df405512fe170b62000a4d0208085c013be85512de193f7597f7791b6202f01c0709eba4be87a1c2fc3ff88791e32e386f,0x2d3eb7ba2dee8cc38a2d51699898b4d145999457a6accd5ab56ad59ab54d534786429d34104109002082bb0cde19198bb1c042122ef3082bb0fde167fbbb56d,0xa48893678d1e2422fc24633d1576d1d2739227329040895da3769a65317ff31234f61b5fcddabe6fb0d145362999961ac36acd5164599d5d5d53aa7575675675,0x6ed4079c36efbb98efb26d36d2eaf5daeae5d55d45d509eba68d0bb5dae975765da37d262ee358cba99a343a9222689a25d7952b359acd669259e69636444a52,0x339ebd5ab55260331985ddab1ec7bcb9b576c2ed1b577608c5808a0137fee9e6a65090f0874e44e65208112011bb4dbe70e54a4a3fd2bb1d391352d94900aed1,0x1563d8f68dcdab168dabbb72f5baeb75e17d765d766666acf0eaaf5438f186ad594f01764999771fc81b3593fb16804e1f48da91c6fb0236154554838f185782f,0x4248289a13be1016ad14a8f3309b358f63dcde58b56ad1b1ef33b577798eb2ff63d8f737962d5ab6b1ef05e777798d647e6c58f63da3736ac5b5abbbccc6669b,0xb22369ef9c20207121a101adda033cc286d6c5abb9c210424208040242c5a9e74e724d1d2952d6a402154913515e92576a1cf6ad1bb9e759a739268e94c90890,0x899120090a650b168db87bb68f73373615de798bbb70f76d1ee66e45dab5292bbccb1ec7b9bcb1690cbbbbb285d3c5dcc7cc0c209333ab6da7fdcfc09002092,0xb002abb7fdd7fbae175c071e308138aebaed1a24ba23ba11a26899765e67d765ead07af37f55d7c2020220fc2e000d0039e6c118bf08019b4ff8011083820347,0xae3391f02a84b8e07f1f88461bdfcdde3e6e30ead5105e26be1fe67da038ff8ef4d13332ecccceacbb2ecbd56aad43eccefe10101113e170029345f841350f8,0x6eed5b71a33edd67feedf3c7cccbcb1eedaeeef2daeeedb199ada0a103c421ebc22710005c0548784970a4bc0aa0a103c421e7c2100030004e039c8784030cf3,0xddbef8f99968d8f764bbbbcb]) (by decide +kernel))
  have e6 : 63 = n48d6.length:=by decide +kernel
  have f7:=S n48cfg (nx:=n48x6) q6 e6 rfl
  have q7 : L n48T 7 n48d7:=(f7 n48d7 (G 162 n48g (Y n48j 98 256 [0x2a3e790fc399fdce723c7ce05ff8f803fe737c7e364de7fc3cd71ec35aa358a3cd6d8d11ac73041b234cc3c419e3cd20cd1b6f6f8782f05a168592100b746581,0xb5a341ce3b5cc8ec8ee3b5cfd0eff0f6eda37391b9c8dc8dcc91a33b91bb38bdbdc67f9fe6f5cec7dce05e8320c0308c1f7a9f066f6f7337c4df0eadc1f800,0x27612c36960f4f71a40a050280b9ed696969692fa5ebd9532a82903192fa47a7ba583e0f40051d73cf48341d29d1d7af752fa9194ea64bea6bd7d4745f3a7314,0xb1eb3f1aac06ab6c769d1e73ab1cc6318ae10807844df00683e1183e16dfa033c54898764321779d70d3ab4da6d369cd0160a26d39d5c0f0d2501b9adaf69098,0x6020a76958c71518bf999f15856158485a08c2b9cce69fdd31585616acd1b568f4228140aad4d8280b4d0bd8f5968c7ab98f52b19cb9e9155ab6b9d79ce990c8,0x35981947a64773a91b91d1fee3d64edcc4c3ca43c3c8693fcacfcce8e8ff999f3d1d73d59e3d598f44d82285a62e19d60b2f1b02fc5f8bf17e2ce7f41c080607,0xb5bc1fbb6ff10cf392521f0c86c23186c34e389d584a7411a6c2539f8d3cb446b565ccfe1c87f3caffbbc769313f8939cbf6d37fcb4f53e8ea767d1d5bdef1de,0xd2f8e2db25d92f53d4f172b38cb48cf0eeb40ad5573cd9be05c2202d6f3e1a22d9386d331c38f0d139c51d2f4a87c8f71cd2f19c8737ef083f4a88490717b4b4,0x8330b00bff313e7003bc2307e767c157ab98c959fe5e7e7877856ea82ab42717181728d0c6de623f116a8d888fc2f5f105029f653a33122ea076b9e8ebd7d2f,0x2b2f2f2b5bcaf31e24f49a8d647595a7828c8ec991d1a347ca769e2a1e721e221e6e1eddb9fdce05d2643fb79c8fcc5ae3d191f973a3fcff38c7f1f7470e701e,0x3cadb1ad])) (by decide +kernel))
  have e7 : 12 = n48d7.length:=by decide +kernel
  have f8:=S n48cfg (nx:=n48x7) q7 e7 rfl
  have q8 : L n48T 8 n48d8:=(f8 n48d8 (U 128 73 [0x1f8878f1e3c78b1e2f18bd82c78e1e3b28ed63b20b1db748b1e3078ccc3350c163340b1c3338e]) (by decide +kernel))
  exact hh3 n48B q8 (by decide +kernel)
def n49T:=0xfeaee000feaee
def n49R : List Nat:=[0,1,2,3,4]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,0,16)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0x55555555,5,[2,4,3,1],false),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[0,4,1,2],true),(0x44444444,3,[3,2,4],false),(0x550055,3,[1,4,2],false),(0xaaaa5555,5,[0,2,1,3],false)]
def n49z1 : List SliceD:=[(0x3030303,3,[0,4,3],false)]
def n49Z : List SliceD:=(n49z0 ++ n49z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (zAppend (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x56390) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x56309) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x92416) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x63410) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x38573) n12B n12L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z1 from zCons (mkMap (m:=0x46002) n3B n3L (by decide +kernel)) (zNil)))
def n49C:=(BC (C 65536 12 8388608 22 [0x70000024010408020c000000200cec0000100000000000300000a0000040000100000]))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[]],[1,2,3,5,6,7,9,11,13,14,15,16,17,18,19],[0,4,8,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 12 15 17 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (J (V 277) (V 390)) (J (V 474) (J (V 447) (J (J (V 490) (V 16)) (V 451))))) (J (J (V 331) (J (J (V 475) (J (V 75) (V 83))) (J (J (V 455) (V 478)) (J (J (V 12) (V 46)) (J (V 88) (V 336)))))) (J (J (J (J (J (V 454) (V 457)) (J (V 477) (V 479))) (V 426)) (V 220)) (V 434))))
def n49d3:=F Wd 474 ((U 512 56 [0xd954296dc]).take 4)
def n49x3:=(B n49d3)
def n49d4:=F Wd 474 (Y n49w 490 512 [0x1076f9bc29bcc85ef32537cc5af05bd4dc82fb9b2f17aaa9bc3726f09d])
def n49x4:=(B n49d4)
def n49d5:=F Wd 474 (Y n49w 490 512 [0x5bc217bc25f3470f19bedf3845af08bd5722d55e11775786ee])
def n49x5:=(B n49d5)
def n49d6:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 7:=by
  have f3:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 2) rfl rfl
  have q3 : L n49T 3 n49d3:=(f3 n49d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n49d3.length:=by decide +kernel
  have f4:=S n49cfg (nx:=n49x3) q3 e3 rfl
  have q4 : L n49T 4 n49d4:=(f4 n49d4 (U 16 128 [0x7c2]) (by decide +kernel))
  have e4 : 11 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5 : L n49T 5 n49d5:=(f5 n49d5 (U 32 102 [0x850a32cda84200000f98802a8e451a26a526834a1311c8ae0804b70d0f340c6194a50804b420ed00427]) (by decide +kernel))
  have e5 : 10 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6 : L n49T 6 n49d6:=(f6 n49d6 (U 32 102 [0x6964578e237147380c0c0d001004010040121055208a23146220c8101001]) (by decide +kernel))
  exact hh3 n49B q6 (by decide +kernel)
def n50T:=0x7f207f207f207f2
def n50R : List Nat:=[0,1,2,3]
def n50E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n50B : Bp n50T n50R n50E:=by decide +kernel
def n50z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n50Z : List SliceD:=n50z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok : hh0 n50R n50T n50Z :=
  (show hh0 n50R n50T n50z0 from zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zNil))))))
def n50C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n50X:=cutIndex n50Z n50C
def n50t : Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 10 8 8 n50X:=hh2 n50B n50tp (hh1 _ _) (by decide +kernel)
def n50w : Code:=(J (J (V 331) (J (J (J (V 426) (V 475)) (J (V 477) (V 490))) (V 474))) (J (J (V 220) (V 390)) (J (J (J (V 63) (V 350)) (J (J (V 75) (V 206)) (J (V 361) (V 394)))) (V 277))))
def n50d3:=F Wd 474 ((U 512 56 [0x57a97156e76b15ddaf52e2a3f]).take 11)
def n50x3:=(B n50d3)
def n50d4:=F Wd 474 (Y n50w 490 512 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n50x4:=(B n50d4)
def n50d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 6:=by
  have f3:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 2) rfl rfl
  have q3 : L n50T 3 n50d3:=(f3 n50d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n50d3.length:=by decide +kernel
  have f4:=S n50cfg (nx:=n50x3) q3 e3 rfl
  have q4 : L n50T 4 n50d4:=(f4 n50d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n50d4.length:=by decide +kernel
  have f5:=S n50cfg (nx:=n50x4) q4 e4 rfl
  have q5 : L n50T 5 n50d5:=(f5 n50d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh3 n50B q5 (by decide +kernel)
def n51T:=0x3fee0e003fee0e
def n51R : List Nat:=[0,1,2,3,4]
def n51E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,5,13),(4,0,16)]
theorem n51B : Bp n51T n51R n51E:=by decide +kernel
def n51z0 : List SliceD:=[(0x55555555,6,[2,4,1,3],false),(0xaaaaaaaa,5,[1,3,2,4],true),(0x33333333,5,[2,4,0,3],false),(0x44444444,3,[2,3,4],false),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[4,1,0,2],true),(0x88888888,3,[2,3,4],false),(0x3030303,3,[0,4,3],false)]
def n51z1 : List SliceD:=[(0xf0f00f0f,5,[0,1,3,2],false)]
def n51Z : List SliceD:=(n51z0 ++ n51z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51Z_ok : hh0 n51R n51T n51Z :=
  (zAppend (show hh0 n51R n51T n51z0 from zCons (mkMap (m:=0x48370) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x94721) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x48307) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x30946) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n51R n51T n51z1 from zCons (mkMap (m:=0x86842) n16B n16L (by decide +kernel)) (zNil)))
def n51C:=(BC (C 65536 14 8388608 22 [0x80330100658000000400840803101006170000000000080000080000400000a0000180000180000]))
def n51X:=cutIndex n51Z n51C
def n51t : Tabs:=((Index.flatten n51C).map (mkCut true n51Z),[],[],[1,2,3,9,10,11,13,14,15,16,17,18,19,20,21],[0,4,5,6,7,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51tp : TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51cfg : Cf n51R n51T n51E n51t 14 15 17 n51X:=hh2 n51B n51tp (hh1 _ _) (by decide +kernel)
def n51d6:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51L : Lo n51R n51T 7:=by
  have f6:=S n51cfg (nx:=B []) (nl:=0) (Z n51T 5) rfl rfl
  have q6 : L n51T 6 n51d6:=(f6 n51d6 (U 16 128 [0xd2c2b3a329388307072702370316041020123013050400]) (by decide +kernel))
  exact hh3 n51B q6 (by decide +kernel)
def n52T:=0x7e607e607e607e6
def n52R : List Nat:=[0,1,2,3]
def n52E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n52B : Bp n52T n52R n52E:=by decide +kernel
def n52z0 : List SliceD:=[(0x5555,3,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f,4,[1,3,0],true),(0xff,4,[0,2,1],true),(0x9999,5,[0,2,3],false),(0xf00f,4,[0,1,2],false)]
def n52Z : List SliceD:=n52z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52Z_ok : hh0 n52R n52T n52Z :=
  (show hh0 n52R n52T n52z0 from zCons (mkMap (m:=0x4620) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6642) n0B n0L (by decide +kernel)) (zNil)))))))))
def n52C:=(BC (C 65536 12 4194304 23 [0xa4008a10045c4010b00000a0000310021e00002000006000010000020000000000]))
def n52X:=cutIndex n52Z n52C
def n52t : Tabs:=((Index.flatten n52C).map (mkCut true n52Z),[],[[],[0]],[1,2,5,6,7,8,9,10],[0,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52tp : TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52cfg : Cf n52R n52T n52E n52t 12 8 8 n52X:=hh2 n52B n52tp (hh1 _ _) (by decide +kernel)
def n52w : Code:=(J (J (J (J (J (J (V 333) (V 355)) (J (V 396) (V 407))) (V 477)) (V 474)) (J (J (J (J (V 422) (V 426)) (V 394)) (J (J (V 490) (V 31)) (J (V 63) (V 80)))) (V 220))) (J (J (V 277) (V 331)) (J (J (J (J (V 186) (V 316)) (J (V 361) (V 416))) (J (J (V 476) (V 478)) (J (J (V 39) (V 43)) (J (V 72) (V 78))))) (V 390))))
def n52d3:=F Wd 474 ((U 512 56 [0x3194b8ab73b58a8ab70a1dac3455b84e]).take 14)
def n52x3:=(B n52d3)
def n52d4:=F Wd 474 (Y n52w 490 512 [0x194615cbc7823814e817b839e3d3ba9e9cee67e97ec65a9e9d6e7a71b9d3a6a])
def n52x4:=(B n52d4)
def n52d5:=F Wd 474 (Y n52w 490 512 [0x18abcfc74e97ec674f4e0e7a7353d3aa])
def n52x5:=(B n52d5)
def n52d6:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52L : Lo n52R n52T 7:=by
  have f3:=S n52cfg (nx:=B []) (nl:=0) (Z n52T 2) rfl rfl
  have q3 : L n52T 3 n52d3:=(f3 n52d3 (U 2 512 []) (by decide +kernel))
  have e3 : 3 = n52d3.length:=by decide +kernel
  have f4:=S n52cfg (nx:=n52x3) q3 e3 rfl
  have q4 : L n52T 4 n52d4:=(f4 n52d4 (U 16 128 [0xdac51a61ada05e4a709]) (by decide +kernel))
  have e4 : 14 = n52d4.length:=by decide +kernel
  have f5:=S n52cfg (nx:=n52x4) q4 e4 rfl
  have q5 : L n52T 5 n52d5:=(f5 n52d5 (U 64 85 [0x70510447430003c10410402020025008800080801c06001005800400002c401010000000f1c70006570000400800c00001c000000c2400401005400800c0000,0x514514514410308308100100001305204110110a2830410810410070100418813811c000304108c041041004006041341]) (by decide +kernel))
  have e5 : 7 = n52d5.length:=by decide +kernel
  have f6:=S n52cfg (nx:=n52x5) q5 e5 rfl
  have q6 : L n52T 6 n52d6:=(f6 n52d6 (U 32 102 [0x392443cf07252e43b22723604421ee]) (by decide +kernel))
  exact hh3 n52B q6 (by decide +kernel)
def n53T:=0x1a801a801a801a8
def n53R : List Nat:=[0,1,2,3]
def n53E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n53B : Bp n53T n53R n53E:=by decide +kernel
def n53z0 : List SliceD:=[(0x3333,5,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n53Z : List SliceD:=n53z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53Z_ok : hh0 n53R n53T n53Z :=
  (show hh0 n53R n53T n53z0 from zCons (mkMap (m:=0x6402) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))
def n53C:=(BC (C 65536 13 2097152 24 [0x10047080230401142008810043080210401042008100000080108400810000000000]))
def n53X:=cutIndex n53Z n53C
def n53t : Tabs:=((Index.flatten n53C).map (mkCut true n53Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53tp : TabsP true n53R n53T n53t :=
  mkTabsP (cutsGood n53Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53cfg : Cf n53R n53T n53E n53t 13 4 12 n53X:=hh2 n53B n53tp (hh1 _ _) (by decide +kernel)
def n53d5:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53L : Lo n53R n53T 6:=by
  have f5:=S n53cfg (nx:=B []) (nl:=0) (Z n53T 4) rfl rfl
  have q5 : L n53T 5 n53d5:=(f5 n53d5 (U 16 128 [0xcba90000000000000876544321100]) (by decide +kernel))
  exact hh3 n53B q5 (by decide +kernel)
def n54T:=0xff3ee000ff3ee
def n54R : List Nat:=[0,1,2,3,4]
def n54E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,0,8),(4,0,16)]
theorem n54B : Bp n54T n54R n54E:=by decide +kernel
def n54z0 : List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0x33333333,5,[0,3,2,4],false),(0xf0f0f0f,5,[1,4,0,3],true),(0xffff,5,[1,3,0,2],true),(0x11111111,4,[3,2,4],false),(0x5050505,4,[1,4,3],false),(0x5555,4,[1,2,3],true),(0x3030303,4,[4,0,3],true)]
def n54z1 : List SliceD:=[(0xcc33cc33,6,[0,2,1,4],false),(0xf0f,4,[3,0,1],true)]
def n54Z : List SliceD:=(n54z0 ++ n54z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54Z_ok : hh0 n54R n54T n54Z :=
  (zAppend (show hh0 n54R n54T n54z0 from zCons (mkMap (m:=0x86420) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x49026) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x4836) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6430) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27004) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n54R n54T n54z1 from zCons (mkMap (m:=0x86462) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zNil))))
def n54C:=(IC 16 (BC (C 65536 16 8388608 22 [0x200d3200000080238100450200c404018600000010041700000c000014000010000030000080000000000080000])) (BC (C 65536 1 131072 30 [0x1006a])))
def n54X:=cutIndex n54Z n54C
def n54t : Tabs:=((Index.flatten n54C).map (mkCut true n54Z),[],[],[1,2,3,5,6,7,8,9,12,13,14,15,16,17,18,19],[0,4,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54tp : TabsP true n54R n54T n54t :=
  mkTabsP (cutsGood n54Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54cfg : Cf n54R n54T n54E n54t 17 16 16 n54X:=hh2 n54B n54tp (hh1 _ _) (by decide +kernel)
def n54d7:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54L : Lo n54R n54T 8:=by
  have f7:=S n54cfg (nx:=B []) (nl:=0) (Z n54T 6) rfl rfl
  have q7 : L n54T 7 n54d7:=(f7 n54d7 (U 32 102 [0x1c1e3191c4691841ac0a501204008038061104c308441088822900110440]) (by decide +kernel))
  exact hh3 n54B q7 (by decide +kernel)
def n55T:=0x2c4ce0002c4ce
def n55R : List Nat:=[0,1,2,3,4]
def n55E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n55B : Bp n55T n55R n55E:=by decide +kernel
def n55z0 : List SliceD:=[(0xaaaaaaaa,5,[1,2,4,3],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[3,0,2,1],true),(0xaa00aa,3,[2,1,4],false),(0xf000f,3,[0,1,4],false)]
def n55Z : List SliceD:=n55z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55Z_ok : hh0 n55R n55T n55Z :=
  (show hh0 n55R n55T n55z0 from zCons (mkMap (m:=0x68521) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2685) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x60341) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60042) n3B n3L (by decide +kernel)) (zNil))))))
def n55C:=(BC (C 65536 6 4194304 23 [0x40109000002000000000080000180000]))
def n55X:=cutIndex n55Z n55C
def n55t : Tabs:=((Index.flatten n55C).map (mkCut true n55Z),[],[],[1,2,3,6,7,10,14,15,17],[0,4,5,8,9,11,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55tp : TabsP true n55R n55T n55t :=
  mkTabsP (cutsGood n55Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55cfg : Cf n55R n55T n55E n55t 6 9 23 n55X:=hh2 n55B n55tp (hh1 _ _) (by decide +kernel)
def n55d5:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55L : Lo n55R n55T 6:=by
  have f5:=S n55cfg (nx:=B []) (nl:=0) (Z n55T 4) rfl rfl
  have q5 : L n55T 5 n55d5:=(f5 n55d5 (U 8 170 [0xcd81a200]) (by decide +kernel))
  exact hh3 n55B q5 (by decide +kernel)
def n56T:=0x6b206b206b206b2
def n56R : List Nat:=[0,1,2,3]
def n56E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n56B : Bp n56T n56R n56E:=by decide +kernel
def n56z0 : List SliceD:=[(0x5555,5,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,5,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[0,2,1],false),(0xff00,4,[0,1,2],false),(0xa5a5,4,[0,1,3],false)]
def n56z1 : List SliceD:=[(0xaa55,4,[0,2,1],false),(0xcc33,4,[0,2,1],false)]
def n56Z : List SliceD:=(n56z0 ++ n56z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56Z_ok : hh0 n56R n56T n56Z :=
  (zAppend (show hh0 n56R n56T n56z0 from zCons (mkMap (m:=0x4620) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x462) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6252) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n56R n56T n56z1 from zCons (mkMap (m:=0x2462) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil))))
def n56C:=(IC 16 (BC (C 65536 16 4194304 23 [0x4010990021c401041002304008410043099d042644104010580000c00002800008000000000020000100000])) (IC 16 (BC (C 65536 16 4194304 23 [0x84008d90043699d04100206401078000064008e10021c401081004604011c10045098d141004409851310046])) (BC (C 65536 15 8388608 22 [0x64011cc802302604532008a098910d30a219004490000009a4880801121004442008ec4011408020400000]))))
def n56X:=cutIndex n56Z n56C
def n56t : Tabs:=((Index.flatten n56C).map (mkCut true n56Z),[],[[]],[1,4,5,7,9,10],[0,2,3,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56tp : TabsP true n56R n56T n56t :=
  mkTabsP (cutsGood n56Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56cfg : Cf n56R n56T n56E n56t 47 6 10 n56X:=hh2 n56B n56tp (hh1 _ _) (by decide +kernel)
def n56w : Code:=(J (J (J (J (J (J (V 478) (V 349)) (J (J (V 225) (V 272)) (J (V 353) (V 359)))) (J (J (J (V 366) (V 479)) (V 321)) (V 361))) (V 220)) (J (J (J (V 476) (V 477)) (V 475)) (J (J (J (V 142) (V 490)) (J (J (V 41) (V 69)) (J (V 75) (V 148)))) (J (J (J (V 154) (V 259)) (J (V 265) (V 426))) (J (J (J (V 36) (V 70)) (J (V 71) (V 189))) (J (J (V 235) (V 308)) (J (V 347) (V 356)))))))) (J (J (J (J (J (J (J (J (V 42) (V 43)) (J (V 60) (V 65))) (J (J (V 80) (V 117)) (J (V 139) (V 143)))) (J (J (J (V 146) (V 149)) (J (V 160) (V 174))) (J (J (V 192) (V 226)) (J (V 236) (V 245))))) (J (J (J (J (V 251) (V 253)) (J (V 263) (V 290))) (J (J (V 291) (V 342)) (J (V 345) (V 348)))) (J (J (J (V 358) (V 367)) (J (V 395) (V 403))) (V 416)))) (V 474)) (V 277)) (J (V 331) (V 390))))
def n56h : Code:=(J (J (V 4) (J (J (J (J (J (J (J (V 10) (V 29)) (J (V 32) (V 38))) (J (J (V 40) (V 42)) (J (V 45) (J (V 8) (V 9))))) (J (J (J (J (V 11) (V 12)) (J (V 17) (V 19))) (J (J (V 23) (V 34)) (J (V 41) (V 44)))) (J (V 18) (V 22)))) (J (J (V 15) (J (V 28) (V 7))) (J (J (V 13) (V 16)) (J (V 20) (J (V 25) (V 26)))))) (V 2)) (V 3))) (J (J (V 5) (V 0)) (J (J (J (J (J (J (J (V 27) (V 39)) (J (V 43) (V 46))) (J (V 14) (V 24))) (J (J (V 35) (J (V 21) (V 30))) (J (J (V 31) (V 33)) (J (V 36) (V 37))))) (V 6)) (V 47)) (V 1))))
def n56d3:=F Wd 474 ((U 512 56 [0xb2455b9db8ab708e29]).take 8)
def n56x3:=(B n56d3)
def n56d4:=F Wd 474 (Y n56w 490 512 [0x176234e8a424f766867bb2433c459da7bb0433dd9c197e760d3dd8c19eeca0cf82c6d3dd8bd3db864f4f6145d9095f0c6ad3dd981981d94ec18032efaca766f16,0x1f87684fe0ea46788c0bcc65c632ffd2fd1940fd2ed162f0502eca22ef2369d16857616757])
def n56x4:=(B n56d4)
def n56d5:=F Wd 474 (Y n56w 490 512 [0x1834f761067e1d95dd83369ec5dd93d3ba47190b1e07c01ea2e8bba7d2bbb0757706aeec6d5a7bb1033f0ec80cbaba53b0757760c5a7e1c9d16577676aee561e,0x6bbb0c9abe1d5d5c0f87611357760b3571eeceaeebc26aee9f5776c35dd2127bb0c33dd9bd3dd8a19eece83a7baba769f876b748d8f03c0e5dd145dd088bbbe1,0x3c7e05f83b3c44b77c4bf097c596697612f04bd3a662e2e81777c2ee5b35aeec466aeed0])
def n56x5:=(B n56d5)
def n56d6:=F Wd 474 (Y n56w 490 512 [0xee038f97c317745aeeaeaeece93dd83a7bb3b4f760d3dd8da7bb2b4f76169eec1e])
def n56x6:=(B n56d6)
def n56d7:=F Wd 474 ((U 512 56 [0xc352e2adc]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56L : Lo n56R n56T 8:=by
  have f3:=S n56cfg (nx:=B []) (nl:=0) (Z n56T 2) rfl rfl
  have q3 : L n56T 3 n56d3:=(f3 n56d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n56d3.length:=by decide +kernel
  have f4:=S n56cfg (nx:=n56x3) q3 e3 rfl
  have q4 : L n56T 4 n56d4:=(f4 n56d4 (U 64 85 [0x101045c041044450050014c5201bc5043083101109bf0]) (by decide +kernel))
  have e4 : 35 = n56d4.length:=by decide +kernel
  have f5:=S n56cfg (nx:=n56x4) q4 e4 rfl
  have q5 : L n56T 5 n56d5:=(f5 n56d5 (Y n56h 47 128 [0xdaab6dbadd66129a73f4bdffffce6438c830b03308635f61010442a3259d7e5edf24dbfef3221191840c818123081857675fd817ec88cb6d456caed6dad6ed2d,0x4fe57e20e737c7d7c00036d8a5d75a156f74a5d75b42215294dd6dafece94d0db2937fd0db2a5b3ad2ebfb5edb2b4d256bdcdaecc35fd837c934bb65b5b495d2,0x1d12ef8d7f3fbbe3dff53f3fda5a1f32dfffb7febb943be784223f636f2ee95aff4b7f675d889a459e5df88bf36e970157ff489270e0502fcc32493fb39ddfe26,0x6f38bffcf392fbd7bc912feffcf3ee79fa7fdd47f9856d6f47cf3b3bfbd7a7ff1fbfd796bb7e5375d7fafeafb0b747f94baccbbfd7f498cf72ee5ce7ee7be7ff,0xea5b7a2bebd316e901d29bacebbfa951bffd7b4ea534badb585ebd24ebabfee9f75d0ed4329bad5ffff5efe02fe88c2dc194ba9b6faf675ddff6be19ce73f79f,0x312c3efbf096564255b9b917febadbf7df84921192491dbaeb6ff97ac160b0c90862d8061e1d140c2ce73b8bfabfbc52fffbcf3efb6afed8ffdffa5c74d4194d,0x3ccbf3ffcffef8cb0f945e8df3801bfc00d17f42f6d81c60038c2d0d75b7fcbd3fb9f7cf09eb9cdf99ff79cffefbb1762fcf32e063000c61fceceb6b]) (by decide +kernel))
  have e5 : 59 = n56d5.length:=by decide +kernel
  have f6:=S n56cfg (nx:=n56x5) q5 e5 rfl
  have q6 : L n56T 6 n56d6:=(f6 n56d6 (Y n56h 47 128 [0x19ed68937bb52dddd530480496b66db34b0926db33b51b09464902dd926649a24d3b24849636103092cd7dd9ce848c2fc6cafc77c73a49c4dc364d0b44da564d,0x6559f46b6f7f15c9bdeaad4f980000ce2f078037144bd0ef8b07c4010af604c0a02ad80e2f40bd35f7673ba7a73d5d5927f64b127b79cdd2539d1e59a5f59673,0x11041c3d7af5e80c1f1d87a161e61c9f6d9e4c2de536f6dbd7adf2dbedebd18f38fb6a37b79edeb7876cee5dc8b9d9d9b9bb39df5ebd54cbf555553f548f679,0xe5b0245b1109886b60005264ece8182e7b0a4a0136d4ad5a95529d2d17ec2edb4eceedae9e31a7176d3d675d8eb5d8f6dad8e775ad7af6a34b0000d1babd1ceb,0x947aad37ebd7a396d67992e25ecd7aaa90d95a1dab9a1b7bf3f66ec5e7b687bd569bf5b7deab56997ebd500180080c6c036d8215906c993000c161b6c1451a2c,0x2490009313249376c849a05a0f4fb24934424ce59af4bb7241b91262d93cfc424e0b264f3ee5909006fec075ac39c9]) (by decide +kernel))
  have e6 : 13 = n56d6.length:=by decide +kernel
  have f7:=S n56cfg (nx:=n56x6) q6 e6 rfl
  have q7 : L n56T 7 n56d7:=(f7 n56d7 (U 64 85 [0xcb0ef81af1b71b11b6d42e82d02e42cc2182]) (by decide +kernel))
  exact hh3 n56B q7 (by decide +kernel)
def n57T:=0x2edd0e002edd0e
def n57R : List Nat:=[0,1,2,3,4]
def n57E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,5,21)]
theorem n57B : Bp n57T n57R n57E:=by decide +kernel
def n57z0 : List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0x44444444,3,[2,3,4],false),(0xf0f0f0f,6,[4,0,1,3],true),(0xff00ff,4,[0,1,4,2],false),(0xffff,6,[2,0,1,3],true),(0xffff0000,4,[0,1,2,3],false),(0x88888888,3,[2,3,4],false)]
def n57z1 : List SliceD:=[(0xa5a5a5a5,8,[1,0,3,4],false),(0x5050505,3,[1,3,4],false),(0xa0a0a0a0,5,[1,3,4],false),(0xaa55aa55,4,[2,0,4,1],false),(0xaaaa5555,6,[1,2,3,0],false),(0xaaaa,3,[2,3,1],true),(0x3030303,4,[0,4,3],false),(0x30303030,5,[0,4,3],false)]
def n57z2 : List SliceD:=[(0xcc33cc33,5,[2,1,0,4],false),(0x3333,4,[3,2,0],false),(0xf0f,4,[0,3,1],true),(0xff0000,3,[0,1,2],false),(0x9090909,3,[0,3,4],false),(0xa500a5,4,[1,4,0],false),(0xa5a5,4,[1,3,0],false),(0xa5a50000,4,[0,1,3],false)]
def n57z3 : List SliceD:=[(0xa0a05050,4,[3,1,0],false),(0x88228822,4,[4,2,1],true),(0xc030c03,3,[0,1,4],false),(0xc030c030,4,[1,0,4],false),(0x44441111,4,[3,2,1],false),(0x30033003,4,[0,4,2],false),(0xf00f,4,[0,2,1],true)]
def n57Z : List SliceD:=((n57z0 ++ n57z1) ++ (n57z2 ++ n57z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57Z_ok : hh0 n57R n57T n57Z :=
  (zAppend (zAppend (show hh0 n57R n57T n57z0 from zCons (mkMap (m:=0x84620) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68351) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x64310) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x29064) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x70842) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x8265) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n3B n3L (by decide +kernel)) (zNil))))))))) (show hh0 n57R n57T n57z1 from zCons (mkMap (m:=0x86424) n56B n56L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64121) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64394) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86428) n50B n50L (by decide +kernel)) (zCons (mkMap (m:=0x4261) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46102) n18B n18L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n57R n57T n57z2 from zCons (mkMap (m:=0x84347) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x2406) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4063) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10642) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x64022) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x50626) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x16242) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n57R n57T n57z3 from zCons (mkMap (m:=0x62146) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x27571) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x62125) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62460) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4463) n0B n0L (by decide +kernel)) (zNil))))))))))
def n57C:=(IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x500000880000700000900000780000090062090061680000090066480000300000380000080000200000000000100000])) (BC (C 65536 16 16777216 21 [0x7900410a89666000007100470a816be8000051004609006b5100455263450a8469090069890021910041280000180000]))) (IC 16 (BC (C 65536 16 16777216 21 [0x790042510023790040910042b000000900467900430900645100217a6741a80000c00000980000510022c80000580000])) (IC 16 (BC (C 65536 16 16777216 21 [0x7900477900457900227a6a227a69227900215100425100207a43425269229245427a6540810047a00000510043c10047])) (BC (C 65536 15 16777216 21 [0x1900630a826b290064b80000290061510041d00000f00000d80000800000910045410046e00000290066428146])))))
def n57X:=cutIndex n57Z n57C
def n57t : Tabs:=((Index.flatten n57C).map (mkCut true n57Z),[],[[]],[1,2,3,8,10,11,12,14,15,17,18,19,21],[0,4,5,6,7,9,13,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57tp : TabsP true n57R n57T n57t :=
  mkTabsP (cutsGood n57Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57cfg : Cf n57R n57T n57E n57t 79 13 19 n57X:=hh2 n57B n57tp (hh1 _ _) (by decide +kernel)
def n57w : Code:=(J (J (J (J (J (J (J (J (J (V 397) (V 419)) (J (V 435) (V 452))) (V 31)) (V 316)) (V 479)) (V 475)) (J (J (J (J (V 280) (V 329)) (V 292)) (V 422)) (V 220))) (J (V 331) (J (J (J (J (V 127) (V 206)) (J (V 490) (J (V 13) (V 120)))) (J (J (J (V 310) (V 426)) (J (V 436) (J (V 458) (V 10)))) (V 478))) (V 474)))) (J (J (J (J (V 476) (V 103)) (J (J (J (V 21) (V 41)) (V 399)) (J (V 477) (J (V 281) (J (V 451) (V 480)))))) (V 390)) (J (V 434) (J (J (J (J (J (J (V 24) (V 27)) (J (V 29) (V 37))) (J (J (V 101) (V 104)) (J (V 214) (V 215)))) (J (J (J (V 283) (V 293)) (J (V 295) (V 377))) (J (J (V 392) (V 442)) (J (V 445) (J (V 11) (V 17)))))) (J (J (J (J (J (V 49) (V 102)) (J (V 269) (V 282))) (J (J (V 332) (V 376)) (J (V 380) (V 391)))) (V 443)) (V 457))) (V 277)))))
def n57h : Code:=(J (J (J (V 79) (J (J (J (J (V 39) (J (V 41) (V 29))) (V 11)) (J (J (J (J (V 19) (V 28)) (J (V 30) (V 31))) (V 20)) (J (J (J (V 45) (J (J (V 73) (V 76)) (V 21))) (V 17)) (V 33)))) (V 35))) (J (V 0) (J (J (V 14) (J (J (V 24) (J (J (V 51) (J (V 32) (V 34))) (J (J (V 43) (V 46)) (J (V 53) (V 54))))) (V 10))) (V 13)))) (J (J (J (V 5) (V 6)) (V 1)) (J (J (J (V 3) (J (J (V 7) (J (V 23) (V 36))) (V 8))) (J (J (J (J (J (J (V 65) (J (V 77) (V 27))) (V 47)) (V 9)) (J (V 18) (V 63))) (J (J (J (V 62) (V 26)) (J (J (V 40) (V 42)) (J (V 69) (V 74)))) (J (J (J (J (V 48) (V 49)) (J (V 52) (V 55))) (J (J (V 56) (V 67)) (J (V 68) (V 70)))) (J (J (J (V 75) (V 78)) (J (J (V 22) (V 37)) (J (V 50) (V 57)))) (J (J (J (V 58) (V 59)) (J (V 60) (V 61))) (J (J (V 64) (V 66)) (J (V 71) (V 72)))))))) (V 15))) (J (J (V 12) (J (J (V 44) (J (V 25) (J (V 16) (V 38)))) (V 4))) (V 2)))))
def n57j : Code:=(J (J (J (J (V 12) (V 1)) (J (V 13) (J (J (V 44) (J (V 25) (J (V 16) (V 38)))) (J (V 161) (J (V 39) (J (V 41) (V 29))))))) (J (J (V 2) (J (V 156) (J (V 11) (J (J (J (V 19) (V 28)) (J (V 30) (V 31))) (V 20))))) (V 79))) (J (J (J (J (J (J (V 162) (J (J (V 45) (J (J (V 73) (V 76)) (V 21))) (V 17))) (V 4)) (V 14)) (J (J (J (V 33) (V 24)) (V 158)) (V 35))) (J (J (J (V 10) (V 160)) (V 3)) (J (V 5) (J (J (J (J (V 51) (J (V 32) (V 34))) (J (J (V 43) (V 46)) (J (V 53) (V 54)))) (V 7)) (V 159))))) (J (J (V 6) (V 0)) (J (J (J (J (J (V 23) (V 36)) (J (J (J (V 65) (J (V 77) (V 27))) (V 47)) (V 9))) (V 8)) (J (V 157) (J (V 163) (V 164)))) (J (V 15) (J (J (J (V 18) (V 63)) (V 165)) (J (J (J (V 62) (V 26)) (J (J (V 40) (V 42)) (J (V 69) (V 74)))) (J (J (J (J (V 48) (V 49)) (J (V 52) (V 55))) (J (J (V 56) (V 67)) (J (V 68) (V 70)))) (J (J (J (V 75) (V 78)) (J (J (V 22) (V 37)) (J (V 50) (V 57)))) (J (J (J (V 58) (V 59)) (J (V 60) (V 61))) (J (J (V 64) (V 66)) (J (V 71) (V 72)))))))))))))
def n57g : Index (Nat × Nat):=(IB 5 (IL [(1,1),(2,2),(0,0),(1,0),(5,5)]) (IL [(35,35),(0,1),(13,13),(1,2),(1,4)]))
def n57d4:=F Wd 474 (Y n57w 490 512 [0xd774a573be8be73b11cc79d9385d24891f9d80343a52174902eb98c9e75470fd4a83562f18bf19207eaa00d1504889])
def n57x4:=(B n57d4)
def n57d5_0:=F Wd 474 (Y n57w 490 512 [0xd5183f55f90e14c2af0d5f9103f6f532ec483e2a09f9157e71e2afc0d0e9505d4e43bd4cbb13e30ec1e177e3244f3abe3f3f3a6af8abe2259b9d357c55f113d6,0x1417529fe1d5f478f3b27c48fceaf882fdbbb07c3a6b2e8b32eb965d09f90efe06874a1de15dece9acbb2785d2e464f3abf30fcd49f03abba82f67549e87e74,0x2ea1687465d2a0baa4f243a84f0ea730ea091bd7dacfb35a180839e16782b4100f6a401b333ecf97acbacbb2ee9d97697])
def n57d5_1:=F Wd 474 (Y n57w 490 512 [0x35dd3543a6a93f9c02a87529c2ec473f9ce9abe376f075401b9d5f947e74a43bc2bba32e94d51])
def n57d5:=(n57d5_0 ++ n57d5_1)
def n57x5:=(I 64 (B n57d5_0) (B n57d5_1))
def n57d6_0:=F Wd 474 (Y n57w 490 512 [0x143f383a55f907e7541f0e5ab2e92ecef07983a54cbb1197539fc8757e31e1d5e1757e461dfc930eafc80279d5f1877f24c3abe0455f8259b9d5f8f3f3abe3d6,0xa0baa4f874a83bfcd77074d4cbaa4fc8757c68f3abf21d5f185f9d83e3783cbd9d2fe43bf91a1dfce6877c2efe464f6ff2aceafc8757c68757c6073abf21d5f1,0x5dd3a0ba8582ea902ea1385d4e42ea09f9dbfcbabf38fceafc63f3abf1a69b9d5f8bc4dcefe464b26edfe5d5f81b9d2a0bbf064d9cdce9546f0aef674d])
def n57d6_1:=F Wd 474 ((U 512 56 [0x393b2c352e7915ed70f65a6c352fb7c9d96ab0ddce5f7f7bdfde77f77dfda6cbbdc9d969bbdb2c7f7b6588c352e2adc]).take 42)
def n57d6:=(n57d6_0 ++ n57d6_1)
def n57x6:=(I 64 (B n57d6_0) (B n57d6_1))
def n57d7:=F Wd 474 (Y n57w 490 512 [0x5d507f396a1de0f2f674abf39d5f91b9d5f9cdceaf8757e479dfc93ceafc81ceafc13ceafc66])
def n57x7:=(B n57d7)
def n57d8:=F Wd 474 ((U 512 56 [0x1b2c352e2adc]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57L : Lo n57R n57T 9:=by
  have f4:=S n57cfg (nx:=B []) (nl:=0) (Z n57T 3) rfl rfl
  have q4 : L n57T 4 n57d4:=(f4 n57d4 (U 64 85 [0x6d709b6]) (by decide +kernel))
  have e4 : 15 = n57d4.length:=by decide +kernel
  have f5:=S n57cfg (nx:=n57x4) q4 e4 rfl
  have q5 : L n57T 5 n57d5:=(A (f5 n57d5_0 (U 128 73 [0x202040066e1803300840800219bb340851a34c7868042790aca2990d36cd8f1e4d48f50006c64fa031f8e1a9edbf1a0498db64c6d52618d0d002278458027a6,0x7000408634340010218d2c00b0aa61a02c8db418d581a8c606141aa8a0d703580c4dab51a3450aad5c68d4e368ac1a2abd61a2832d140aa0848180840408102,0x331a9d080b43c3800e19703003c30000000810206abf0e0180000027880cc6a001e1800000040810204334660030002840014c987084210026761c0007818d00,0x3270e00300020408100ceca94202b29]) (by decide +kernel)) (f5 n57d5_1 (U 128 73 [0x2cba040a10e0810000081012b6d0502b407582c00000000000002140a14200000ba0002100faed31c1c0573e1d080]) (by decide +kernel)))
  have e5 : 77 = n57d5.length:=by decide +kernel
  have f6:=S n57cfg (nx:=n57x5) q5 e5 rfl
  have q6 : L n57T 6 n57d6:=(A (f6 n57d6_0 (Y n57h 79 256 [0xccccccce64e676dced597edb55a7b733314416cc444477111c1388ae02c222311ffff487ffcf3ffbd3ff5f7d54f069deb32945edb5402a6af82be8b366c4056d,0xddf7b7e4c5cfff3e61d502a8c3f9f3fffbdc87cfedfd59fd5f04f3bfb9a8834ecca5676daa415debd8afc2cd9aad880adb69edb999333393b4ce4e4fce7f4b88,0x11fffd9ffbe5c7cfa0bf388ac097197dfe225a55feee5ccae0bc5228a832cc632c832ba783162c65705cbf4ab095ef7973dc651212c0eaa61e0551062c279df2,0x7ffc55fff2c455f2d5c7ffce7f0a7e5fabfe0bf1f13ffad0115b0ae1780c7ffffc70444f9827cc1318dc22238223c22271cbc5906e09fe3ffe27ff3889d582e8,0x11cfd0d1dea14c833fccccbc338a451542b962c58b162c63163545e19e7c96ba257bdaba59648b725d8afd5e7ff9ff2f3f2f15d5ff2d5f3ce7fffefcbf57f8bf1,0x36cee16a55c681f6d54bd81177b366ab6282b6dbd6d9097755ad59d1a4ecd9aadb30b85a9559c3306516d54bd80172966cd8a0adb82314cc4228c611f1cf91d3,0x7b8bf77378ee2f2da25ac4b609db6d8bc979df7774f74ccccf350da769da7696eb9db6993ce4fcba0fda6662e666666666654c747469c6e5cedffb9f6dabed43,0xe61f3369c9ee3ce49f30e7cc3b6b6d7dd99fffdfdb4ed2de39a87774f484eeefff99db3f3fffbdcc7cffcc5fce7fff5fff767e7fff7cfedffd27f17540dc0b97,0x3042d44bd36ee6d8e0ada96aa1d425edb6db6db6db25f725f7776ddb25a5a5a5c5f76db6db6db725f25ffe667e7b80cceda725b83a83ce49f30f999f9f9987c,0x1b57c189a5bddeda4fed9da26addeef4abb49cec68a517b062ef7a6ddcdbcad8e0adb658556dbd6dffffbf51f3b7106dfa79b7736ab6c8d0aca55bd2aa62f6c30,0x61017b7a5dc4af7b4494891a23022d65ad72270e2c2e660ca2cd0b343285595689ed35009badd248692dd6eb75ba583497fa5e96f77b526051a71deef6daaf3,0xee77332da07ad722e91a401bbacb972f4bd671362abaacbb00620c221418bbf8b773b96c1945dd3864d72e92423c2d5b5650136268224d0bd29326d6110ba98,0x98cb22441bbb8dc13b6116d7046f1d204e329008690d28d11814908f0b9044ae0c5cb975705cdb9dcb7015ae5c691065379161453438a952d760a62143d03438,0x1fbbddeef5556db7ed5972fd555b7fe2ecad011951c7535a067002b1132324a50259f8af47f3ca5bd34846a557fffe0d7ffffaff5fffe967e7ffafdf7af5e9902,0xa479422b2ddd2dd2a34ac405555b14775b14d254e8da966ade8dfb52cd9aaab6cabd1fb56f46fddecd9aaab6c84bbd5bd1bf77bbddeaaadb36b356aeff6ade8d,0xf931faf681f7eff7dfdea21567d76b211cfc6bd6f4d23ca50be894dab7dd2546958a0aaae432d08e7e4d7ad35223fffeaab1212497066e2235a11cfda42f5bd3,0x1f1cfc7edfff3fceff4fffbfa647affbf7cff7f7af6337301108e7e4d7ad3538bfed5ba546958e0aabff9f8fda79ffde9fffffaf]) (by decide +kernel)) (f6 n57d6_1 (Y n57h 79 256 [0x1358464673108f21de8db604164227138ad7488cd8c0f413e7d2daeb9d39741ab226bd25204c9fddfba5276585ca13cc6398fe63839db939ce62cd67ddedafc33,0x8ce60a546a56e7e3ffe6b08ce6211e14d7bd1b6e6418a9ff9f8fffbf588ce6211cd0e66f46ee2635b9e3f826b08c8ce6211cd0e60ef47868d1b986aaedcf1fc1,0x15e05b3cf35e199b697b4b750a6aa2a952a54a9282542e5c6ea8658bce9259a5ebf3166625fe7cc53c53cccfcf3e0af33b0571798a6a782b53111c1cd31]) (by decide +kernel)))
  have e6 : 75 = n57d6.length:=by decide +kernel
  have f7:=S n57cfg (nx:=n57x6) q6 e6 rfl
  have q7 : L n57T 7 n57d7:=(f7 n57d7 (G 156 n57g (Y n57j 79 256 [0x128acb590a1b2cea9564fe14ea3a5c19e794f2a78df0e772cf71bcdc6ceb59ead089d4b4567838302a9a2bed6ad8ed3fe447e9ff200df0f3084bfc889d691508,0x6d22acfa03072bd9a0413fe59fe04ad81832c2c106aee68145731045604951d2e0812ae925247fc9092b195f30e931c15ecd0026c05bc0f27bd7f2c0248a86,0x22a00003def40406c145011d5734e11de6f37d7f37bceeffee8f747ba3dbeceaa5a2b58ad6b5ab3e838302cda2be808ff91259a30456b5037c3cc212d97445e,0x6315859b456174d1585f158522b5bad6b69011fc893cef822333ae65d1219db39e8037c3cc22b5baa402b670c008df81b323764154f0a02d7f15b70ad79ab38e,0x6ea55b73c5158cfba3147a3daf234f48a451a691fb34dde8f6f14fcf9a2f59933de72c8f7a56b58abe78d189bcded58def3b4b4b691e75a5bd1f67585534561,0x26f87bde61096e7a2375a4559f464b2517109b3235dfcaf368dfb7edfc06b42b4b486e1b2b84a1b8696adaa432a18a536409b93603fe4793ded77f026a035c26,0xb769bda5a4370dd6d975d6e175c370dc370d2fd9a79d6d5b5792c93cf264db8def2bcd904883656fb3ac662a4cfa2b5a9c18174d15f433f912bb2115a936041e,0x16fc0d141c80585a34102e2931af369615bfc6d5b1b865b86e1b86e1a6371a42d8f31696d6118ae691d146f14788f7816fb0478dd91a7896d24c6b480cd5c06b,0x40250cb86097c0f981d0591b2d9a9109433191d90883857d7e36ad87d11bd4a1969deb3e87ffa0f4fb9e34cef516ed8e543365b362e2ee96398c41af68004a19,0xd6b5ad6b5ad6b58a451a4691bb7ab557bdef7bfbf60d2fbbf7b63da69a69ef7bda69a6b1df8efc77e3bf1df8efc769efc77af6c16806432bd9a1839783835ed0,0xc5874ce8c51e8f71c8f7a56b5])) (by decide +kernel))
  have e7 : 13 = n57d7.length:=by decide +kernel
  have f8:=S n57cfg (nx:=n57x7) q7 e7 rfl
  have q8 : L n57T 8 n57d8:=(f8 n57d8 (U 128 73 [0x2342c911e407901f4885a1e4088bb02ea8bae2c58f1e2c1cf06441d1075818f063c1d4a76c18b]) (by decide +kernel))
  exact hh3 n57B q8 (by decide +kernel)
def n58T:=0x4cccffcc4faaaaaa
def n58R : List Nat:=[0,1,2,3,4,5]
def n58E : List (Nat × Nat × Nat):=[(0,0,1),(1,28,30),(2,24,28),(3,16,24),(4,8,24),(5,1,33)]
theorem n58B : Bp n58T n58R n58E:=by decide +kernel
def n58z0 : List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[5,2,3,1,4],true),(0x3333333333333333,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,7,[3,4,5,0,1],true),(0xf0f0f0f0f0f0f0f0,9,[4,3,1,5,0],false),(0xf0000000f,3,[0,5,1],true),(0xff00ff00ff00ff00,8,[2,1,0,5,4],true),(0xf0f00000f0f,4,[1,5,3,0],true),(0xffff0000ffff0000,8,[0,3,2,5,1],false)]
def n58z1 : List SliceD:=[(0xffffffff,6,[1,3,4,2,0],true),(0xffffffff00000000,5,[4,3,0,2,1],true),(0x9999999999999999,8,[2,5,3,4,0],true),(0x1111111111111111,5,[5,2,4,3],false),(0x2222222222222222,4,[4,3,2,5],true),(0xa5a5a5a5a5a5a5a5,9,[0,3,4,5,1],true),(0x505050505050505,6,[1,4,3,5],false),(0x5050505050505050,5,[5,4,3,1],false)]
def n58z2 : List SliceD:=[(0xa0a0a0a0a0a0a0a0,4,[5,3,1,4],true),(0xaa55aa55aa55aa55,7,[4,2,5,1,0],false),(0x5500550055005500,5,[2,4,1,5],true),(0xaaaa5555aaaa5555,7,[2,3,1,5,0],false),(0x5555000055550000,4,[3,5,2,1],false),(0xaaaaaaaa00000000,4,[4,3,2,1],true),(0x303030303030303,6,[0,4,3,5],false),(0x3030303030303030,5,[3,5,4,0],false)]
def n58z3 : List SliceD:=[(0xc0c0c0c0c0c0c0c0,5,[0,3,4,5],true),(0xcc33cc33cc33cc33,8,[2,4,5,0,1],false),(0x3300330033003300,5,[0,5,2,4],false),(0xcc00cc00cc00cc00,5,[0,4,5,2],true),(0x30300000303,3,[0,5,3],true),(0x3333000033330000,4,[0,3,2,5],false),(0xcccc0000cccc0000,5,[0,3,5,2],true),(0xcccccccc33333333,6,[4,0,3,2,1],true)]
def n58z4 : List SliceD:=[(0x33333333,4,[2,3,4,0],true),(0xcccccccc,5,[3,4,2,0],true),(0xf0000000f0,3,[0,5,1],true),(0xf000f000f000f00,5,[4,5,0,1],true),(0xf000f000f000f000,5,[5,0,1,4],false),(0xf0f00000f0f0,4,[1,5,3,0],true),(0xf0f00000f0f0000,4,[0,5,3,1],true),(0xf0f00000f0f00000,6,[0,5,3,1],false)]
def n58z5 : List SliceD:=[(0xf0f0f0f00f0f0f0f,9,[4,3,1,2,0],true),(0xf0f0f0f0,5,[3,4,1,0],false),(0xf0f0f0f000000000,4,[4,3,0,1],true),(0xf0000000f0000,3,[0,5,1],true),(0xff000000ff000000,4,[2,5,0,1],true),(0xff00ff00,5,[1,4,2,0],true),(0xffff0000,5,[1,3,2,0],true),(0x101010101010101,4,[4,5,3],false)]
def n58z6 : List SliceD:=[(0x2020202020202020,3,[5,3,4],true),(0x1100110011001100,4,[5,2,4],false),(0x500050005000500,4,[4,1,5],true),(0x5000500050005000,3,[5,4,1],false),(0x505000005050000,3,[3,5,1],false),(0xa0a0a0a000000000,3,[1,3,4],false),(0x300030003000300,4,[5,0,4],true),(0xc000c000c000c000,4,[4,5,0],true)]
def n58z7 : List SliceD:=[(0x303000003030,3,[0,5,3],true),(0xc0c00000c0c00000,4,[3,5,0],true),(0xc0c0c0c0,4,[3,4,0],true),(0x33003300,3,[0,4,2],false),(0xcc00cc00,4,[0,2,4],true),(0x33330000,3,[0,3,2],false),(0xcccc0000,4,[0,2,3],true),(0xf0000000f00000,3,[0,5,1],true)]
def n58z8 : List SliceD:=[(0xf000f000,4,[0,1,4],false),(0xf0f00000,4,[0,1,3],false),(0x9900990099009900,6,[2,5,0,4],true),(0x8484848484848484,5,[0,3,4,5],true),(0x8844884488448844,4,[4,0,2,5],true),(0xaa550000aa550000,5,[0,5,2,1],false),(0xaa55aa5500000000,4,[4,0,2,1],true),(0x2222111122221111,6,[2,0,5,3],false)]
def n58z9 : List SliceD:=[(0x8888444488884444,4,[3,0,2,5],true),(0xa0a05050a0a0505,5,[3,5,1,0],true),(0xa0a05050a0a05050,6,[1,0,5,3],false),(0xaa005500aa005500,5,[1,0,2,5],false),(0xaaaa555500000000,4,[0,3,2,1],true),(0x2222222211111111,5,[0,2,4,3],false),(0xa0a0a0a05050505,6,[1,4,3,0],false),(0xa0a0a0a050505050,7,[4,3,1,0],false)]
def n58z10 : List SliceD:=[(0xaa00aa0055005500,7,[2,1,4,0],true),(0xaaaa000055550000,7,[3,0,2,1],false),(0x8282828282828282,5,[1,3,5,4],true),(0xc300c300c300c300,7,[1,0,5,4],true),(0xc3c30000c3c30000,7,[0,3,1,5],false),(0x8822882288228822,4,[4,1,2,5],true),(0xc030c030c030c030,7,[4,5,0,1],false),(0xcc330000cc330000,5,[5,0,2,1],true)]
def n58z11 : List SliceD:=[(0x8888222288882222,5,[1,3,5,2],true),(0xc0c03030c0c0303,6,[0,5,1,3],true),(0xc0c03030c0c03030,8,[1,3,5,0],true),(0xcccc333300000000,5,[1,0,2,3],true),(0xc0c0c0c030303030,4,[4,0,3,1],true),(0xcc00cc0033003300,5,[0,4,1,2],true),(0xcccc000033330000,5,[0,3,1,2],true),(0xf00f0000f00f0000,6,[0,5,2,1],false)]
def n58z12 : List SliceD:=[(0xf0000f00f0000f00,5,[5,0,1,2],false),(0xc0c0c0c00c0c0c0c,6,[0,3,4,2],true),(0xf000f0000f000f00,6,[1,2,4,0],true),(0xf0f000000f0f0000,6,[1,0,3,2],true),(0xcc00cc0000cc00cc,5,[0,2,4,3],true),(0xf000f00000f000f,4,[4,3,1,0],true),(0xff00000000ff0000,5,[2,3,1,0],false),(0xcccc00000000cccc,5,[0,2,3,4],true)]
def n58z13 : List SliceD:=[(0xff0000000000ff00,5,[2,4,1,0],false)]
def n58Z : List SliceD:=(((n58z0 ++ (n58z1 ++ n58z2)) ++ ((n58z3 ++ n58z4) ++ (n58z5 ++ n58z6))) ++ ((n58z7 ++ (n58z8 ++ n58z9)) ++ ((n58z10 ++ n58z11) ++ (n58z12 ++ n58z13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58Z_ok : hh0 n58R n58T n58Z :=
  (zAppend (zAppend (zAppend (show hh0 n58R n58T n58z0 from zCons (mkMap (m:=0x2b6581) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0xa87402) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x6530a8) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x93517b) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x400063) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x8b1246) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x506038) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x8146b2) n42B n42L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n58R n58T n58z1 from zCons (mkMap (m:=0x7593a) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x1259a7) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x4972aa) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x269400) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x925701) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x8752a2) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x957020) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x247190) n6B n6L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z2 from zCons (mkMap (m:=0x294161) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x73b59b) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x851260) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x9b537b) n51B n51L (by decide +kernel)) (zCons (mkMap (m:=0x412690) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x125781) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x847002) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x562109) n12B n12L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n58R n58T n58z3 from zCons (mkMap (m:=0x875112) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x65b3b9) n54B n54L (by decide +kernel)) (zCons (mkMap (m:=0x481602) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x641913) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x406003) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x814602) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x614913) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0xa279a5) n55B n55L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z4 from zCons (mkMap (m:=0x75208) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x53718) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x400163) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x431086) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x281174) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x506138) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x416083) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x416192) n28B n28L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n58R n58T n58z5 from zCons (mkMap (m:=0x92596a) n57B n57L (by decide +kernel)) (zCons (mkMap (m:=0x53179) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x125187) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x410063) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x411287) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x51738) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x15738) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x427000) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z6 from zCons (mkMap (m:=0x274101) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x261400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x631040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x241170) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x412070) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x164121) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x271004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x421117) n1B n1L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n58R n58T n58z7 from zCons (mkMap (m:=0x406103) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x412117) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x53116) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x41602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x61513) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x14602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x16513) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x410163) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n58R n58T n58z8 from zCons (mkMap (m:=0x61152) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x16152) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x491266) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x875212) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x825715) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x412692) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x125785) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x659305) n21B n21L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z9 from zCons (mkMap (m:=0x852715) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x583068) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x748124) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x951625) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x125782) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x269402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x957029) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x935179) n33B n33L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n58R n58T n58z10 from zCons (mkMap (m:=0x871248) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x412694) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x794331) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x691224) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x814772) n52B n52L (by decide +kernel)) (zCons (mkMap (m:=0x925751) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x439197) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x218785) n16B n16L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z11 from zCons (mkMap (m:=0x734931) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x468063) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x624129) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x138735) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x827185) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x641963) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x614963) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x416692) n28B n28L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n58R n58T n58z12 from zCons (mkMap (m:=0x281874) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x875813) n53B n53L (by decide +kernel)) (zCons (mkMap (m:=0x571538) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x916934) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x878513) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x525068) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x515379) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x887513) n9B n9L (by decide +kernel)) (zNil))))))))) (show hh0 n58R n58T n58z13 from zCons (mkMap (m:=0x551379) n8B n8L (by decide +kernel)) (zNil))))))
def n58C:=(IC 176 (IC 80 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x4c000024000023000005800007800003000001a0000100000010000058000009000000000003000002800001000000300000])) (BC (C 65536 16 67108864 19 [0x6401ac190069a20000019008d0e000013800002c000001900891c000017000005a000002900830a000001000000a401a4400000]))) (IC 16 (BC (C 65536 16 67108864 19 [0x6a000004100814200001f000003c40104d9004130401848100420040188b100619000000a800006200000d800005e00000080000])) (IC 16 (BC (C 65536 16 67108864 19 [0x48000010900403c4019011008d164019150000060000001ab3695200001e800007600002d000003200001b800005600001100000])) (BC (C 65536 16 33554432 20 [0x7880334a00000b200d1e100448510225a40113f000017900406080223800001220041c800008480223640190b20089e00000]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0xa4022c180000c800001a00000b44008019008b640000238000066000010900225e4010cc1004616401ad0a88204240080d90066])) (IC 16 (BC (C 65536 16 67108864 19 [0xb44019289002306a3612000000049a62812896904401a68000006e40114780000b600000390020a2400802a698b0aa2da5190045])) (BC (C 65536 16 67108864 19 [0xb00000230000006acd98e800000e4008e500000a24008a8900210aab62c29008922000007100661c401901900840440228110089])))) (IC 16 (BC (C 65536 16 67108864 19 [0x96000001a2080064020289004082000001a8d809e0000041004440401101900868a00002180000504021a200000b4401981a8d86])) (IC 16 (BC (C 65536 16 67108864 19 [0x6882081900820e40112480000aa00002a0000006a3609300000a2401926000005c40113380000a28810842af4410ab11281006a])) (BC (C 65536 16 67108864 19 [0xa44010c5900233e00001c90045069a6341a6b8db4401a5d1002034401a0c244613098511b1002102402054900200640232700000])))))) (IC 80 (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0xa2900881a8d205a4011851008602ab2040aa88116401800a816a16981a00a8168bc401041a8d6bba40106d269431c4018cf90085])) (BC (C 65536 16 67108864 19 [0x24020a10000006a82341aa48dca000001a8d230aaa63c2aaf890aaae342a698fc8401a02a8f69a0401a681006b0aac1a41a208d]))) (IC 16 (BC (C 65536 16 67108864 19 [0x30a3510c28e4434a15a11900668640110390065ac00001b00000b440181d00000024020c68000050000005100859a000001a8d69])) (IC 16 (BC (C 65536 16 67108864 19 [0x72400840ab16832aa6110a8b2002401a189004732ab610d10061ac40181f1004432a8212b289603240212b80000c2a3512e10040])) (BC (C 65536 16 67108864 19 [0x84a259d42b1205040081390045a400000da4564b200002d10043a6000001ab26bb4a2481b900233640114f100456e40084f24564]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x46401074000000a4023429008f0e911983aae440eab5130000000a4020149002202401aaf00000c44011542ad20a0401000aa168])) (IC 16 (BC (C 65536 16 67108864 19 [0x6ac882f800008e401183900211a401101ab1200e88512d28d200e994801ab0200640083180000c400002d900400e4019ac10060])) (BC (C 65536 16 67108864 19 [0xe99512c900460e99911710046c2a311331002306ab48142ae20d04008cb8000006acc803a4423a2885003900220e88998728a64])))) (IC 16 (BC (C 65536 16 67108864 19 [0x50abc82710044724008d91004706aa881c000001a9911281006806881881a642006abc830800000eac19730000050ab0828a4021])) (IC 16 (BC (C 65536 16 67108864 19 [0x2a86201900640240221410023064008c1a20640e4021c0a688850990800a8868c24011042a34452a20802a808f0aa3e01190047])) (BC (C 65536 6 2097152 24 [0x3200c49008ec8030240233200cc9008a])))))))
def n58X:=cutIndex n58Z n58C
def n58t : Tabs:=((Index.flatten n58C).map (mkCut true n58Z),[],[[]],[1,3,5,7,9,11,13,15,17,19,21,23,24,25,26,27,30,34,35,38,39,40,41,42,43,44,45,46,47,50,51,54,55,58,59,62],[0,2,4,6,8,10,12,14,16,18,20,22,28,29,31,32,33,36,37,48,49,52,53,56,57,60,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58tp : TabsP true n58R n58T n58t :=
  mkTabsP (cutsGood n58Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58cfg : Cf n58R n58T n58E n58t 342 36 28 n58X:=hh2 n58B n58tp (hh1 _ _) (by decide +kernel)
def n58w : Code:=(J (J (J (J (J (J (V 381) (V 413)) (V 479)) (V 490)) (V 390)) (J (J (V 220) (J (J (J (V 385) (J (J (V 154) (V 156)) (J (V 276) (V 383)))) (V 468)) (V 478))) (J (J (J (J (V 328) (J (J (V 421) (V 54)) (V 162))) (J (J (V 128) (V 208)) (J (J (V 204) (V 206)) (J (V 221) (V 389))))) (J (J (J (J (J (V 93) (V 142)) (J (V 170) (V 245))) (V 152)) (V 481)) (V 476))) (V 375)))) (J (J (J (V 434) (V 331)) (V 460)) (J (J (J (J (J (V 318) (J (J (J (V 251) (V 325)) (V 120)) (V 473))) (V 480)) (V 474)) (V 277)) (J (J (V 475) (J (J (J (V 321) (J (J (V 414) (V 33)) (V 167))) (J (V 463) (J (V 431) (J (V 77) (V 166))))) (V 472))) (J (V 466) (J (J (J (V 470) (J (V 213) (V 429))) (J (J (J (V 322) (V 9)) (J (V 256) (V 316))) (J (J (V 330) (V 343)) (J (V 373) (V 387))))) (V 477)))))))
def n58h : Code:=(J (J (J (J (J (J (J (J (J (J (V 149) (J (V 46) (V 100))) (J (J (V 112) (V 199)) (J (V 239) (J (V 28) (V 31))))) (J (J (J (J (V 37) (V 56)) (J (V 80) (V 106))) (J (J (V 148) (V 180)) (J (V 182) (V 191)))) (J (J (J (V 265) (V 270)) (J (V 284) (J (V 30) (V 86)))) (J (J (J (V 116) (V 130)) (J (V 132) (V 170))) (J (J (V 171) (V 179)) (J (V 184) (V 186))))))) (J (J (J (J (J (J (V 187) (V 228)) (J (V 233) (V 237))) (J (J (V 244) (V 246)) (J (V 249) (V 250)))) (J (J (J (V 258) (V 260)) (J (V 266) (V 267))) (J (J (V 287) (V 300)) (J (V 306) (V 309))))) (V 145)) (V 74))) (V 71)) (V 14)) (J (V 70) (J (J (V 45) (J (J (V 243) (J (V 163) (J (J (J (V 310) (V 324)) (J (V 326) (V 330))) (V 123)))) (J (V 73) (J (V 121) (V 144))))) (V 9)))) (J (J (V 34) (V 36)) (J (J (J (J (J (J (V 167) (J (V 165) (V 195))) (V 41)) (J (J (J (V 242) (J (J (V 334) (V 339)) (V 253))) (V 98)) (V 84))) (V 58)) (J (J (J (J (V 99) (V 124)) (V 95)) (J (V 162) (J (V 223) (J (V 32) (V 119))))) (J (V 43) (J (V 15) (V 263))))) (V 3)))) (J (J (J (J (V 22) (V 13)) (J (J (V 49) (V 26)) (J (V 19) (J (J (J (J (V 314) (V 62)) (V 52)) (J (V 76) (V 118))) (J (V 47) (J (J (V 160) (V 164)) (V 59))))))) (V 342)) (J (J (V 4) (J (V 54) (J (J (J (J (V 65) (J (J (J (V 340) (V 79)) (V 60)) (V 93))) (J (V 91) (J (V 115) (V 200)))) (V 57)) (V 135)))) (J (V 5) (J (J (J (J (J (J (V 277) (J (V 189) (V 247))) (J (J (V 252) (V 296)) (J (J (V 127) (V 129)) (J (V 151) (V 177))))) (J (J (J (J (V 203) (V 204)) (J (V 205) (V 211))) (J (J (V 214) (V 256)) (J (V 275) (V 299)))) (J (J (J (V 331) (V 336)) (J (J (V 85) (V 90)) (J (V 126) (V 131)))) (J (J (J (V 133) (V 146)) (J (V 150) (V 155))) (J (J (V 161) (V 192)) (J (V 194) (V 196))))))) (J (J (J (J (J (J (V 202) (V 206)) (J (V 207) (V 208))) (J (J (V 209) (V 213)) (J (V 215) (V 217)))) (J (J (J (V 219) (V 222)) (J (V 226) (V 230))) (J (J (V 231) (V 232)) (J (V 245) (V 248))))) (J (J (J (J (V 254) (V 259)) (J (V 271) (V 278))) (J (J (V 279) (V 281)) (J (V 283) (V 286)))) (J (J (J (V 289) (V 290)) (J (V 291) (V 292))) (J (J (V 293) (V 294)) (J (V 295) (V 303)))))) (J (J (J (J (J (V 304) (V 305)) (J (V 308) (V 323))) (J (J (V 327) (V 328)) (J (V 333) (V 335)))) (J (J (J (V 338) (J (V 109) (V 110))) (J (J (V 111) (V 114)) (J (V 125) (V 128)))) (J (J (J (V 134) (V 138)) (J (V 141) (V 142))) (J (J (V 147) (V 153)) (J (V 156) (V 158)))))) (J (J (J (J (J (V 159) (V 166)) (J (V 169) (V 173))) (J (J (V 174) (V 175)) (J (V 176) (V 178)))) (J (J (J (V 181) (V 185)) (J (V 198) (V 210))) (J (J (V 212) (V 221)) (J (V 224) (V 234))))) (J (J (J (J (V 236) (V 251)) (J (V 255) (V 262))) (J (J (V 264) (V 272)) (J (V 274) (V 285)))) (J (J (J (V 288) (V 298)) (J (V 301) (V 302))) (J (J (V 307) (V 311)) (J (V 312) (V 313))))))))) (V 35)) (J (J (V 108) (V 55)) (V 29))))))) (J (J (J (V 6) (J (V 10) (J (J (J (J (V 50) (V 68)) (J (J (V 96) (J (V 20) (V 97))) (V 139))) (J (J (J (J (V 273) (J (J (J (J (V 315) (V 317)) (J (V 318) (V 319))) (J (J (V 320) (V 321)) (J (V 322) (V 325)))) (V 67))) (V 269)) (V 69)) (V 17))) (J (V 33) (J (J (V 72) (V 104)) (J (J (V 61) (J (V 40) (V 51))) (J (J (J (V 94) (V 197)) (J (V 229) (V 257))) (V 38)))))))) (J (J (J (J (V 89) (V 23)) (V 11)) (V 12)) (J (V 53) (J (V 21) (J (J (J (V 39) (J (J (V 137) (V 241)) (J (V 297) (J (V 282) (V 75))))) (V 81)) (V 1)))))) (J (J (J (J (J (J (J (V 92) (V 27)) (V 66)) (J (V 136) (V 48))) (V 2)) (J (V 87) (J (J (J (J (V 83) (J (V 113) (V 122))) (J (J (V 238) (J (V 107) (V 120))) (J (J (V 172) (V 193)) (J (V 218) (V 227))))) (J (J (J (J (V 240) (V 276)) (J (V 280) (V 316))) (J (J (J (V 101) (V 168)) (J (V 183) (V 188))) (J (J (V 190) (V 225)) (J (V 261) (V 337))))) (V 77))) (V 78)))) (V 7)) (J (J (J (J (J (V 216) (V 63)) (J (J (J (J (V 88) (V 117)) (J (V 140) (V 220))) (J (J (J (J (V 341) (J (J (V 329) (V 332)) (V 24))) (V 103)) (V 157)) (V 268))) (V 42))) (J (J (V 64) (J (V 25) (V 44))) (J (J (J (J (V 235) (J (V 154) (V 201))) (V 82)) (V 152)) (J (J (V 105) (J (V 102) (V 143))) (V 18))))) (J (V 16) (V 8))) (V 0)))))
def n58j : Code:=(J (J (J (J (J (J (J (V 81) (V 135)) (J (J (V 92) (V 715)) (J (V 27) (V 695)))) (J (J (V 66) (V 136)) (V 22))) (J (J (J (J (V 709) (V 707)) (J (V 716) (V 702))) (J (J (J (V 83) (V 735)) (J (V 763) (J (V 113) (V 122)))) (J (J (J (V 238) (J (V 107) (V 120))) (J (J (V 172) (V 193)) (J (V 218) (V 227)))) (J (J (J (V 240) (V 276)) (J (V 280) (V 316))) (J (J (J (V 101) (V 168)) (J (V 183) (V 188))) (J (J (V 190) (V 225)) (J (V 261) (V 337)))))))) (J (V 70) (V 21)))) (J (J (J (J (J (V 77) (J (V 772) (V 724))) (V 216)) (J (J (V 704) (J (V 738) (V 773))) (V 63))) (J (J (J (J (J (V 88) (V 117)) (J (V 140) (V 220))) (V 690)) (J (V 698) (V 711))) (V 36))) (J (J (J (J (J (V 727) (V 756)) (J (V 760) (V 771))) (V 64)) (J (J (J (J (J (J (V 341) (J (J (V 329) (V 332)) (V 24))) (V 103)) (V 157)) (V 268)) (J (V 746) (V 751))) (J (V 25) (V 44)))) (J (J (V 689) (J (J (J (V 235) (J (V 154) (V 201))) (V 82)) (J (V 733) (V 105)))) (V 10))))) (J (J (J (J (J (J (V 152) (V 703)) (J (J (V 730) (V 768)) (J (V 722) (V 740)))) (V 9)) (V 7)) (J (J (J (V 13) (J (J (V 743) (V 744)) (J (V 765) (V 729)))) (J (V 687) (J (V 18) (J (V 731) (V 741))))) (J (V 87) (J (J (J (V 755) (J (V 102) (V 143))) (J (J (V 149) (V 720)) (J (V 769) (J (V 46) (V 100))))) (J (J (J (J (V 112) (V 199)) (J (V 239) (J (V 28) (V 31)))) (J (J (J (V 37) (V 56)) (J (V 80) (V 106))) (J (J (V 148) (V 180)) (J (V 182) (V 191))))) (J (J (J (J (V 265) (V 270)) (J (V 284) (J (V 30) (V 86)))) (J (J (J (V 116) (V 130)) (J (V 132) (V 170))) (J (J (V 171) (V 179)) (J (V 184) (V 186))))) (J (J (J (J (V 187) (V 228)) (J (V 233) (V 237))) (J (J (V 244) (V 246)) (J (V 249) (V 250)))) (J (J (J (V 258) (V 260)) (J (V 266) (V 267))) (J (J (V 287) (V 300)) (J (V 306) (V 309))))))))))) (J (J (V 0) (J (J (J (V 697) (V 74)) (J (J (V 145) (V 243)) (V 700))) (V 5))) (J (J (V 4) (J (V 688) (J (J (V 762) (V 747)) (V 19)))) (J (V 2) (V 3)))))) (J (J (J (J (J (J (V 45) (J (J (J (V 163) (V 759)) (V 73)) (J (V 745) (V 749)))) (V 16)) (J (V 53) (J (J (J (V 761) (J (J (J (J (V 310) (V 324)) (J (V 326) (V 330))) (V 123)) (V 121))) (V 694)) (J (V 701) (J (J (V 144) (V 167)) (J (V 737) (V 742))))))) (J (J (J (J (J (J (V 758) (J (V 165) (V 195))) (V 41)) (J (V 752) (J (J (V 242) (J (J (V 334) (V 339)) (V 253))) (V 98)))) (V 58)) (V 34)) (J (V 14) (J (J (J (V 84) (V 739)) (J (V 750) (J (V 99) (V 124)))) (J (J (V 95) (V 162)) (J (J (V 723) (V 223)) (V 725))))))) (J (J (J (V 684) (J (J (V 43) (J (J (V 767) (J (V 32) (V 119))) (V 15))) (J (J (V 263) (V 734)) (J (J (V 774) (V 775)) (V 753))))) (J (J (V 23) (V 26)) (J (J (V 699) (V 696)) (J (J (J (J (V 314) (V 62)) (V 52)) (J (V 76) (V 118))) (J (J (V 777) (J (V 160) (V 164))) (V 47)))))) (V 342))) (J (J (J (J (V 12) (V 682)) (J (J (V 71) (V 54)) (J (J (J (V 714) (V 78)) (J (J (V 59) (V 65)) (V 710))) (V 1)))) (J (J (J (J (J (V 721) (V 728)) (J (J (J (J (J (V 340) (V 79)) (V 60)) (V 93)) (V 91)) (V 705))) (J (V 57) (J (J (V 726) (J (V 115) (V 200))) (J (J (V 277) (J (V 189) (V 247))) (J (J (V 252) (V 296)) (J (J (V 127) (V 129)) (J (V 151) (V 177)))))))) (J (V 35) (V 685))) (J (V 683) (J (J (J (J (J (J (J (V 203) (V 204)) (J (V 205) (V 211))) (J (J (V 214) (V 256)) (J (V 275) (V 299)))) (J (J (J (V 331) (V 336)) (J (J (V 85) (V 90)) (J (V 126) (V 131)))) (J (J (J (V 133) (V 146)) (J (V 150) (V 155))) (J (J (V 161) (V 192)) (J (V 194) (V 196)))))) (J (J (J (J (J (V 202) (V 206)) (J (V 207) (V 208))) (J (J (V 209) (V 213)) (J (V 215) (V 217)))) (J (J (J (V 219) (V 222)) (J (V 226) (V 230))) (J (J (V 231) (V 232)) (J (V 245) (V 248))))) (J (J (J (J (V 254) (V 259)) (J (V 271) (V 278))) (J (J (V 279) (V 281)) (J (V 283) (V 286)))) (J (J (J (V 289) (V 290)) (J (V 291) (V 292))) (J (J (V 293) (V 294)) (J (V 295) (V 303))))))) (V 108)) (J (J (J (J (J (J (J (V 304) (V 305)) (J (V 308) (V 323))) (J (J (V 327) (V 328)) (J (V 333) (V 335)))) (J (J (J (V 338) (J (V 109) (V 110))) (J (J (V 111) (V 114)) (J (V 125) (V 128)))) (J (J (J (V 134) (V 138)) (J (V 141) (V 142))) (J (J (V 147) (V 153)) (J (V 156) (V 158)))))) (J (J (J (J (J (V 159) (V 166)) (J (V 169) (V 173))) (J (J (V 174) (V 175)) (J (V 176) (V 178)))) (J (J (J (V 181) (V 185)) (J (V 198) (V 210))) (J (J (V 212) (V 221)) (J (V 224) (V 234))))) (J (J (J (J (V 236) (V 251)) (J (V 255) (V 262))) (J (J (V 264) (V 272)) (J (V 274) (V 285)))) (J (J (J (V 288) (V 298)) (J (V 301) (V 302))) (J (J (V 307) (V 311)) (J (V 312) (V 313))))))) (V 50)) (V 55)))))) (J (J (J (J (V 29) (J (V 693) (J (V 68) (J (V 770) (V 96))))) (J (J (J (V 713) (J (J (V 20) (V 97)) (J (V 273) (J (J (J (J (V 315) (V 317)) (J (V 318) (V 319))) (J (J (V 320) (V 321)) (J (V 322) (V 325)))) (V 67))))) (J (V 139) (V 717))) (J (J (V 736) (V 69)) (V 17)))) (J (J (V 11) (J (J (J (V 269) (V 748)) (V 72)) (J (V 712) (J (V 766) (V 61))))) (J (V 33) (J (V 49) (J (V 104) (V 706)))))) (J (J (J (V 89) (J (V 691) (J (J (V 754) (J (V 40) (V 51))) (V 42)))) (J (J (V 692) (J (V 719) (J (J (J (V 94) (V 197)) (J (V 229) (V 257))) (V 38)))) (J (V 686) (J (V 39) (J (V 48) (V 718)))))) (J (J (J (J (J (V 732) (V 757)) (V 708)) (J (J (V 764) (V 776)) (J (J (V 137) (V 241)) (J (V 297) (J (V 282) (V 75)))))) (V 8)) (V 6)))))))
def n58g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(0,0),(6,6),(7,7),(5,5),(12,12),(53,53)]) (IL [(0,6),(4,4),(6,0),(0,7),(10,10),(0,78)])) (IB 6 (IL [(70,0),(78,0),(36,36),(0,70),(7,0),(8,16)]) (IL [(34,34),(3,3),(7,6),(87,87),(6,7),(34,53)]))) (IB 12 (IB 6 (IL [(70,70),(14,14),(2,2),(54,54),(16,16),(0,13)]) (IL [(8,8),(19,19),(21,21),(53,34),(7,48),(12,10)])) (IB 6 (IL [(12,3),(71,71),(10,12),(16,8),(10,3),(13,0)]) (IL [(7,49),(36,12),(12,36),(48,7),(10,34),(7,53)])))) (IB 24 (IB 12 (IB 6 (IL [(53,10),(4,3),(3,4),(10,8),(70,7),(7,14)]) (IL [(87,14),(13,7),(3,10),(3,12),(7,13),(13,13)])) (IB 6 (IL [(53,7),(70,6),(11,11),(0x87,0x87),(7,22),(42,42)]) (IL [(11,7),(5,12),(54,11),(2,0),(10,11),(12,23)]))) (IB 12 (IB 6 (IL [(0,2),(49,7),(21,53),(8,36),(11,54),(6,70)]) (IL [(7,11),(0,21),(22,22),(7,21),(36,8),(12,4)])) (IB 6 (IL [(16,36),(10,53),(14,0),(53,8),(4,1),(14,7)]) (IL [(36,5),(4,36),(1,4),(78,78),(53,9),(53,21)])))))
def n58d3:=F Wd 474 ((U 512 56 [0x61927dcc32450036]).take 7)
def n58x3:=(B n58d3)
def n58d4:=F Wd 474 ((U 512 56 [0x40f6bb377a5befb7d9c352df5dbece1bbbd2c0dddea80ed763bdd2bbd5db9dbe95de96b53c76b99868aa4fb7ccc345523dbbbd2df7dcd961bbb86bbbd50036,0x3ad86bbd5e03dae95de96d0]).take 66)
def n58x4:=(B n58d4)
def n58d5_0:=F Wd 474 (Y n58w 490 512 [0x498fd244d43a34ef1bf7b5801d2ca21a44f7d5801d905e26fb374c77d17bc60b44c7f81920e02b13bd36219ec9b7d41ecebc58f785fb23de9b5a41ef593ae088,0x1bd7b5eb7311ef5965cefbd72c71fd0fde241c3af37deba63bef5d289513b26c87113bd36219e8cfecebc58f7a6d6907b26d6307b26d5f07a2a6e58e3353a616,0x33dfa63d0477f4dd31f0e69e2ba616269deb7c8f7a496b07c3e9ff783f8196dd2597d9fd32c4d439efd2ca23bc4f81dbd21dd071f86123ac8169d03ac8b51357,0x8fce0647bd254c703a4b2e7bd254a42c4c7e70380c1c7e75bfb6e33fde687e17091a1f0381920e277011a5703a48f7a4a98ef9d32c818])
def n58d5_1:=F Wd 474 ((U 512 56 [0xee74b99779f455a1dae9732ef428ab33b57dbbd2e2adc5c76ba586bbd2e2ab5ed7679977a5c5569dae65de85156e29fb5d2d961ab1155176ba5ccbbd0a2a98,0xd277bb192bbd2fb9cfe65de85dcec696ef3e8af6fb1a5ef76349dee9e17bdd8c1dde9714edf3301dee7df6ef4b89f6f9977a1455badced753a5dee973eef4b,0x7679977a5c55f7daecf330d4b8abebb5d9e661bbbd2e6606ef157af6b9986bbd7fb9d8d961bbbd8eff4b0d77abf739977abd57b9d8]).take 159)
def n58d5:=(n58d5_0 ++ n58d5_1)
def n58x5:=(I 64 (B n58d5_0) (B n58d5_1))
def n58d6_0:=F Wd 474 (Y n58w 490 512 [0x9e8cd59d36663d9d36c383d9d36ba83d9d369483d9d370b1ef4d950cf675914e0f675913e0f675912a01113bd64eb9ec9b2a301a2764d95180513b26ca8c008,0x67bc2c1d3fde07647bd3654b85e26f8ef4fef8e88bd91df466ecc77d9378c1689d9d3640e89d93654697e76fd10a074ff6706fece90ffa3356703b23d9d369f,0x107647bd3654c7b01d9631ef4d9528f606d580eca586b13de1bd86e074d90d22740e9b211c4e8cd59d3642289de574d91e81d645383d03ac89514bce81d364208,0x68cd59d36ba83bec9bdac9b2c63bec9bdac9b2963d19ab3a6d2907a335674dc2c71909d3644c7bd36543a34c7c6687e400e])
def n58d6_1:=F Wd 474 (Y n58w 490 512 [0x1d3e3a2b5bc2c0075ed675b988efb3ad3e7bd654c77d9d6663d9d65973becebc63deb2a51df675cb12a27675b9888113a866aa90a2a140e9b23d19ab3a6d87146,0x3357b34f8e8ad6f0b001d7b59d6e623beceb331eceb2cb9df675cb14e276003ac89f131fd6f01f83eeac1dfef781d91ef594b1fac81675e7c0ec8162644d5ec,0x17d858381ded7a6dcc47bd365973bef4dcb1f783e160e9fef032daf494b1350e631ce076f483ee335bc801c0ec81698fceb22dc4f703af6b399447b3acb2e598,0xabde9ff7bc6fff60e0dfd83a43fe8c1ade3])
def n58d6_2:=F Wd 474 (Y n58w 490 512 [0xffbc6f9c1bfdc66b78df381d91de326f6bd3654c778c9b458f3a6cb2e778c9f5cef9d3fbc60bde31de3035928ef9d372c4d3b3a43b23cc4ee463a76c3bd36543,0x27b3a493e7a3356749198f674965cf6749631ece929642c4c7e03f1d80fc746703241c4d5ece923d9d252c8189bc64bf20f871abc86fe683c574ffb8cd6f38df,0x1b3836cfa33f7d9c0ecf48dd36477de9ba6969e1d9a7d15d369489e1d9a7d15ab001d367dc0e9b285a77cdadc0e9dacefece937f6b3836d467f670323d9d24db8,0xef7a6ca953a9e33f7d1141ac953a9f07abcd3e8ad3e81dfbecbb44ecf])
def n58d6_3:=F Wd 474 (Y n58w 490 512 [0x1fece0dfd19ab381ded674b28b2f3b04e9b3d9c1bfb381d97af3a9f34fa2bbf7d97689daa78e9f5af05f67d9c0ecf465622c8efbd374d8d37d115fbeeac1d374a,0xf4db0e2787669f456ac0074d9f703a6c97513b3a6c96f13b3a6c96b13b3a6c95b13a335674d92b22753c74fad79368b4ece9b254c4ea90be686f1d03a7fb38df,0x253dc0e9b26dc4ef2ba6c9b3137d15d369f9d4f1d3eb5e7efbab074d9f78ea8df1abd8583a7fbc0ef6bd36e782a69be8ad3e81d36669d9d6e6262c4f0ecd3e8a,0x3b81d36ca3abd9d31383d19ab3a6e1f07b3a6dd107bca8503a7fb3837f466ace076e6])
def n58d6_4:=F Wd 474 (Y n58w 490 512 [0x1cfc13fa3001fd236b7aa153e0af6687e03f1dc246afbfa7c7456af2b5bc07e1bc63f1bec292f0b001dfef0b0477c1edbde98f459ef9b5bc37a074ed7cdd36ca2,0x186e4b81dfe1c7bd85825da276dea9abe6d6f0de81c6fedbd50a9f057b357dfd3e3a2b5bc2c0077fbc2c11df0db5cdc4d5800e90f6a0751236dea82bd1d6f9fd5,0x6a7c30e3dec2c02b4af7011ade160e56ac17e8d6ef82bc30e357b0b9f8])
def n58d6_5:=F Wd 474 ((U 512 56 [0x1d2e66cb034b8ab93b5d2d961ab1dce677f99b2c35deafdcec697bdccd2e77bdd9ea77fa9cfc377bb1d4c2f7bb1dfe667707dee97839982bbd2e2adc]).take 53)
def n58d6:=((n58d6_0 ++ (n58d6_1 ++ n58d6_2)) ++ (n58d6_3 ++ (n58d6_4 ++ n58d6_5)))
def n58x6:=(I 192 (I 64 (B n58d6_0) (I 64 (B n58d6_1) (B n58d6_2))) (I 64 (B n58d6_3) (I 64 (B n58d6_4) (B n58d6_5))))
def n58d7_0:=F Wd 474 (Y n58w 490 512 [0x756703bdace9b7311ece9b26cc1ef4d950cf4642ce9b2a5c0d13a326c809137d6b3a7f7d6a305ec8efa326ecc0289beb5181ac8efa326d3e0189beb59d364008,0x3460bff6703b23be8c9bb31ece9b2a5e5f9d19ab1d18ec13a6c81113a22a7f7d181ac8efa326d3e7a33654c0789ee335bc7bd67d8ec1217950a074ff6706fe8c,0x642c7440ed5190b39df9b2a5e77a7fa22f647a3365660bc4df5a8c9b20b44ea7c9bdacdc2a08f64daee0f64d97ae77c9b2260ac4eb5e6b78f7acfb1d8274fef,0x6ce9b2331ece9b2c63d190b3a6ca586b137d6a326c85f13b9f])
def n58d7_1:=F Wd 474 (Y n58w 490 512 [0x31ce07640b4df467f6703bda8cb79c116e26fa33fbdfde0764ebce8cd59d3643789beb519a7d6b3a6ca8d303a7fb3837f466ace07647b3a6c93e7a326c8cc358,0x13bc64ded674ea8c17b2c63bc64ded4606b2251ece9b296269d8274d91e627bc6fb0b1d183a7fbc1bfb0a3c0ec8f7a6cb18f7a6ca58ef19abd244d439d8ed61,0x614609a78c15ade37c7bd678c7609d3fbc66ace0dfbc60bff63a3381decf197048da8c97e411de326d3e7a326ca98ef1937663bc64daee0f464d922c7a324bd7,0xef1f4623e840c1e2d7])
def n58d7_2:=F Wd 474 (Y n58w 490 512 [0xce9b3ef5aaacfacaf63b048503a7fb3837f466ace077b59d36e7823de9b2a6969ef467fbc7614674921627460b92122753c64920a27d588ea78c9d9e3275f226,0x66dc10477d1937b5e9b2a6c69d193649e89d9d3649d89be8c9b3de9b2a54ea78e9f45af3f7d1153b3e8c0d67aa8c0d644a9d19ab3a6c933137d19fbec1f46160,0x353e0fa326cf63a33a7fa3037f460bd91e8cb26247af3b3a6c94713a9e3a7d6bcfdf460afdf61609d3b3e8c17b3ef5aaacfb1d824281d3fd5460bff6703bdace,0x3464d92a227466b7ad63a33a6cb2f3])
def n58d7_3:=F Wd 474 (Y n58w 490 512 [0x19d4f1d3e8b5e4dd9a7614674db36274609fbec1f461609d367de8cd6f64281d364669d8519d367a326d5f5dc4e8c9b25bc4e8c9b255c4df464d9eaa326c916,0x4606b8541e8cb8242be7a33563a33a6dcc53dece9b26dc4ea78c9b6d44ea78cfdf460afdf61609d367dec8503a6c93f37d19367aab3e8cd5e9b2a69d19364cf8,0x33a7f1b6f47547451aa304fc7e1bc63f1d51bec07e31fad5567d185cfc2e8a21609ab0a2077f466ace77c1ed6706fec746703d7f6bd31d8b3ef467fbd9d2ca3d,0x1a305e811b5851])
def n58d7_4:=F Wd 474 (Y n58w 490 512 [0x335bc7609cefcedbd19fef671bfb54f19fd19effefad460aff78ea8df6174510b04d503bfb39df0db51827f609d21ed6146751236a9e3aa3b18d3eb516bc17b2,0x186f9f85559f63b9f82173910b066e2172310b8e89adef9b56147dfd3e3b07d6a22b5795ade1bc6fb0dc61497858e8c10be603bf7d6a334fad675da3fdc61460,0x77aa153e1871e1d6ddf1abd86f54753e357a307d6ad7])
def n58d7_5:=F Wd 474 ((U 512 56 [0xea743bfd9f073f99b2ef74bc3ccd96c3bdd4e96cb5fdee66cb39dee66cb2bdee66cb23dee66cb1d86eef4bc3ccd961b05ddea74b6586c0f7799a5bbd2e2adc,0x399b2c34560900ed74b99b2c352e2afced74b99b2c352e2ae4ed7336586ac773b1d4eff53a3df]).take 90)
def n58d7:=((n58d7_0 ++ (n58d7_1 ++ n58d7_2)) ++ (n58d7_3 ++ (n58d7_4 ++ n58d7_5)))
def n58x7:=(I 192 (I 64 (B n58d7_0) (I 64 (B n58d7_1) (B n58d7_2))) (I 64 (B n58d7_3) (I 64 (B n58d7_4) (B n58d7_5))))
def n58d8_0:=F Wd 474 (Y n58w 490 512 [0x258c7a326ca5f03c4e8cd58e8ce9b23d193652f9e8c9b203c01a27464d90162755193647a326c89807137d6a326c8f464d94be0289beb5193647a326c80f0018,0x193641789d51bec9fec9d7ec8f64d93620f64d9131ec9b233c05626fa30b9f9ab3a7fa305ec8f464d9598f464d912a5f9be8cd51027fa303591e8c9b24f9e8c9b,0x2fa3356147a7fa303591e8c9b2c63d19244d439d8e8ce9b233c4e8c17b22e44e8cfe8c17b22dc4e8cb275e7466ac74674d90d627464d90c22763a33a6ca979d1,0x6c74674ff4606fe8c17bda8cb8246d464dabe47a326c93e7a326cacc7a326f6a326c9770719364a583d193658c7a326c8944d3])
def n58d8_1:=F Wd 474 (Y n58w 490 512 [0x12a6c69d193654a9d193649b89be8c9b3d559f461473f27fa303591e8c9b2c6254e8cd58e8ce9b2969beb5193648289d1936af9eaa3276a3275fd9f1be8c9b226,0xe7e4d959a763a33a6c8cd3a326d7713a326c9169d55a8c9b2f5e750c9b252c4e8c9b251c4df464d9eaacfa3354601ab3a7fa305ffa3275fbda8c9b70411e8c9b,0x9e8c9b57cf464dbf20f464db9a0f464db920f464db820a75519364da89be8c9b3d8e8ce9b26c44df464d9eaa3354601ab3a6c93f3a326ca9a6fa326cf551851,0x1a326751b5193368da8c99846d464ca636a326511b5193258da8c99246d464c7636a3262f1b5193168b3d19370a83d197048])
def n58d8_2:=F Wd 474 (Y n58w 490 512 [0x1b1d1d1442c74609ab0a2077f466ac74673bf3b551be8cfe8c03fb3836dd788ea8df475473f05f6a33fb0a3381ecfa33563a33a7fa3037f460bebfb51933b8b2,0x18fa311f4223e7447cd8b0bbe81d3eb516bea8eba34fb1ddf40e7f5448daa24bea8c13fa33dffdf5a8c15fd19cafdf4614497807fbc7546fb0deb5559f46173f0,0xd1936afce8c98b41ea7c378fab11f562b54f])
def n58d8:=(n58d8_0 ++ (n58d8_1 ++ n58d8_2))
def n58x8:=(I 64 (B n58d8_0) (I 64 (B n58d8_1) (B n58d8_2)))
def n58d9:=F Wd 474 (Y n58w 490 512 [0x193afd94e8c9b26c44e8c9b24fce8c9b2b34e8c9b252c4e8c9b2c69d193644a9d193644d3a326ca873a326c8cf13b26c82b13a326ca5f9d193640789d19364038,0x6a8df475473f3fa300fec28ce9da8c0db5182fb51])
def n58x9:=(B n58d9)
def n58d10:=F Wd 474 ((U 512 56 [0x399b2c352e2adc]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58L : Lo n58R n58T 11:=by
  have f3:=S n58cfg (nx:=B []) (nl:=0) (Z n58T 2) rfl rfl
  have q3 : L n58T 3 n58d3:=(f3 n58d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n58d3.length:=by decide +kernel
  have f4:=S n58cfg (nx:=n58x3) q3 e3 rfl
  have q4 : L n58T 4 n58d4:=(f4 n58d4 (U 512 56 [0x16eddabd5aaf56]) (by decide +kernel))
  have e4 : 14 = n58d4.length:=by decide +kernel
  have f5:=S n58cfg (nx:=n58x4) q4 e4 rfl
  have q5 : L n58T 5 n58d5:=(A (f5 n58d5_0 (U 512 56 [0x2391db847ad8d5bd5d53d706b5b293600e5948a448446034f5df3c9e1188d3c77b70a4462114ab157ad55ab357ac5586a06000180c06030000007233c1e32b,0x3bddf639591a5763783d1e0f477948a4522958ac4e06c586c15faf2dca55d23360a55c]) (by decide +kernel)) (f5 n58d5_1 (U 512 56 [0xb0d82bf5e780008cf0038008d5dae2900e912391dbe47233780edfb156c6a06]) (by decide +kernel)))
  have e5 : 94 = n58d5.length:=by decide +kernel
  have f6:=S n58cfg (nx:=n58x5) q5 e5 rfl
  have q6 : L n58T 6 n58d6:=(A (A (f6 n58d6_0 (G 682 n58g (Y n58j 342 1024 [0x459dd5dd33b9a3774f8ce57755ed6d56d93649ef405ffbd2adb26f31cc666abeab7aad6ab3a4d827f8ab1a48f7feac6924b1a35d18b0b59ccbae993d3ddd6ed,0x17ace2d9db6db6cf1ff22f9be607f7958f402c5b03f80900161d8f8320700e977d5c8f1ac1b1b6dd951d5fd8d60d968e38d5fd2b012a471d978307a84700cf54,0x3ce66b36ad9ab2eadbab5eacdbf2c9ab2ea2b26831b47f79f3b9cf6ba9a4902f5929ef2ba8a029d1574e4f2c82416b84990db0ec91be079b980f10703598c0,0x40ad5a0167d])) (by decide +kernel)) (A (f6 n58d6_1 (G 682 n58g (Y n58j 342 1024 [0x5877919028f6836ae65bf51438f6b86c731dca3b2c71c6b7eb39acc6b6b86a28d2dfb1b528ecb1c71b6b86b2da6f91fd67dfde0670dc0fde06405a779ad1b79,0x6c6523163fbc7571f6357ab8b4b29ec65a2303eaf2ca71f2c616c65c2e170b85c21459d122b158ac0525e3642d7052b120a4d86a35b24c827214524246f22f9,0x4ad2b3d9d72e20c1060b4168969696b3cb59d73d1fbd47f0b85e3f8ffaadbfcb3641b168d759fee2bfc84ced33b35da9cf2d8ec708907ae7a6b3c72c65db63b1,0x29e2d8cb85c2e146dae96331ff20dc42527a4f4ba6b76715f8a6ef3902c6b9729cc796663ae3a418211223111888c0fb38fb38fab8fab8af51215a45614f8ce8,0x3fb6d8750ebf8a4d86a37fc87b2098101489091bc8be5b6f08d06bb9b31673598d6db965b64a731e59972d88c4488c588b0fab8fab9aae3ec6af5763d4f8ce8,0x37fa5d458ad22eaf2a7bcaeac27814855e36428b5cfcad224c82b158adc27cecc046b3ec595dcc1f49f1c718b3bca3dedb6f7df390dbdef7ff83db61d43a875,0x498a775c5ff6b9115f5c5fb7eedabd82d884d5eaffc9af9a8cd7a2c0e974b977fafbf1cba53f8fe3de7c7ae573c75eb4ac56f1e5a5b7ad5cb939808bafb5cb,0x3fde322426c2fdb78cbd3db690beeaf9a8aa557cdf45f2bfeafbac06fdef9be6f9be6261b555f2b26b01b09ed7ed54be6ab412824101104a09412825154a980d,0x49b135f0240cae317d1105a0c9232033d93617fd])) (by decide +kernel)) (f6 n58d6_2 (U 512 56 [0x1b0a06a36138d44e6b1409c4e271382010281382057851aa5c6b972e0d88b7c1ae146b9a030000c35030d40c06030180c06048186a06030c00e47236006a07,0x5b8388c3a233840f0377919e4fa0380092ac15a908af01b919f4f0006b9e0a27791afefa038035aacbf2935845c280f0a4700138046343808077d230d46a28,0x2110ab84cc7bc5de3a1e9331e50278e8458ac491b0f881a8d4502b140d44e2b138d44e27358a04e271a8d450351391b0184233140e4e3c21e08df038c14b83,0xca3731a4cc7372b84c6e5c9b8dc78b72793c9e3708c466e4adb9909e644858c6e62c997123108a44cc71087adc6e11084dc2391e793c9e3708c422391c8442,0x30180c5226131e2f10312c0c06220188806030187406030188e42210180c4c970186406221088406290180c4cca9100c440311c0c472110b2424c964f2806,0xc211f67b2d8e0c2a15d801c0e0703ea40e06038c00d44035100c06030180c060311c160b031440c06030180c06c98180c516fb7ca251031480c0678d140c06,0x9c00c91180c062b81c6b9fc3e7ace150a8390e8743dcc0c635f8197f73036750ec54391cc60631e789c30]) (by decide +kernel)))) (A (f6 n58d6_3 (G 682 n58g (Y n58j 342 1024 [0x5f97904da60759ad81226d7e48f4a012121e2c9ec974df7af7a5d363639a82c7335facfebbf0aeea9ff6774ccbe90a3f04dadfa3d5ab669c0828198feb91e3,0x2c2eb3fb0c609e3f99e8f1a3b29ac3dfb2f33fb023e8bcc46b0f7ecf6b2f67533d64719033bb1c6569471d95b979b960bcf1dd3698372936677800cdee4609,0x100bdeb4db26ab60345ad0e93fb99b479824474cf6d7ef23a42ebad1807b68c03daebad197a29b3faaf6c7db5c359dd])) (by decide +kernel)) (A (f6 n58d6_4 (G 682 n58g (Y n58j 342 1024 [0xd7227a8ad22b572259db5df5b5cb06ae5cba36c92c55fd9e88828080c36b0583dcf72db73fa6934036b0eb07f6db00bdeb4bbfaf42c5b0307b891319fd00c824,0x817ebc69585145149c490f9640a05f8a28a425a44ffc802c8145149e4471c71c765c86ef3f8a484990d3e92709b02915a53a0514562f624a24490f957276e63b,0x5bb12457f64d95ab8d3eb75c89109abcac5690a9e9e3a0bf49e982d1f8b1ae76bb69063842814978d5e7653a05158dd892891243c9384565e74acc66c4c8145,0xd722193d3d305a3f1635db4831902bdf8a2844a9ff90f640a293fc91bc8246f20c4d064dae5cb9746dd8bdedb6f640aae31d1f66545cec830b9b58365235d1ae,0x4912262b4881262b5a2d6d723c6dd951def17e3bfc04d7ca07e2b13ad0eca6bf65a453026be98091f1dc96ed92a646401014891bc86c91b246f22fa163dfdef,0x2cabce92262b9af])) (by decide +kernel)) (f6 n58d6_5 (U 512 56 [0x380000426c0f484216fea90e876fb85bfa76fe980e070381c8edb23a1c8c000381c0e877981d0e871801c0e0779e8c0edf1801c0c0743a1c0000000000e46,0x2b95c54212b95cae571a95f2e572b95cae57130d4ae572ba45224ad69087a466c01d22e503eac00002311b04422391c84426c109b84ad6360843d256b80000]) (by decide +kernel)))))
  have e6 : 333 = n58d6.length:=by decide +kernel
  have f7:=S n58cfg (nx:=n58x6) q6 e6 rfl
  have q7 : L n58T 7 n58d7:=(A (A (f7 n58d7_0 (G 682 n58g (Y n58j 342 1024 [0x29f1f33101a34f5d1c62c2c5d6b323d8f24b3cb0bcf98b6796b0cf15513fb9979dccb49acd19d4956d94c134bee099af927a3c765d4a6a5b53e38e31616cb86,0x7817ad5ef554989251db5fc73444e1b67b6bfb7fb1b6e7b4e75a3ade39b675255f6503d2fb1182b13d1e3b2ea5352db28e25d1c711a38e31616c0c8a180880ba,0x196347bfa4f8d59d4f8ecb62ba64d4f8e38c585ace69334c8f286b51c95b1e5ce50a280605a02d96402428a2c4c0a4d814124e6ec89c858a428e766e05f3473b,0xc85002bd090ae2b0451604a9812893f64ac963469eacea7c71c765b15d827c71c62c2d67349da677300ee5bfa548e38d3ec6caba34f8e3161620349ba66e4f2,0x5b5cb91d1e36c9225d486ae8e3b1a049f8ae4798c608aa153dab1b4232ec19c128e1e8fda12a668d3e38ecb486e06893e38e3161692b4d2869a84a84015822c0,0x9e2b26e8b1e99b545db7fb36adeacfa78a3476ffb00ef5c996b96b3a196b39b0a7c491e9696542e96b6b2b516d6339a4865a6bd6bb5c68fae1d66dbfd66d98,0x1dbedbcd9e39b6cb5a75bd9798ecbd96ad6acbaaeeecbcc4f1d97b2cf158b55fd58755ed5835b562d5bfc5fecb4f6e3b96c55ec346cb8d663fecae6ad1b2566d,0x1301508ba2ea52c68d3e353a7c765b15d326a79f2ba38f5238e31616b3991435308e05eb5b5d81b65ecb9398c9d96734cc74d97a49d3b3d9c36cf6d2dbfd8db73,0x4979e4a4bcf25d8dad3d1f6d67426da5ace6cdae5c8e8f1b64912e8e90d5d1c71c7634e5917d723cc165d87e8fea8c16bda119760cc2ce08f819751fad97542,0x34de8fc7d52a54a9eee51e536f88122f7e47bd10279577239554c211a68bd4deb75bebb9e7f73cfb72b556edeaaddf48abe7a228145badd6e65eb73dcf252525,0x1fc795caa72b8a8c95f954d395c5a4546231a45a45a20688296a0a969154aa0912082206517a21e69e69e69e69e6517a9143c8bd4dea4bd25c81e2ed3c5d17a9,0x17a4f1c9f1f3e66fa4a478e3ddcbd4fb3cfb75bbb957dca2f22f2ab76f556a896dc4a4a4a4bcf2525484854a818f7fe3f88b48b4cb95ca861ea0c7bff11c8e51,0x31d5847f14fe05e23f25925632e572b943a14677c5bf1c77dba145389e74228eab44972d5c356dd5bb7038f43b3219c3a545c755054f5bf53c7431dcafeb33e2,0x5161162c45b811e187a9973d5d763b96c400062823f8d04f464528ee5b1272268fe3f88e863c3b99130c6ecd1efe8c8b08b1622d622d0c3d4ceeef1ddddd8c75,0x7f940e6e06db7bf5e347ab578c940aad980cbdd82cbde06eacce9b8c7bef2f7ca206b40163ebce8f147584060e7b369c0b9e87e03d4cbb68c51d1eecd1ae9a6,0x64c1eb4f7034f9ec3c984d6177f65ee0643ca465a660b63e6c9d18ec981d617651c0c9e3186bb99dce183393e347bfae354d61d1c7f58eb0e1973d])) (by decide +kernel)) (A (f7 n58d7_1 (G 682 n58g (Y n58j 342 1024 [0x121fb7206d7aaf56db61b4adfcb197372cc3ea9ff53ff79965d6b9fb03aba5057edd56db61dc0f7fc8243f1f676f6bf6bffc860f7f69ee0683ca078f81e6e74,0x5ba0d054ffa9ff6fedb965d7e7ff60b574a0afdb2edb7a8db0ee82ba4121f8fb3b61c3b72c65cdb72cc46ff77fa9e5975613571f3280405fca36053a207bfe41,0xc824d736336e050950fd822c0bcc9b61b6541820183281fc09407bd834284024c806244000018342050608af43fa128141ef80c160d0a10285080de14ff9632e,0xb673c2a539f9cd77dfa9250e84efdefd99d55b7f64768580fbb678fd98d5637f6db6d8ad66b589d6db6435b63b596d633594d9465b8bf6cbb6d8a9499e499ae,0x5828fedb6da3fa3fca22dc5fc0fcbff01b152933c9335d288fed7f28efeabefec9ed0bb9cc3396bdfdb6db62f59bdfd92d6db63f597d637595d36bbf14a3c72e,0x1d488c4463507d5c7d5cd571e6d41e287faac6af5763d4f8d5919785c2d4f559623e3c2e1709aedb6db5dae6d77e235f7b6bf297f67b52ff3f39df8daff3c71e,0xab3ad8ea9d8f118f118f118f114e3dafd1ed668f6bb47c41ec71e298e298e298e298e2a20a882878a1ea7335ba66af54fead46cb5b0df56a31f52231118b116,0x205f814809a0261abb8dddde3020202e6040404668d67b3e46464640f1ed7ea9c790bc485e25a0b44b4b4b59e5acea71e3c7ef51fc2e10f1fcc7f73b9e3f8ea7,0x377d795023011bb9dcbbe77777c2bb35d9808d76b971b81b771d5946a82df78fef1b43e368799dccee68b13e5238f50f98e316167733b9809dc09a0268c04046,0x7d49ff78feea9ea4fab8f8fd56357abb0f8fa9aad4f9670b4f9bcb14c4b44607d5e59c4d1f2d0404602364645dddabd30af4c42c858b96b96b96d2e5b48a15bb,0x4ba963387a6bcb5cbbfd7dca2ec8945c3d1432fe9515230235dc6a74ffb347f75416fbc6eeef1900f8ddddcf94f9670f63bcb1ee2e8a5fd49abd15c2bbd48965,0xa2af544d50a2b0a7c5c1d2b4a58ce169f25d6a5e5cb6a29fd579152cc4462b95c96ab8f968df1fcadfd59158cd9f32cc1020c0fb3cb4b6d78f96b3bb99dcdc2,0x17184c25177bdbaef4768480440395a0152bd157abdc7d2601100e4e8045c6d56e46ab57abe2268abd175f49a2af455e8abd157a24d51345513449a24d126893,0x5eb28a4de93c28ae36b02ab72f64082f29d5d90a28b130293605572562d945262c5216dce4e92f3e124b09e7aa2525b742612df0984c26130984a2ef77a24b09,0x22ad7ca2485892882fa89de32bc4743a1753b145bd8a2faec4bef225640a3a7715d1d2e855af02901485026ff8a49912bb02abec1795d828a28b65b2cb08ac,0xe178caf12e2a322485464416944ef195e32ae49d0d944ae4a24492be4e3e93609c46251185af60588c446255cabb9fb5c955dced16af57b2abd88978caf15af,0x114124082fdd5a7eb95ca6dbb4eed3b1d6123f4e9ea43a3a2927df3f2ec950654191390b125726c1388c4953b60bb02fde5f3f57ecf9f955dd3d168341b2abd8,0x498026c13895b0e4e8041282402b008aa044411cbd57bd55aa895a3f893012a14002b0001154aeebada88202138fd3de0c88e96ca3f4e76b91aac9b04e41c8,0x3f75d02aae57289cf43de0c88ea6831ef9e8743498026c13886861cad017cdf201b733411d6d048a5ad47f1260254259faa126db040462764eb6c921227a1cfd,0xbb5a97cf77bbf9ff73fe4bf9c55fd394b7177f5ff3bfefe7a5fda38b3f73ddadf29ca8367cc654ecf271b5d9d45ebd78349a328e064f132319e989bb1bfb743b,0x24aee6a592a5bb7aef7792fc4bf25fce3397877e4b7177f5ff3bfef254bfb4717e5fc4a5ddcd78351268a338190e64634d33b7a423435a408a188080ce36e4b,0x16b9287cf0e121f5ff37fdf092c7e1e7c142dc8214b4e92e1200e17177f7cbfc0f373ac33d57d69fd5177eceeeecefd9dfb3be9e88e8d47d74b5d6e2d727e1f71,0x7ef9cb79292864a192bc1af0ea2dcc6031e6e5ebf9d3d6e858dedc1db83e787cf0d53bfa1b8a680faffbe72df6e0f9e1f3edd092584f3c3bf09bf090e121c243,0xdf84c2493dc309852d2db906cc8157d4bfd5177eb77e85f446d5a8fae8efd1eddd1de5ed51b57147ea8e88e84aac94955b70c94943250c9430871561a680faf,0x4810a836210310203ece4086d7ed79021ebcb3c9aaf508bf0844f5c837337289edc74fe8f452dcc9eefc26fc249613cf8492c279f0984b5c9496ddd7dfa4f709,0xbb7adedc9a13475e8b7e7a259967cf6aa1d6b9f6e33db9a2b15a59e3d21ebcb44639088af9660830e3e905790211086292cf16c421f77c7f2b7eb5f22b4a2ed4,0x2c72110810265e4259820c1720af2042210c5259e5d8843ef2bff4ff4653945da84283568240c4080fb390201c390216e858dd2d2edf4c73d8e7b7e7db9342a,0x621345c8da1dca5ada3fa7e878676ce092579752d2cb43714f7dc92f724a4a4adc9534041292bb5add34268ebe9b725a759d664a4a4a4adde2525782259e6d08,0xf3d5aab73b3aaf7aab77a455f3d10404a142dd6e33db9a3137ecfbcdb67de4d62ac34189ab0d11a7f012b17bf42c79752dbf3d592c27e77355fdeef4ca2f6693,0x3566221a1872b6ad7cdf356ab0d156b3eef6bd9a3455bef2a19fa9508ead331fd4cead56ab55aadcf7a758ad7b379e4b6e858f16dbe98e7b0e4ef3d04a09b72b,0xf3c3e786e36ade28bcf929d49e7eb0de0f9ef7d09fbef0fd2cb712955f5e13f29e9cbf19ef9b273d3bf427efbfdf529ed9a0f56aaab189b3ef3ed5aad67de3d,0x131356ab55bef1a3eab189ab55aad67dc6d7ef18b56999e5cceadaead5625564a4aadbedf6df12864a19286e36bf78c9497586f064af5ba1637b76df6df73c3,0xa356a6626ad56b3ef46989])) (by decide +kernel)) (f7 n58d7_2 (Y n58h 342 1024 [0x174c98d9331ddda70f47ae7528d94c7a4c771cbaf317a63e3af96c5f38e3d1e8f47a3da8f6a3d5f23d1e8f6a3da8f57cff23d1e8f6b0c5f351ed47a3d1ed47a3d,0x5d8f8f31b2663b9cee71b398fc98e73b9ce0f47a3d6c1ee3e3e38f57caf96c5f38eeed0f47a3d1e8f5b07b8e3d5f351ed47b5862f9860f5c3d1eb9cd8ec7c7c7,0x11808229210f9273e6392644c8990899089e474e3943a67ca68cf23a52993c724fc3c4e9f87933e534d34d34e1d34d19a6449124491244d3490899134a69226e,0x482247d6845f8a0cc100649012024023040411820820808480848049c6f46f46511111738c088886460117fa8432229198331fda10cbed422fd55068fcd10460,0x8888c054222300d5e88888de888864601180285ffaa7b4f44445f7a117eeb81272c1606f49c9c8241bd20938de9251803305e9201121033008bf9419bd2727bd,0x1fff6209af8fff73dfc7ff688fabe41afffffff47a3e45a902bf8bf739c2e711c2e7385c2e74ae1739c222974c73919e74c98e9833068e752ae2771609e824e4,0x1bffffffbff45a02c1944bfff03e72afffbfffff47a3c7c2db035fb4f5fffb5957fff68f40582ebeb3ffff81f35d7c7f57ffffffe8f478fdc2fd887b1ff1f57ac,0xfb107d5ddc2ed0fb5dd1954555f643ed77faefb5dddddf6b276dcac2db055f7ed655fffffffda3d0160dafacffe07cfd5f802fffffffd1e8f1f25e16f69ef,0x79ff3fffb1e07e45a1fffff47c2ef9fbeb4811fd22542e12a6fc1eda6ea43a85b215f083be3eee0c90aa176f75220308d37fe41a4f9f8fc8149c2eeeeeeee0aa,0x7e9b868428c842a8c83e991a1183aa8c7628ca319da82e9d9a84a9cbaa31d77d816b7d88469b235699826a10264996b5d813369506d7d8328601657d811b1f1f,0x15ad374fa52ffff9fd294fa39c6ff8ffffff9e8f8cc6721db7eff9fffda20ea7edf1f0afffffffd1e8f4fc7cd4318c6a328cfaec7da339c5cc631a8631a06d326,0x6da14ab6c7a739ca739ce72f72bcb6e73811a06350d0fb09d7386318d51518c6acd64288c274142fdfa142bb550a5441442b2d59acac15d872e49926565a14a,0x1342b526499e7183af856bf9ff3f67abffc2fde45e47a11ffcf9fc209c2f504fe09c2d50ffe7cfd09ecd0869da6877f2df17ffcf9fa20b813b4ed3be739cc7c7,0x1f3466b309a2f3193f4c6e1b8631897a440724210845e2711421a8274600b40f028bf11ffe7cfd1e8408a69c218a84217a7620ec058422c1cdebd05b74d3de10,0x3fff81e91fe3fabff1fffff8bffffffd1e8f1f8e3fd0a5f1c71fac86682ac71c0c6ff8e19aff0a3ff8d11fc7fffffffff1fc7f1fc7ed6fd5beb69ca1b86a19c6,0x1b64abe1577c7ddfd215563e7e3fe3f2052630bbb8eeeee5082bbbbed617643ed1ddc7daeeeeeeefb593b12b876807e03f0b6c257dfffd2bfffb47a02c375e03f,0x3fff22d0fffffffffa3c060348f67b3c39546519162a478bf7ebb750ed3ae80eced680c06d8434ce99264996b6177cfdf6a408fef1f912861710537e0f90e9b0,0x9a1fa0a1ea24674d085190fd0413274230f50415194633f50dd3b9510569f4eebb485adfdf9b235699866b4ce998574ce99264996b7d811b1f1fe7fcfffec781,0x1bdfe3fe7fff6883b1fb7c7c2bff1fffff5fffffffd1e8f4fc7f9ce71b220ab66cb6876a9ce729ce739caf248ae5b739c350c12db50f57d872b9c318c631a47a,0x1f8e3fb11b8bd65a32d85be35968b12b35a1973f7eb5ad6b5a9a1adfb3d9fec46e2f6a70e9b7d0d6a12d6b69ca1b86fab7d6d0d4379ace6b334dc370c6327e996,0x131cff4c6370ddbb3566b43310d35ad6b5b7a23a6b53435b6237e23f17b79c3f36fa1ad440d58331157d7353788ff984dfcd688abefd8cb95965965968e2c596,0x36237e23ffcf9fa2081022ec36b513d7d89a84de23fe61339cd6cc5a635dda771ce771ce5b8de7f3339ce7386735bf56fad370c67769dc7397318c6718c658cd,0x1347402807d763ed00e71c68cce379a334661379be9b86e18c6a0115d4554ded4514fbd4494229d008a6a803b140280341512d3bd51653995401d8f60453ff58d,0x2d6acb35bbefbefee76ff1b8d7b8ef17eff53f77ffdf7e466]) (by decide +kernel)))) (A (f7 n58d7_3 (G 682 n58g (Y n58j 342 1024 [0x1793f9f337c5ef6c73d0c7ce47d5042a6bb5ded77cd1f54bfb1da97f9f9cef9be6bfcf1c7a3edcc5dbc4f12dc95e278977f62fd3d5aedf49cef1fc7718bf5ed66,0x1a74fb4fb4fa7d3dff9e0e1faf978f97a60a92082200ef997f97a105e91c4b84074aaaeb9f30ceb5d3ce5aef469b1f639047fe79f9787d1f8fbab6be68feb3f,0x2c99d982a608ce6782826516a9046a185d10868bbd4bcd5f917c5f828fdecbb45da1e5eaf4c2ef6d1034dc79013449a2aff1b97e20ce5da66965e65e675a1689,0x642bc28aad98f34517194200af77bca050802bdc58028a2c0953025141a45aa0a8678b2f4b5796b16d4152d5edaabb43eaea951345a26d224d1268938245945a,0x55ab56cbc76caa85f62293b3e3f8ea9b96db6d1e9d37a4f989cb16ff90b9723a3c649299d2e85b574718b6b0b3b477e7587bf8c75a14b3b477e3586e30d8575a,0x3fe0f7ef7f7f8fefb71fbbfda6c7ff576feff69b6ff90006d101f81bffdf65b699fd97bf7963dfd72e8d1d1e50923ce972e8fe341331eeb31e6b6cb7310d0e8f,0x15517e86e3af41b8addacc5da88743f47fa08ffc7e8b387ed5e5a44ced99eeda6c7d5d52a008fe03f440368808254d19ccffb3fb4cb6d414122d0235ff1fa3fd3,0x73a7a45d9034dac99d8bcadea19d3d9d5033cbbd127eb267624de279d3d1f8f8a28aa951cbfaded619e70de7397314a9f7e3f3c723e1dba1637e7db83e786d7,0x1e2789787648d8635e93d270d939e3f8ee321ec91b7f5bc8bd239216bcc9c44e3ccb2985d3489a6474768b4d1c7fa67835890f58b116e0476e5b97a46d90b4cf,0x15c8e8f1924a2e85b7f8e33a38c59a151dfad61b8b74cba15dd1a90af48595d9c051604b0814200a2c0145145812a606123edcc8fa72d789e2646d6e7896e5b9,0x76d7f2121f87e1f7178325564a4aadb92864a1b5c21c5587af41b8c93b0c6d30e09992759c1b6708868f47ab56ad9c19550bec4445273a23c7f1d52c9bfe42e,0x169364cd73772e23b2ff6a4da7b71e499b39b33d48ef5857b19a3048b1c7f78f3436fb276f393765171cf1c6478ce3341e4bd6aaefde82371eb5aa934e4a3b5f,0x9a980808df8f2af97df31798166ab902683177cbef9797b5f2e65ce79a39e5c3b639e39e38c73c748ef399cd4381f07f63863a47181f399724fdcb99a32e65c,0x2db72c6cafbfb6da3fb6df6fe1d5b884a0ea1d5b6e9fe60d0340d1fc49ad825395c514563c8517ca649dc9a3ea89ec715f154ee65e77327883d4c2d134df20,0xc0270283049c060d0a1015ab56aef2afbcc0a14182af81b6bee75c5b7fb6bff6bfacf3dedfedaff6ef3bda4eb6fb4993b49fe4ffe6d3068dbed9084a89b6e59d,0x12157212d26d3db8eae40c42aeafab9020418fb9062cfebabd422f9ca2e945d0285060d0a102f24ef24e25e685081428406d142050814205060936093804e013,0x993d72e9a9f1c6a79471c6a82df78e5bd359f6bcc43e7c8176390ab90204f9f840855c84b49b4f6e3a0d04c42aeaf20418fb9062ce42b843d7abd5d8e42aeaf,0xcbda28f977451e3e512b95c1eee3a24c8aa052021720bafc5029552416ec51451d3b8beb8e9dc59bf4cee9eba35cf728e3548e38fef1bb98817a98ad28e5cd96,0x3f929cedfd742e945cbacf1fdfd45661b4ad298f661d955162c15c1d2b4a62d983655459a345bcde6456ae570acb5f2ae4ddb5c1625705895c91587cbfa5690f,0x31c7f75416b3ed7c7386ff20c835cfd6bdb15fb720b6dfdc3939298e4a2546b5ffc82b977ddbfbb6b2eff2dfcbbbfb6dcb7add676d8f1e7fafc7b5dbf8ffc790,0x26c8e107d2e5cc4699cf9af2eed4f25f0d6172ec8f5d72e5d673d57a845c95cbb21145cbaed4fce1bd1f066b75c564f5d34c9eba39c765a38f5234f8e38d4f2,0xb9fa3e5a5a5acf2d671e3e0bd1fe3f8fbd47bb99dcf94f0fa54546234ce7cd1811af2cce06c67969e7971be3a2df75416fbd8c6eeef1900f30f32e5cee677,0xd7172e5d66dd21ebc431034488c721115e408106259857c43a40859d759b36cf67143ff24997666d90f97f572e1e8a0f30f30f1ed7e8f1f763c83041878b66cd,0x334ebe3ea7c662d98364b9730fa673e7c87d4b0abcb96d4d46c37d57629f2d7cf48304224462231118882a20a1f671f671f571f571e2bee2887e4933e90910,0x29f571f18f15eab1abd5c58f96db8b1b6e63d9877f6d74b9b2c6fcedbbbfeedc2d73ed8efed6eff76fe6fe41b884a78f66dd7437f5d7f8975bb3c7eafc9268d,0x5b1e3ff1e9d7e3ff1eba3f21f929d1d5cbacf1b71fdfd4f8cd5b261f4ce7cf90fa95e5fa9b2d15c2ce4fa8fa6c462244622597d49ff78e27df507d5c7d5e5ea,0x1feeff53bfbbf906db929e4d9cf575ff53bfe26d6c8186e411602fc0b51b6c09bfb92af3bfe41165c2d284a253720ce1bfacdbfcb180bf02d46e6fdaceff6db02,0x14f6e3f558800120ca4a27e129297ccba30234790d19f31b1d747e471ea46daa2ebffc6dc6dc7280460214b974e3b2c66c0bfaadb65d7ff9db6dfdff76e1eb9f,0xa31aa479321a3e03e518c0a38d3d7471ea462df78da2e8d43f24a049287ce1f8a44f9d4aa2b847cffa990d1ea22c22c0024019128bac459119f29b])) (by decide +kernel)) (A (f7 n58d7_4 (G 682 n58g (Y n58j 342 1024 [0xebd6bd2a8eecc0463e7523548d8ea91197643648e38e3d4e08fef631acb334b2cd9234500970d661cd459322805428d5235bf5522948e38f823fbc6b2cc0431,0x1b1163399e4da7b71c158b40920ca4a27f6772928b974667e43467cc6bbc3467cc728b8925174a2ed67f62d53ecdba0a163793279f6e61bb08b48b4aa1dd6f6e,0x2ea07ce18e1cfce303ffacfbfcedbfcebadb6db793f1edb6ec6fe4a74b574a2e5d678fee2bf249d349250f9eceff68cd1b8529a990d1ea2b615b0ac905644a2e,0x5722d3f9f169d0654cdd4e46e147cf3a2d06832a7f3ff3e1128e78d96327ae64e9f1a9e51c71c71aa0b7de39df4d670e63b49a40239a877ed9cff9ffe1cbcff,0xb6b46ff2dfcf3bfb6dcefadb757fa0ca0a5cd76fe3ff6f9b643f253a7bfd67b5d28b9759e3fbfaa9e14e53d6e12b8b545a72a0ca740ac716f3214cb208084653,0x4cd7e8f1e3c7ddf31e3c83041879767fdec1f2d2d2d6796b38f1f06e8ff1fc7dea3ff90641f9ffcbb65ff6e416dbaa4a9414b98e4a6c94dc65ff90572efbb7f7,0x7f6cf7fc4fadd9fee2a9fe493eed39042e5cbad01a11413504cc721108102727c20408106259857c45a40859d759ff6cf67143ff249ef67cd91b972e37504d41,0xd36f21e2cf7b22479ba7c7d5051455454ee7cee643e4f60679f2db755b6e7adc3f6d74f1b2c66eeffa0ca0a5d41a0b63bfa9ff6e4b6ff6fe41b884a79b680dec,0x5babf72f37a6dc967fd9324b437252525ee5bf734dea6f041292c29adf5eb5e82254c59f76449dcd396b0cf145153d3c2254e5dcd3ee64f107a43e7cdfe13d,0x1dbfd73a36ff6d7fb7e6d264ed27f93fa0f7b2ebadbecc3d1a84d90863e5b6e83d6dba0b681dfdb5d2c66f27f7719d8fe9b6e00dfd756e2129e7da135d4dfe28d,0x1947c11c71aa0b7de3a1765062b9b5cffa5d1ae478e78d3704728b8597cd9df51db5cba3e972edaba347478e5cd8e36c92c57bd5d751e5bddb5816b15b1b6d66,0xe450812bc8a290f72145145814c09004663289d1704874f77fe1ed6519dd3efeb8d523e08e38fe6237739e38d5a13e87dfd72d83b5166b427d0db294a11971d,0x15a768bd80daefb0289d80dc437796cf5ef067e7b9d764d2ecbbb4c0a6027ea9dd17198c1604d8db474ee49a371b3cea44dfa2d081902bd0fdb168406e0306840,0x60fd8f36f37960b6de4126436dedfb6dcee4373d6fe48de436298924c88142840a1419a14288d5f76544eca8074848bccbdb4c0a6050010182c16605014580c1,0xd03b24848bccc3a00053029498cafb0280001428008a759a2f59a18268dda0cd088a1428331b2a2f65428dda01d2122f32fed30298140050010182cc0a0c1,0x190a2b4db26e63d9403a01b963655dcfd48053da02449900c488ab5b92f6582688d912640312203d000235d1658bfed06d8342064409406e05e6f2f783087b,0x1a14e54e84b0a66a43703174f893d1d1d1d1d4e68e64d353629b04eca4e9cac45b811e99ba9c8dc9ebd6d1fb1dcb6332630c06cb17eda143fc8c86ff5ef6e82d,0x1e09c9593982ab992062470cf3b38ce7963292d9031215b2ad9771d126071c6ef67cd87f649d3b0984c895de93c2eb15e38b92375a28b3de8a28e9dc5263ac21c,0x1888a22850667654a6cb00e9090d46ccdb315cc56f4ed2ba0007033678678e784363dd81f639d817637da128e7a1254527b2b8b545484814569f642ccbb2e15cc,0x1bdc8599f654c060f10283049b065009c09407bd82ae63075a0495d31b206244057b04750322577a03d2812d7215edbc24bd8a2cfba28a11280ef0254e54c7584,0x7f26b9b6bf6bef9141b6c57a1fd06dba1fb757f7bdba0f7f063dedb7016fe5db9677f95b5eada6b407f15eb61e84060d0813204a99d9900bc0953260831822c0,0x93fc9401736d7ed37b2ef33b6ff288ff42836df68fdb45b2ede4fe67c029736dd3f936d73afbf93fdb26d9e2db5fccfd1fc036db6de4fe67c029736d93fd713,0x3291aed8d1ae478d1e39c7636ec64d93fd5539bfd31a4e2447acff29c1e3c7f496ff42edd8fa4e65b3572ebba23ce1bfca23fd0fdb6d16dbc9fccf8052e6db,0x2cdeed0b27fd92de20d57f7ff291ca0b9a2feb36c66f367ed93396d320d6892e5a71c4593bfa11b04f5c74c9ebb598e34468d3e38d1e3b116b2ca0c4e2e6d76d,0x598e86a5fc903d23b2d4b2a3368ad92e5d1ea5cd08e8f72ea5d4ad4ecd7b4bdfa4d82714a9ac3d7b4debabba963d35fb59a304c6a8626fec6b3f406c99cf5825,0xb6dd5fdba2f5b6f27f33e014b9b6e9fc9b71129ecda735d6d6e3d36dc11b1d6c0db1c698f1643ff4a6ff43edd8f98acf1336cd00ffd27b46eff436dd8f98acf1,0x9aac626cfd09b72d5aad67e6ddab30343156ab5f37cc59b4e6b0d53ecf3edd4aeb35b4e6f3c96dd0b26cde7db9856c2094128b48b4aadd096abdeaad57fb2e2,0x6c6274ed1ab535b569533b56fc55191])) (by decide +kernel)) (f7 n58d7_5 (Y n58h 342 1024 [0x3dbb21f6bded7b4f55ef6228fda0820edda083b76820ed0410413754087dbb7643ec8687da083b41e67da0ed076ed7b7bdbb4107682aaf53b57a082083b41076,0x1e71fc118f9c1114f3eff22e788f39ce1bf9ce70dc3739c2566352f42635c0c6ab9df74b57deee76ffc4771fd98d7777f7fefdf13c318d19a3852b57b9caa1f6,0x1338d1c6676ff1c7f4a471c76674771c7f7fefdddf23e1a33462de39dbfc631f1e22b4a22223bc6328888a47effd887c44601148a78e1f18044d19a3e39dbfc7c,0xa5c973aaee636719c68cc631a331beccecc6ab9d1b9de635ffdc7fffffffcfff88f318d19bd1ce5694339d4f8e91f1f4a504638e82229a7dffb153c453ca7294,0x1c798e98e6663baae73b8e8f8e338d198dc1bcc2634a611149be98d11bfe8fd149b86354dce38c630984df4dc31a373bddfbb9d6ebf59eb3eb9dff5d334ce67ac,0xa70d5267ca69a69a69a69a6a76a644a6e755ce739ce77b9ce73acb05873b9ba608c9858739dc71638e73aae73bdb2f4c6c98e5d5739dc747c739d5739d6ebc7,0x1e269c2a2a841d80b085ebcb437dcc6854992679c6ba7cb536a6d4c844c844e1d36c3a67ca6c40874a69a644dad6b4896a54ed23534c8d22534e1daeb53a869d,0x3beeb6eb6edddbbeebafba52b2d2a5296b489dd29df75d7de5596948d69374a774a529350918d6d6fdbe5f5a6e18cf6d539ce18cb98c6350c6d399a631cff4c6,0x3bacb6fbb5bbb48b3484df7]) (by decide +kernel)))))
  have e7 : 340 = n58d7.length:=by decide +kernel
  have f8:=S n58cfg (nx:=n58x7) q7 e7 rfl
  have q8 : L n58T 8 n58d8:=(A (f8 n58d8_0 (G 682 n58g (Y n58j 342 1024 [0x1da9fd95ce46694ee7851f1e7e1de7314ca611de7de70cced8077ac5932932d72da5b4b693b73dbeda45edc69b7076b675cb696cb9ecb693b49d91da9426c1eb,0x3b1d5069d81dce738ee3ba9d5c1c77d72917ac5e7179e5cf5c968f7ce5cd59d973f3973e7948bd7f4be77fa5f48bfa5f73756c7691dce91cc9d2394e507c1f88,0x1da5b4b636c6dbed98db0d36c0ed61f5b01a6da5b4b636c6d98d98426c1eb3b677392e73993a143a5cfcee39cbcd5ade7cff1c71d8e1cd8e2b1a7739ca0fc4719,0x9ba8e66e6ae698deb5fc6f9854f8debe37dccc76c7693038c7674748e71cc0f83e1f4bb07d29a98d9447452d29da9e1de1f2ca611de7de71b8ed8dad3e347d66,0x13b60e7607694e36747241d5fde670dcc3f35777e38e3b1c39b1c0e72b7a7283e5ce07d8e0e7533a732738ee3ba9d581c37ad66c35a787155ed373d66ea0d187,0x1fbc3ef8db830810c08604305877f00f80fec344ec9f87f67847e1e20a16e410c94ea4c241ac37a1d17abaef5bd421e0101f0a83fb0f4ed97c3ae9befb5c41843,0x1e0c3a707f3c1d6f6bec6b5ab56ae4eb9325bc96fb43b6b0c93b426be0bc84d909f9fcc987db3587afcd61ebc4ef5f66d4f657b23b49da4ecd97f5f9c1426c33,0x3275c9ec925e4b76eae4d325bb7021f07821b7b7b7b7b7c9921fe76e0dafe7f3f9fcc9d3ea199665d75c1021f04b87c1021f0620f82064f07c93c185bf83e56f,0x118ed2d8db1b6636610884da2db5eb01deb164ca4cb58c75aa36566c6da67b31b48b42213615f5cb6566d27693b23b5284426c5f597d606957ac081a5597a55ab,0xed1c69fffa8e35a36347ffd471acfa68feea82df78dddde358b7432ee23c13e13471d8d8d08d1ae9b636bd69f1a3eb18ecacd6acd8db1b6636610884d9b46b,0x116e047e0f15b3550334f58756bd8ee5b19931815d6ed5b767bd962d5b2e063a990d90da913149a9622a12c9aab69a36d5975933b99dcd827b2754547fd0c56fd,0x160575bf76e06382b353cdbc3e760d8f36f18e0fe74bb46fba70658a8e169d9711f5c2ddab6e8c658c9e48e8f2c99f04b0dffa346b369b862630b1ed9658a8b1,0x1da67b31b174221368b597d7c6b966b37a77d63191722f5e09f2c1659c1accc9cd1b2734b267c12c348bd6c588b59645cb811f4d908677d0da71a4b83436922f4,0x195aaa2d65a49d11d29d2d6d4d1f54d0dcf99bed0bfcf1c7b83b40ef6dc3da694ed72db5cb58b265265ae5b2b35aa35c9da4ec8ed4a1109b6b18eb546b96c6,0x2de4de5959d96d7cb37c60a28a2e3171dd05d11d72b590a2c9932e5532c2349f1f544fb96c648c7b18f06a8f796dc0a199092b514516d563bb5b5d9092d170d,0x114ca2996541950657777232c8532ca5a22eb2c3a7717d42d06832961eb96cb0e9dc5f50b41a0ca20f5d478af5327923118c9e582b384c7931e5c26f2c5e5796,0x7582cd657e4d7d77fee4ca4ab2fca4b5f5df95f77bed76bcafc927f5dabbe9275f427e4e92d00e80be36546d2c366a855127693b5fd91422136c26130f57ab0,0x2cdae94edb5bbeb971b23ad73dda5b33ac67275c992b96c9e29d70cd909b6bb55c774e3493a4335f39db4476c1ebd7c6dc6d0ed276e7b7db01db8d363b83b5df,0x1b19231511f14514514395327a42fa7837a41e5b60286f21256a28a2dab4776b6bb210da4953436933b1d0be96b6b2d25a4b4973e7a7da53f68734c0ed19d36,0x2312e8ba5419a7ddddd8cc98c0af54bae0632c94468a52c36a6436436a44c526a588a845d2b9a6450ba64dc47e428a28be979dd05d30a72d83ec2aa27da9ae5,0x6586e21344613e06961b5321b21b522629352c4542c15ed307c193711f5c552e862a8e13e582cb0c31bb345868e2c329d4f2e1898c588b59551622dc0be97bd,0xaa3856431f4315ff57ed84d82b11d1e5933e0961af3d9a35eb4dc31318ecb2f62a2c45b811f80ebeeaa0669ebc6af9b1dcb63326302bd5c27bd962b2237744ac,0xed869b1d81daf66d7d77cdc0b09afeb3471fdccf80637f5df335d51babe6be8fa6c84343a1b4474970686d00e80bc366a87032a36971b1b636d7f6610884db0,0x31fa5e2ef177a97b5e1b53d6c06ec6db0d7c6b961b60beeccf59a4e1257bd2fad8c36426daed70d179dd24e94f0d7a53b62e76c1ebd70ed86cced276e7b7db01,0x472281cc10a08208839f4f32f34f34f34f34f44c8a291444f71acf4cd67a96a27a26a9785354bd91aa5ed6144513c5de2ef525e92e40f1769e2e287a91cbd1f,0x1462a7d84da6829fee8a82812e0aa473415725239a71740c1eb3ad401c3d3aca823165e9a5012390251a74d34572b9a05cae681aa5aa5a20688296a0a9687228,0xc43c8bd4de670670207b069ec117b0a6f47e3ecbc5dec1e2ef22a95667b1ce2c72ab5b8a7e822c5aac5e2c7288e6f70c86303a7ad062e20e472adfa111cd239,0x8e4b8a0b8a07348e45028a50a1a45a45a206880cf04674552a824482088194597b864cef34f34f34f22f0a1ee1944cf13d134cbc29ac8f646853d162dea089e,0x69145239c828a472285148e4503956281c8a072281c8a07228d61473e850ac5148a22141476281c8a22885110a291444c8a2954aa4bd34a1c971cd285148e69,0x5977d2b655bbe990e1cbe01c397c03f1807c38e70fce1c7e01eef00eaf00f3300ece01c3b31531523928ec73cfaa47310e69d61cab145239e05148e62144439,0x15cb311133cfcf133cfcecf0cf192ec50fc976287f03eef8e71f11ce3e99912ba6644ad81de15b0bb3385710ac7ab98af8198ce23888e766239d904ec7b23c13b,0xd23914aa20e716394717ad414114329f54a87288e5160b71639a472ca331156c2ecc4683171072395688e472897c5d3a40954118b2f4d28091c8128d3a69a2b9,0x22f0aa64818910c3d474ee2f0a988d9031effc408146145514fc3254771754452962a3672e1792f25c20ca5910839068c2923d439454fd3f414fd02a55931639,0x5bcea85f87ac8fefc7e1ffee9465bdd5b8a51b6f756e5ad9499d599ae9069fe377547184851fc6192a38158ad64ea84848bb90ac9e4a8e0562778bb92a543a77,0xff2de8a33e4fe8bc86715fc4094ff48245fb267fd78dfd8fdfd8ddfe73b7bf79b58b7f6335b8f9febf69b1ffd5db4ebf69b6ff902b6c115feadb0f3aa136c99a,0x1fd8bd6673bfdaabb55733b6673fd34d8fabab045608ad9fd9fc115b6095782043399cced99f3a6623f338f6a08ceac11a0433f111fbde23f67f8bf8bf67fdd59,0x32c353629b1622d65032e047a66ea6677775419a7dcb62040b10bbe062eef09b666564468a52c36a786f0da81b1e1bc603306efa5360ee1d0bf67f63b59fd61d,0x5101f81bffdf6535b65f593d6d96d8fba5386c576e233787ed976c576e53d9499d599ae9069fe24d65b0e1db85dccef09a9cb84fc0596191d1f03478194f33e0,0x1953457179c9fec4e4e2f22bf8b17fd045fc4bacf033fdeef719b2dc7d71287a99bc29b7836dbfeb89435336ddcb77fde5b66b7fbb6fefffb6d99dfeef89801b,0x467ff10cc3f3d6f37779865e5b19ddde5b6636ef8553150047f01fa201b440220150ce18df0c96b6caeddde6f3768800088ce19ff74543f8bfabc50fc57e3f,0xdffef81be06f82cd706f0e1be3efefefeef81020b35eec21fcd4bc3f9af1f9ac5f9ab50ad99ad5f3666a182db97cd7cbb3350e1f666b43f3d7f66f68710c8fa,0x58e3c7fa87c41ec71e298e298e651465638a24f558ed4d5ea882a20a1e28782f0a70ff0b5cf5fcd7fe1be3f8417f66bf7f6de1f7f7f6df1f70b5c0b5e9dffdba,0xe435d81643e753201446880b21b2643440549a9028a840590c540b2198ea763a9c5194529cca28cac714d1ed5329958f118f118f118f1227aa229c7b49a3ea8f,0x72011808cd49a4fc8040590d91a6a36469a8c59ef53219a9ab5326495ed8bd8b01011acad49a8d918c8c351aedabb68c0404a90526a3646b234d562d3763802,0xd5bbc97792ef212724f9093927bdb65eeeef756f6d97bc992f77655a7dbb8b2ad52a49f26424ed97bbd95bbc97791a9a9a893e4c99093e4bde4bde42b91a5d,0x1c8d2a551d518eaaa0918eb0489ead15e1a2ad174d4141414122d4756bd48cabb93235572646b23513513591ac991a8b16d5044d156723591a7b95c8d646aee2c,0x152290ce5daf9ef9e619a58e29994d166d6fdaabfeb19a24c8050df7fef535bffdface047d6fbf10c5fd1ead6445ac88b593235932357ab234291c8d0a69a8564,0x2d4cd66a96a26a26a96a8bd66a83dd6685354b591aa5ad6048a268bcc2e02900d177a979a0322e601828fdecbb45da1e5eaf4c2ef6964096dc79013042608af,0x2e2694a4221777842c5b54b40290132600a4bd2d55da014b5054b57b6aaed0fab93042608af689b4084c1098213820400d19e0a08ce67828289904a41226b8d6,0x13bf1a52a558bc5d0359a5f58a5211797a24bd542c0a205add028d2a95418b2f2f8884422110885178a8bca5211794a42211080f8a8ba2422f8594a5294a422f,0x5188c6e8ce123224af2ba25bde28c8978a3056bf6428b2babd8efe97cafb05e85e85e576485145145e5792c2616b2d619ee26e7ccc8c78e3d11d2f1e944f4bc,0x1c2612f195e32bcae2b65a5e24a832a0c8be51242c49226f1f225e23a777c4bde2892e2d06832f276fd9e4e3a7716f1bc45a0d0657897de385e28c8978a31188c,0x93609f6304e51304d888554ec360bb018bf790057d801afd95ddcbbbab155b67b2063df6557b18452891914bb417272bc522720e48cab56214516944e29452,0x156dae806bb55b69aae22bd5c4af8a3cd889c5da09c5da09b0444d5eaf1393889c44cbbbf64aeee024025d928a2924241a765c9c9184e4d969789263c856c3657,0x55abdeaad544aca53a511c5281943ae15607002e3dce7cc08103e544eaa34e44300b1eb6da009c42600d3b27109b63b11acd271131722262e45da09c4af5780,0xc1487ca9e7d1df3a656a67a4e7b9d4b50a1d4c2d5f33d309d7dbf0984e57295ab6d77b15a42476762b57e01f0a5895a2d6e8184c240ec77f01f91541a21f62b,0x26b52af173839c5ded29c5e17afc33af1784ebfad7b6e775b4fb4fa9574eb2bfb86eb78fa5f52fa47f30fc8be2fab08051bda82f57d5f2fd3c6c27d5388e9dc5,0xc20bf8d4ac26bf176f3694c76ef74fb4f8bd28142ec7fb06f770f85e85ea9fe61f37ac2fb7b85aa8146a0bd5f57cbf4f1b09f0871d619f2bca12e18bf3ea3997,0xfd81a7f53c3e028fd0cf80a5fc97f6e34fe9ca3f4e52fe4bde87102e34fea7f23f23f4297f4297f7c2e30fd0fd6f50fd4efd36e9babfb305a5df026a1ecfe87e,0xdf0eba6fbe6bb3b7a843be5c203a5507a7d3b65f0eba6fbed7d9978fc34c142dc821693a6a1200f666b0d687b37af870e186534467f6974d2f0fbfb4b452f8,0x5c0d352e101d2a83d3e9f7a2f87a7059aae4d5726b406b406a57cd99ad7ebc8766dc350f0d6ece985a269843d9e9f4fa735d9b81b0877cb84074aa0f4fa7de8,0x16f947c582937952f7a74f7d320e90de6f7b874bc1bc1c21df7b874c2f35c21aeaafe2e9a3ac0b352f084497aa85c2182c16dca77c09be42bf8bbe5f7cbc160b,0x326e62f334ea665cc1970de6f0e1977833070877c3865e135fd6bdb7d66fa43a43a43a436f707786f541b79ab7ba7bc077dbfd080e90da80f4ed97c3ae9befaa,0xc34c31c6f90f333fcf676adf0c35a1ecce059a97574a56dc360bb05c32e1970dbdc3dc1bc2036f356f753700ef970d5aa0da80f4ed97c3ae9bef84302d1f5482,0x7cd9956fb335aa7638dd99ad30b44d3a7da309134979afd0dbd43f5f5c813418b2f2f6c27fc2f87cd7e844187ebeb902683165e5e2093fe17c3ed7712f097869,0x5efad417c21aeaafe2e9a3ad0f80b05b729df026f90afe2ef82cd4bc21125eaa177cbcbc160b7174d57204d062db1b85f7cbcbe1355c9aae4d680d68216e1ad5,0x12fe29fa0a7e1652b62340aa821652b510c86391a7ab77bebfaede8316d4376ed43614b490a2a7e75a682ad341414fd3f40d42b5a82a6dc94eb62e80ab3ad40f7,0x2dce9020dda86edda86ca7e2269e0b95cae572b98e7482e45105cb50aa52e6ab1cbd28095c956f4a5c870f4a5cc33d754a956b62e81a83d6f77bf5fd76c6a3c,0x309afa5c35333ab33a4dad0deb3ac1c3eb53080896214c81708727572d4614fc2f63c42041b1a8c172b95cae4217289a7e365344d3f1a8a7853c1cadc29ae409,0xf8d478d8e36b51c314b1ac4d1262e1744bd2af85c2db8d82e5fa6f7c399ade6d2958281ba3a18b94fde8b36b7e8d5ff58c8caffd3fd194e8b3530ff7e9bdfe9,0x62a08d3fda29a08d174d0509b4d06e58aa49d06c4e4a49d38ba087359d6a07bbdf5a82185d10845734d344d78916eaef0e6edf54117b2e4cb937274bc4a6177b,0x618e7ef18b2f4179278b26ab5af64e21371f62714fd053ed66d24d513c5e2c9a24c5cc593449dee190c73b4f5a0c5b71aadcbd57115eac5c449d24d18a9fa0ee,0x1a08aaa10c])) (by decide +kernel)) (A (f8 n58d8_1 (Y n58h 342 1024 [0x37d6cbdf057cea71cf3b74b93bab0ee3af4e8670c0461d317dbeebefcaeeb8413aedf5f2b1bd29bd6abf3812e2b35dd5e0bc5be5fe93dfabaee745aae6fc65d7,0xf2db9fcdb2b1fcab1ce3ad5cfe795ad5b176c5f1d7c75dc5a865b6e02d973c03af50c8b5702abc563955eabac500b04b84d8bb71b35d5ddc75dd7537c9beb6,0x71dcea732adb9cb6a80b66cb672a9cd405b63db3914e78ac578ec572bce73d0ce43158e35b50ce43158e787adb96de1ee2ebf1bdae578e1d55baae578e0d57f9,0x1ad0954d1e544bc8c528eb55294ad2b4ad2b47951e4953d2b5400940094009400940094bc92f240116a9ad134aa00aa6b44d2a801b39c74ab1f9c742b1d81a6c,0xd16a4b46d0949947979d2beebafbadbadbb776eebafbaf3375d7a2f4dd0052880100528800842108479528f24bc92f295297925e444d0c5689a5689a5692d534,0x2d5f7aa692baebee4f52baebee95f78b0d52eba5776e973a5df773b7dd2e7137ddcedda459a426e97393beee76e998b4c952998d9844b7d54725d45e8e75e9d4,0x16b7769166909baebee94acb4a94a5ad22574eebeebee95b75a5dd2ddda4dd29dd29dd7dd75617de5596948d691294a558dd294eebafbcab2fbcab2fb91abee4,0x294f132f129e249c4db72d93ce5795e5795e5795e5b72d93ab3e713c4f17e56a638ba65e2532f12927129e3894a789b64f136c94f2a9e2fcfdf93caf37596df7,0xdb739ce70c739a7e13f2d958e18dcaf39cabb8edc02fce18e18e18e18e7de5b18d179c37e37392cb2ca4210842108425b26d929b64db4a94db26d889498e253c,0x1ff78abffd08fb47f11eec3d75e4897ee7f83b3cdeefd1b5f0ffc017f5ffffff47a3c7f95979cd3939c272727b6e72dadb4f6c4fab337126e738e7669dc31c31c,0xbcb50ffe7cfd10bc875e0a55abe90a79a9df8a6a58efd5c21f17c3fc3fc5fc209e4471fb93d54f2d12f25f2cbfeb1f7f6c9d7d3ffefce9effff78ebff9fe33ff,0x188d5e24c9e54db93b0d2c85c1e4ab64abde9af96758be7fcfe59cff9cb3ce9efff786bdb8a43d1486baad12c85fa11ffcf9ffb1ec41eca79ea17085ee7841eaa,0x7e9f0a52fe59772cffbff7f19ffff58fc67f7fecb3c23f29cfe23ef90e7f3ef99d8a3db46a1a048d0f340d66fa6f370dc5e8ec3543545cd087cb1d9717a4c9f,0x18ac2d85b8adcd665b96b2e6e28a2bbfb7f6e86b318d6631a86a1acd11ecc68598df4df4dc370c6350d4343cc684663466f37d370dc318dc18d298d0319d86312,0x1bb0b6d8b6c5a990b616eec2db734e5f0a7364895dc515db61b16142d65f1a0b59b244ae21c7a28a27376d86c5b9acb9ac8559566ac2d642b0b72dcb7d62dcb9b,0x60e31a0681aa6fa6fa6e1b8631ae94b2574a5dddddddfdbfb7777c271d74d0b4ef366bb76ef7b777fbbf5fee23d9a176bf9aeff9f3fdee5ddb64ac95c5715d85,0x1351cea5ea2d4ad1e54994de89a5286a1231ae064cc688e6b843e98df7e85fb0e18dce70c634286a18d0341b1e31a2c0c6fa6fa6e1b9031b64c6e0c65cc6850c6,0x7832e65e143428b9aa7a81a0f6d1b662c0e7fa6fa739bf9e1b9fc9b9c254a5a74a5909f69f6de4f853c89425394e1a86a728fa5539380a5290a512e325d488f4,0x34760c67ce9da51dd9e206e0cf956cc294761b3b30d9d9fa637dfb4faf2eb3df42fd7c682ecfd87dd90bc31b8dd53bc7d2a9c30f709f97b90e5b73ef196cc0c6,0x9f5dd85b85ddc2db4a36c912bb4d3bbc3c3ba428ed294254ba553a56e9874ba2744d7a3b4e28bd2172d25b7bea8baf715a689b8a954d344a75a5690a714ad210,0x1bc3c3b84137daa09c2c94095dd534eb778787754ea9ae9de6e09af70b652c2f8b7642eb5b8ad369b8aea9a6d29d6ea9c2f84eb64a94b5d3a517bb85dc2f0e94b,0xd7e331bfefdfe472f2331a38ee3b8471bb2cd1bb2cd1dc771dc771c7c47192b2569da770b85dbeb5d6217877877d62eec2dc2e177160e6ef56f56c912bb4d3b,0x4df1c7f48e91ffdfbfc8e9c347fa868e38e33458e3a519a37650d1af43471c748e91d23a4748e9fa38e38e94f8df9afb8e3bb8dfaa8e38e331828e91fcb238e3,0xfee548072defb2fd726a1a86ac66357cc6a9acdf4df4e1b94304018c6318c6e1a86a1aa6bc6e0df4df4d531926324c6a98d5e18c9e18c637fc6fdd471bc8066,0x7f19e33b6ee90fed23d08fb442fd08f8b140701d4501bd9e800e900e1f60385f80c07e801b943a03572bd2380ddf843e597c7f172cf8be1fe1fe2fe104f2238,0x1afff3e7e885e43afdd2bd5ffbf3bf14d4b1f9abe3f8965cb3e15fe3d932967cb3e2f87f87f8bf8413c88e3f72a54807e03f85c2fe59772cf8bf17ea3fffc5,0xafb9aeeef7b26e4ae590b83fd56ca57c055f2ca57cff9fcb39ff3967839efff7f2bdbca4403486bead12c85fa11ffcf9ffefd0816a00a85c217fb9eb08129ffa,0x17618d298cb98dfa8637e718d534554681be9be9b86e18c6ba52eedfeabb85fc71fd297777f7fefdf25e0415c2ecd16e3fd668f7b0b7bbbbbb5f78dd966a72ae3,0x5c64ba37650d473a95a457546d1e54994de89a52868e91a3319d86f818d7fa00afa637fd8bf62f0c6e738631a2d0d432e3c63458a6351868a6fa6fa6e1b948c6,0x131a532e65ff50dfa8b9a2c58b1653f546d32f6d18e7fa6fa739bf9e1b9fc9b9c8fe3f852972c035f7fefbca5793fb54969ca70d19a3e5208aa7020294a7ea469,0xfe94234a681ebf054a054618d035054a05467e082816bf7d31befda7d797efa17dfd99bb3df68cfb01d45e18dc6f682e41154e187b81734fcd3f2db9f794bf52,0x10bf33cff9c5f5a9447c71fda0c5ff3e7f40a30a91fd638ebf48e91fc74fa4748d78c2f9635fd75fc28f8fe237bebe2f4fa7e2fac69f4c75fac6ecf963afc58b4,0x36c4ee575f75b8b71bc6f2db96dce569cad38b72bc6f2bcb6e5b739ce56b45b8b71bc6f0c5b70c5b72bce72bcc278c7178fe35fd6a52fc28e3826bf9fd3c2fff,0x1327893717a54ca7a2e66279694d2acec34514de0dc36239bcf14155f526a49880fb11abc5cc9e54c949b7a537de94dda4eb349c9f7a537d3db2d6da7724f6cd,0x66529bd37a39dbd29bef4a6ed60a966c1d506d7da7dde203eadf60ca73101f5bf60ba72df56fca513dc5b8b71bc6f2db9f786227a907d1a8658d5334d537d37d,0xbb3e2f4fa7e2fac69f4c75fac6ecf963aff39bd29bef4a6ed6fda7ddde4b3c9adf5537a729c4ba8971a9c74214ee6f4ad294abb8e314e2d45a8da368a7795289,0x18fe3f85c2fe591c72cfe7fcff007ffc5f9673fe72cf6fe910b523e38fed10bfe7cfe2c58e17a8b1fd638ebf71c23f8f9fa23ac6bc7fbff46bfd6bf2c8f8fe23,0x1eb17eecffffff47a3c7d70a55d7748b9183a9490e54374bdf257a202654c573440491315caf54ae9aa6a9aa6a9aa6b157ac58abc5acb5854957354d62d6b16b5,0x1842e590f8be1fe1fe2fe104f2238f841325e4be17f803efed96af87ebffe3fca7bfffc2fff3f5cffffee7ffd08fb47a11f0886bc912ffafc711d7c1dffdf2cff,0xcbbb6e09da70ed5b2b5f0f57c3005f3fe7f0e7fce1f94f7ff85fbc8bc8bd688277e847ff3e7f0827115413b4d3b87c13882a10fe7cfd09ecd0ec21f79843df5a,0x1757785a965ab4a1009932bbd6bbb5b1dbb1c71dddddb115770bbbbbbbbbbbba92dd76eb71de6d9b47776eafbddfe76f7fbbf5feeb71febb5fe3bbfe7cff7b,0xaeed7657ac2f516b162d7662c0e77357273d7f9ad6b16b5ac771da769d90987787619724212a4ad6b58eb1d6b13d13d68d6d218adeb57469756bbc6637abaa3a,0x1a858add0591353abcd058ef10d9e21b30760ec367661b3b27ce4f9cbae4f9d4b3c7ce4fa2b9d90b086cb927a93d5c1a76b13d13d49ea4f5bd5855cd5cd5d75d,0x3876160591c595155471c238e11c47b8e5908ee3c38ef477a35f73fe8ff6e75e39646ca59647c475846ec765c5698d371475dce98d3b9eb1d63963964758eb5,0x3c42e1f2c87f1ec9943e1f17c3fc3fc5fc209e4471f08271dc7705c2ae590b965cb238e29ac012cbc3bc3bc0171c7802e597772cb70aaf45757ae38eee10bbc3,0x53b4e2dab65ebe2eaf852be7fcfe1cff9c3f6cf7ff85fbc8bc8bd688277e847ff3e7f0827185413b4d3b87c138bea10ffe7cfd09ecd0ec21f79843df5a842f8f,0x1deaea929d5de94bcd6d4804c995deb5dd65aee177716d5da77f1c7f777777cff9fda25b8057770badc7fae11ef616f777776bef75bffd76beff7777bd9372570,0x2e6a10412e1562af5fd162bed50ac22d4e77357273d7f9ad6b16a8447f1fa769dcb7b9ff3f965bce65aca8aa2b1d63ad632ad3d68b2d4856b7ad5de9756bbf98,0xfa08444215ad650bf4a17e08208282b1508c6a0b8d40287e0a11857eccb9ccb909ce642fd990828ae66cf058422b9d3d74f570e82ac655a7ae9ea156f5615735,0x18469ef4a6e9a71c67c1261261423cc217c7c980d37214077adbd6dede98dcc6f083b082704e91d2376104d7c2029d21843d3b11b7bebe8b8c74ed0d17f8ff9f3,0x1bd6a77a9b6f5b7adbd4d36c1b04dd84134d34e09c134d34d36a7b34dd83609f09f09c137baa104e86a8413893874e1d3893e1a44c8de1384136baeb565930a3,0x9873b7ddcedd6dd6ddbbb7731bccdcf91f25e8baf40a9bd17ddda6f45f7bea6f45f7314de8bee869b53436b5d75b00a09ab136c134d38267c99e530a796b5ad,0x1aba34ba9474674ea6f4880a50c528e53ba94a6f4de9bd37a6f4de9bd3773aabb967382ddceddae73bbb9dbb5d59aebb31ce99bb9dbdf4c5a6057d7d31b31dbe,0x635e3768bc7c5178e2a2f1a68bc75a2f1a68bc6bd178d7fd48e38e38e91d23a4748e91d235e35eb1d25e946bc74a4748f7de94ddadde94dde4b3c9b4de94a6f4,0x609c3c94097da69dff3e7e84e08e3ea4a04abf18548d7df7a5376bb1c6ebbbd29bdf00e38c201df3c806f27407bd29bad1c7bb776ee03dde5baebd028d78e5,0x57a2f5a325e145e84bc97a769dfc2ee1fcff9ff58fff0bf0e7fce1f791791e847da13bfe7cfd7250fbc925fdd90f85f1fc5d7e2f4fa7e2faa13e9457e104ea7a,0x69bdf26b2615f5f269a704f7a5375b75b76ee9ee6374f75d7a0545f7968bef0a2fbf145f78a8bee9a2fbd68bee9a2fbaf45e8bc294a2744e89d13a2744e89d37,0x69c197a706978e0cc4f715355bc1b86f06a49e3ea4de78b8fb53278935786bd4aa28d434b594d5e0cd371537d37d327893712936f4a6fbc2945f74e0b27086f4,0x6537eade4c4a90d79aff264fd49bf9fbfc993c49bf9e2eb99b4a35b4a35bc70de38fb4faf2e27becbf41dcf1f5bf78e1c4a6f29c713c4f1bc6f2db9f78b9960a,0x1fb4faf2fdf65fbf9c93dfa4fb7972bf29c4f13c4f13cb6e7de2e6ad364cbd1d8696594dfbf4473704e0d79bcc464fd49a2fb5327893578b98f953f197a7e34b5,0x1adae14abaee9172233ca4c1e4675cc2574ca995244917892ba33a654f9e2c1e4913e789294a577315746796572148472e52973125312f4a2ebd28b93f4a4bcfe,0x3619bbb8e6ac97764b6b5adb244ad36d4b6ef0f0ed76bb7c357b25cb64b4dad75ec974924b4df9e225d5a9b4b6b6d75d6d922576d6dde1e1db5296c47bab48d,0x535ad535ad535ad535ad535ad535ad535ad535ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad57ad6b16b5ac13d5ad6b5ad6b5a92b256bb6dabddb095292c964bc3bc3,0x14b5296b4c186cb2cb291ad225294de5356a5b54cc79a94a5b2cb2ca42108421084225294a5294ca94a5292257ad6a9aaf54d6b54d6b54d6b54d6b54d6b54d6b5,0x15ef2ebefba53bb6595ad6b5ad211a4235296a5294ca94a5ad22576986a5abb52d95296ca95db56a5a46a5b49294a5be74a52d30d4b5a94b532b52d6b48d4a5a9,0xaebef7c95960afb84b5bc70bafb84b2fbcab2fbf0d5f7e1abef12ebee95d7dd7df74efbadbadbb776ee9dd3bafbd774eebefbaebee12cb05c35bc5f2537cbef5,0x92e5e12c23f2b5b25a789b8b89e2797c25c4df129f2f987c4f2bc4f2bce27c4f84b97caa7cadf30f970e579c72bce739cdd65b7df86b57df86f0b363ca0b8e37,0x789b64f13c4f129e265e253c4c9cb6e5b7129e713e27c4f89f13e27cb6e5b4395e2795e439c4f384ac95a769dd92ec9787787619bbb0b64bbb25ae993f089afc,0x1e557e2fbf16e578de5796dcb65f95e6cf17e45e70c7392cb2ca99132264226425b26d929b64db4a94db276c44d74cc7129afc4a72f129cbcaa75e25327136c9,0x14f39bacb6fbb5bbb5d59aebbbaf6dbdf5b2d6c15f5f5b36d9dbe5d7dc2597e4ab2fc75abf386afc8ad97e26d97e2fbf13bf16e2dc6f1bcb6e5b717e5789e2fc,0x36d2a536cdb62257debc4eebf12b4bc4ad2f12de38969389b64f136c9e2fbf375f8b716e378de5b72db8bafce579bf16e578de5796dcb6880e5789e579ae7b9c,0xaf64bad92eb69ad92eb69bad92b5ad6b64895d6eb5adde1e1dd6eb5ad6b75ad6b64895d6eb5adde1e1dd6eb5ad6b75ad6bbacb6fbb5bbb48b3484dd36dba6d96,0x6a9ad6a9ad6a9ad6b5aa6b5ad6a9ad6b5ad6b54d6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b52564af8be2ec9764bc3bc3b0cdddb9b25dd92d7ad6c95,0x35dde5bafbd695a2fbaf4a5694a2d4ad1b4ad1e54792f4ad2b45e94ad37965965e09c1382138211294a5294a654a5294912bd6b54d57aa6b5aa6b5aa6b5aa6b5,0x1de94df776945f76bab35d777a537be792cf20afaf9e4d793b7cbaf40a8bef2d17ddda2fbf145f78a8bee9a2fbafbd2b4dd6dd6ddbbb77]) (by decide +kernel)) (f8 n58d8_2 (Y n58h 342 1024 [0xca94bc9af22257a5689a2f44d2bba695dd34aee9a5774d2bba695dd7de945f75b75b76eeddebbbcb75d7deb4a5694a2d4ad1b4ad1e54795695a5695a52b5a577,0x244fe4973f927f24fe49fc93f925cfe444fe4427e51cbf273f939fc8f9fc89f971f951b7e4e7f2e38fcb8fc89f9710fcb7a537de94dda459a426f4a6e9792cf2,0x1721b4ae4369436943695c86c7c939f31cb82704e084e0848e546ce639065c9f27cb9a364a5244b9fc88977f2225cfe444b9fc889e3f2e124fc88987fc8898bf2,0x654b90da54841b4a99436953286d2a620da54b90da54b90da54c41b4a90d92e436486c90d921b2436486c90da59436c590d9c86d286d286ce436830da8d836,0x1182f7ecec46d3e6a8d5226afd7f9f3f25e836706ce0813c4f084bdb397666a9aa84208884b2cb2c1ae5078b3072cb071fd4b8b346ce7165294c65cc1c1b9a36,0x6f6cc9b3e3677b677b6679d9c1b3e38d9f1b326cf886ce52796f497bc4b2909c18a50c71c1250ccb04b047f529e4844867ed1b7d731ed51b12f11d27c1787664,0x180f305e920e202103301e608fa8f2482f6cc903bb3241c6cf8809b32417b66482f6cc9043ecc9045b3241b382f6ce08367041b3836706ce0d9c1b3213677bb3,0x135ebd7be98df7eb9fae5731aa6324c6a98c6ab8c6ad0c6a9aa6a9aa6fa6fa9370c6a9b8eb5539ce1b86318d431aa6a9beff26318dc31382717a4bd2727bd24a4,0x36a654cd2f71a912452136f071a8e20fed8558fb06d881ee4651a173fe847a470b23d057f2bc28d4710bf6236f157b9194285cff850be80b1ed20d494c6d3f06,0x8578682c8941620a162070b1f505a8e2bd57d47191abfd83632155c5f51e97b07d910b3342b3d7ca54320d7c517fb290b534d557c95524d7a99532d357d2f652,0x2e7d917b2290ebd8cc52cd52754815eca8fec6a29aba8a4fa936a268ebd8d1544a65364d9c7a0793281db1a078bd9103a6c0f22d03c40e0f16fc8592e82858a2,0xfa239472452a8f4aa3c5ec8bd917b3d917b3d9e7f3c5e7f3c4a67cfe7f679e253b953b962039a4e41e289cc5e7f3c515cc57315cd27216289cc5e7f3c4e5cb9,0x2dd1ddf6db6fddbb77f8f6269d76d93bc5bbedf77cfbffea3fc3fc5f0ff17df5f5b50d47a11e4fe104471f686dfa11ed75d6f800007bbf076f2ec3edadbf3e3e,0x273ecc50a427e1c909f872e453ae659a27749dc93b9bd083939dcb939dd75d75d841d84203a8b08b161b30843660739cf072739cffcb98398b075aefbb49d75d,0x17246b48401cb9200d4a5b0842924757295daa491e56a95e9d5ee923bbc436767886cecc1d83b0d9d986cecc39f4473c39f4473c574e78a7c73b4f47c739f45,0x5a4e7cb78691bc348d6b5ad6908d2121da44913135a40032d0c864f93e54e401294908d23786bbc352d4b5ad6b52d4b60ba691244c1a4ed732cd13b5fda3e4f9,0x30e9bb550e487e1322783d0fc43bae432e865c865cc3a69c3c50e9a7e78a2a70e9c3a704cf9d4e29f271538a9a69a69a70e9a7e74dca6e53e386d2691244ce4d,0x18a20af1d0598282c4142c40e163fa0b14515287874e1d3962a1cf9d3e1803e7784e1d3e13874d387874e1e1d387874e1e1e1e1d3874e28bcf1450e9c49f9e287,0xadec8bd914bf5ec66a968a992a5eaf652f6528a944d1d7b294517b22f644a669528bd9ecf644e4d03cc740ed9503c5ec881d360798681e207078bf0598a8285,0xc512c15cb72d857ec0ad6b6c5df5f5e66eefd97167715c66e2b596596b244aed6c59b96dcad2ac15dacd8b582096b244aee28ac2b7217e082bb6c362d6c59c59,0x109ccd15a70b4e104e74ee42b939dcb939c208208272e427217e8a10515cbe3415c858ae4e739dcb939ce7fe5cb97315c92b25712c15851441585772fd05ecb,0x172e5cca17efd285fbf041041441559a56aa20b32d4cd412e541420bf820a62afd19ccc473c673311ce11cf9939ff45ccb49414e70b14e7974ee5ccba772e5caa,0x19632b4a995312cb1008cac94a6320f0706a72012cab4ab4ab052acb2cb2c9592b2564ad0652d2a654b95b4eb399a2b4eb4ab2d2be150706e480397240164a56,0x6ff47ff3effff97abff9fdf7fffc835ffffffe847da3f747fa11fe4897fb19536d7fc3f7cae569569569569565965968969532a667a5965ca0d6839565a63a,0x7e1fe2f87f8bda86a2f6d17adbf423c9fc2088e3ff9f3f6baeb6dadbf62ea6baf77e0ede5d87ff3e7e8bdbd412f25eb5f85f7f6befff3753bfff7e3fa3ff859,0x3ba3ef76eebfd774eebffefcff75d7dfc912fb6b6d7faaff975fff9f3fdcc18dd0db6d43b75aefbb3653ae856ebad62a9d76f4777f9ff3f779ff377cfbffe40a,0x1bbc3c3b5820967faac2241128b6aec20aed8da9d2aef0f0ed6bdbd5b75fd725fbdb77f76eddf5d7dc25fdd5ef7fe7f7dffe17df73fe6efaff17a7d7fdf7df7f,0x4921d8412c15d2950ee50ad0ec2582b0a77a0add76e5b0ae9054aef0ef0ec6b012b2c2b565cbf41666eeeef337772155acb2cb5ed844af4969ee5b5a55aed6bd,0xab10f6b0acdac2b243adac21dedea1f99a1ded2d57a877b4cf5ed33d7aacbd959a1de678a4343bcced486f2531d53ad43b4358562b06b0b58bdbd5ac21920ac2,0x11f1173d1fa3f650a10a966237882286ce84c3dc1e4095effd08c5f5f0ff1176798623af87fa10c9921b37486b4d4f553cd21d2435a6a0739d21a1ab1588686ac,0x5eaa796a03105420e7a16015cf6151ebd0bd51e80af94343d0aeb42ef1e3011dc8459788ce942b002222222234a4db4235111173d14b311982842d21e7fcda9e,0x29b39ec3a59c430e2d4f4b95105dc8288ee415cf52cc4644a0ae5d5ea26af11b7ae0483c5e6d2af0ee43792cc46f05bc9677b064288a83d552c796b72808ee50,0x1f1148a04651a1413d0229b7a3fe51408a7d029b7a10228408a1022874576a5d2a93a17685adc877219d6b72e07721e0772115ae866ba84077258010a782a5985,0x784210845ede27bd7de904120c1041122045080e41c90882040a050281471e3c0890459788de8ca22223288ca222281408d444443228119868514879ff34671,0x37a82093a082ea08241bd2703e670105941c09045028e38124a21c901c909b121d04120e0f122410390891019408c8b488110208447999208060122088e0536,0x1fe3ddd1fd93acbddf742be7fcfe1fe2f87f8bdde7fcddf3efff91abda86a09fc2088e3ef6d17adbf423ff9f3f6baeb5df83b79761f6d6dfb1f543d7ff3e7e8bd,0xa1ccaa3a89ef13ded3e9cc70c71d75d83b0816bf40150fd1857e86cecbdb4f5d1aa68b10d54d666b368068075d6a1b6da877c7b154ebb6ef16efbad77dda2a9d,0x1a32bdd5f6bf3acb646c67ca9f6ac20a1f82d90a0cf533f42ec37d454619c6a72af5dce5e10082e7fcfcd67f8f829f4c55f82ecec93dbc7be9cff62c8f4739104,0x6a5a751f5bb5ab2dcff9f86658258263a941c844866610098a7922880108443a881b0360813ba77836884813d1d500d4b2dea569584297e157a95fafa5f868ba,0x444338a1cdaa3e89c4499e9c4566224ce11a11840542317550690fd21149a2483c900a6cdf693cad64b0d8d014b5acb365588b35a1adc52ef4b8536dfcc6e4ee,0x3c0fcb222c87c57fa5fabc68aa77c21111a422233bd0422e662222b888adf4ef9ba9df1111a43cff9e460ff3e6cf44f84664a167a22cf4660cc94a859ebb7424,0xc9741484fc5e213f179cea76f52944eeb6b57a1b30bc4f789ef05bc4f79d75d75d841d843661086cc1eca79ea14454455035985805359c1a02f42f34043fdd11,0x6081b084196cf10d9d9e213f54ff5b3b3b307613c53ace533b4ab52af549d525537d4e14ead9548d3bb3fb661cfa20b0e7d1057429f3bb21610d90b78f1f053e,0x49da49490ed24048226b41e069206b4840cc00f049940e42348de1aef0d81ad81ad81b03606c0d83a9a4809041a4edbd4a513b48d691e8abd44d5e07820bcd,0x933273e2767b095427501a4e8611a53b83291a765911965e9a1187a99e9f1f33d2664e4e4cf8e1ac89c348de1b40d108d235adbd6b414d24048136693b49e95a,0xbb2cb998a6ccf61cfa21871c8c9a6a267a24074f9c9e3e76593e11964f99e9f08c9d4cf5dca776884fc090433c755c13373e9d27a5689dd6da89c6591272711,0x1a5f058778777cefdbefab93726ebf0c737deef7deed7dcd05f75eef7dd6ead1d6da652cf032c8f0303a0aa5919646597467aa9e6a5975d745d15ba96da766ca,0x184175d709709773b0ef0eef82be77edf7d5c9b9375cc2fc31cdf7de1bae104ebabee6a997dd7bebedf7dd75f7b244ad7a520ebb3b504eb6db6bae12e12f582f4,0x6c2bbb0af33777a3da6e2b4dc56b2cb2d64895daceda6eab256adde1e1dac104b5922576ebb615d42fc156ef0f0ed627275a0b92b256db6daee741d7678a09d,0x5375bc927adde1e1dbb0d9859225711ee1b30b5eeb0d9d9adde1e1dde85e83a4ac93b6b05613b61585773dd05a3daeb4b612cbd856ca50af8b5ddbd1c2bc3bc3,0xc47a23df80fc012b25705ceaf6617b37b3773f54f95b36bc2b7b3b2bdb21572dcb738d5ecc47bc3bc3b88f5ddccb57b3777b369b8ad3715bb789ddb244aee10b,0x4d7b26839db3b33fd4fb5b3c420bb9cbb23410539518d87787711e99ab6767e9cff4e727bc4f79d0aa5e8c70c71d75d83b081aa31a7cab64c6d95dd354db3b35,0xa537bde1ee19bbb99eac97764b4ee4b4dc5b937df7777bdc96e9bdd2ddd7debba77aef7be1efbde27dec912bb6b6e23ef521095def0f0ef74a778409592b8447,0xf2a649abcbdc1e5b73ef0d4351d86809960210763b0db9184db941cf4df4ce7bf4239b8608fcdec96fb93d91bb92c97740d50144b5f7aee4dd7dc972ee4b4db7,0x15805ccbbd52a2a32f4e0d580ca664cb7211a53721dc847721a8ca6e0db90fda7d792c07d1fab0016939ea7ec4649bcf2ed45f772fa3f7720ae8d729c30f70789,0xd3ebcbf7d0befe0a9fb119268beecfd87dd90abf29c31c31c4f2a649abc31c31cb6e7de2e6a197a7e340dfa0bae6d9340db303e46fa63e5f799e370dccf70694,0xa56dd69775d7dd2ddda4dd3ba77dcc18de559695f8adea94a6bb91ad225294ee94eebd28bae6ad364cbd1d8694294dfbf2f4a2f0d90a1b3b3586c9b836cecfd,0x2639beffffebf999b2febddffefbeeb2dbafbd774eebee95a5dd2b4bbeed6ee469166d2d529095dd2d4b49bee94ee94acb4a94ee94a529dd296b4895f7df75f7,0x6fbeaf7cecbbcbbae617e18e6fbeecdb75c2097dcd532fbaeebb7d7dbefbaebeebd2812deb7aebd59b2f4a36db6ebabbaeafcff9fdf05f6fbeaf7cecbbcbbafc,0x79ff377da86a3d08f4fd509457ed0dbfe7cfdaebadf244bddfa92bc92afdb5b7fcf9fa09c9d0cd975bd6f5dce0bf7e5d75dce6db6d775d757760bf3fe7f7c17d,0x3cf9f84cdbf04ecf0bf05ebfd42fdfabf76676677fcf9fa34fa741277dd25eb92e3dd24bfe8eefbadb6bb7eeddbbfc7bb7c5affcff9f9f7ff859f4fc5e9f8bdd,0x148f010008013015ff82f5c2afc5fcbfbb1d9e15d99dffebba2ebf8f61aaf8b9c6bf9ff3ffdffffbd3f17a7e2f48f73fe72b57848d3a3d08f4fd509457ed1a7bf,0x4c139d28412ee72e63599dd99dfea32a0c3d4272ae7fcfff7efa73fd39d23d2bd69d1a743a554f518e18e04104cd8266d03d7e31bf2e11aa68bfaaf9d44d491e,0x7efefa17dfd9927bf5dfb793e5f94e2795324d5e18e18e18e18e5b73ef17350cbd175ccec3046fccdaf2674d7966c7c8df4c7cbe847370c11f8cd99b04ec37fe,0x14f2db9338bf2aed97579cab9d5a72bcaf2bcaf2672d8c739c31c5cd5a6c997a2f4a2f509d8694dfbf2f4a2fc3b11cdc1af37977f04ede7f7da7d7927ec4649a2,0xf149947951346d6ae965d3ba5718312b9c638213bb8718304738c109e521393a6644e4b8c4c98e74cd3cc96669dc93cc24c27729e55c972fc4a5c97713c4f13c,0x3c3b86b7873b86b78e1bc70999c392e3132639d334f325980e0fc4c6cce3865c25b5725dc2ed3096b92ee1a96a5ad6b5a99931a6295770ead28e75292d2f51b4,0xcc73322b9d999099b2e524f5725d5aba74ebaa3a754567527adeac2ae664caaf4abb65d5a52ae75694ad2b4ad2b49947952b4aa52e978e1dc38c70d739abb6ae,0x3326557a55db2ead29573ab4a5695a5695a4ca3ca95a56b574bfbf3a577efcefe73bf3abc365dc3b67661b2e76cbb0d9d986ceca6644e4ba298b9e63973ba67e,0x172e13b1d2bbf7e0bf39df82e2179770ebcde60e7050fc142f3f93322725d14c98e74cfd3029915c93d9909915ca74f5725d5aba9413aa4a75456750ab7ab0ab9,0xb9da759ced3b639c620e713b5ce27c7738c1393fd73a64c73a64c73a64cd3cc2772e9725ce53bb775e9d0c73b907d38ce345751d430ee39d4a69e84f4994deb5,0xf2a6354ce338231b4f298da7818c4e43189c9c9fe98df7e98df7ee9fe939b89370cac1b8ec53b8e741f46318c6338c6d3989cdf4dcab8d57392e345739ce7382,0x269532b9d2f09499262248e71084210844fd499264fdfae74c4fd4fd9529fa9fa44a53c4a5ce31c4f13c4f13cb6e7de26200c671a86a9aa6a9aa6fa6fa9370c9,0xcb330664b27de4f3bd4927ab92e53c7755266ead3aea969ce8acc474e4e224e4f32633d852a9575454ead28e752834733a0d259a4ca3ca84f42675aba54a4c9,0xff3c5beb4773ab8f0e95cca59642e8b99b9ceb99ba12e32bb8752733964421965ce0a5974659119646933d4cc89c9779e6aa8a610f4c710f3a6399cc198e6799,0x5b264d14e4f01331e64b34e5d7adc0431d9ae55ce562bc867219c867219cb6e4ce4215cab9d19d56860c7208ae57919555f4ae57913d57f9e4ce7f36dfcf39c,0x1aa6a9aa6a9aa6a9ac53158b16b16b2d615255cd535827ab5ac5ad5d573a2a9e2b9b1ce6c6c73a9eac773b1f1dcea5eb1d85a6cc7a52a8ea98e74c98e74c3c04c,0x32a7f4649ea489bc86573095d32a65491244a5295cf97e5ff4b2febc90979fe529fe7f94a7f9974f29821390c13f4a4bcfe4b9498fc995315c93d491315ca6a9,0xae14abaee91727e94979fcbdf257fc9]) (by decide +kernel))))
  have e8 : 187 = n58d8.length:=by decide +kernel
  have f9:=S n58cfg (nx:=n58x8) q8 e8 rfl
  have q9 : L n58T 9 n58d9:=(f9 n58d9 (G 682 n58g (Y n58j 342 1024 [0x590db86dc35ea54a952be50fe52be57bb21b3e52adc36fe544ec36ff2b3d152a1cad50ea95f2bdd9ee0fb99f2b537aa1d56ed41aa56cf2f960fd7337cbe52be5,0x1e1ab8ab775786abb6ce367cc737786c9857855f556d7bf055ee1c3870ecbdd97bb21c3b2f70e9d374e9b874e9ba7455b99f1f1055bab9a1abba1870c386ac3,0x6ed67dfe8eebb19f75df1326713193cc91dcc19cc997733fa387bad3bc2cbac9d93acdbdc33eefe8bbbbfe891dcc9923b13f1016f15593d5e163d57f7b968d,0x1ec045d5ab8302ddb83f3b8774b3bb058f560d6ac2aa9eae0d4a76cc275ec9d706cec2b82b5aace87c0a87e164d64fc09f8eee168d1989f813f17777c7f45db27,0x564d96612c60372dbac1829d4f83029cdcc0a702c53cb14eb6681661d9d98761bbb3b259d808bec53f6016601d6fdc180dcc0b56cb258b5e81629d4e05808bec,0x22713ae3afd0baebf409c4e972ad511d870eba6ae5a271388eead511dbf42e1ab9ebf4305560abdcc1dcc156ab055aac0c1558182ab05560aac1570ab82dda6e,0x1d3e9f4fa7d3810fcbe52e1b21d21b70f4ed9e5f2f95d1d03e581b40f96752f543aa5fcae7ed3dc1f753b3c36af2a8757c6a0f059e52be51389ead0595447627,0x62d9fe4eb16cff2ac5b3fceed9f13579b3fcabe357827f0ac5b3fc72362d9fe17ec2e06999481a570d2f4b05ac0ef8dfc0351df8892adea3bf21655be9f4fa7,0x1ee8bb8bc4c3eb0da27f22780793bf112c2ec4eef22f3ba2307be45e2a58bc8bc884f17779b3e22f2f02ad88d02c26d295ab8a25710bd5c45f139db16cff207d,0xf8cc6f8d8d8d90cea5eac354bceb0b97b4f743dd4ecf85cad6a6477cab0e0eeaf3d78d50b3e999df1b6d2ac6eb19a1e18435c9d66b590d2b097ec2e06299101,0xc3f7e43cf5e22593d63f3d790b64b6f6a95b00b33be3643e9df88954a5d83df216a969e7af0bf9ebc62f61573597d65b6162b694c7eb13bacc76b617b62a56c,0x44ecf7325591ec8f655b2ad971f5955f6147bb21e1471b59ab0a55659fd853b8ab2d4cd51f5596a1ed8cecf56e86b2d8ac4ecc3817d9f14c34ae3a5e9657594d,0x6ad5ab4c56ada62d16b3dccf73227644fd1d8fbe58f18f77cb1f4c5a1d1fdc3e23b87b13aada4d577cb574c55ab88563d5df2d5bddeecb4bad1eb2d06b34c59,0x2574ba5d2d5aa54ab41a793c952bd475054142ad56828e2eb53aad6e943870fa52a54ab79ad46f7697b8f2cfee95aba8aba5abd435695b0149d74b3a828d9a5,0x21c3d560aac0795974f2d6e9e582a9e5acd60ea0af505583a8abd43055f8f7d41e7a86af4ab15a0a35fa0a3002954146134f2790512e751d40281c3956c35aed,0x6601fb0243b5ea54a870e5610e6e2af719952bf7f65693b0204a952b087c2ac35700f0bdf8ee87bb80f09a7b6a0ff7561c1dd50ff6d50b6010f0ba5a05b2167a,0x12b543aa57cbdc5596a6f543aadda836c0f6786ea687e5138709bb66338780f870f70f0fdfdc21fef0fb0ea733ff7c7dbdeed8bd840b65a06103801ec03c01,0xb3dcc89d913a74dd3a6f51ed3a6e9d156fdc3e23b9bb1da1b75a1947b0fdd06ac36436e1b70caf95bbdf2f97ca559ee0c4ecb70db86dedef72be58234af95b5d,0xb21b70db8657cae06f94a95aa1d52b5590d90db86dc36f6f0e57cb04e95f2b0152ad3eb3dc1f733e56a6f543aadda836c0fcb3a87e5ab543f74b5efba6e759ee,0xb3dd0f7325616afbab0d5fb6a85b032b0bada19584af96ab055606566d65bed6582ab2deeb0274dd3a6ec09d374e8ab758f63e20ab763f436ff43600ea86ac3,0x7065c2d70761fbfb84e3bfbc3ecab738efed9fb2ade10c0c2043021810c0860430219587cae1e952be5c036436436e1fd86dede1cac2d8ee1561ab81585a6d,0x10eaf93a87b3fcee0fbbc74f436af2a8757c6a0d98df2ba54a1e9f4fa7d3e9f4e57ca04376f436ab432e1ab0e90db87a76c6c0db03f2b67961376cf86616572d,0xb6353dcabc1a55abd2b16151389da8a956a6c2aebe952fd85c0d3329034ae7a5e976b5d9df1bf807059e225d8d6f82cf216ebeb70fe2bda1c19be3aba1cebe55,0x957974ab055aa55a1d32994ab555aad4d855d8d2b162d9b163bfa271389c4e276035a9e2d6a5ff57ed6a8b1ded6aee9d7b992d6c7875b2756c8b1b04e276adcb,0x4ab6fa72ead53962e303aece8b95582ab019567d32bc9a6560aa6578f582ab5556a609d6aafbb55a8caef6b5327ad8f36b63055aad8c2e994cad8d556ab507,0x2d472d94d171f2d1728b6060aac1545c6061b7b84e27d9f45b60b93abddad82e25cab54e5870ef8eb83ad66b0305560aadeeb009c4ecfeb3ba5577d7f75ecd,0x2c02713bd5bdc2760abdc2713af9abd6ac7ab0ec1baf9ebd3af3e89c4f57baaec4d539672d828baac15582abc7ac072ea89c4e279d4e5d5aad472ead577b5dcd,0x3459cba2dddd396cae8b8fae8b8c3ef709c4f458b8f7e8b9b97b97459cb7bbddf4d70b44e2767b578d7b75b8d39745d1672c5c60b5dad17182aadbac0c155f0d,0x40b64207ec090ee17bbf1b0b5ba6e6fb7b867dc1e12af77fb5f7d2b09627efecb12c3d8102c3d89c4ef5ef72f7ab16bedaf46f730776c4ec4d1672c4e27139cb,0x227e3bb8eec387af5ead1389e15e770ab0d5c1e9d87b968de21fbfb84b13f787dbc9aa7eefbe3efbaeeac2d5f757edab66040c207003d8078033367c2d805ffd,0x7eddfdbb84081840e007b27585b00cea05b2103c019807ec090ee10f00ec2c06e600f0950f02ec01a56168b466dced627efeeb1223d810223dc26e87ba15a378,0x59e8a952acf45441104abb7a2095ab0addb83055c2ad585816edc2119c3c3061c3e1ac1dd0aedbc7770f4eecfefee160fbc3ed814f5616afbabf6d50d627ef8,0x2f069566f59cd6c1060cd82f5b04165f596d1060ed82b44144f61c3882c46f3f388254cf99f2a1c3870e1ca9570f4a956c35aed2a1dc0d2ad2eb47bcfcedde95,0x156b55bdaa1e03d81343adfa1e01deee755f558deee77eb5fbde75a779df8de75d343f3be9af8ed533ed456a99f6a2a67ca99f2acf467ca877974ab3d19fe7e7,0xb3ebc85bc3b7b66779ebc6677c6c02a95b00f88944c2e92f2f6cf5b4d2be419be157135b2d02aeec1db056816bf694dfeb49bacdd6b617b63617b6152a56a87,0x16c6c0354bcebe55f275a5761703dd4ecff3bbc7f375a6520695d74bd2faebe5b57c6af2af8d45e43bf00b3ebc44bcdac7])) (by decide +kernel))
  have e9 : 22 = n58d9.length:=by decide +kernel
  have f10:=S n58cfg (nx:=n58x9) q9 e9 rfl
  have q10 : L n58T 10 n58d10:=(f10 n58d10 (U 512 56 [0xd84ecf6669b4c685e2f0d0361bb2978bc340984ec85eae082d6201a06c3620ad84c26202f0d0685eafd5ad562af06c3761ae84c27602f0d0685e1056ac620,0x37580dda4275709da02759]) (by decide +kernel))
  exact hh3 n58B q10 (by decide +kernel)
def U0:=0x1333ff331faaaaaa
theorem B0 : baseOK U0 n58R [(0,0,1),(1,28,30),(2,25,29),(3,16,24),(4,8,24),(5,0,32)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n58R U0 11 :=
  hh60 (show hh23 true n58R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xca8652) n58B n58L (by decide +kernel))

def raw : Nat:=17063013968136983893
def wit : Circuit:=⟨[⟨.and,[4,3]⟩,⟨.or,[6,0]⟩,⟨.not,[3]⟩,⟨.and,[5,1]⟩,⟨.or,[1,0]⟩,⟨.and,[10,2]⟩,⟨.or,[11,9]⟩,⟨.or,[7,5]⟩,⟨.and,[9,8]⟩,⟨.or,[14,6]⟩,⟨.and,[15,12]⟩,⟨.not,[13]⟩,⟨.or,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=1) (p2:=35) (p3:=43)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128299__k13

theorem PEqualNP.Outside.V_meta_128299__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063013968136983893 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063013968136983893 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128299__k13.upper, PEqualNP.Outside.V_meta_128299__k13.lower⟩
