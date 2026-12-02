import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128270__k13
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
def Wd : Index Nat:=(IB 268 (IB 134 (IB 67 (IB 33 (IB 16 (IB 8 (IL [0x22222222,0xaaaaaaaa,0xcccccccc,0xff00ff00,0xffa2ffa2,0xa2000000a2,0xaa000000aa,0xa0a00000a0a]) (IL [0xa0a00000a2a2,0xa0a00000aaaa,0xa0a02222a2a2,0xa2a20000a2a2,0xaaa00000aaa0,0xaaaa0000aaaa,0xaaaaaaaaaaaa,0xafaf0000a0a0])) (IB 8 (IL [0xf0f00000f0f0,0xf0f0f0f0f0f0,0xf2f20000f2f2,0xff000000ff00,0xffa00000ffa0,0xffa00000ffa2,0xffa20000ffa2,0xfff00000fff0]) (IB 4 (IL [0xffff00000000,0xa000a000a000a,0xaaaaa000aaaaa,0xc000c000c000c]) (IL [0x50005000500050,0x5f0000005d0000,0x5f000f005d0000,0x5f005f00000000,0xa000a000a000a0])))) (IB 17 (IB 8 (IL [0xa000a000a200a2,0xa0aaaa00a0aaaa,0xa200a200a200a2,0xaa000000aa0000,0xaa00aa00aa00aa,0xaa00aaaaaaaaaa,0xaaaaaa0000aaaa,0xaaaaaa00aaaaaa]) (IB 4 (IL [0xae00ae00ae00ae,0xc400c400c400c4,0xcc00cc00cc00cc,0xea00ea00ea00ea]) (IL [0xee00ee00ee00ee,0xf0000000f00000,0xf000f000f000f0,0xf000f0ccfcccfc,0xf000f0f0f0f0f0]))) (IB 8 (IL [0xf0aafa00f0aafa,0xf0f0f000f0f0f0,0xf0fff000f0fff0,0xf400f400f400f4,0xf800f800f800f8,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000]) (IB 4 (IL [0xff0000ccffcccc,0xff0000ffff0000,0xff000f00ff0000,0xff000f00ff000c]) (IL [0xff00a000ff00a2,0xff00f000ff00f0,0xff00ff00000000,0xfff0f000fff0f0,0x202020202020202]))))) (IB 33 (IB 16 (IB 8 (IL [0x202a2a20202a2a2,0x300030003000300,0x808080808080808,0xa00aaaa0a00aaaa,0xa0a0a000a0a0a00,0xa0a0a0a02020202,0xa0a0a0a08080808,0xa0a0a0a0a0a0a0a]) (IL [0xa0a0a0aaaaaaaaa,0xa0a0aaa0a0a0aaa,0xa0aaaaa0000aaaa,0xa0aaaaa0a0aaaaa,0xa0e0a0e0a0e0a0e,0xaaa0aaa0aaa0aaa,0xace0ace0ace0ace,0xafa0afa0afa0afa])) (IB 8 (IL [0xc0c0c0c0c0c0c0c,0xc0c0ccc0c0c0ccc,0xc0ccccc0c0ccccc,0xc4c0c4c0c4c0c4c,0xcae0cae0cae0cae,0xccc0ccc0ccc0ccc,0xcfc0cfc0cfc0cfc,0xcff0c0c0cff0c0c]) (IB 4 (IL [0xcff0c0f0cff0c0c,0xe0a0e0a0e0a0e0a,0xe0e0e0e0e0e0e0e,0xf000f000f000f00]) (IL [0xf000f000f020f00,0xf000f000f020f02,0xf00afaa0f00afaa,0xf00ff000f00ff00,0xf00fff00f00fff0])))) (IB 17 (IB 8 (IL [0xf020f020f020f02,0xf02ffa20f02ffa2,0xf040f040f040f04,0xf080f080f080f08,0xf0a0f000f0a0f00,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000]) (IB 4 (IL [0xf0f0000ffff0000,0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f000f0000]) (IL [0xf0f0f0f02020202,0xf0f0f0f0c0c0c0c,0xf0f0f0f0c0f0c0c,0xf0f0fff00000000,0xf0fafaf00000000]))) (IB 8 (IL [0xf0fafaf0000aaaa,0xf0fafaf0202a2a2,0xf0fff000f0fff00,0xf0fffff00000000,0xf0fffff0000f0f0,0xf0fffff0c0ccccc,0xfaa0faa0faa0faa,0xff00ff00ff00ff0]) (IB 4 (IL [0xffa0ffa0ffa0ffa,0xfff00000fff0000,0xfff00f00fff00f0,0xfff0f000fff0f00]) (IL [0xfff0f0f00ff0000,0xfff0f0f0cff0c0c,0xfff0fff00000000,0xfff0fff00f000f0,0x1212121212121212])))))) (IB 67 (IB 33 (IB 16 (IB 8 (IL [0x2020202022222222,0x2222222222222222,0x2a2a2a2a22222222,0x2a2a2a2a2a2a2a2a,0x2f2f2f2f22222222,0x3030303030303030,0x30f030f030f030f0,0x3232323232323232]) (IL [0x32fa32fa32fa32fa,0x3300330033003300,0x3322332233223322,0x3330333033303330,0x3333000033330000,0x3f2a3f2a3f2a3f2a,0x4444444444444444,0x44f444f444f444f4])) (IB 8 (IL [0x4848484848484848,0x4c4c4c4c4c4c4c4c,0x4f444f444f444f44,0x4f4f4f4f4c4c4c4c,0x5050505050505050,0x50505050f0f0f0f0,0x5050f0f05050f0f0,0x5055f0ff5050f0f0]) (IB 4 (IL [0x50dc50dc50dc50dc,0x50f050f050f050f0,0x5454545454545454,0x5500550055005500]) (IL [0x55005f0055005f00,0x5500ff005500ff00,0x5550555055505550,0x5550fff05050f0f0,0x5550fff05550fff0])))) (IB 17 (IB 8 (IL [0x55550000ffff0000,0x5555ffff00000000,0x555a555a555a555a,0x55f055f055f055f0,0x55ff000055ff0000,0x55ff50f055ff50f0,0x5a5a5a5a5a5a5a5a,0x5d0c5d0c5d0c5d0c]) (IB 4 (IL [0x5d5d00005d5d0000,0x5d5dffff00000000,0x5f005f005d005d00,0x5f005f005f005f00]) (IL [0x5f505f505f505f50,0x5f5f00005d5d0000,0x5f5f00005f5f0000,0x5f5f0f005f5f0f00,0x5f5f0f0f5d5d0000]))) (IB 8 (IL [0x5f5f0f0f5f5f0000,0x5f5f5f005d5d5d00,0x5f5f5f005f5f0000,0x5f5f5f005f5f5f00,0x5f5f5f5f00000000,0x5f5f5f5f4c4c4c4c,0x7070707070707070,0x7272727272727272]) (IB 4 (IL [0x7722772277227722,0x7770777077707770,0x8080808088888888,0x8888888888888888]) (IL [0x88c888c888c888c8,0x88cc88cc88cc88cc,0x88f888f888f888f8,0x8a8a8a8a88888888,0x8c8c8c8c8c8c8c8c]))))) (IB 33 (IB 16 (IB 8 (IL [0x8f888f888f888f88,0x8f8f8f8f88888888,0xa000aaaaa000aaaa,0xa0a00000a0a00000,0xa0a00000a2a20000,0xa0a00000a2a22222,0xa0a00000aaaa0000,0xa0a0a000a0a0a000]) (IL [0xa0a0a0a0a0a0a0a0,0xa0a0a0a0a2a0a2a2,0xa0a0a0a0a2a2a2a2,0xa0a0a0a0a8a8a8a8,0xa0a0a0a0aaaaaaaa,0xa0a0a0a0ecececec,0xa0a0a0aaa0a0a0aa,0xa0a0aaa0a0a0aaa0])) (IB 8 (IL [0xa0a0aaaa0000aaaa,0xa0a0aaaaa0a0a0a0,0xa0a0aaaaa0a0aaaa,0xa0a0ffa0a0a0ffa0,0xa0a0ffffa0a0a0a0,0xa0aaa0a0a0aaa0a0,0xa0aaa0aaa0a0a0a0,0xa0aaa0aaa0aaa0aa]) (IB 4 (IL [0xa0eca0eca0eca0ec,0xa0f0a0f0a0f0a0f0,0xa0ff0000a0ff0000,0xa0ffa0a0a0ffa0a0]) (IL [0xa0ffa0a0a2ffa2a2,0xa0ffa0afa0ffa0a0,0xa0ffa0ffa0a0a0a0,0xa200a2a2a200a2a2,0xa202a202a202a202])))) (IB 17 (IB 8 (IL [0xa2a20000a2a20000,0xa2a2a200a2a2a200,0xa2a2a2a2a2a2a2a2,0xa3a3a3a3a2a2a2a2,0xa8a8a8a8a8a8a8a8,0xa8aa8888a8aa8888,0xaa00aa00aa00aa00,0xaa00aa00aaaaaaaa]) (IB 4 (IL [0xaa00aa0aaa00aa0a,0xaa00aaa0aa00aaa0,0xaa00aaaa0000aaaa,0xaa00aaaaa000a0a0]) (IL [0xaa00aaaaaa00aaaa,0xaa00faf0aa00faf0,0xaa0aaa00aa0aaa00,0xaa0aaa0aaa0aaa0a,0xaaa0a0a0aaa0a0a0]))) (IB 8 (IL [0xaaa0aa00aaa0aa00,0xaaa0aaa0a0a0a0a0,0xaaa0aaa0aaa0aaa0,0xaaa2aaa2aaa2aaa2,0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa000aaaaa000a,0xaaaa00a0aaaa00a0]) (IB 4 (IL [0xaaaa00aaaaaa0000,0xaaaa00aaaaaa00aa,0xaaaa0a00aaaa0a00,0xaaaa0a0aaaaa0000]) (IL [0xaaaa0a0aaaaa0a0a,0xaaaaa000aaaaa000,0xaaaaa0a0a0a0a0a0,0xaaaaa0a0aaaa0000,0xaaaaa0a0aaaaa0a0]))))))) (IB 134 (IB 67 (IB 33 (IB 16 (IB 8 (IL [0xaaaaaa00aaaa0000,0xaaaaaa00aaaaaa00,0xaaaaaaa0aaaaaaa0,0xaaaaaaaa00000000,0xaaaaaaaa22222222,0xaaaaaaaa88888888,0xaaaaaaaaaaaaaaaa,0xaaaeaaaeaaaeaaae]) (IL [0xaaeeaaeeaaeeaaee,0xaafa00f0aafa00f0,0xaafaaafaaafaaafa,0xae0cae0cae0cae0c,0xaeaeaeaeaeaeaeae,0xaf00af00af00af00,0xaf0faa00af0faa00,0xafa0afa0afa0afa0])) (IB 8 (IL [0xafaa0f00afaa0f00,0xafaaafaaafaaafaa,0xafaf0000a2a20000,0xafaf0f0f00000000,0xafaf0f0faaaa0000,0xafafafafa0a0a0a0,0xafafafafa2a2a2a2,0xafafafafaaaaaaaa]) (IB 4 (IL [0xafafafafaeaeaeae,0xb0b0b0b0b0b0b0b0,0xb2b2b2b2b2b2b2b2,0xbb00bb00bb00bb00]) (IL [0xbbb0bbb0bbb0bbb0,0xc000c0c0cc00cccc,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0cccccccc,0xc0eac0eac0eac0ea])))) (IB 17 (IB 8 (IL [0xc888c888c888c888,0xc8c8c8c8c8c8c8c8,0xcc00cc00cc00cc00,0xcc00ccc0cc00cccc,0xcc00cccccc00cccc,0xcc08cc08cc08cc08,0xcc0ccc0ccc0ccc0c,0xcc88cc88cc88cc88]) (IB 4 (IL [0xccc0ccc0ccc0ccc0,0xccc8ccc8ccc8ccc8,0xcccccccccccccccc,0xccfcccfcccfcccfc]) (IL [0xccffccccccffcccc,0xccffcccfccffcccc,0xce0ace0ace0ace0a,0xcfcccfcccfcccfcc,0xcfcfcfcfcccccccc]))) (IB 8 (IL [0xcfcfffffcccccccc,0xcfffcfcfccffcccc,0xd5c0d5c0d5c0d5c0,0xdc50dc50dc50dc50,0xdfdfdfdfcccccccc,0xeac0eac0eac0eac0,0xeaeaeaeaeaeaeaea,0xeca0eca0eca0eca0]) (IB 4 (IL [0xecececececececec,0xee00ee00ee00ee00,0xeeaaeeaaeeaaeeaa,0xeee0eee0eee0eee0]) (IL [0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf000f000f0f0f0f0,0xf000f0a0ff00ffa2,0xf000f0a0ff00ffaa]))))) (IB 33 (IB 16 (IB 8 (IL [0xf000f0f0f000f0f0,0xf000faaaf000faaa,0xf030f030f030f030,0xf050f050f050f050,0xf0a0f0a0a0a0a0a0,0xf0a0f0a0f0a0f0a0,0xf0a0f0a0ffa2ffa2,0xf0f00000f0f00000]) (IL [0xf0f00000f0f0f0f0,0xf0f00000f3f30000,0xf0f00000fcfccccc,0xf0f00000ffff0000,0xf0f000f0f0f000f0,0xf0f05050f0f05050,0xf0f0f000f0f0f000,0xf0f0f0f000000000])) (IB 8 (IL [0xf0f0f0f0f0f0f0f0,0xf0f0f0f0fcfcfcfc,0xf0f0fafaf0f0fafa,0xf0f0ff00f0f0ff00,0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xf0f4f0f4f0f4f0f4,0xf0faf0faf0faf0fa]) (IB 4 (IL [0xf0fcf0fcf0fcf0fc,0xf0ff0000f0ff0000,0xf0fff0f0f0fff0f0,0xf0fff0fff0f0f0f0]) (IL [0xf200f2f2f200f2f2,0xf222f222f222f222,0xf2f20000f2f20000,0xf2f22222f2f22222,0xf2f2f2f2f2f2f2f2])))) (IB 17 (IB 8 (IL [0xf300f300f300f300,0xf300f3a2f300f3a2,0xf3a2f3a2f3a2f3a2,0xf3f0f3f0f3f0f3f0,0xf400f400f400f400,0xf444f444f444f444,0xf4f4f4f4f4f4f4f4,0xf500f500f500f500]) (IB 4 (IL [0xf5a0f5a0f5a0f5a0,0xf5f0f5f0f5f0f5f0,0xf5f50000f5f50000,0xf5f5f500f5f5f500]) (IL [0xf888f888f888f888,0xf8f8f8f8f8f8f8f8,0xfa00fa00fa00fa00,0xfa0afa0afa0afa0a,0xfa32fa32fa32fa32]))) (IB 8 (IL [0xfa50fa50fa50fa50,0xfaaaf000faaaf000,0xfaaafaaafaaafaaa,0xfabafabafabafaba,0xfaeafaeafaeafaea,0xfaf0aa00faf0aa00,0xfaf0faf0faf0faf0,0xfafaf0f0fafaf0f0]) (IB 4 (IL [0xfafafafaf0f0f0f0,0xfafafafaf2f2f2f2,0xfafafafafafafafa,0xfc00fc00fc00fc00]) (IL [0xfc00fcf0fc00fcfc,0xfc00fcfcfc00fcfc,0xfc54fc54fc54fc54,0xfca8fca8fca8fca8,0xfcccfcccfcccfccc])))))) (IB 67 (IB 33 (IB 16 (IB 8 (IL [0xfcf0fcf0fcf0fcf0,0xfcf0fcfcfcf0fcfc,0xfcfcccccfcfccccc,0xfcfcfcccfcfcfccc,0xfcfcfcfcfcfcfcfc,0xfcffccccfcffcccc,0xfeaafeaafeaafeaa,0xfef0fef0fef0fef0]) (IL [0xff000000ff000000,0xff000000ffff0000,0xff000f00ff000f00,0xff005500ff005500,0xff00f000ff00f000,0xff00f0f0ff00f0f0,0xff00ff0000000000,0xff00ff00ff00ff00])) (IB 8 (IL [0xff00ffa0ff00ffa2,0xff00ffa2ff00ffa2,0xff00ffaa00000000,0xff00ffaa0000aaaa,0xff00ffaaf000f0a0,0xff00ffaaff00ffaa,0xff00fff000000000,0xff00fff00000f0f0]) (IB 4 (IL [0xff00fff0f000f0f0,0xff00fff0ff00fff0,0xff00ffff00000000,0xff00ffffcc00cccc]) (IL [0xff00fffff000f0f0,0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0f0000ff0f0000,0xff0ff000ff0ff000])))) (IB 17 (IB 8 (IL [0xff0fff00ff0fff00,0xff0fff0f00000000,0xff0fff0fcc0ccc0c,0xff22ff22ff22ff22,0xff30ff30ff30ff30,0xff33ff00ff33ff00,0xff44ff44ff44ff44,0xff50ff50ff50ff50]) (IB 4 (IL [0xff50fff05050f0f0,0xff550000ff550000,0xff55fffff050f0f0,0xff5f0000ff5d0000]) (IL [0xff5fff005f5f0000,0xff5fff00ff5dff00,0xff5fff00ff5fff00,0xff70ff70ff70ff70,0xff88ff88ff88ff88]))) (IB 8 (IL [0xffa00000ffa00000,0xffa00000ffa20000,0xffa0a0a0ffa0a0a0,0xffa0ff00a0a00000,0xffa0ff00a2a20000,0xffa0ff00ffa0ff00,0xffa0ff00ffa2ff00,0xffa0ffa000000000]) (IB 4 (IL [0xffa0ffa0a0a0a0a0,0xffa0ffa0a2a2a2a2,0xffa0ffa0ffa0ffa0,0xffa0ffa0ffa2ffa2]) (IL [0xffa0ffffa0a0a0a0,0xffa20000ffa20000,0xffa2ff00ffa2ff00,0xffa2ffa2ffa2ffa2,0xffaa0000ffaa0000]))))) (IB 34 (IB 17 (IB 8 (IL [0xffaaff00aaaa0000,0xffaaff00ffaaff00,0xffaaffa0ffaaffa0,0xffaaffaaffaaffaa,0xffb0ffb0ffb0ffb0,0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffccffccffccffcc]) (IB 4 (IL [0xfff00000fff00000,0xfff00f00fff00f00,0xfff05550fff05550,0xfff05d50fff05d50]) (IL [0xfff0f0f0fff0f0f0,0xfff0ff00f0f00000,0xfff0ff00fff0ff00,0xfff0ff50f0f05050,0xfff0ff50fff0ff50]))) (IB 8 (IL [0xfff0fff0f0f0f0f0,0xfff0fff0fff0fff0,0xfff0fffff0f0f0f0,0xfff4fff4fff4fff4,0xfff8fff8fff8fff8,0xfffaf0f0fffaf0f0,0xfffafffafffafffa,0xfffcfffcfffcfffc]) (IB 4 (IL [0xffff000000000000,0xffff0000ffff0000,0xffff00aaffff00aa,0xffff00f0ffff00f0]) (IL [0xffff00ffffff0000,0xffff0a0affff0a0a,0xffff0f00ffff0f00,0xffff0f0f00000000,0xffff0f0fcccc0c0c])))) (IB 17 (IB 8 (IL [0xffff0f0ff0f00000,0xffff0f0ffcfc0c0c,0xffff0f0fffff0000,0xffff0f0fffff0c0c,0xffff555500000000,0xffff5f00ffff5f00,0xffffa0a0a0a0a0a0,0xffffa0a0ffffa0a0]) (IB 4 (IL [0xffffa0a0ffffa2a2,0xffffa2a2ffffa2a2,0xffffaa00ffffaa00,0xffffaaaaffff0000]) (IL [0xffffccccffffcccc,0xfffff000fffff000,0xfffff0f0f0f0f0f0,0xfffff0f0ffff0000,0xfffff0f0fffff0f0]))) (IB 8 (IL [0xffffff0000ff0000,0xffffff00ffff0000,0xffffff00ffffff00,0xffffffa0ffffffa0,0xffffffa0ffffffa2,0xfffffff0fffffff0,0xffffffff00000000,0xffffffff00f000f0]) (IB 4 (IL [0xffffffff00ff0000,0xffffffff22222222,0xffffffffa0a0a0a0,0xffffffffa2a2a2a2]) (IL [0xffffffffcccccccc,0xfffffffff0f00000,0xfffffffff0f0f000,0xfffffffff0f0f0f0,0xfffffffff0ff0000]))))))))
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
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh3 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0d2:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact hh5 n0B q2 (by decide +kernel)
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
theorem n1cfg : Cf n1R n1T n1E n1t 0 3 5 n1X:=hh3 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (V 274) (J (J (V 330) (V 538)) (V 537))) (J (V 351) (J (J (V 553) (J (V 139) (V 148))) (J (J (V 293) (V 298)) (J (V 311) (V 324))))))
def n1d1:=F Wd 537 ((U 1024 51 [0x15f5121949512]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F Wd 537 (Y n1w 553 1024 [0xa54dcc9bc8b])
def n1x2:=(B n1d2)
def n1d3:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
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
  exact hh5 n1B q3 (by decide +kernel)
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
theorem n2cfg : Cf n2R n2T n2E n2t 1 6 10 n2X:=hh3 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2d3:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3:=(f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n2B q3 (by decide +kernel)
def n3T:=0x3ce03ce03ce03ce
def n3R : List Nat:=[0,1,2,3]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n3Z : List SliceD:=n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  (show hh0 n3R n3T n3z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n3C:=(BC (C 65536 4 1048576 25 [0x10023100210000080000]))
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 4 7 9 n3X:=hh3 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 5:=by
  have f4:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 3) rfl rfl
  have q4 : L n3T 4 n3d4:=(f4 n3d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact hh5 n3B q4 (by decide +kernel)
def n4T:=0x7f007f007f007f0
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6241) n1B n1L (by decide +kernel)) (zNil))
def n4C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 7 9 n4X:=hh3 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5:=by
  have f4:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4:=(f4 n4d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact hh5 n4B q4 (by decide +kernel)
def n5T:=0x1e1e1e1e1e1e1e1e
def n5R : List Nat:=[0,1,2]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  zNil
def n5C:=(BC [])
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 4 4 n5X:=hh3 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (V 330) (J (V 274) (V 311))) (J (J (V 537) (J (V 135) (V 553))) (V 351)))
def n5d1:=F Wd 537 ((U 512 56 [0x2bf4a]).take 2)
def n5x1:=(B n5d1)
def n5d2:=F Wd 537 (Y n5w 553 1024 [0x70e23e5])
def n5x2:=(B n5d2)
def n5d3:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4:=by
  have f1:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 0) rfl rfl
  have q1 : L n5T 1 n5d1:=(f1 n5d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n5d1.length:=by decide +kernel
  have f2:=S n5cfg (nx:=n5x1) q1 e1 rfl
  have q2 : L n5T 2 n5d2:=(f2 n5d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n5d2.length:=by decide +kernel
  have f3:=S n5cfg (nx:=n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh5 n5B q3 (by decide +kernel)
def n6T:=0x7f207f207f207f2
def n6R : List Nat:=[0,1,2,3]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zNil))))))
def n6C:=(BC (C 65536 10 4194304 23 [0x440110a614644008c9004649a88e000004000008000060000000000]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 10 8 8 n6X:=hh3 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=(J (J (V 351) (J (J (J (V 487) (V 538)) (J (V 540) (V 553))) (V 537))) (J (J (V 274) (V 417)) (J (J (J (V 74) (V 375)) (J (J (V 94) (V 240)) (J (V 395) (V 431)))) (V 311))))
def n6d3:=F Wd 537 ((U 1024 51 [0x17757d3744a196be1c5dd5f4dc4a]).take 11)
def n6x3:=(B n6d3)
def n6d4:=F Wd 537 (Y n6w 553 1024 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n6x4:=(B n6d4)
def n6d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3:=(f3 n6d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n6d3.length:=by decide +kernel
  have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
  have q4 : L n6T 4 n6d4:=(f4 n6d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n6d4.length:=by decide +kernel
  have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
  have q5 : L n6T 5 n6d5:=(f5 n6d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact hh5 n6B q5 (by decide +kernel)
def n7T:=0x1aa01aa01aa01aa
def n7R : List Nat:=[0,1,2,3]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n7Z : List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  (show hh0 n7R n7T n7z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n7C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 5 11 n7X:=hh3 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact hh5 n7B q4 (by decide +kernel)
def n8T:=0x24e024e024e024e
def n8R : List Nat:=[0,1,2,3]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8z0 : List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n8Z : List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  (show hh0 n8R n8T n8z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x624) n0B n0L (by decide +kernel)) (zNil)))
def n8C:=(BC (C 65536 2 1048576 25 [0x8000000000]))
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 2 5 11 n8X:=hh3 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d3:=F Wd 537 ((U 512 56 [0xafcde242b]).take 4)
def n8x3:=(B n8d3)
def n8d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 5:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n8d3.length:=by decide +kernel
  have f4:=S n8cfg (nx:=n8x3) q3 e3 rfl
  have q4 : L n8T 4 n8d4:=(f4 n8d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact hh5 n8B q4 (by decide +kernel)
def n9T:=0x606060606060606
def n9R : List Nat:=[0,1,2]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 2 6 n9X:=hh3 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9d1:=F Wd 537 ((U 1024 51 [0x19662e1914c4a]).take 5)
def n9x1:=(B n9d1)
def n9d2:=F Wd 537 ((U 1024 51 [0x19657d128655f4dc4a]).take 7)
def n9x2:=(B n9d2)
def n9d3:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4:=by
  have f1:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 0) rfl rfl
  have q1 : L n9T 1 n9d1:=(f1 n9d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n9d1.length:=by decide +kernel
  have f2:=S n9cfg (nx:=n9x1) q1 e1 rfl
  have q2 : L n9T 2 n9d2:=(f2 n9d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n9d2.length:=by decide +kernel
  have f3:=S n9cfg (nx:=n9x2) q2 e2 rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh5 n9B q3 (by decide +kernel)
def n10T:=0x2e002e002e002e
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 0 4 12 n10X:=hh3 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10d3:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n10B q3 (by decide +kernel)
def n11T:=0x1818181818181818
def n11R : List Nat:=[0,1,2]
def n11E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 0 2 6 n11X:=hh3 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (V 351) (J (J (J (V 395) (V 539)) (J (V 553) (V 74))) (J (J (V 195) (V 330)) (J (V 538) (J (V 135) (V 137)))))) (J (J (J (J (J (V 139) (V 141)) (J (V 154) (V 209))) (J (J (V 238) (V 293)) (J (V 326) (V 367)))) (V 274)) (J (V 537) (V 311))))
def n11d2:=F Wd 537 (Y n11w 553 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n11x2:=(B n11d2)
def n11d3:=F Wd 537 (Y n11w 553 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n11x3:=(B n11d3)
def n11d4:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 5:=by
  have f2:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 1) rfl rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact hh5 n11B q4 (by decide +kernel)
def n12T:=0x1ea01ea01ea01ea
def n12R : List Nat:=[0,1,2,3]
def n12E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12z0 : List SliceD:=[(0x5555,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n12Z : List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  (show hh0 n12R n12T n12z0 from zCons (mkMap (m:=0x6420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n1B n1L (by decide +kernel)) (zNil))))))
def n12C:=(BC (C 65536 13 4194304 23 [0x10047800000267410401049004744011c90044298511800000400850000000000080000]))
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[1]],[1,3,5,6,7,8],[0,2,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 13 6 10 n12X:=hh3 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12w : Code:=(J (J (V 417) (J (J (J (V 406) (V 538)) (J (V 539) (J (V 56) (V 68)))) (J (J (J (V 106) (V 309)) (J (V 316) (V 389))) (J (J (V 396) (V 408)) (J (V 493) (V 541)))))) (J (J (V 311) (V 351)) (J (J (V 537) (J (V 476) (V 487))) (J (J (V 540) (J (V 553) (V 94))) (V 274)))))
def n12d3:=F Wd 537 ((U 1024 51 [0x771a16161a6859857d37]).take 8)
def n12x3:=(B n12d3)
def n12d4:=F Wd 537 (Y n12w 553 1024 [0x3b04a783875515632d966f35fc1ca7c63d87f7329fe8ca7da])
def n12x4:=(B n12d4)
def n12d5:=F Wd 537 (Y n12w 553 1024 [0xac382a7cca7f7])
def n12x5:=(B n12d5)
def n12d6:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 7:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3:=(f3 n12d3 (U 8 170 [0x3d]) (by decide +kernel))
  have e3 : 2 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4:=(f4 n12d4 (U 32 102 [0x20e01182d420f03214a52008]) (by decide +kernel))
  have e4 : 11 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5:=(f5 n12d5 (U 64 85 [0x1149009609e09a01a00000088910904924024e3565425c00008820020000000c40c10830030823c220808c30c08208f00e50004c30b]) (by decide +kernel))
  have e5 : 3 = n12d5.length:=by decide +kernel
  have f6:=S n12cfg (nx:=n12x5) q5 e5 rfl
  have q6 : L n12T 6 n12d6:=(f6 n12d6 (U 32 102 [0x68a42801e0101c008421088210882008420]) (by decide +kernel))
  exact hh5 n12B q6 (by decide +kernel)
def n13T:=0x1bff08001bff08
def n13R : List Nat:=[0,1,2,3,4]
def n13E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0x5050505,4,[3,1,4],false),(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,4,[0,3,2,4],false),(0xf0f0f0f,6,[1,0,3,4],false),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff0000,4,[1,0,2,3],false)]
def n13z1 : List SliceD:=[(0x22222222,4,[3,2,4],false),(0x88888888,3,[2,3,4],false),(0xa0a0a0a,4,[4,1,3],true),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,4,[3,0,4],false),(0xf000f,3,[4,1,0],false),(0xff0000,3,[1,0,2],false)]
def n13Z : List SliceD:=(n13z0 ++ n13z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (zAppend (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x62040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84621) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86025) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x82164) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x90652) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x18634) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n13R n13T n13z1 from zCons (mkMap (m:=0x62401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64311) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x27041) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x62104) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20047) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x10634) n0B n0L (by decide +kernel)) (zNil)))))))))
def n13C:=(IC 16 (BC (C 65536 16 8388608 22 [0x520082c401088801150000040000000000380000100000700000c0000140000080000b0000060000340000480000])) (IC 16 (BC (C 65536 16 8388608 22 [0x4200d224011488022b10067c0000004008c4801121004152004644010888020a90021800000a4010c08010990042])) (BC (C 65536 1 4194304 23 [0x21006b]))))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[]],[3,8,9,10,11,12,13,14,15,16,17,19,20],[0,1,2,4,5,6,7,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 33 13 19 n13X:=hh3 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13w : Code:=(J (J (J (V 274) (V 537)) (J (V 311) (V 351))) (J (J (J (J (V 74) (J (V 553) (V 37))) (J (V 476) (J (V 57) (V 146)))) (V 417)) (J (J (J (J (V 475) (V 522)) (J (V 538) (V 539))) (J (J (V 541) (J (V 43) (V 440))) (J (J (V 472) (V 487)) (J (V 515) (V 542))))) (V 495))))
def n13d5:=F Wd 537 (Y n13w 553 1024 [0xf487727c32febb909d3738fd4033d402ccf72e71])
def n13x5:=(B n13d5)
def n13d6:=F Wd 537 (Y n13w 553 1024 [0x3cddca74dc9fb7738fdbbe5f4dc84f721ccf500cf720ccf70573dcb1])
def n13x6:=(B n13d6)
def n13d7:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 8:=by
  have f5:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 4) rfl rfl
  have q5 : L n13T 5 n13d5:=(f5 n13d5 (U 32 102 [0x1202204811841c07b8030280a]) (by decide +kernel))
  have e5 : 7 = n13d5.length:=by decide +kernel
  have f6:=S n13cfg (nx:=n13x5) q5 e5 rfl
  have q6 : L n13T 6 n13d6:=(f6 n13d6 (U 64 85 [0x104604604164925a0461866410534924c12082482481882014920486592090490570490411811810612495811961860415d704a24928410404a5d728158a296,0x288e8ce00d00d01336400d10010028400a10400400a00400014514514514c1451400051051470470492492492628010471c31490c9082209000289049052049,0x822820090000000821c29822030820c31822422020822080810820c20c008200600000008201c7036c70820880830a10000020080810a5083083082080080,0x514104674618178924a04514528104618678178a79d1c71c91c71c11471c32490870882490071ca2498df0872420811c91420c208a0830c90820821c2242102,0x11811810402405400000001951800405000422429c90490482083c32430c20830460c60430090110020800061860010243c060314124124124114605b249741,0x240109049044184501241114000101]) (by decide +kernel))
  have e6 : 11 = n13d6.length:=by decide +kernel
  have f7:=S n13cfg (nx:=n13x6) q6 e6 rfl
  have q7 : L n13T 7 n13d7:=(f7 n13d7 (U 64 85 [0x8c6a0614a14a14b2a91469489c81a222a98828514810a10a1212ab1061241452ca10a108]) (by decide +kernel))
  exact hh5 n13B q7 (by decide +kernel)
def n14T:=0x3da03da03da03da
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0xff,4,[0,1,2],true),(0xa5a5,5,[0,1,3],false),(0xc3c3,4,[3,0,1],true),(0xcc33,4,[0,2,1],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x643) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n9B n9L (by decide +kernel)) (zNil)))))))))
def n14C:=(IC 16 (BC (C 65536 16 4194304 23 [0x401139004184008210047840088100474400868000004008780000c00001000008000018000000000080000])) (BC (C 65536 2 4194304 23 [0xa4008510022])))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 18 7 9 n14X:=hh3 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14w : Code:=(J (J (V 417) (J (J (J (V 487) (J (J (V 493) (V 553)) (V 139))) (V 472)) (V 311))) (J (J (J (J (V 539) (J (V 144) (V 395))) (J (V 406) (J (V 540) (V 541)))) (J (V 274) (J (V 538) (J (J (V 37) (V 47)) (J (V 56) (V 105)))))) (J (V 351) (J (J (J (J (V 439) (V 476)) (J (J (V 45) (V 55)) (J (V 93) (V 106)))) (J (J (J (V 141) (V 145)) (J (V 308) (V 309))) (J (J (V 312) (V 330)) (J (V 340) (V 438))))) (V 537)))))
def n14d3:=F Wd 537 (Y n14w 553 1024 [0x341defaf768f8d1fbf4f3d])
def n14x3:=(B n14d3)
def n14d4:=F Wd 537 (Y n14w 553 1024 [0x42271092e438c2337cd10f5d7c5c8c23cb2ff436d0f34611e547c7945fe879a21931cb978f2f3fd0f34797ef8f2b3f8f2bdf1e5a7f1396ef8f293f8979a3d91d,0x684b6d0ddf7d0d5fe3896d109])
def n14x4:=(B n14d4)
def n14d5:=F Wd 537 (Y n14w 553 1024 [0x343de2e63f343225931611dbe5f1e5cbc796ef8f1d])
def n14x5:=(B n14d5)
def n14d6:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 7:=by
  have f3:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3:=(f3 n14d3 (U 16 128 [0xe]) (by decide +kernel))
  have e3 : 4 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 32 102 [0x4869001e04b9a9488613b1956198c02a60025744a5630a80a02d4a02d41030752cc1200401]) (by decide +kernel))
  have e4 : 31 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5 : L n14T 5 n14d5:=(f5 n14d5 (U 64 85 [0xc060008004100100000000100274c3021420927827030a90820840810000830820825430c30820840a80810000830c30c30c30d2413403041041041041041,0x10c3001640002840800004004243000001040040001001001001197a8356c14512d0820850844f000100146b1c70160030017c000472b040000000080040014,0x4105a000bc30c30e388002e2432430c30de2702420830c30830a59a41aa12711db000400430c619b0aa0861861830c4b40040]) (by decide +kernel))
  have e5 : 10 = n14d5.length:=by decide +kernel
  have f6:=S n14cfg (nx:=n14x5) q5 e5 rfl
  have q6 : L n14T 6 n14d6:=(f6 n14d6 (U 32 102 [0x73d0c64c8e84b90720ef01406c1206a1]) (by decide +kernel))
  exact hh5 n14B q6 (by decide +kernel)
def n15T:=0x3ee03ee03ee03ee
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil)))
def n15C:=(BC (C 65536 4 1048576 25 [0x10047100440000080000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 4 8 8 n15X:=hh3 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh5 n15B q4 (by decide +kernel)
def n16T:=0x3dc03dc03dc03dc
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n16Z : List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  (show hh0 n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6424) n1B n1L (by decide +kernel)) (zNil)))))
def n16C:=(BC (C 65536 7 2097152 24 [0x24011f00000a6144480220000020000080000]))
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 7 7 9 n16X:=hh3 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16w : Code:=(J (J (V 351) (V 417)) (J (J (V 311) (J (J (V 47) (V 94)) (J (V 331) (V 401)))) (J (V 274) (J (J (V 487) (V 539)) (J (V 553) (V 537))))))
def n16d3:=F Wd 537 ((U 512 56 [0xd0e46bf12]).take 4)
def n16x3:=(B n16d3)
def n16d4:=F Wd 537 (Y n16w 553 1024 [0x278bc34bfc175fc165])
def n16x4:=(B n16d4)
def n16d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5:=(f5 n16d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact hh5 n16B q5 (by decide +kernel)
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
theorem n17cfg : Cf n17R n17T n17E n17t 0 8 8 n17X:=hh3 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17d3:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 4:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n17B q3 (by decide +kernel)
def n18T:=0x2ee02ee02ee02ee
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  zNil
def n18C:=(BC [])
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 0 7 9 n18X:=hh3 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d3:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n18B q3 (by decide +kernel)
def n19T:=0x2fe02fe02fe02fe
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zNil))
def n19C:=(BC (C 65536 1 2 512 [0x0]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 1 8 8 n19X:=hh3 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d3:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3:=(f3 n19d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh5 n19B q3 (by decide +kernel)
def n20T:=0x25e025e025e025e
def n20R : List Nat:=[0,1,2,3]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x247) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n9B n9L (by decide +kernel)) (zNil))))))
def n20C:=(BC (C 65536 6 4194304 23 [0x800001100214000018000000000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 6 6 10 n20X:=hh3 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 417) (J (V 311) (V 406))) (J (J (J (V 74) (V 537)) (J (J (V 56) (V 395)) (J (V 538) (V 553)))) (J (V 274) (V 351))))
def n20d3:=F Wd 537 ((U 1024 51 [0x1a16591212a196595f44838]).take 9)
def n20x3:=(B n20d3)
def n20d4:=F Wd 537 (Y n20w 553 1024 [0x137695e9c9d31])
def n20x4:=(B n20d4)
def n20d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6:=by
  have f3:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3:=(f3 n20d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n20d3.length:=by decide +kernel
  have f4:=S n20cfg (nx:=n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4:=(f4 n20d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n20d4.length:=by decide +kernel
  have f5:=S n20cfg (nx:=n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact hh5 n20B q5 (by decide +kernel)
def n21T:=0x25a025a025a025a
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n9B n9L (by decide +kernel)) (zNil))))))
def n21C:=(BC (C 65536 11 4194304 23 [0x1004724011a0000024011410044040084900414000018000000000080000]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 11 5 11 n21X:=hh3 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21w : Code:=(J (J (V 417) (J (J (J (J (V 80) (V 94)) (J (V 178) (V 209))) (J (J (V 240) (V 331)) (J (V 395) (V 472)))) (V 537))) (J (J (V 274) (J (J (J (V 487) (V 539)) (J (V 540) (V 541))) (J (J (V 553) (V 74)) (J (V 154) (J (V 47) (V 55)))))) (J (V 311) (V 351))))
def n21d3:=F Wd 537 (Y n21w 553 1024 [0xf652c76161bb6eecfd])
def n21x3:=(B n21d3)
def n21d4:=F Wd 537 (Y n21w 553 1024 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n21x4:=(B n21d4)
def n21d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5:=(f5 n21d5 (U 32 102 [0x1aba44000002000400000429c1cc93c0000020]) (by decide +kernel))
  exact hh5 n21B q5 (by decide +kernel)
def n22T:=0x256025602560256
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22z0 : List SliceD:=[(0x3333,4,[0,3,2],false)]
def n22Z : List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  (show hh0 n22R n22T n22z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zNil))
def n22C:=(BC (C 65536 3 131072 30 [0x200470021]))
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 3 5 11 n22X:=hh3 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4:=(f4 n22d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact hh5 n22B q4 (by decide +kernel)
def n23T:=0x246024602460246
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23z0 : List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n23Z : List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  (show hh0 n23R n23T n23z0 from zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zNil))
def n23C:=(BC (C 65536 5 131072 30 [0x1004780224008e00420000]))
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 5 4 12 n23X:=hh3 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x8c0440]) (by decide +kernel))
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
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n1B n1L (by decide +kernel)) (zNil)))))))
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
def n24d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6:=by
  have f5:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 4) rfl rfl
  have q5 : L n24T 5 n24d5:=(f5 n24d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact hh5 n24B q5 (by decide +kernel)
def n25T:=0xff7f0000ff7f0
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8),(4,0,16)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0x88888888,4,[2,3,4],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x64200) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x64211) n1B n1L (by decide +kernel)) (zNil)))))
def n25C:=(BC (C 65536 8 2097152 24 [0x48035a401a9200d290068000002000030000100000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[4,5,6,7,8,9,10,12,13,14,15,16,17,18,19],[0,1,2,3,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 8 15 17 n25X:=hh3 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25d6:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 7:=by
  have f6:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 5) rfl rfl
  have q6 : L n25T 6 n25d6:=(f6 n25d6 (U 8 170 [0x1f58000000016492492c800005924924b200001249449]) (by decide +kernel))
  exact hh5 n25B q6 (by decide +kernel)
def n26T:=0x3ae03ae03ae03ae
def n26R : List Nat:=[0,1,2,3]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26z0 : List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n26Z : List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  (show hh0 n26R n26T n26z0 from zCons (mkMap (m:=0x4620) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n9B n9L (by decide +kernel)) (zNil)))))
def n26C:=(BC (C 65536 5 2097152 24 [0x180000800004400850000000000]))
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 5 7 9 n26X:=hh3 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (V 311) (V 417)) (J (J (J (V 553) (V 537)) (V 274)) (J (V 351) (J (J (V 106) (V 143)) (J (V 472) (V 476))))))
def n26d3:=F Wd 537 ((U 512 56 [0xd0cde246a]).take 4)
def n26x3:=(B n26d3)
def n26d4:=F Wd 537 (Y n26w 553 1024 [0x5f327f32cccb7])
def n26x4:=(B n26d4)
def n26d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 6:=by
  have f3:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n26d3.length:=by decide +kernel
  have f4:=S n26cfg (nx:=n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4:=(f4 n26d4 (U 8 170 [0x12ac4]) (by decide +kernel))
  have e4 : 3 = n26d4.length:=by decide +kernel
  have f5:=S n26cfg (nx:=n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5:=(f5 n26d5 (U 8 170 [0x6dba716cb6401c0000201]) (by decide +kernel))
  exact hh5 n26B q5 (by decide +kernel)
def n27T:=0xfaaee000faaee
def n27R : List Nat:=[0,1,2,3,4]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,2,10),(4,0,16)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x55555555,4,[1,4,2,3],false),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,4,[3,0,2,4],false),(0xf0f0f0f,4,[0,4,1,3],true),(0xff00ff,4,[0,4,1,2],true),(0xc3c3c3c3,6,[0,1,3,4],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x48620) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x56309) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x83614) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x49063) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x40963) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n26B n26L (by decide +kernel)) (zNil)))))))
def n27C:=(BC (C 65536 7 4194304 23 [0x2900676000020000020000100000a4018400000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5,6,7,9,11,13,15,16,17,18,19],[0,4,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 7 14 18 n27X:=hh3 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d5:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 6:=by
  have f5:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 4) rfl rfl
  have q5 : L n27T 5 n27d5:=(f5 n27d5 (U 8 170 [0xd6c69a040]) (by decide +kernel))
  exact hh5 n27B q5 (by decide +kernel)
def n28T:=0x2de02de02de02de
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x463) n9B n9L (by decide +kernel)) (zNil)))))
def n28C:=(BC (C 65536 4 2097152 24 [0xc00002000020000000000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 4 7 9 n28X:=hh3 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28d4:=F Wd 537 ((U 512 56 [0x1a1afcde244a]).take 5)
def n28x4:=(B n28d4)
def n28d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4:=(f4 n28d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n28d4.length:=by decide +kernel
  have f5:=S n28cfg (nx:=n28x4) q4 e4 rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (U 8 170 [0x6596db4524430c4042482]) (by decide +kernel))
  exact hh5 n28B q5 (by decide +kernel)
def n29T:=0xaf3fa000af3fa
def n29R : List Nat:=[0,1,2,3,4]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[1,3,4,0],false),(0x330033,3,[0,2,4],false)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x92471) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x86412) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x65039) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x60402) n0B n0L (by decide +kernel)) (zNil))))))
def n29C:=(BC (C 65536 5 4194304 23 [0x800004000020000060000000000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,4,5,6,7,8,9,12,13,14,15,17,19],[0,2,10,11,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 5 14 18 n29X:=hh3 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29d5:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 6:=by
  have f5:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 4) rfl rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (U 8 170 [0x263723408]) (by decide +kernel))
  exact hh5 n29B q5 (by decide +kernel)
def n30T:=0x2aeeee002aeeee
def n30R : List Nat:=[0,1,2,3,4]
def n30E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,19,23),(3,17,25),(4,2,18)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30z0 : List SliceD:=[(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[4,1,2,0],true)]
def n30Z : List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  (show hh0 n30R n30T n30z0 from zCons (mkMap (m:=0x86042) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x20758) n18B n18L (by decide +kernel)) (zNil))))
def n30C:=(BC (C 65536 3 2097152 24 [0x4000010000000000]))
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 3 15 17 n30X:=hh3 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30w : Code:=(J (J (V 495) (J (V 553) (J (V 37) (V 57)))) (J (J (J (V 417) (V 537)) (V 274)) (J (V 311) (V 351))))
def n30d4:=F Wd 537 (Y n30w 553 1024 [0x4eef49dd6])
def n30x4:=(B n30d4)
def n30d5:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4 : L n30T 4 n30d4:=(f4 n30d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5:=(f5 n30d5 (U 8 170 [0x888048688]) (by decide +kernel))
  exact hh5 n30B q5 (by decide +kernel)
def n31T:=0xf727a000f727a
def n31R : List Nat:=[0,1,2,3,4]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,4,3],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff,6,[1,4,0,2],true),(0xff00ff00,4,[2,0,1,4],false),(0xffff,5,[3,0,1,2],true),(0xa5a5a5a5,5,[0,4,1,3],false)]
def n31z1 : List SliceD:=[(0x3030303,3,[0,4,3],false),(0x330033,4,[4,0,2],true),(0xff00,3,[2,0,1],false),(0x88448844,4,[2,4,0],false)]
def n31Z : List SliceD:=(n31z0 ++ n31z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (zAppend (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x40936) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x81264) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x2875) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x48262) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n31R n31T n31z1 from zCons (mkMap (m:=0x46002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1264) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x46216) n9B n9L (by decide +kernel)) (zNil))))))
def n31C:=(BC (C 65536 12 8388608 22 [0x90000080000180000580000500000e000000000010000030000140000040000400000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,3,4,5,6,9,12,13,14,16,17,18,19],[0,2,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 12 13 19 n31X:=hh3 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d6:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 7:=by
  have f6:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 5) rfl rfl
  have q6 : L n31T 6 n31d6:=(f6 n31d6 (U 16 128 [0x72722393bb3a732104101770300329999287753653041110]) (by decide +kernel))
  exact hh5 n31B q6 (by decide +kernel)
def n32T:=0x1fff10001fff10
def n32R : List Nat:=[0,1,2,3,4]
def n32E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0x55555555,6,[2,1,3,4],false),(0x22222222,4,[3,2,4],false),(0x44444444,4,[3,2,4],false),(0xf0f0f0f0,4,[0,3,1,4],false),(0xff00ff,4,[0,2,1,4],false),(0x50505050,3,[1,3,4],false),(0x550055,3,[4,2,1],false),(0x30303030,3,[0,3,4],false)]
def n32z1 : List SliceD:=[(0x330033,3,[4,2,0],false),(0xf0f00f0f,5,[3,0,1,2],false)]
def n32Z : List SliceD:=(n32z0 ++ n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (zAppend (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x86240) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x62401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62410) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84163) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x90563) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x64130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20460) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64103) n0B n0L (by decide +kernel)) (zNil))))))))) (show hh0 n32R n32T n32z1 from zCons (mkMap (m:=0x20406) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x82864) n7B n7L (by decide +kernel)) (zNil))))
def n32C:=(BC (C 65536 15 8388608 22 [0x401ac08034c800000200c004010808020c0000060000040000000000200000300000200001c0000280000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[4,8,9,10,11,12,13,14,15,16,17,18,19,20],[0,1,2,3,5,6,7,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 15 14 18 n32X:=hh3 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d6:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 7:=by
  have f6:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 5) rfl rfl
  have q6 : L n32T 6 n32d6:=(f6 n32d6 (U 16 128 [0xe4d43c3b3aa93421214216846133212020460274203360212052220]) (by decide +kernel))
  exact hh5 n32B q6 (by decide +kernel)
def n33T:=0x6f206f206f206f2
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false),(0xff00,4,[0,1,2],false),(0xc3c3,3,[0,1,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x6250) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x6442) n0B n0L (by decide +kernel)) (zNil))))))))
def n33C:=(IC 16 (BC (C 65536 16 4194304 23 [0x4008e1002364008d90021a401041004709a08410021600002800008000000000040000290045a4010880000])) (BC (C 65536 4 4194304 23 [0x84011010044a4011b00000])))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 20 7 9 n33X:=hh3 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33w : Code:=(J (J (V 417) (J (V 537) (J (J (V 538) (V 540)) (J (J (V 74) (V 368)) (J (V 377) (V 382)))))) (J (J (V 311) (J (J (J (V 402) (V 406)) (J (V 539) (J (V 94) (V 148)))) (J (J (J (V 280) (V 295)) (J (V 302) (V 372))) (J (J (V 374) (V 553)) (V 83))))) (J (V 351) (J (V 274) (J (V 395) (J (V 161) (V 303)))))))
def n33d3:=F Wd 537 ((U 1024 51 [0x6859262d378657457d3744a196857944853]).take 14)
def n33x3:=(B n33d3)
def n33d4:=F Wd 537 (Y n33w 553 1024 [0x8ff9943d9fd0f656a05b1f587ac1db17326199ae895bbe8b9aa31ae61bbfea19fce])
def n33x4:=(B n33d4)
def n33d5:=F Wd 537 (Y n33w 553 1024 [0x47b2895987b2619fdd0cbbe865faa1976a86a8cbfa864e])
def n33x5:=(B n33d5)
def n33d6:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 7:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3 : L n33T 3 n33d3:=(f3 n33d3 (U 16 128 [0x9]) (by decide +kernel))
  have e3 : 3 = n33d3.length:=by decide +kernel
  have f4:=S n33cfg (nx:=n33x3) q3 e3 rfl
  have q4 : L n33T 4 n33d4:=(f4 n33d4 (U 32 102 [0xb6388760128101aa2184081a8b4]) (by decide +kernel))
  have e4 : 14 = n33d4.length:=by decide +kernel
  have f5:=S n33cfg (nx:=n33x4) q4 e4 rfl
  have q5 : L n33T 5 n33d5:=(f5 n33d5 (U 64 85 [0x310000415144555144f1453c514f5c34431c71cf0d60c70d10d00c71c30c51433c70da0c60c70c30c40000c504114d04150d14514d144101101105104104104,0x41930c31830c71831437830c352048300400318e5581800001001001801407000c01c00000c710010300001900600501b0030000061861451451461461831c7,0x2c08452cb14410430b2e030001f3051453051c70821c71420851c51d80822072072051481452001807401070000c51402c0100000104004000100]) (by decide +kernel))
  have e5 : 10 = n33d5.length:=by decide +kernel
  have f6:=S n33cfg (nx:=n33x5) q5 e5 rfl
  have q6 : L n33T 6 n33d6:=(f6 n33d6 (U 32 102 [0xb98c5398da3dabc39726310b427764c10e4]) (by decide +kernel))
  exact hh5 n33B q6 (by decide +kernel)
def n34T:=0x8e8e8e8e8e8e8e8e
def n34R : List Nat:=[0,1,2]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  zNil
def n34C:=(BC [])
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 0 4 4 n34X:=hh3 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34d3:=F Wd 537 ((U 512 56 [0x57e6f12]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 4:=by
  have f3:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 2) rfl rfl
  have q3 : L n34T 3 n34d3:=(f3 n34d3 (U 2 512 []) (by decide +kernel))
  exact hh5 n34B q3 (by decide +kernel)
def n35T:=0x7b207b207b207b2
def n35R : List Nat:=[0,1,2,3]
def n35E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35z0 : List SliceD:=[(0x5555,4,[3,1,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,2,1],false),(0x9999,4,[2,0,3],false),(0xaa55,4,[0,2,1],false)]
def n35Z : List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  (show hh0 n35R n35T n35z0 from zCons (mkMap (m:=0x2640) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x462) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x6244) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2462) n9B n9L (by decide +kernel)) (zNil)))))))))
def n35C:=(IC 16 (BC (C 65536 16 4194304 23 [0x4008410047699d059004144008790042698d15100456400878000060000100000a000020000020000000000])) (IC 16 (BC (C 65536 16 4194304 23 [0x640119900440401119004764011590023640081a212049a48d100236400892614669a48b1004744011990042])) (BC (C 65536 14 2097152 24 [0x348e8da6045d31226985132008626144d3220e401034cc81a6540d3491e9a8882004626a23]))))
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,4,5,7,8,9,10],[0,2,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 46 7 9 n35X:=hh3 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (J (J (J (J (J (V 94) (V 195)) (J (J (V 105) (V 141)) (J (V 161) (V 173)))) (V 395)) (J (V 487) (J (J (J (V 278) (V 381)) (J (V 441) (V 442))) (V 431)))) (J (J (V 472) (V 541)) (V 553))) (J (J (J (J (J (V 148) (V 302)) (J (J (J (V 385) (V 37)) (V 47)) (J (V 74) (V 303)))) (V 540)) (J (J (J (J (V 358) (V 359)) (J (V 374) (V 387))) (J (J (J (V 125) (V 276)) (J (V 293) (V 338))) (V 542))) (V 539))) (V 311))) (J (J (J (V 538) (V 537)) (V 351)) (J (J (J (J (J (J (J (V 382) (V 402)) (V 154)) (J (V 164) (V 492))) (J (J (J (V 474) (V 43)) (V 83)) (J (V 209) (V 298)))) (J (J (J (J (V 88) (V 151)) (J (V 240) (V 280))) (J (J (V 285) (V 337)) (J (V 340) (V 375)))) (J (J (J (V 432) (V 451)) (J (J (V 82) (V 196)) (J (V 310) (V 373)))) (V 331)))) (V 274)) (V 417))))
def n35h : Code:=(J (J (J (V 4) (V 2)) (V 46)) (J (J (V 0) (J (J (J (J (J (J (J (V 23) (V 34)) (J (V 35) (V 36))) (J (J (V 38) (V 44)) (J (J (V 10) (V 18)) (J (V 24) (V 37))))) (J (J (J (J (V 39) (V 40)) (J (V 43) (V 45))) (V 16)) (V 17))) (J (V 7) (J (V 19) (V 33)))) (J (J (V 29) (V 8)) (J (J (J (V 26) (J (V 14) (V 32))) (V 22)) (J (V 11) (J (J (V 41) (V 42)) (V 21)))))) (J (J (J (J (V 27) (J (V 30) (V 12))) (J (J (V 28) (V 31)) (J (J (V 13) (V 20)) (J (V 25) (J (V 9) (V 15)))))) (V 6)) (V 5)))) (J (V 3) (V 1))))
def n35j : Code:=(J (J (J (J (J (J (V 249) (J (V 11) (J (J (V 41) (V 42)) (V 21)))) (J (V 247) (V 252))) (V 0)) (J (J (V 240) (J (V 250) (J (V 27) (J (V 30) (V 12))))) (V 1))) (J (J (V 2) (J (J (J (J (V 28) (V 31)) (J (J (V 13) (V 20)) (J (V 25) (J (V 9) (V 15))))) (V 246)) (V 5))) (J (J (V 6) (J (J (J (J (J (V 23) (V 34)) (J (V 35) (V 36))) (J (J (V 38) (V 44)) (J (J (V 10) (V 18)) (J (V 24) (V 37))))) (J (J (J (J (V 39) (V 40)) (J (V 43) (V 45))) (V 16)) (V 17))) (V 248))) (V 3)))) (J (V 46) (J (J (J (J (V 245) (V 244)) (J (J (V 7) (V 251)) (J (J (V 19) (V 33)) (V 29)))) (J (J (V 243) (V 242)) (V 239))) (J (J (J (J (V 8) (J (J (V 26) (J (V 14) (V 32))) (V 22))) (V 241)) (V 4)) (J (V 238) (V 237))))))
def n35g : Index (Nat × Nat):=(IB 8 (IL [(3,3),(0,0),(1,1),(4,4),(0,1),(2,3),(2,2),(1,3)]) (IL [(2,1),(1,0),(3,1),(5,4),(1,2),(4,5),(3,2),(1,4)]))
def n35d3:=F Wd 537 (Y n35w 553 1024 [0xeb8a9e1e2b6773ec2e09f715393c5c873ef012d93c4547de0a09f78085c9bac553ac54413e113013c5b09c92e2ce493184961092d663ac543af5a06b0220a2,0x93b3a244ae7a4979c29f0a9364f4eec9cf115ae165c])
def n35x3:=(B n35d3)
def n35d4_0:=F Wd 537 (Y n35w 553 1024 [0x1b2ab06eb43125c08494f4b4d64024bb5ac031514fbac2cc9e2eb91cf17585593eeb0a727a55d7aa2661f2f0b087dc303ee95088eeb1f7218f85a0914fb90c19c,0x28a7bb5ec2b1f7401f7021f6e806eb001be4fbac36c9f7586b92485c24b8607cc4bc54b854b0e84a4ce9c5179cb2234f6bd85ab8a7624b8f9c1f6eb3125d006e,0x28e7ae8e7dd659cfbac51c9f7518a193eeb13f27628b1e5f2ae8979ebd52330fb8a63eec98f8a97a9eb1f7218fb613629])
def n35d4_1:=F Wd 537 (Y n35w 553 1024 [0xfb2bcf58fba00fb81104fbac67c9f758cd93d2a4b1419d38bb5ec2d7caab1f0cc63edc4c04fbac5cc9f0b6139f758af924f6c56c9f9570f0a9714e9d97d56ba3,0x6eb609f7593d93e07ae0e7dd64c64f85147b7139f7592b93c4b8f2e15744bcf029f7592793eeb23b2780ed8f8563a09f0d64664a29758f9924bac7bc9479714,0x33e1610fba543e2b5b1cfbacc9c9f7598d9387e5f2ae8979e1f714c7dc31027dd660e493dc6064f85c5fe4a3eb2fb27dd659e4fbacaec9f2f0bb826f3d687233,0xfbace1c])
def n35d4_2:=F Wd 537 (Y n35w 553 1024 [0x3af541cd7aa066bd4ef30a3d6cc78b932c1e2ee21479701dd7bce10fb92cc1e152e29d3bb8c7dc9460fb91bc1f722f9728f71fd9387ee3f727dd93111dd693,0x7cc691e2b48e15a42c491420ce587447127ab28f4e51d9ca38594d8f2ec064baff92ebe64bf672eb965d23b4f48faad23d4f5d2a587499d38bcf5ea8b9af543c,0x5ceca4ce9b1458f0d761335e022d13cc689d78cd13a551f069892179e927b0a7e55c96e4f86554a3dc89e4f81c348])
def n35d4:=(n35d4_0 ++ (n35d4_1 ++ n35d4_2))
def n35x4:=(I 64 (B n35d4_0) (I 64 (B n35d4_1) (B n35d4_2)))
def n35d5_0:=F Wd 537 (Y n35w 553 1024 [0x104375801f75d18fbad8a8a51a89e9e1758fbad8c7dd7063eeb621f75d148e7c2e147bb5eee3b1f7021f75d18fbae887dd723914fbac1cc947bac1bc947bac19c,0xeb01473ee143249ee147b2f79ed7bb8b5eee3b1f7418fb810fbac00fbae8d8a7d3c2eb0df25142511a89abd3c2ed7b933cd7b862c7dd67ce0fbae00dd6c03eeb,0xf85ba09f75919924d5eeb209f0bb5eee3b1f75b18fbae00fbae0c7dd60804fb613946a27a78597bcf58fbad263eeb631f75b00fbae0c7d])
def n35d5_1:=F Wd 537 (Y n35w 553 1024 [0x78ad8e7db317249e5e170a3d97bcf5c09f7597d928d5eeb439f771db04fbac9fc9f0b851ab6357bb5eee2d7b919cb1f759919073edc4e49e5e170a3d97bcf582,0xebd52335ea899851ee4d7049ee4d307c2ee21f2f0baf0ba10a3513d3c2ee31f72a87dc531f764c7dc303ee955ca3dd67ee4fbb8ed273eeb38b27c2e147bb5ee,0x3c79781c91abc25d87c97ca97800e5e625d79c974e5d2a5e2a5c2ae89abd69ebdd56bda9e914253c2f3])
def n35d5_2:=F Wd 537 ((U 1024 51 [0x761a162e1b6858357d37865af871ec875ec879e7875da875e7879d8875ce875c3875ba875b9875b06855f4dd12]).take 36)
def n35d5:=(n35d5_0 ++ (n35d5_1 ++ n35d5_2))
def n35x5:=(I 64 (B n35d5_0) (I 64 (B n35d5_1) (B n35d5_2)))
def n35d6:=F Wd 537 (Y n35w 553 1024 [0x28a13cbc2ebde787ddc43eee3b9f75a4e7dd6c73eeb813eeb609f75c1cfbac14fbac04fbae8e7dd6c53eeba29f75c8e7dd722])
def n35x6:=(B n35d6)
def n35d7:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 8:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3 : L n35T 3 n35d3:=(f3 n35d3 (U 64 85 [0x20]) (by decide +kernel))
  have e3 : 28 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4 : L n35T 4 n35d4:=(A (f4 n35d4_0 (U 128 73 [0x3040c0830c181838b10081410903e06d80813a15c81661993460198060cc01b066c192f680170072b97b862d58210d0a221850c09d2c580812c0d4013af1f3f,0x1a830a10103]) (by decide +kernel)) (A (f4 n35d4_1 (U 128 73 [0x808442010a24280140408802e9ebb80202370400146100841328509800048bc892040bb8c101b002c1806601978d00b86800a1809d02ddb863c101970c50045,0x140]) (by decide +kernel)) (f4 n35d4_2 (U 128 73 [0x204d63813ace3810204102040c18102180810c4e0be02f808102044060c041010524102022c24802e42006c4c006040431402740840f1ce813a740ac08b1f96,0x4101020408204f1a01062c1c80208081]) (by decide +kernel))))
  have e4 : 191 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5 : L n35T 5 n35d5:=(A (f5 n35d5_0 (G 237 n35g (Y n35j 46 256 [0x8792ed3c62f38364add235c258f56fe39bb154f20c63e3c63e3c372e2dd433a26e319a9c9283865c4accc64ed86d180d0700c359b69b6c3b6d8bbc9726cd5769,0x2789ebc9896d8f6b6d8b21db54411b354a07cf7779f62aa62ad2bd6a5b46ef30e59f1d36766c0b0bacfbb5a6d89452d8bef2f71cd53471f7cec161e0c136826,0x7f50708174d39acbb968a374d3d8a49551ce432f5c9ec5232a6c068ef2624022bc9a9292a451b0550d34b7e9cf7cc6e44509daa0e4d0f2b1e25fd212e21acb74,0x2fd68d683c618de7b70d08f6b4312deb83b4fa857575dacab4e06682d948d0dac2b6a13d686a7bd5967ca0a7ea7a94fcf554509455e98a7a6fc23aa69bf4d012,0x16a52b53fc756f27bde59eacaeb6b72b1f7f6d042fb1c6cfeaabcf032b0ccf6239cc323d78f45fbdccbb56d9e7cc993425eb13f738946b706b33a5bdf24c8b1b,0x79f5795f9a909650a74ff5af2ead3fd642211b553b6fec3b20cb777ed767503d53d4da96cd4b9315b457bd7b27b623edd32c6ef3ae16ca0adb9f1edbf4e9feb,0x1c51cbdcdee2dcc0993caee5c535d65dcae5507b41729c4e7ca027ec330692895b816092834cf857b7b2804eaef053d2f0d4854d09e17742acdda2918ea97a79,0x1c587231])) (by decide +kernel)) (A (f5 n35d5_1 (Y n35h 46 256 [0xf7ff25e7f06ffe85fd5ebbd252849309958c000804249e606e8547ddeebfbae35fffbfffe48f59bf3eaff552fe9bbfffbf4ff9e7da5f4eef661d8f8f98f4f997,0xf69634d3c5a1cda49f84864734692083933f910e2eb943a6a30bafdde6f7f42f3be3f7fe3b3e05dc9e15931c7e413b0ff3cfff54ff9eafb39ffd54ffbfa179c7,0xd5924f529068eb98746dbedbeff2fe56db000e5ff94982a9e45a9675fdd5d71b8d75a18b679afd6aa789aa97a96ad5aa96a9eba82327fd069ea2add48cfdb90,0x3ff38bbfdf39e3d7cc57e3feb977cf9fbdfc0e677f3d1df83d7f7bed379cfedf32bfabbf1ffb6c2eeba8f0a8e7ee39f89d87f8f14322eaca3859d94e5374fe56,0x25786e5795e5795e57addeeae57bd29a5fffeb2feaa5ffbeaf309bd11d7f1d4fe8fad5f1e69048e6953f2641279bf4e9aa6be1ecf1227df7e12f3f78ed8efe92,0x169d36db65b8a2cb71f52cf1a6c91b733ac978a87f7df76bc3f8ed92fff1ceeef9f025e7f1c1b5fcfff1c06f7fefe7a236fdc55bb1ef524d775cc0000a81cd6,0x3095adcec6f3e654e19fc08b041d9d9e71d3f85cf264cfe85246ea41d969864ee39e4c89cec90412471c11829cc3d14f11a1c88a269236d249ab1a920ec6a1e,0xb4b9bffa3a1be7cfdb6db6db815be816d66db6c924925aada737eb1efe104037b92e7cfdf7b146db808c3039e586aa9ae5e285b55b6f47438d6f77d93211fd2a,0xb0dbbb9eb977cf7f7f1c1ffff3f3e36db7d1d182e0adfb7927becff3bf8efbffb35e7bd7d35fae5195d5cf6ad6a4d4adc890952ce000940079ae79249712e6db,0xdb6c253c7b932d5b12e8e8653a996f2f39b6d26462e36db6dc0001cf32f6ededed76]) (by decide +kernel)) (f5 n35d5_2 (Y n35h 46 256 [0x64e8e8f6f3693d95b6c0535289b62cfb007b79b49ebbf71c93a3a105417beff68baafdfe9a747db6676b200a2f7dfecf74df37e681d9d8f96c4e3007b7999b5e,0x1249264a2493d72f0927d8d77f7f1c7fe9eb5764fa1a0dbebd85236e39d1d1ede6471c91860001bede4c6ae8347b794ea1acab9ee12fe274fbf8fff7cfe647dc,0x3cfefffdfff8ef152e2b9f57fe1bbaf7db8e335fc6dbbd7fe0a3957ac85932d6b126539996f66570996dab6d]) (by decide +kernel))))
  have e5 : 142 = n35d5.length:=by decide +kernel
  have f6:=S n35cfg (nx:=n35x5) q5 e5 rfl
  have q6 : L n35T 6 n35d6:=(f6 n35d6 (Y n35h 46 256 [0x1319c47d36180d803a03318f66751cc791dc3a001d027600514006d900454086651b4d98d4574533a8a6b3b592d924de24d2249367133d136d0c4da09b7a4dadb,0x92b112a712492a51249a49924dcd5b12cd544824f4924968334d92e719c54d7102a6c43999499254e1fc91442a9b4d44ada4d92e6e047bb3b4d10a2c6148b91a,0x16489a4d669b76d361b7d6d96dc6cdb5a9026297e00740e80000b919cc32f4b7284c12ec00e80c015d063a0000802320428c7f2bcad7d4e6faaadf550beaa91,0x4f2dd230bd84ef3e4c0e777f46a3d54f376490a6f9ba00000740e69171b9ea5170b9048e4b03d7c1f8e80f4701c93d1da0cdb6db6c9ab5135a26db659466999e,0x4926062492412c9363165fa24d344904925a1cdb6db67aae47abdced6fb7cf3cf2db879bf4b37e0e0dbfdeb6fd9cfb2d1e28353a86aeb45b86b39e54e25e6e67,0x57a216226db65924924b6dea6dd4cdb0dbeb6cb6cf485a39a7739b0945d9cd84926130d12492c9965171da31ca0499de9261259a44a027f801d03a000093051,0x5b8dd2351aff36db6db0c001b6d936eb26d86db6dd655a56848001b2e666db452468000201d01812d60e744003dc6b48511454a3e83a00021131031b6db6c85,0x2494a792595badb7528fdf2949c24a4ac1258fb9bc6eee5e676bbcdc9868970b9f0316dc73936da4ce36dc5f91b1c63987d7d6e36e6e6e2b5354716665dd4ea2,0x4dab49bc4af55d0b37c1a1b01125aa6b8c2f7179fa82699255694dcfb8d1fbc4b4cf6c6bc6b0d8d909bef92cbeb11bbb971b9f0517d3e4eae2ee9e69922aba6a,0x5364992e6db69b25ce727d0d05f74344bccfa0d61ac506c8cf93ec4bab8ade3133]) (by decide +kernel))
  have e6 : 18 = n35d6.length:=by decide +kernel
  have f7:=S n35cfg (nx:=n35x6) q6 e6 rfl
  have q7 : L n35T 7 n35d7:=(f7 n35d7 (U 64 85 [0xcf0ffc16f17b17217adaefb9d71f78d05177]) (by decide +kernel))
  exact hh5 n35B q7 (by decide +kernel)
def n36T:=0x1eaefe001eaefe0
def n36R : List Nat:=[0,1,2,3,4]
def n36E : List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36z0 : List SliceD:=[(0x55555555,6,[4,2,3,1],false),(0x22222222,4,[4,2,3],true),(0x33333333,7,[4,2,3,0],false),(0xcccccccc,5,[0,3,2,4],true),(0xf0f0f0f,6,[1,4,0,3],false),(0xff00ff,4,[2,4,1,0],false),(0xff00ff00,4,[2,0,1,4],false),(0xffff,4,[0,2,1,3],true)]
def n36z1 : List SliceD:=[(0xffff0000,7,[0,1,2,3],false),(0x44444444,3,[2,3,4],false),(0x88888888,4,[4,2,3],true),(0x55005500,3,[2,1,4],false),(0x5555,3,[3,2,1],false),(0x55550000,5,[1,2,3],false),(0xc0c0c0c,4,[3,0,4],false),(0x33003300,3,[2,0,4],false)]
def n36z2 : List SliceD:=[(0xcccc3333,8,[2,0,1,3],false),(0x3333,3,[3,2,0],false),(0x33330000,4,[0,2,3],false),(0xf00ff00f,6,[2,1,4,0],false),(0xf0f0000,4,[0,1,3],false),(0x22221111,4,[0,2,3],false),(0x41414141,4,[1,4,3],true),(0xcc0033,4,[1,2,0],false)]
def n36z3 : List SliceD:=[(0x30033003,4,[2,4,0],false),(0xc00cc00c,4,[2,0,4],false),(0x55000055,5,[1,2,3],false)]
def n36Z : List SliceD:=((n36z0 ++ n36z1) ++ (n36z2 ++ n36z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  (zAppend (zAppend (show hh0 n36R n36T n36z0 from zCons (mkMap (m:=0x37490) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x27401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x37409) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x94613) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x59027) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x40279) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x81364) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x8563) n2B n2L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z1 from zCons (mkMap (m:=0x18642) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x27411) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x61340) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2470) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x62015) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x61304) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n36R n36T n36z2 from zCons (mkMap (m:=0x68265) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x2407) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x16402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62259) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x16042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x56330) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20427) n34B n34L (by decide +kernel)) (zNil))))))))) (show hh0 n36R n36T n36z3 from zCons (mkMap (m:=0x42207) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x62215) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x66420) n11B n11L (by decide +kernel)) (zNil))))))
def n36C:=(IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x190041100000680000a00000900000200000700000080000780000600000380000300000280000000000180000480000])) (BC (C 65536 16 16777216 21 [0x28568010068a800007268211a8c21010044710021190021a10021710023390041310045910021690045580000090045]))) (IC 16 (BC (C 65536 16 16777216 21 [0x22846988000001004021006921006a210068690047c800000100476a6045128c45810045b00000190045c00000190047])) (BC (C 65536 11 16777216 21 [0x11004741006bd00000410069980000a10047428769110045400000b80000500000]))))
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[]],[5,6,7,8,9,10,11,13,14,15,17,19,21,22,23,24],[0,1,2,3,4,12,16,18,20,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 59 16 16 n36X:=hh3 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (J (J (V 538) (J (V 395) (V 472))) (J (J (J (V 105) (V 327)) (J (V 409) (V 491))) (J (J (V 541) (J (V 45) (V 145))) (J (J (V 161) (V 329)) (J (V 377) (V 382)))))) (J (J (V 311) (J (V 487) (V 468))) (V 351))) (J (J (J (V 274) (V 537)) (J (J (J (V 539) (V 540)) (J (J (V 553) (V 55)) (V 94))) (V 330))) (J (V 495) (V 417))))
def n36j : Code:=(J (J (J (J (V 74) (V 13)) (J (V 0) (V 59))) (J (J (J (V 1) (J (V 5) (V 16))) (J (V 76) (J (J (J (V 51) (V 52)) (V 6)) (J (V 26) (V 54))))) (J (V 3) (J (V 75) (J (V 12) (V 33)))))) (J (J (J (J (J (J (J (J (V 58) (V 19)) (V 31)) (V 15)) (J (V 21) (J (V 41) (V 49)))) (J (J (J (V 57) (J (V 23) (V 28))) (J (J (V 35) (V 47)) (J (V 53) (J (V 22) (V 29))))) (J (J (J (J (V 32) (V 36)) (J (V 37) (V 38))) (J (J (V 40) (V 42)) (J (V 43) (V 44)))) (V 30)))) (V 8)) (J (J (J (V 11) (J (V 34) (J (V 18) (V 27)))) (J (V 10) (V 39))) (V 4))) (J (J (J (V 2) (V 20)) (V 9)) (J (J (V 7) (J (J (J (V 48) (V 50)) (J (V 55) (J (J (V 46) (V 56)) (V 25)))) (J (V 14) (J (V 24) (V 45))))) (V 17)))))
def n36g : Index (Nat × Nat):=(IL [(8,8),(2,2),(17,17)])
def n36d4:=F Wd 537 ((U 1024 51 [0x1eb751a157d4a865d46855f5285e]).take 11)
def n36x4:=(B n36d4)
def n36d5:=F Wd 537 (Y n36w 553 1024 [0x16ae80d7db2fa9a0feb80fa9b2069af8865fda24bc7da1af887597f6d5])
def n36x5:=(B n36d5)
def n36d6:=F Wd 537 (Y n36w 553 1024 [0xbc715f46d96afb41fdb2035740baf2bff257de621966357c3b25fc4224bfb4578f887597f10d597f68ac])
def n36x6:=(B n36d6)
def n36d7:=F Wd 537 (Y n36w 553 1024 [0x2fed06a31e3cafa310cbf884e4bf8875])
def n36x7:=(B n36d7)
def n36d8:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 9:=by
  have f4:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4:=(f4 n36d4 (U 32 102 [0x37d]) (by decide +kernel))
  have e4 : 2 = n36d4.length:=by decide +kernel
  have f5:=S n36cfg (nx:=n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5:=(f5 n36d5 (U 64 85 [0x147152086c855b51421b21b2228a28d07df41f4228514628e64545114494515089518107d0c07211f1450820820821555451450823b6bb594208554514502214,0x4d145245100245041045145045050d51555cf15ed4]) (by decide +kernel))
  have e5 : 10 = n36d5.length:=by decide +kernel
  have f6:=S n36cfg (nx:=n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6:=(f6 n36d6 (G 74 n36g (Y n36j 59 128 [0x1fbbbbbbb61d757b9adfdf5a145b4ead5689634d759d4b1479e63dc74d8efea9de1fd2d17775b47a7d4d6dfdbf10bd13e55399aa4ff6bc5f44bfbf17a4fcfc693,0x14d452b5a3b3577777bb62e82e9fba82e82e8743a1f750e8744124a26b4766b66b776f776ff75153a739d5ba73ebaebabec9d5214549b75b74e88746d518587fe,0xe5fb1a925517f893ccdda8a4735d23ee9e4f274bed25fbbfeffeffee7f7f8793efefe930acccccd58b368d86cc746674dae99d3a485f49b75999985e9e93e70f,0xddd8bd3d20e7dfda54acaa1cd267e939aa265f9feec424520aed0a2da44bbbb8597032d53c78f10e3c645c788f8a071480a9954c83f1b7b64a4a97d3d32f544c,0x19c3c809c4e1d38ebc75df64ce672f7273ebbb83b83bcce60ef33983bcbbcc2452300100ef002eee2eeeee265d8dd0420841983304208410821e2fdaf65f56bea,0x3330])) (by decide +kernel))
  have e6 : 15 = n36d6.length:=by decide +kernel
  have f7:=S n36cfg (nx:=n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7:=(f7 n36d7 (G 74 n36g (Y n36j 59 128 [0x65a167cb4f8985f2c39f1111678459eb7afefbef4adb70f0dfcdf5b5fd7f30eaf6adabdc6bd55d403f6afb2fe11f42b0af7a6bb657d2b3f0985f4b0f5969f436,0x30f3d002c84483cc908792f45c3d6aab71715b1b8000052029000739ce974b9ce73a4648ddeded1110ca6e1e10653000fc7eef9f1b0fc7eef77c7cb0bf2ce6bf,0xd9d97def9f1ece8d5bbeadfc5c57c68ff1f2fe760590d89901b1b0ed88887f81b3b72f7377b193c9c479d16c9cfba793c9c7e3f91fcf8f5de3f1f8ce3f9392ef,0x6e2df65c7cb1440a31813bc146c158ae1ce73a4e0dce918e6eeb5f45785d575757d7b55d5eef5eb7afd2aafa56f55bbb3d9e0e40c11e745adc6a4e7dd3ab671a,0x188888])) (by decide +kernel))
  have e7 : 6 = n36d7.length:=by decide +kernel
  have f8:=S n36cfg (nx:=n36x7) q7 e7 rfl
  have q8 : L n36T 8 n36d8:=(f8 n36d8 (U 128 73 [0x190d1ac990d1a29d8a7e2990d1ac870e1c3850e1c286821a09e027c085027a0870e0500702]) (by decide +kernel))
  exact hh5 n36B q8 (by decide +kernel)
def n37T:=0xff0f2000ff0f2
def n37R : List Nat:=[0,1,2,3,4]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,0,16)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0x22222222,3,[3,2,4],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x86431) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x63401) n0B n0L (by decide +kernel)) (zNil)))
def n37C:=(BC (C 65536 7 1048576 25 [0x10047100451006110041100210000080000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,4,5,6,7,12,13,14,15,16,17,18,19],[0,2,3,8,9,10,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 7 13 19 n37X:=hh3 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37d5:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 6:=by
  have f5:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 4) rfl rfl
  have q5 : L n37T 5 n37d5:=(f5 n37d5 (U 8 170 [0x1a8818441041000]) (by decide +kernel))
  exact hh5 n37B q5 (by decide +kernel)
def n38T:=0x3d803d803d803d8
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x6240) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2065) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zNil))))))
def n38C:=(BC (C 65536 13 4194304 23 [0x9004704011c900210400859002344008d90021440085800004000008000000000200000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 13 6 10 n38X:=hh3 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (V 417) (J (J (J (V 472) (V 540)) (V 406)) (V 311))) (J (J (J (J (V 541) (V 476)) (V 274)) (J (J (V 487) (V 539)) (J (J (V 37) (J (V 56) (V 94))) (J (J (V 106) (V 143)) (J (V 145) (V 160)))))) (J (V 351) (J (J (J (J (V 238) (V 316)) (J (V 371) (V 399))) (J (J (V 400) (V 493)) (J (V 538) (V 553)))) (V 537)))))
def n38d3:=F Wd 537 ((U 1024 51 [0x1a16421b6858f57d37]).take 7)
def n38x3:=(B n38d3)
def n38d4:=F Wd 537 (Y n38w 553 1024 [0x4a1888a88a7be2536e52ab5c909dd471f4f94f07f29efbe3d2f7c7a4ef8f4adf286248a78d])
def n38x4:=(B n38d4)
def n38d5:=F Wd 537 (Y n38w 553 1024 [0x887bca189229e9f1e9bbe3d3b7c78d])
def n38x5:=(B n38d5)
def n38d6:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 7:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 16 128 [0x2e00212121d1]) (by decide +kernel))
  have e4 : 16 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (U 32 102 [0x2170130318f24190631b742988220d02a525201800002d600101600c01080021000020000031800100305401080021000043c003b8083b4e2084210842108421,0x2108842100dc00842108402ec062e8a420000200921dc64c08220bf831c4972000018063c88220bb60]) (by decide +kernel))
  have e5 : 7 = n38d5.length:=by decide +kernel
  have f6:=S n38cfg (nx:=n38x5) q5 e5 rfl
  have q6 : L n38T 6 n38d6:=(f6 n38d6 (U 32 102 [0x1c4911e388c8380c4d0cc411044110441]) (by decide +kernel))
  exact hh5 n38B q6 (by decide +kernel)
def n39T:=0x188018801880188
def n39R : List Nat:=[0,1,2,3]
def n39E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x6042) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zNil)))
def n39C:=(BC (C 65536 12 1048576 25 [0x100471004610045100441004310042100411004080000100211002000000]))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 12 3 13 n39X:=hh3 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39d5:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 6:=by
  have f5:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 4) rfl rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact hh5 n39B q5 (by decide +kernel)
def n40T:=0xf7250000f7250
def n40R : List Nat:=[0,1,2,3,4]
def n40E : List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,0,4),(3,1,9),(4,0,16)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,5,[3,4,1,2],false),(0x33333333,7,[0,3,2,4],false),(0xcccccccc,5,[2,4,0,3],false),(0xf0f0f0f,5,[4,0,1,3],false),(0x330033,4,[4,0,2],false),(0xa5a5a5a5,6,[0,4,1,3],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x64200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x42861) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x48216) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x28065) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x20604) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x48363) n39B n39L (by decide +kernel)) (zNil))))))))
def n40C:=(BC (C 65536 14 4194304 23 [0x44019d100654401ad10069a000011004544018910061c00001000008000018000000000080000]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[4,6,9,12,13,14,16,17,18,19],[0,1,2,3,5,7,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 14 10 22 n40X:=hh3 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40d7:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 8:=by
  have f7:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 6) rfl rfl
  have q7 : L n40T 7 n40d7:=(f7 n40d7 (U 16 128 [0xd9c9b3a39383241421421241212307160101010503042041]) (by decide +kernel))
  exact hh5 n40B q7 (by decide +kernel)
def n41T:=0x1a001a001a001a
def n41R : List Nat:=[0,1,2,3]
def n41E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x3333,4,[0,2,3],false)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x6402) n9B n9L (by decide +kernel)) (zNil))
def n41C:=(BC (C 65536 5 131072 30 [0x100468022c010a00820000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 5 3 13 n41X:=hh3 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41d4:=F Wd 537 ((U 512 56 [0xd0d7e6f12]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 5:=by
  have f4:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 3) rfl rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact hh5 n41B q4 (by decide +kernel)
def n42T:=0xa535a000a535a
def n42R : List Nat:=[0,1,2,3,4]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,4,[1,3,4,0],false),(0x330033,4,[0,4,2],false),(0xff00ff00,4,[1,2,0,4],false),(0xffff,6,[3,1,2,0],false),(0xaa55aa55,5,[2,1,0,4],false),(0x3030303,3,[0,3,4],false),(0x3333,4,[2,3,0],true)]
def n42z1 : List SliceD:=[(0xf0f,3,[0,3,1],false),(0xff00,3,[1,2,0],true)]
def n42Z : List SliceD:=(n42z0 ++ n42z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (zAppend (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x86412) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x65039) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x40602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x81436) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x2648) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x86246) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x64002) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4207) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n42R n42T n42z1 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1427) n0B n0L (by decide +kernel)) (zNil))))
def n42C:=(BC (C 65536 12 8388608 22 [0x900000840105c00002800002000008401ad08034800000600001000000c0000080000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,3,4,6,8,9,12,14,17,19],[0,2,5,7,10,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 12 10 22 n42X:=hh3 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d6:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 7:=by
  have f6:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 5) rfl rfl
  have q6 : L n42T 6 n42d6:=(f6 n42d6 (U 16 128 [0x1b122020770a102734434411730734302992811706503443]) (by decide +kernel))
  exact hh5 n42B q6 (by decide +kernel)
def n43T:=0xbf5aa000bf5aa
def n43R : List Nat:=[0,1,2,3,4]
def n43E : List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,9,13),(3,0,8),(4,0,16)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0x55555555,5,[3,1,2,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,6,[3,2,0,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0x3333,4,[0,2,3],true),(0x11111111,4,[3,2,4],false),(0x5050505,4,[3,1,4],false),(0xaa55aa55,6,[0,2,1,4],false)]
def n43z1 : List SliceD:=[(0xc0c0c0c,4,[0,4,3],false)]
def n43Z : List SliceD:=(n43z0 ++ n43z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (zAppend (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x82640) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x83417) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6403) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x62040) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x82462) n39B n39L (by decide +kernel)) (zNil))))))))) (show hh0 n43R n43T n43z1 from zCons (mkMap (m:=0x46012) n1B n1L (by decide +kernel)) (zNil)))
def n43C:=(BC (C 65536 13 8388608 22 [0x9006a1200d260000048030b800001200822000008000028000080000080000180000000000]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,3,5,7,8,10,12,13,14,15,16,17,19],[0,2,4,6,9,11,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 13 13 19 n43X:=hh3 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43d7:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7 : L n43T 7 n43d7:=(f7 n43d7 (U 16 128 [0x2cb221a2a1a15222623625321a2532209080701010620540]) (by decide +kernel))
  exact hh5 n43B q7 (by decide +kernel)
def n44T:=0x3fddcc003fddcc
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0xaaaaaaaa,5,[2,4,3,1],false),(0x3030303,4,[4,0,3],false),(0xf0f0f0f,5,[0,4,1,3],true),(0x550055,4,[1,2,4],true),(0xa0a0a0a,3,[1,4,3],false),(0xa0a0a0a0,4,[1,3,4],false),(0xcccc3333,5,[1,3,2,0],false)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x56391) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x26004) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x49062) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60530) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64121) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x24628) n23B n23L (by decide +kernel)) (zNil))))))))
def n44C:=(BC (C 65536 7 4194304 23 [0x280000c00001000006000008000000000200000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[2,3,6,7,8,10,11,12,14,15,16,17,18,19,20,21],[0,1,4,5,9,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 7 16 16 n44X:=hh3 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44d6:=F Wd 537 ((U 512 56 [0x1efd0d7e6f12]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 7:=by
  have f6:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 5) rfl rfl
  have q6 : L n44T 6 n44d6:=(f6 n44d6 (U 8 170 [0x6dbd048240e0b524920a4803241208640002241]) (by decide +kernel))
  exact hh5 n44B q6 (by decide +kernel)
def n45T:=0xf5fafa0025fa2a2
def n45R : List Nat:=[0,1,2,3,4,5]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,16,24),(4,0,16),(5,1,33)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45z0 : List SliceD:=[(0x1111111111111111,4,[5,3,2,4],false),(0xaaaaaaaaaaaaaaaa,8,[5,3,1,2,4],true),(0x30303030,4,[0,3,4],false),(0xff00ff00ff00ff,7,[1,5,0,2,4],true),(0xff00ff00ff00ff00,6,[5,1,4,0,2],false),(0xffff0000ffff,6,[3,1,2,5,0],false),(0xffff0000ffff0000,6,[3,0,1,5,2],true),(0xffffffff,7,[2,1,4,3,0],false)]
def n45z1 : List SliceD:=[(0x3333333300000000,7,[0,3,4,2],true),(0x2222222222222222,5,[4,3,5,2],true),(0x4444444444444444,4,[5,3,2,4],false),(0x8888888888888888,6,[3,5,2,4],true),(0x101010101010101,3,[4,3,5],true),(0xa0a0a0a0a0a0a0a,5,[3,5,4,1],true),(0xaa55aa55aa55aa55,7,[1,5,2,0,4],true),(0xaa00aa00aa00aa,5,[1,5,4,2],true)]
def n45z2 : List SliceD:=[(0xaa00aa00aa00aa00,4,[1,2,5,4],true),(0xaaaa0000aaaa,4,[1,5,3,2],true),(0xaaaaaaaa,5,[3,2,1,4],true),(0x1111111100000000,3,[4,3,2],false),(0x2222222200000000,4,[4,3,2],true),(0x303030303030303,5,[3,5,4,0],true),(0x404040404040404,3,[4,3,5],true),(0xc0c0c0c0,4,[0,3,4],false)]
def n45z3 : List SliceD:=[(0x33003300330033,6,[5,0,2,4],true),(0xcc00cc,4,[0,2,4],true),(0x3300330033003300,4,[0,5,4,2],false),(0xcc00cc00cc00cc00,4,[0,2,4,5],false),(0xcccc3333cccc3333,9,[2,5,3,1,0],true),(0x333300003333,4,[3,2,5,0],false),(0xcccc0000cccc,4,[5,2,3,0],false),(0x3333000033330000,4,[3,0,5,2],true)]
def n45z4 : List SliceD:=[(0xcccc0000cccc0000,4,[3,0,5,2],true),(0x33333333,5,[3,4,2,0],true),(0xcccccccc,5,[4,0,2,3],false),(0xcccccccc00000000,7,[0,3,4,2],true),(0xf00ff00ff00ff00f,6,[1,5,4,0,2],false),(0xf0f00f0ff0f00f0f,8,[5,1,3,0,2],false),(0xf0f00000f0f,4,[0,5,1,3],false),(0xf0f0f0f00f0f0f0f,7,[2,1,4,3,0],false)]
def n45z5 : List SliceD:=[(0x3030303000000000,4,[0,3,4],false),(0xff0000ffff0000ff,7,[3,1,2,5,0],false),(0xff000000ff00,4,[5,2,1,0],true),(0xff00ff0000ff00ff,8,[0,1,3,4,2],true),(0xff00ff,6,[1,0,2,4],true),(0xff00ff00,4,[1,2,4,0],false),(0x33003300000000,4,[0,2,4],true),(0xffff00000000ffff,7,[1,0,3,2,4],true)]
def n45z6 : List SliceD:=[(0xffff0000,4,[2,0,1,3],false),(0x333300000000,3,[3,2,0],false),(0x808080808080808,3,[4,3,5],true),(0x22002200220022,4,[4,5,2],true),(0x8800880088008800,3,[5,2,4],false),(0x88888888,4,[2,3,4],false),(0x4444444400000000,3,[4,3,2],false),(0x8888888800000000,4,[4,3,2],true)]
def n45z7 : List SliceD:=[(0xa0a00000a0a,3,[1,5,3],true),(0xaa00aa,4,[4,1,2],true),(0xaa00aa00,3,[1,2,4],false),(0x30300000303,3,[0,5,3],true),(0xc0c0c0c000000000,4,[0,3,4],false),(0xcc000000cc00,3,[5,2,0],false),(0x330033,4,[0,2,4],true),(0xcc00cc00000000,4,[0,2,4],true)]
def n45z8 : List SliceD:=[(0x33330000,3,[3,0,2],true),(0xcccc00000000,3,[3,2,0],false),(0x2121212121212121,6,[3,5,0,4],true),(0x8844884488448844,6,[2,5,0,4],true),(0xa050a050a050a05,4,[1,0,5,4],true),(0xaa55aa55,6,[2,1,0,4],true),(0x8888444488884444,4,[5,3,0,2],false),(0xa0a05050a0a0505,4,[5,3,1,0],true)]
def n45z9 : List SliceD:=[(0x2222222211111111,7,[2,3,4,0],false),(0x8822882288228822,7,[1,5,2,4],true),(0xc030c030c030c03,5,[0,1,4,5],true),(0xcc330000cc33,6,[5,2,1,0],false),(0x8888222288882222,7,[2,3,5,1],true),(0xc0c03030c0c0303,6,[0,3,1,5],true),(0xcc003300cc0033,6,[5,0,2,1],true),(0xcccc333300000000,7,[0,3,1,2],true)]
def n45z10 : List SliceD:=[(0xa00aa00aa00aa00a,5,[1,5,4,2],true),(0x3003300330033003,5,[5,4,0,2],false),(0xf00ff00f,5,[1,4,0,2],false),(0xa0a00a0aa0a00a0a,4,[1,5,3,2],false),(0x3030030330300303,7,[5,3,0,2],false),(0xc0c00c0cc0c00c0c,5,[2,3,0,5],false),(0xf0000f00f0000f,5,[2,1,5,0],false),(0xf0f00f0f,5,[0,2,1,3],false)]
def n45z11 : List SliceD:=[(0xa0a0a0a00a0a0a0a,5,[3,2,1,4],true),(0x3030303003030303,5,[3,4,2,0],true),(0xc0c0c0c00c0c0c0c,5,[4,0,2,3],false),(0xf000f0000f000f00,4,[1,2,4,0],false),(0xf0f000000f0f0000,4,[2,0,1,3],false),(0xaa0000aaaa0000aa,6,[5,1,2,3],false),(0x3300003333000033,6,[3,5,2,0],false),(0xcc0000cccc0000cc,5,[2,3,0,5],false)]
def n45z12 : List SliceD:=[(0xf00000f0f00000f,4,[0,5,1,3],false),(0xff0000ff,4,[1,2,3,0],false),(0xaa00aa0000aa00aa,5,[4,1,3,2],true),(0x3300330000330033,6,[4,3,0,2],true),(0xcc00cc0000cc00cc,7,[0,3,4,2],true),(0xff00000000ff,4,[3,2,1,0],true),(0xcccc00000000cccc,6,[3,2,0,4],false),(0xff0000000000ff00,5,[1,4,0,2],false)]
def n45Z : List SliceD:=(((n45z0 ++ (n45z1 ++ n45z2)) ++ (n45z3 ++ (n45z4 ++ n45z5))) ++ ((n45z6 ++ (n45z7 ++ n45z8)) ++ ((n45z9 ++ n45z10) ++ (n45z11 ++ n45z12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  (zAppend (zAppend (zAppend (show hh0 n45R n45T n45z0 from zCons (mkMap (m:=0x295600) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x3b4871) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x64102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x5a0937) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x261a59) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x90264b) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x812b74) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x7834b) n31B n31L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n45R n45T n45z1 from zCons (mkMap (m:=0x164903) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x724901) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x295610) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x492611) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x634000) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x563091) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4a9739) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x560931) n4B n4L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z2 from zCons (mkMap (m:=0x691421) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x406821) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x92471) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x124600) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x124701) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x563008) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x634010) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64112) n1B n1L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n45R n45T n45z3 from zCons (mkMap (m:=0x380705) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x60513) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x461802) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x961512) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x59629a) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x702409) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x207419) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x612904) n18B n18L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n45R n45T n45z4 from zCons (mkMap (m:=0x612914) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x52708) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x38715) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x164913) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x46aa39) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x3a6a48) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x409062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x37834b) n31B n31L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z5 from zCons (mkMap (m:=0x164102) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x92264b) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x301478) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x686b53) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x80735) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x61439) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x160503) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0xaa7935) n44B n44L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show hh0 n45R n45T n45z6 from zCons (mkMap (m:=0x18365) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x102407) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x634011) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x520701) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x261411) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x64211) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x124610) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x124711) n1B n1L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n45R n45T n45z7 from zCons (mkMap (m:=0x406021) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x20751) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x61431) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x406003) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x164112) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x201417) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60503) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x160513) n5B n5L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z8 from zCons (mkMap (m:=0x12704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x102417) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x492606) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x487317) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x685025) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x87357) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x275817) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x385078) n18B n18L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show hh0 n45R n45T n45z9 from zCons (mkMap (m:=0x974309) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x492621) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x864043) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x207479) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x794291) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x864063) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x380785) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x164963) n14B n14L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z10 from zCons (mkMap (m:=0x569931) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x348807) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x48837) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x487831) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x284806) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x924216) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x620248) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x48462) n23B n23L (by decide +kernel)) (zNil)))))))))) (zAppend (show hh0 n45R n45T n45z11 from zCons (mkMap (m:=0x492471) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x752708) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x738715) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x461439) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x318365) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x388641) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x522609) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x944217) n23B n23L (by decide +kernel)) (zNil))))))))) (show hh0 n45R n45T n45z12 from zCons (mkMap (m:=0x499062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x66439) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x626951) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x434906) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x464913) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x303478) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x992517) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x441837) n3B n3L (by decide +kernel)) (zNil)))))))))))))
def n45C:=(IC 192 (IC 96 (IC 48 (IC 16 (BC (C 65536 16 33554432 20 [0x3c00001200000d00000580000b400000e00001300000f800004400000e4018d0000011000008400004c00000a00000000000])) (IC 16 (BC (C 65536 16 67108864 19 [0x240194b800003600000d0000092000004000004600000c0000006000000800000240185280000040000009006a0c00000280000])) (BC (C 65536 16 33554432 20 [0x1c802062000008200d0f000007400005000002400000a80000b000001800002700000a000001000004a40227a00001500000])))) (IC 16 (BC (C 65536 16 67108864 19 [0x5c00001190045024021529008272000009000000240189800000024023419008d7000001000000ac00000a900417a00000690041])) (IC 16 (BC (C 65536 16 67108864 19 [0x4a40190590041044011c7900616800001c90045640000039006abe000004100474a4022ef00000464011d780000ba00000410045])) (BC (C 65536 16 67108864 19 [0x4c40109490084a84019c790046a840195a800007600000c1006810915a0c1006ba0000004100671e4019ab100648000002a00000]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x104018001004210a29804a8f413a4011d2aae8604400868800001240195190060980000199004612401a87900629a40109980000])) (IC 16 (BC (C 65536 16 67108864 19 [0x2840115128e4444a35126100212e400844a8166124019842856046a1582490041724011869006742401ad11004412401a5090068])) (BC (C 65536 16 67108864 19 [0x6e000011244622840118c900200298614b9004778000012a8f6746a298042896046a25804286602e4008cba6a23988850ee90042])))) (IC 16 (BC (C 65536 16 67108864 19 [0x4440182180000109811df90020109158249006146915811a60452e40110ba6144c04010a490046984010d126044464018c790065])) (IC 16 (BC (C 65536 16 67108864 19 [0x444018809008f1091dae980000ac4019c42456b10401ad19006b92401a842856baa000020800004aa259f20000010a259d290067])) (BC (C 65536 16 67108864 19 [0x2abe155aa9802c00000790021a400001410021b6000003aae8024a38887a8f210ea020c5100420e402003900837e00000c80000])))))) (IC 96 (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x2acd962900680290d966800000c40234210081244008a8900614840216910062a4401852100811c000024285606c00002280000])) (IC 16 (BC (C 65536 16 67108864 19 [0x4a40219290085b0000019900451e400880a438f16401ae428a604a4023d2aa98f90a2582e00000b2000001100230240199f00000])) (BC (C 65536 16 67108864 19 [0xc0000003a68806a4011e4100604e4020139006a4a40205410047ae00001290023b400000090043ac401152a218b3c40101290021])))) (IC 16 (BC (C 65536 16 67108864 19 [0x58401ad61006930401a419008c84401841100440e9a20d2ab3214aa0a1a1000004a402352a8d23a040089110046c400000390068])) (IC 16 (BC (C 65536 16 67108864 19 [0x1091500428e4010a15004100400e40220710045084022c710089a89891ea10047104008a200000464008871004110a24891a8922])) (BC (C 65536 16 67108864 19 [0xe4018042404538402325800009a40116b900479a90916ba824790a39084100424691501190040664008c49002146a15000a8561]))))) (IC 48 (IC 16 (BC (C 65536 16 67108864 19 [0x109091c424245a8401ab0800001091d0a30000010915091a45428e0000119004246a150842854210a390b280000baa3d05410044])) (IC 16 (BC (C 65536 16 67108864 19 [0x94400844a8f47a840115090061a8401889100472440116b100219c00000e000004aa2615a9004458401a91a856b58401a1190068])) (BC (C 65536 16 67108864 19 [0x9e9098e7a6342aca388cc1006abc4018ea100699a9150a690041124010e2a8a2352ac91a400000124008ca10021a899516a24562])))) (IC 32 (IC 16 (BC (C 65536 16 67108864 19 [0x16401a43a406a0e9a900426b4738ab48c1a218c0640086928a624aab085490046cc00000428568ac4008d1a60479aa3509f10044])) (BC (C 65536 16 67108864 19 [0x10a3114428e471091d8042604542a1989f100221ea1589090062c6401144100637c4011df26247aa401901a8d214aa2c86f90040]))) (IC 16 (BC (C 65536 16 67108864 19 [0x1e4011479004152000014900694aa0625190067ac4010eb10041524010549006602a350eb10046029950d4aa96652ac9992aae23])) (BC (C 65536 14 67108864 19 [0xc6000012aab814a4020d2900410c4018949006b109ad14e10069384008d79008bce000004268453840085490042])))))))
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[1,5,7,9,13,15,16,17,18,19,20,22,25,37,39,40,41,42,43,45,47,48,49,50,51,52,54,56,57,58,59],[0,2,3,4,6,8,10,11,12,14,21,23,24,26,27,28,29,30,31,32,33,34,35,36,38,44,46,53,55,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 398 31 33 n45X:=hh3 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (V 351) (J (J (J (J (J (V 463) (J (V 78) (V 483))) (V 255)) (J (J (J (V 349) (V 433)) (J (V 544) (V 348))) (V 110))) (J (V 532) (J (J (J (V 530) (V 290)) (V 510)) (V 416)))) (J (V 540) (J (J (V 406) (V 236)) (J (V 342) (J (J (V 57) (V 74)) (J (V 83) (V 486)))))))) (J (V 417) (V 526))) (J (J (J (J (V 539) (V 537)) (V 274)) (V 495)) (J (J (J (J (J (J (J (V 500) (V 508)) (V 211)) (J (V 135) (V 519))) (V 542)) (J (J (V 543) (J (J (J (V 129) (V 178)) (V 113)) (V 505))) (J (V 462) (V 535)))) (V 553)) (J (J (J (J (J (J (V 470) (J (V 289) (V 335))) (J (V 181) (J (V 428) (V 467)))) (J (J (J (V 188) (V 195)) (J (V 238) (V 410))) (J (V 427) (J (V 423) (V 94))))) (V 522)) (V 311)) (J (J (V 541) (J (J (J (J (V 187) (V 352)) (V 213)) (V 487)) (V 209))) (V 538))))))
def n45h : Code:=(J (J (J (J (J (J (J (V 58) (J (J (J (V 45) (V 268)) (V 107)) (V 39))) (V 95)) (V 15)) (J (V 1) (J (J (J (J (V 267) (J (J (V 166) (J (V 85) (V 184))) (J (J (V 248) (V 271)) (J (V 380) (J (V 131) (V 135)))))) (J (J (J (J (J (V 142) (V 237)) (J (V 270) (V 284))) (J (J (V 366) (J (V 92) (V 108))) (J (J (V 125) (V 151)) (J (V 152) (V 156))))) (J (J (J (J (V 194) (V 199)) (J (V 212) (V 215))) (J (J (V 241) (V 263)) (J (V 281) (V 286)))) (J (J (J (V 301) (V 311)) (J (V 342) (V 359))) (J (J (V 374) (V 383)) (J (J (V 127) (V 128)) (J (V 130) (V 145))))))) (J (J (J (J (J (J (V 147) (V 148)) (J (V 154) (V 172))) (J (J (V 213) (V 216)) (J (V 221) (V 235)))) (J (J (J (V 256) (V 257)) (J (V 259) (V 273))) (J (J (V 276) (V 277)) (J (V 279) (V 283))))) (J (J (J (J (V 289) (V 290)) (J (V 294) (V 296))) (J (J (V 298) (V 317)) (J (V 327) (V 331)))) (J (J (J (V 348) (V 349)) (J (V 353) (V 357))) (J (J (V 363) (V 367)) (J (V 371) (V 373)))))) (J (J (J (J (J (V 378) (V 379)) (J (V 390) (V 395))) (J (J (J (V 82) (V 94)) (J (V 124) (V 129))) (J (J (V 136) (V 146)) (J (V 150) (V 163))))) (J (J (J (J (V 167) (V 171)) (J (V 183) (V 196))) (J (J (V 197) (V 200)) (J (V 201) (V 205)))) (J (J (J (V 206) (V 214)) (J (V 218) (V 229))) (J (J (V 234) (V 238)) (J (V 243) (V 244)))))) (J (J (J (J (J (V 245) (V 246)) (J (V 249) (V 251))) (J (J (V 258) (V 264)) (J (V 266) (V 282)))) (J (J (J (V 293) (V 302)) (J (V 303) (V 308))) (J (J (V 309) (V 312)) (J (V 319) (V 320))))) (J (J (J (J (V 321) (V 322)) (J (V 323) (V 324))) (J (J (V 330) (V 332)) (J (V 333) (V 334)))) (J (J (J (V 335) (V 338)) (J (V 339) (V 343))) (J (J (V 344) (V 347)) (J (V 354) (V 355)))))))))) (J (V 24) (J (J (V 278) (J (V 169) (V 316))) (J (V 182) (V 222))))) (V 43)))) (J (J (J (J (V 89) (V 75)) (V 46)) (V 3)) (J (V 53) (J (J (J (J (J (J (J (J (J (J (J (V 356) (V 358)) (J (V 361) (V 362))) (J (J (V 364) (V 365)) (J (V 368) (V 369)))) (J (J (J (V 370) (V 372)) (J (V 375) (V 388))) (J (J (V 391) (V 393)) (J (V 394) (V 396))))) (V 137)) (V 55)) (J (J (V 139) (V 220)) (V 27))) (J (J (V 115) (J (V 240) (V 140))) (V 105))) (J (V 76) (J (J (J (V 252) (J (V 87) (V 153))) (J (J (V 295) (V 310)) (V 78))) (V 50)))) (J (V 20) (V 180))) (V 4))))) (J (J (V 398) (J (J (J (V 96) (J (J (J (V 60) (V 112)) (J (V 71) (V 98))) (J (J (V 99) (J (J (V 91) (V 274)) (V 37))) (V 178)))) (V 52)) (J (V 44) (J (J (J (J (J (V 102) (V 223)) (V 70)) (J (V 83) (J (J (J (V 329) (V 119)) (V 54)) (J (V 86) (V 174))))) (V 42)) (J (V 63) (J (J (V 100) (J (J (V 255) (J (V 210) (V 254))) (J (J (V 260) (V 387)) (J (J (V 113) (V 155)) (J (V 159) (V 170)))))) (J (J (J (J (J (V 185) (V 207)) (J (V 209) (V 217))) (J (J (V 275) (V 288)) (J (V 315) (V 325)))) (V 138)) (V 80)))))))) (J (J (J (V 81) (J (J (J (J (J (V 307) (J (J (J (V 341) (V 384)) (J (V 385) (V 389))) (V 79))) (V 41)) (V 164)) (J (J (J (V 74) (J (V 134) (V 143))) (V 225)) (J (V 61) (V 68)))) (J (J (J (J (J (V 173) (V 381)) (V 67)) (V 57)) (J (V 117) (J (V 160) (J (V 219) (V 239))))) (V 51)))) (V 7)) (V 0)))) (J (J (J (J (J (V 32) (J (V 49) (J (J (J (J (J (V 250) (J (V 103) (V 350))) (V 31)) (V 120)) (J (V 72) (V 22))) (J (J (V 188) (J (V 204) (J (V 84) (V 261)))) (J (V 25) (V 65)))))) (J (V 73) (J (J (V 179) (J (V 77) (V 208))) (V 40)))) (V 38)) (J (J (V 5) (V 19)) (J (J (J (J (J (J (J (V 64) (J (V 269) (V 62))) (J (V 21) (V 202))) (J (J (J (V 66) (V 232)) (J (J (V 162) (V 297)) (J (J (V 101) (V 126)) (J (V 132) (V 133))))) (J (J (J (J (V 149) (V 161)) (J (V 247) (V 262))) (J (J (V 272) (V 291)) (J (V 300) (V 306)))) (J (J (J (V 326) (V 376)) (J (J (V 118) (V 141)) (J (V 181) (V 190)))) (J (J (J (V 198) (V 280)) (J (V 285) (V 287))) (J (J (V 318) (V 328)) (J (V 337) (V 346)))))))) (J (J (V 111) (J (V 97) (V 177))) (J (V 233) (J (J (V 106) (V 123)) (J (J (J (J (V 351) (V 352)) (J (V 377) (V 382))) (V 88)) (V 6)))))) (V 14)) (J (V 110) (J (V 36) (J (V 203) (J (V 47) (J (V 18) (V 116))))))) (J (V 8) (J (V 10) (J (V 26) (J (V 23) (V 144)))))))) (J (J (J (J (V 29) (J (V 59) (J (J (J (J (V 305) (J (V 69) (V 109))) (J (J (V 230) (J (V 236) (V 292))) (V 187))) (J (V 193) (J (J (J (V 304) (J (J (V 386) (J (V 397) (V 122))) (V 121))) (V 165)) (V 104)))) (V 12)))) (V 13)) (J (J (V 189) (V 11)) (J (V 28) (V 9)))) (J (J (J (V 33) (V 56)) (J (J (J (J (V 35) (J (V 90) (J (J (V 175) (V 195)) (J (V 228) (V 242))))) (V 30)) (J (J (V 176) (J (J (J (J (V 93) (V 226)) (J (V 227) (V 299))) (J (J (V 314) (J (V 157) (V 168))) (J (J (V 253) (V 313)) (J (V 360) (V 392))))) (J (V 231) (V 192)))) (J (V 114) (J (J (V 224) (J (V 34) (V 158))) (J (J (V 336) (J (V 186) (V 191))) (J (J (V 211) (V 265)) (J (V 340) (V 345)))))))) (J (V 17) (J (V 48) (V 16))))) (V 2)))))
def n45j : Code:=(J (J (J (J (J (J (V 32) (J (J (J (V 1494) (J (J (V 106) (V 123)) (J (J (J (J (V 351) (V 352)) (J (V 377) (V 382))) (V 88)) (V 6)))) (V 1426)) (J (J (V 47) (V 1452)) (V 203)))) (J (V 4) (J (J (V 1425) (V 1441)) (V 26)))) (J (J (J (J (J (V 1450) (J (V 18) (V 116))) (V 23)) (J (V 144) (J (J (V 305) (J (V 69) (V 109))) (J (J (V 230) (J (V 236) (V 292))) (V 187))))) (V 59)) (V 1407))) (J (J (J (J (J (J (V 1464) (V 193)) (V 1442)) (V 12)) (V 53)) (J (J (J (J (J (J (J (V 304) (J (J (V 386) (J (V 397) (V 122))) (V 121))) (V 165)) (V 104)) (V 90)) (J (V 1481) (V 1485))) (J (V 35) (J (V 1496) (V 1462)))) (J (J (V 1414) (V 1438)) (J (V 1428) (J (V 1476) (J (J (V 175) (V 195)) (J (V 228) (V 242)))))))) (J (J (J (V 30) (J (J (J (J (J (V 93) (V 226)) (J (V 227) (V 299))) (J (J (V 314) (J (V 157) (V 168))) (J (J (V 253) (V 313)) (J (V 360) (V 392))))) (V 1433)) (V 176))) (V 1)) (J (V 81) (J (J (V 1430) (V 48)) (J (V 1420) (V 1432))))))) (J (J (J (J (V 9) (J (J (J (V 1468) (V 1482)) (V 114)) (V 1411))) (J (V 8) (J (J (J (J (V 231) (V 192)) (V 1491)) (V 1440)) (J (V 1429) (V 1447))))) (J (J (V 56) (J (J (J (J (V 224) (J (V 34) (V 158))) (J (J (V 336) (J (V 186) (V 191))) (J (J (V 211) (V 265)) (J (V 340) (V 345))))) (J (V 1487) (J (V 45) (V 268)))) (V 58))) (J (J (J (V 39) (J (V 107) (V 267))) (J (J (V 1459) (V 1473)) (J (J (V 1488) (V 1489)) (J (V 1497) (J (V 166) (J (V 85) (V 184))))))) (J (J (J (V 1469) (V 1471)) (V 1435)) (J (J (V 1472) (J (V 1475) (J (J (V 248) (V 271)) (J (V 380) (J (V 131) (V 135)))))) (J (J (J (J (J (V 142) (V 237)) (J (V 270) (V 284))) (J (J (V 366) (J (V 92) (V 108))) (J (J (V 125) (V 151)) (J (V 152) (V 156))))) (J (J (J (J (V 194) (V 199)) (J (V 212) (V 215))) (J (J (V 241) (V 263)) (J (V 281) (V 286)))) (J (J (J (V 301) (V 311)) (J (V 342) (V 359))) (J (J (V 374) (V 383)) (J (J (V 127) (V 128)) (J (V 130) (V 145))))))) (J (J (J (J (J (J (V 147) (V 148)) (J (V 154) (V 172))) (J (J (V 213) (V 216)) (J (V 221) (V 235)))) (J (J (J (V 256) (V 257)) (J (V 259) (V 273))) (J (J (V 276) (V 277)) (J (V 279) (V 283))))) (J (J (J (J (V 289) (V 290)) (J (V 294) (V 296))) (J (J (V 298) (V 317)) (J (V 327) (V 331)))) (J (J (J (V 348) (V 349)) (J (V 353) (V 357))) (J (J (V 363) (V 367)) (J (V 371) (V 373)))))) (J (J (J (J (J (V 378) (V 379)) (J (V 390) (V 395))) (J (J (J (V 82) (V 94)) (J (V 124) (V 129))) (J (J (V 136) (V 146)) (J (V 150) (V 163))))) (J (J (J (J (V 167) (V 171)) (J (V 183) (V 196))) (J (J (V 197) (V 200)) (J (V 201) (V 205)))) (J (J (J (V 206) (V 214)) (J (V 218) (V 229))) (J (J (V 234) (V 238)) (J (V 243) (V 244)))))) (J (J (J (J (J (V 245) (V 246)) (J (V 249) (V 251))) (J (J (V 258) (V 264)) (J (V 266) (V 282)))) (J (J (J (V 293) (V 302)) (J (V 303) (V 308))) (J (J (V 309) (V 312)) (J (V 319) (V 320))))) (J (J (J (J (V 321) (V 322)) (J (V 323) (V 324))) (J (J (V 330) (V 332)) (J (V 333) (V 334)))) (J (J (J (V 335) (V 338)) (J (V 339) (V 343))) (J (J (V 344) (V 347)) (J (V 354) (V 355)))))))))))))) (J (J (J (V 28) (J (V 1410) (J (V 1431) (J (J (V 278) (V 1477)) (V 1454))))) (V 2)) (J (J (J (J (V 24) (J (V 1455) (V 1466))) (J (J (J (V 1483) (J (V 169) (V 316))) (V 1456)) (J (V 1470) (J (V 182) (V 222))))) (V 33)) (J (J (J (V 1423) (V 1437)) (J (V 1424) (J (V 1463) (V 1486)))) (J (V 89) (V 75))))))) (J (J (J (J (J (J (V 95) (J (J (J (J (J (J (J (J (J (V 356) (V 358)) (J (V 361) (V 362))) (J (J (V 364) (V 365)) (J (V 368) (V 369)))) (J (J (J (V 370) (V 372)) (J (V 375) (V 388))) (J (J (V 391) (V 393)) (J (V 394) (V 396))))) (V 137)) (V 55)) (J (J (V 139) (V 220)) (V 27))) (J (J (V 115) (J (V 240) (V 140))) (V 105))) (V 1422))) (V 3)) (J (J (V 110) (V 17)) (V 7))) (J (J (J (J (J (V 1460) (J (V 1492) (J (J (V 252) (J (V 87) (V 153))) (J (J (V 295) (V 310)) (V 78))))) (V 20)) (J (V 180) (J (V 76) (V 1445)))) (V 13)) (J (V 15) (V 11)))) (J (V 398) (J (J (J (V 96) (J (J (V 1461) (J (V 50) (V 60))) (J (J (V 112) (V 1499)) (J (V 71) (V 98))))) (J (J (J (J (V 99) (J (J (V 91) (V 274)) (V 37))) (V 178)) (J (V 1439) (V 1479))) (J (J (V 1436) (V 1458)) (J (J (J (V 102) (V 223)) (V 70)) (J (V 83) (J (J (J (V 329) (V 119)) (V 54)) (J (V 86) (V 174)))))))) (J (V 0) (J (J (V 42) (V 63)) (J (J (V 1446) (J (V 100) (V 1467))) (V 1421))))))) (J (J (J (J (J (V 14) (V 43)) (J (J (V 1418) (J (J (J (J (V 255) (J (V 210) (V 254))) (J (J (V 260) (V 387)) (J (J (V 113) (V 155)) (J (V 159) (V 170))))) (J (J (J (J (V 185) (V 207)) (J (V 209) (V 217))) (J (J (V 275) (V 288)) (J (V 315) (V 325)))) (V 138))) (V 1453))) (V 1409))) (J (J (J (J (J (V 80) (J (V 307) (J (J (J (V 341) (V 384)) (J (V 385) (V 389))) (V 79)))) (V 1451)) (V 10)) (J (J (V 164) (J (V 1480) (V 41))) (J (J (V 1500) (J (V 74) (J (V 134) (V 143)))) (V 1465)))) (V 5))) (J (J (J (J (J (V 1444) (J (V 225) (V 61))) (J (J (V 68) (V 1457)) (J (V 1495) (J (J (V 173) (V 381)) (V 67))))) (J (J (J (V 57) (V 117)) (V 1449)) (V 51))) (J (J (J (J (J (V 160) (J (V 219) (V 239))) (J (J (V 250) (J (V 103) (V 350))) (V 31))) (V 1427)) (V 1416)) (V 49))) (J (J (V 46) (J (J (J (V 120) (V 1484)) (J (V 72) (V 22))) (J (J (V 188) (J (V 204) (J (V 84) (V 261)))) (J (V 25) (V 65))))) (V 38)))) (J (J (J (J (J (V 179) (V 1412)) (V 189)) (J (J (J (V 77) (J (V 1490) (V 1501))) (V 1419)) (V 40))) (J (J (J (V 1417) (J (V 208) (V 1434))) (V 44)) (J (J (J (J (J (V 64) (J (V 269) (V 62))) (J (V 21) (V 202))) (V 1443)) (J (J (J (J (V 66) (V 232)) (J (J (V 162) (V 297)) (J (J (V 101) (V 126)) (J (V 132) (V 133))))) (J (J (J (J (V 149) (V 161)) (J (V 247) (V 262))) (J (J (V 272) (V 291)) (J (V 300) (V 306)))) (J (J (J (V 326) (V 376)) (J (J (V 118) (V 141)) (J (V 181) (V 190)))) (J (J (J (V 198) (V 280)) (J (V 285) (V 287))) (J (J (V 318) (V 328)) (J (V 337) (V 346))))))) (V 1448))) (V 1408)))) (J (J (J (J (V 1413) (V 16)) (J (V 1415) (J (J (V 1474) (V 1502)) (J (V 111) (V 1498))))) (J (V 52) (V 73))) (J (V 19) (J (J (J (J (J (V 97) (V 177)) (V 1478)) (J (V 233) (V 1493))) (V 36)) (V 29))))))))
def n45g : Index (Nat × Nat):=(IB 48 (IB 24 (IB 12 (IB 6 (IL [(2,2),(38,38),(0,0),(5,5),(53,53),(7,7)]) (IL [(15,15),(0,1),(19,19),(13,13),(56,56),(33,33)])) (IB 6 (IL [(1,0),(38,13),(29,29),(2,38),(0xbd,0xbd),(2,13)]) (IL [(38,73),(13,38),(13,2),(0,5),(1,1),(95,95)]))) (IB 12 (IB 6 (IL [(3,10),(73,38),(38,2),(0,38),(28,28),(53,2)]) (IL [(8,8),(11,11),(5,0),(32,32),(38,19),(52,52)])) (IB 6 (IL [(0xbd,38),(2,53),(38,0xbd),(0,9),(9,9),(81,81)]) (IL [(0,7),(38,0),(44,44),(19,38),(0,73),(0,13)])))) (IB 24 (IB 12 (IB 6 (IL [(19,2),(13,0),(7,0),(2,19),(9,0),(46,46)]) (IL [(13,19),(10,3),(2,11),(2,5),(8,17),(5,2)])) (IB 6 (IL [(73,0),(7,2),(3,3),(43,43),(28,29),(0,3)]) (IL [(48,48),(0,2),(10,10),(2,46),(3,4),(38,9)]))) (IB 12 (IB 6 (IL [(14,0),(3,0),(2,56),(29,28),(53,38),(2,7)]) (IL [(38,53),(43,44),(5,13),(19,13),(2,0),(17,17)])) (IB 6 (IL [(0x6e,0x6e),(7,38),(7,16),(4,4),(38,33),(4,3)]) (IL [(13,5),(32,7),(38,7),(38,3),(1,0xbd),(2,15)])))))
def n45d2:=F Wd 537 ((U 1024 51 [0x20a55443]).take 3)
def n45x2:=(B n45d2)
def n45d3:=F Wd 537 ((U 1024 51 [0x20a559553b2197bdcd57e1a6815f3fce5865a057ce5336197fdef73c70865ef6855586a0a74c6e10e1957d2247a1a7bd223443c]).take 41)
def n45x3:=(B n45d3)
def n45d4_0:=F Wd 537 ((U 1024 51 [0x1ef7311286de6448ff1c61a681121c44e869a13b06e10c39865ef57cec1b81e865ef72e1c7bda057cd386a0e7bcd31801d865ef73d5434c04865ef73d5434c03,0x1ef484d121e1a7bd5f3b081869ef3b0d11b83c865ef7355f86e147995c44a1a821ef871ef7355f86e0e6855c86da057cff34e1a6815f34ccd869ef7991220a1a,0xec1b8658660e7bdc534c608660e7bdca34c5f8660e829d357e1a7bdd36861b829a13b06e10e197bd5f48a1a7bd5f48912869ef57d223b21a7e61d7bcd122a1a,0x219839fe7bdce1c219829d3558ec869ef684ec2ee1a7bda148a1b7e5a13b0b5869ef398d121e1a7bda1488761ba19839fc738871b6197bda1554ec1ae197bda1,0x21a7bda057ce534e197e5ef6852234619839a157ce533619839ef73d5f2e6197e5ef73a1b7f9f9684d1869f9684d12d48a866087bd5f44882865ef6855f34881,0x15f534ec8660e7bdcf57e1a7bda057d1286a0e6855f3fce5865ef72dc586def721a186def715a057e1a7bdcf57d55869ef73dcb86def73da05521a7bdcd68553,0x829ef871ef73d5f86def685565561a7bda1]).take 320)
def n45d4_1:=F Wd 537 ((U 1024 51 [0x2137fdef73d5f865f96855f4891e]).take 11)
def n45d4:=(n45d4_0 ++ n45d4_1)
def n45x4:=(I 64 (B n45d4_0) (B n45d4_1))
def n45d5_0:=F Wd 537 (Y n45w 553 1024 [0x11060adc75662e7f5a33087faccfab7a1e4052e2a411624390833e02171ab7a1e403ee2a7f048721067c036e3abc5c0a17321f00bb8e420cf8045c75a566000b,0x7f9083336fea74124e5fef412415feff19045d0ccb48ce8f243d04c40de93bea7f4f2e64fa9d048729a9a13f90b821d9f23a82335420c1db8ebc38b80bdc7504,0x92f61d38eef43c9fa2720b77fa24530d9df91f81e5c54ae65b14ad5580a9d06902a5fe60e1dfcd25e7ea741283dfd4fe0989fd41197a00e41e06f4121c84483,0x6ae935342467a9470cf55cc97c8ebc3a1fd3a173f55cc821dc75420c3eb8ea20c3db8d1741e7f6e83ceffe9c7449157fa7048a7fac6d890d0ca26e06cef])
def n45d5_1:=F Wd 537 (Y n45w 553 1024 [0x10d5bcb8b0d483b34d6f43a1fea943d4f24740d9de7fa06b78740f7ca68636dc7542e0cb71d4103a824c18c171d6959a1f8f1aa42f0e9a943e47e474ea6a684,0x6de4e6bdffa85c2deff55c0d525eda1ff50832d2ff50832beff54a1c99bfd5217874d4a1c97bfd66cb4ab786ade8722aff59b2d2a41c3a759b2d34d6f0d5bc2f,0x44743ff5943ca7538d4f269fa84d11ebfd426913f3de1d9411940e7d68ed00ce7de1d3c0d4f2681a8241619d08973f45e4e6bfd0401a9e41fea9a0678f4eab81,0x3a7520fbffab3017a1c6a173f56f43fd42482b14e350914c72b8d78ad95ccb53fbfc5313f59b976cae65a6567d277ff55217fea9])
def n45d5_2:=F Wd 537 (Y n45w 553 1024 [0x74e9957410666dc68208311e3aa1702f8ea84197371d4119574107fa84188e5a5c73ff744ff3ff7441ff51065a596371d50b8535c74eade455c740d9a0759843,0x1d5cab66ae2db35702d9ab7d6cd648cd58ecd5c766ad15a0d04e83faa127f55a4fe9d079fd4103a822552ff411cbb65736d32827413fd3a655d044fea81cb7071,0x3a7509a4c75782d0fe9f870f3f50556ffa7509a5c8ea849cb7152f412725c741967e9cfcffdd040d0472ec3ab9561d411c5b0eac70ead15875c233503b2b9b6c,0x611bd695988e9d42691822eb5b6152bc96cae6db14addda1f52ff1693ea4117460ff])
def n45d5:=(n45d5_0 ++ (n45d5_1 ++ n45d5_2))
def n45x5:=(I 64 (B n45d5_0) (I 64 (B n45d5_1) (B n45d5_2)))
def n45d6_0:=F Wd 537 (Y n45w 553 1024 [0xdc3e01771d50902ae3aa106045c7542e00d71d50b802dc7577ed00d4120b9fea8485ffd50929affa742509fcf9da121c84a10f9fd5989052c02b8eb4acc5c01b,0x18a97f899a751789fe9cfd6bd0b9fd5083fce8e090d42e64fa9d0fca2f0cdfc8f2d562f21c85c0e426a67c036e3a73f5af3f568ed0b9fd502beff50b993fa3d50,0x190d671d579df93fab312fc052e3cc98d2b3179feacc6f43fea828f7c04ee3aa17012b8ea841ff35b68f53a066822c5e43909446c3909a99f010b8d579df900fb,0x3aa086115c75420c21b8ea84a8ffd500ea84dcfd579df9017b8ea85c05ae3ad23e64c69599e34a85e7f598bc88ffd598925effab33f5437a1feb317])
def n45d6_1:=F Wd 537 (Y n45w 553 1024 [0xa79391f9f5320cdd05e509fd545f21d54d4ef9fc349790e17941ec385e49cb0e1794208167c8ea84185f71d8750b9fd5083fd42e64096e3b0ea173f50b99023b,0xa170eabfea80754260fea5e819aad5779dff5320cdd05e49cbfea849057f42f23cdfef40cc8fc83c90e426207553bea7fa85c0d5bd0f27f0bc8c77fd77a1f8ff,0x46902a740f02a5e83070eae659fab55619ba0d2335fe60f79fde8199079288dff20f2510bfa99066e82f283dfd4e819bf91e5aac5e627f5af01c83c0e4225cfe,0x1d32763a2f3bc344c8e1d32744a1e4fd1391f9fd3276f392f81e5c54822eb14bfc6299f3b4cad6df401532])
def n45d6_2:=F Wd 537 (Y n45w 553 1024 [0x142e087719ea9c97c10ae3a8bc9c96205c7542e07f71d44d4c3db8ea2f3bffa64e8bc8a7fd3274e066993a13ab650f0fa307bb284c2e4345e506b0d17989903cb,0x58a55d007413685e7fa742e86dff5535342474f545f3fd3d4147fe9ea173f55e453fe9ea9a9fe7a8e486a51c355c0cf55f7e4fcf54e47e5f233d5392f822dc75,0x18f5a566ce740e7d6bac5e7fab366b4ab78755bd0e87e3c754242ffea8494d7fa848a7fa074193a78ca82417219d09881a9e4bc3393d3aa7786a943e47e454d3a,0x75667e81abceffe81c7ade77ca7fd3c7aabc9397fd3d5bd0c6db8eaaf24e58d171d55c192e3ab3381d40e7007566a35879c634])
def n45d6_3:=F Wd 537 (Y n45w 553 1024 [0x1929aff54ef266ff393d3aa7786a94392f7fab79157fab79117facd93c7691e9d3eb34c9ea0ca95ab65483ef0d5bd0e1bbe5343fd4f24354efa9e48e9ea1706db,0x43599f6955e5fbff54ef2f6ff50bc86abcef0bff50bc86abcef2e2fea5419504f6d9a685d955d0790d42f2f0a951f527b67e9abcb2abcbf7a1ff50b857dfea17,0x21a84d03393d3a8486a112e7eb1c5c350b92ffd4035090d42e06a12f83fa959b14b4a993d47193d4a35b2b33ed2a4f6d9a7599f69a6af21a910b0d573dac355c,0x678e00b8f4e9f7874035056ac353c])
def n45d6_4:=F Wd 537 (Y n45w 553 1024 [0x1d50832d2ffacef94ff53c91e2ea71ab07bc8df71a84d3ea563b281d1c64f52fb6c9ea5bec06b1c27b61a84d03599f6955d079fce8e0989f9ea12a3fea076de4,0x40754240eab481d3a655d19a741e4ff4e8faba0989fd549b77fd4100754f20ffab3669e3d694fd59a655d277ff552665fea9de23ff54cd5090eaa77a1ffaa121,0x1a2f2405c6742f3fa85e5e3cdc6a17078b8f39e3e750bc8ef71a85e5e3adc754f124bfdfe20ea97ab0ea08cd59b3563b35c21fa81cfd599fac90fd58e7eae3a,0x1a8273619e9f6bc5c3504c6c3504a6e7f55e77fea1323fea128629c610b])
def n45d6_5:=F Wd 537 (Y n45w 553 1024 [0xd3f5706d00e9ea12072071d87540dcbdff9ea1bc47fea86f0bffab301d033f4f1e81d0cc0e3bdf29ff5410bb28ad0e356f4320ee3aa12415c6a3803504fee453,0xd42f24edc54d3a62957401d04da179272e3aa121792f71d3a84fea12f22ae3ad2b30eb4acd9ab8d687f575ed042effa7a81af7fd05dc7a7acd9a067e82ee3d03,0x6a01d509832d2e2a6b4a03a0bb8f5a40cfd05dd3f5706c5e7fa071ea2f217fd4d43340c5e50f29c7501d44c196371a806a1370b0b8f3a85e4a6b8ea85e4a5b8e,0x3a071f32634a85e7f50bc88e17c7542f25d5c700d0bc96d71d038f69c780685e7faa173faa125edfd4a832a0a15c86a179788e878e])
def n45d6_6:=F Wd 537 (Y n45w 553 1024 [0xd5741e7fa7a82217fd3d42e6f8ea8499d71d5083336e3a09b42f2665c6a12f32ae3ab366acd092f6e350b9fa806a130623c54d53354700754146b0eacc5e42f,0x3a73f3ff67e7eaeb350441aba0fea82b17fd5079fd4119a78f3ff74fd41132ae827faa1120e3a7a96fb1fd3d517854acdcbb6295ccb4c52b3e803ab35aaee1d3,0x1d50b874dc75427faa170e8b8eacc5e4e7b8a9aa01d7a0bc9c971ccc5e4e3b8eacc5e4ddb8f32634a85e4dcb8eac763ef750bfea17482e5f1d3d424d4b8ea081,0x1ac3a13fd1e9ea086dff5410bbfe9cfd3d3f5af3f503a113faa07edff540f6bb91d1e9ea170ebb8e9cfd3d42e1d571])
def n45d6_7:=F Wd 537 (Y n45w 553 1024 [0x2a3c74f59ad7f0e1d5d2b0eacc3ae119a81d9b0ef0ecd5d2b66ae8db3566cada5b359232b0ecd5c766ad1da1fd3d4049fd39fa78f40174fd78741e7f574ac4dc,0x19d0792885c54d3a6295741283dc700d1c01e60342f282dc54bfc4cc034719a751780f301a179891ad75a1793d6e392d1624efb8e019f80753325a2c4ff540f6b,0xa6666b45b39d4b1580ebfc5a40d7a2d334117460e1a829d77fe9d42e83fea095da417fd51c01e750ba397fe750ba35731d58ecd6488074e83c9446e3ac9100e,0x8d278f40e3c03acd96bdaeb60d20bba7eaf259f5d0b3f571ecf1a5706cfd5bfb3eb7b67eaddd9f5a6b])
def n45d6_8:=F Wd 537 (Y n45w 553 1024 [0xd78ad8a6aefdb14ae65b14ad4da0a958fd035874c758754b8d8754b5d875039fab8ea2f1f534e98a55d0693f9f8ba9e7f56b6d0c1ffa067e019e3482eeb3179,0xa9ad2b30a958ed45854])
def n45d6:=(((n45d6_0 ++ n45d6_1) ++ (n45d6_2 ++ n45d6_3)) ++ ((n45d6_4 ++ n45d6_5) ++ (n45d6_6 ++ (n45d6_7 ++ n45d6_8))))
def n45x6:=(I 256 (I 128 (I 64 (B n45d6_0) (B n45d6_1)) (I 64 (B n45d6_2) (B n45d6_3))) (I 128 (I 64 (B n45d6_4) (B n45d6_5)) (I 64 (B n45d6_6) (I 64 (B n45d6_7) (B n45d6_8)))))
def n45d7_0:=F Wd 537 (Y n45w 553 1024 [0x236dff542509fd3d424354e4be7f54243fbfeb5e19907921c84c40ea84df0f9fd87509096ffaa120bdff4f1eb5f1eae3a121d50881a84e40e27aa127c036c02b,0x40903a78f4f50793fd509436ffaa1285dff4f1e9ec7ad7c7a81d0989fd5093f6ffaa127cdff5424f6bfe9ea13bffaa1287fd42621517fa84c40d53bf27f4f509,0x84d606dc75af42f2065c75403aa13700bb8ea85e5ffa85e4350bcbf201371e750bcff5425f8035c7566ccf9dd3f5c21fa81cfd599fac90fd5afb3f571d00e9ea,0x7542e285ff21790eefea68d4d51f91c0cd5f1f351ee82f2142f390385e7c70e425f81c2f22059f3faa17])
def n45d7_1:=F Wd 537 (Y n45w 553 1024 [0x1a85e474bfea84d4fea547d47032a09edb27276bd0bb2a095dc86a17881a85e5f93ea6a848d77fd51c0ce750bc87542f13c7fe9e3d6bd090ea8440d42723f00db,0x18f5796e3d7091d6d2e3d5b3b8eb0f1d692d1faa5aacfc968b179fa9aa66a8e00f3a85e27f58f5af42e7edff542e7f542f2ffd42f241dff21791faff50bc8f17f,0xeaf8f993842c9b0ea3dd05e43909430a179c81c2f3e3870bc88167c042e3aa17de075c54d39ea6b5e7a9ab8e98a55d19a78f5af4719aa8bc079cf1f3b5f1ebfc,0xd413db64e85e4350bcbf27f21790eefea68d4d51f91c0cc82736c])
def n45d7_2:=F Wd 537 (Y n45w 553 1024 [0xde43aa17df7cfea84df042b04ee3aa5bec482571534e98a55d19a7470079cf1ea078eb0e85e7faa1288dff542f2ffe42f255dff4e84a1ff5426a7f52a139010b,0x1accfd5311619cea0f2f3fe750bcc4fea84a8ffd50bc9b77fd51c0cd5051ad9ab38f9a906950bceffea85e49cbfea86f43ff3a85e46bbfea85e509fd51c0ce750,0xc75662f3bffaa179272ffaa17942031715354cd51c01e750bcff542f27edff542f3bffaa1323ff54250ff50bce4fea84bf017b8eacc5e7fab38f542f3bc14b8e,0xdcfea84d4ff51c0cc3a85e727f9d42f21a85e720d77fd875090d42723f3faa174204b71e750bc84971d50b811dc7542f2115c75662f3bc1fb8eb1eb5e85e41ab,0x3aa8bc079e1d42f3fd50])
def n45d7_3:=F Wd 537 (Y n45w 553 1024 [0xc756d6d09fea84a237fd509442ffaa173faa13530bee2a6a8485d71d51c01e750bcff5410ffaa17be05171d50bc84f71d50bef09ae2a6c3a99b0ea382425b,0x3e3ff5af0cc83c90e426206a1391f9fc85e509f535424355e72075bcf8f7cfe42f220dff079790e179881d45e7788167c8eb5e2f21a5c7542f2195c7542430b,0x6f237dfea3819504e6d93d8ed783d0797654131b90a179881aaf3bc350991c350943c9fd45e46dbfea7033509cdb3993842e83f079790e179881d6f3bc3a8943,0x1dd05e627f542547fea8075426e7d4d5066bd05e77ff5af0cc83c991ff90bc9397fd6bc3320f243aa1bd0ff50bc8a7fd45e480bfea84d4ff50])
def n45d7_4:=F Wd 537 (Y n45w 553 1024 [0x1e73c7a08ba7f3b5e7ebfc3f3e771d7a2e3ad75a3f55aac3321a466af8f9a8f740f19af4183de7faa1288dff542510bfe42f283dfd4c8fc8e066af8f9a179887c,0xde7207971d5090eae2a69eb14d6bd8a6c3a7ead6da6297a334f4fd6bcfac3a38cd53276cd531d6cd52fb6cd52df6c5354b4db3551780a991f91c0f02a6a860e1,0xd42f220dc75434979fea85e507bfeacc5e77ff542f24e5ff542f284102e2a6a99aa3803cea0cc83cbcff542647fea84a1fea179c9fd5097e07f71d45e7fa64e8,0x3aa1224dc7542448b8e9ea17911ee3aa3f25a2c5e446b8e9ea121aa725f045b8e9ea121aa725f042b8e])
def n45d7_5:=F Wd 537 (Y n45w 553 1024 [0x35092f3fd5051ffaa173fa7a85f7feabc9077fd54d4fea54ca8e32a4f6d9393d3a8f9ea07d4ad5dd95257721aaf2f0d57df93fa7aaf236dff4f5090d5391f97c,0x2ca9e486a1310350654265e1aa77e4fe9ea1236dbf22a6a8074f1e9ea3f55d05e5091d50bcfea179c826dc74f50bc89971d545e1534f5334f51c01e73d419a7,0x43a78f4f50793fc4f4f509436ffaa1285dff4f1e9ec7ad7c7a81d0989fd5093f6ffaa127b5ff4f509dffa8488ffd50943fea123c5fea091d86727a75065415ab,0x1d59b35c21fa81cfd599f5b4b3f5921f5873f571d00e9ea024])
def n45d7_6:=F Wd 537 (Y n45w 553 1024 [0x6f313faa12a3ff54719aa51ad9ab33f9931a13d6955e77ff542f21d55e77a1ffaade87e3c754245ab8ea848b371d7088074e83c9fd42478b156e3a7a8092454b,0x1d50951ffa8bcca7fd54d4ff3d42f21aaf3bf20d771d50bcc41a2e3aa17918ee3aa179186e3ab366a073f5667eb243f5639fab8e7eb4a85e7faa3819a81e3e750,0x13f5d1c3354048cd3a0f2f3fd50bca1b7fd393d50bcc4fe27a7aaf3bffa7a84c8ffd3d4250ff3d42f3906db8eaccfe73d42f3fd50bca1b7fd51c0ce750bc9e17f,0x6a12445fe727a75065415ab90d425e1a9950de87fa84bc86bfd42f23cdfea1791d6ff509a9e48a9a7a99a7a8e00f39ea])
def n45d7_7:=F Wd 537 (Y n45w 553 1024 [0x321a8fa85e5fbff50bc86a179799f7fa849957fa8498f7f9c9e9d4195056ae435097c8ffa84bcc2bfe52542f21ca4aaf3bd0ffb79df29fea9de4bdfea12455e4,0x1a84dcfd42f26ddfea3803507970d42f125ff52a654718a5419528d6ca8fa827b6cc4eb33e727864f292d09e9d8ed7c759a3e75269d40fa95abbb2a4aed955d07,0x1fd42510bfd42f286dfea17942effa6a4a85e506bfa951f51c0ca827b6c9c9cea4d3a4ed793a0742eca82576ca85d20b989fa85e4fdbfd42f27b5fea12a3fea01,0x1a85d20b9fd42511b])
def n45d7_8:=F Wd 537 (Y n45w 553 1024 [0x4e056ac2a541e06a0f13db0d667e2758e7da137dec9be3763b848ebbb71d03c759c75b3b8ec923ac78eb8e8327a809198751f3939d49a7507970d47d42e83ce4,0x18cf50125e473b8ea82497fd3c79faba9957401d50562c3aa66a83c9fea84c4fea80754260ffaa66a84efa9c6a38123bfce4f4ea38ca97db654b7db2a8bc06a,0x44a18fd71d45e47cb8ea807541e48f571a85e479b8d47195329602a541e06a0f13eb0dc220c9d07979fd42647fd4250c78b8e9e3d506641e5e477b8ea85e475b,0xea85e47fb8ea8e00eb5e7f3a85e7faa])
def n45d7_9:=F Wd 537 (Y n45w 553 1024 [0x1fea81c17fd5036effab3669e3d694fd59a66ab4701d52977bff50de23ff5437a1ffa9faa1be53438d42f2425c6a3827f50bcc4fd579dffa84a190771a85e453,0x31d58ecc033f40971beb71e01c79f1ba7eb843f5776cfd5b3b3f5921fab1d335672d9a7a7eb5fa3b347aa5a2c074f50120761d4cd3a0f27faa085dff540fdb,0x1179ff3a85e6214771d50bca176515c54d500e9e3d3d8f503a3f55d05e7fa742f313faa1792a2ffaa17928ec9cb8eacd9ab3427fa7a84effd42447fea84a1c97b,0xe81d1790e17938ef7ff58f542f28794e3aa170afb8ea85e4acb8ea8e00f3a85e4abb8ea85e4a6b8ea988b])
def n45d7_10:=F Wd 537 (Y n45w 553 1024 [0x85f15354cd51c01d5051ac3ab33f9931a547eaba0bcfd4d509dffca4a85e44743c753803a851ac3ce31a47b0e3d694fd599fad2a179fa9a86681c7a7a2f3be53,0x27eb243eb0e8074f5012074f1e9ea0f26478ea84ff5427797b71a8e00d4146b0d667da58eb342f3f52a0ca82856c9ea1790d42f2fde23c713d3d42f3fd50bcef,0xa173daffaa173c6ffaa173faa17939eff90bc9c77fd50bc9bb7fd50bc9b97be3a7a85e4d0b8ea85e5e67dc54d500e9d1faae82f2665c7542f265dc75c21f5b4b,0x3ab9971eae0dc7ab6771d61d1fab3e87e4b458669ea125e7faa0885ff542e805ff5])
def n45d7_11:=F Wd 537 (Y n45w 553 1024 [0x18d4d694f5356698a55d19a7a8e00e9ea0a358754b55b354b4db341764f4f599fab372ecfd038f00e3d05d93e6a41a4e4f41364f40c9ed3278064f3e5750bcef,0x19fea85cf0b36ee3aa17936ae3aa179366e3aa179362e389e9ea17935ee3aa126b5c7541e5ffaa17892f8ea849a971d50fea84c1c754b7d8feaa2f0a9ab3629a7,0x1fe9e3d874fd6bd09fea844b91d500ea84dc3aae3aa179392e3aa3803cea179382e3aa17937ee3aa17937ae3aa179376e3aa179372e2a6a99aa3803cc9e9ea17,0x1d3c7b0e9fad7a66ab4712a3c74e7ec33f401759ad7b35e1d0754b7d8fea83c])
def n45d7_12:=F Wd 537 (Y n45w 553 1024 [0x45e4fab8a9aa127cdc7542f27c5c7542f27bdc54d5335470079d42f27b5c7542f27a5c75639faa1793cee3aa1793cae3b0ea3803ab1cfe7875066c3a9e5e4f0b,0x18eb6968fd59cb3f4e988b3f54b558669d0125c3aa17482c350ba3f61d50ba3973122a6a99aa3803cec7abbb68fd6bf471793f6e3aa1793f2e3aa1793eee3aa,0x1179412e3aa17940ee3aa17940ae3aa179406e2a69cf5361d4c52ae8cd3a38cd545e03ab1cfe73c7a09b8f40971e01c7ce726fadd8f9daf8f5fe47ce81e3d5d5b,0x2a6a99aa3803cec7abaf685e50bb8ea85e50ab8ea85e509b8ea85e508b8a9aa01d3a3f55d05e507b8ea85e506b8e01c7aa179416e3aa3803cea])
def n45d7_13:=F Wd 537 (Y n45w 553 1024 [0x50ba397fd50ba357fd50ba2b731d3d4caba00ea83c9446e3a7a807541e4a2171d58e2f287dc7542f2875c54d533547007993e73d419a741e5e50db8ea85e50cb,0x874e8fd5741a40e9d415ab0f3c3a99cc9c2b64f4f1e826e3d00dc78071f39ec7abc5683c0ea82a161842ec75874307bfeb69682677fac3a098dff542e905ff5,0x59ab1fa3354cfdb39d672d9ce7a7f3b5e7eaccfd58fa3b34f63d40e988b66a986b66a982b669ea5eed9a74bd5b218b8f9c7cea5a2d9aa58ac079a9216b9ea024,0x2f8dd6d2cfe75b3b3f56cacfe64e0fbb1d6d2e487d6bacfe758e7ead4d9fceb8e7ead2da])
def n45d7_14:=F Wd 537 (Y n45w 553 1024 [0x1af459fad2d79fcc9c2b64f61dc21fabc567eb1eb5eefd9fabbd67f3aeed9fb0ebaf67f327b0e81cfd5d5b3f9931a13d864f5a5667eae659fab8d67f3ade5a179,0x3fe718d23d871eb4acd9ab936cd59b896cd6be48ce74fd5eeb63b3563b516ce6033f9c0971f3806e3e64c69691e7f6e37dee3e6038f99383edf1b8f9be174f,0x746a69ea669ea38cd3d4cad8127d4d50d27f54159bfa9b0ea0ec3a8e054d3a629574669d1c669d32961e7d4d50c1ffab366b4a7eacd051aff9f1ba7eb244138b,0x1c997b668f547168b0e9ea8bc7d4])
def n45d7_15:=F Wd 537 (Y n45w 553 1024 [0xeaccfd5bcb3f56cecfd6487eac73f571d335672d9a7a7eb5fa39c0eb844ca58754c758754c55874f52fb615354bd5874f52df61d52dd61d52df6b6d8754b6589,0x1d40ec53566cd5b5b629ab676c53592314d5afb66ad6db14d58ec53571d07566cd58ecc033f40971e806e3d691beb71e01c79f1b8f3e174fd7087eaeed9fa81cf,0x54d59854d58e1535a1f9f6b3d4cf9d9ea67c6eb14bfc629ae118a6aeedb14])
def n45d7:=((((n45d7_0 ++ n45d7_1) ++ (n45d7_2 ++ n45d7_3)) ++ ((n45d7_4 ++ n45d7_5) ++ (n45d7_6 ++ n45d7_7))) ++ (((n45d7_8 ++ n45d7_9) ++ (n45d7_10 ++ n45d7_11)) ++ ((n45d7_12 ++ n45d7_13) ++ (n45d7_14 ++ n45d7_15))))
def n45x7:=(I 512 (I 256 (I 128 (I 64 (B n45d7_0) (B n45d7_1)) (I 64 (B n45d7_2) (B n45d7_3))) (I 128 (I 64 (B n45d7_4) (B n45d7_5)) (I 64 (B n45d7_6) (B n45d7_7)))) (I 256 (I 128 (I 64 (B n45d7_8) (B n45d7_9)) (I 64 (B n45d7_10) (B n45d7_11))) (I 128 (I 64 (B n45d7_12) (B n45d7_13)) (I 64 (B n45d7_14) (B n45d7_15)))))
def n45d8_0:=F Wd 537 (Y n45w 553 1024 [0x1d50bc9f3faa1790bec0db8ea85e407b8ea85e406b8e9e3d874fd6bd00ea83c9fea84c4fea84effd42727f5426f9fd5093e7f54242fbfea8484b7fd509036c02b,0x63d6be3d5c747eaba1faa676cfd568e7ea961b0cd5057ad9aa1a466a83c66a8297779fea85e27f292a179c9fd50bc8d77fd50bcf8ffd5097e7f542f2205ff13,0x142f287dff542f313faa1793c2ffaa1287fca4a85e727f542f3e3ff542f2205ff13d50bc9f3faa179096c10b8ea85e40eb8a9aa66a8e00e9e3e64f3f7763d5eeb,0x754250ffaa1791aeffaa179be02771d50bc823715354cd51c01d3c7cec7abdd71eb5e8fd5743f55a38bcff5])
def n45d8_1:=F Wd 537 (Y n45w 553 1024 [0x235dff5425f812dc7542f2125c7542f2105c7542f20cdc7541e5e7faa17989fd50bcef062e3ac7ad7a17905ee3aa3803cea0cd507979fea85e627f542f3bc13b,0x6627f542647fea84a1fea179c9fd50bc8d77fd45e7c7fea84bf02fb8ea85e42eb8ea85e428b8ea85e426b8a9aa66a8e00f327b0ea0cd507979fd42f393faa179,0xd179f1ffaa12fcfea85e6f9fd45e440b3e47542f219dc7542f218dc54d53354700754138b0eb5e7f32707d93c4f6193cf8dd8eb6971eb2442e1d504cee7faa17,0x3cc9c2164f13d8763ac3a3f5e87ea969b0cc83c66a860f70ea826373fc85e627f542f3bffaa1323ff54250ff50bce4fe])
def n45d8_2:=F Wd 537 (Y n45w 553 1024 [0xe4feaaf3e3ff5425f97c8ea84df045b8ea84df042b8ea83cbcff542f313faa179de205c713d8750bc87f71d50bc877715354cd51c01d504e6c3a7a7eb5e2f27c,0xd3f5af403aa0f27faa1313faa13bff509c8fc8ea85e450b8ea85e5091d50bc897715354cd51c01e64f4f51faad1c3354af5b354a5dde7faa17dffc4ea3ea179,0x5066a8297779fea85e4f0bfea85e77ff54250ff50bce41aee3aa0f2f2315c75470079d419aa0f2f3fd50bcc4fea8fd50bceffea84a1f8f1d507922adc74f1ec3,0xd42f32ffe2751f94950bceffd42647fd4250f24713d3d42f236dc7542f2365c54d533547007993d3d])
def n45d8_3:=F Wd 537 (Y n45w 553 1024 [0xde483b8ea85e47eb8d4199495079791e2e3aa13538d42e91dfd4a9951c01a827b619c9e193d32763b5e832a0ad5b3292a0f2e1a825773fca4a85e627ea1797e4,0x6a17988545c7542f253dc7542f310a3b8ea85e49fb8ea85e7faa179884e5c7542f24ddc75427792f71d3c7b0e9fad7a66ab4701d50781d5052ee7faa1bd0e350,0x9faad1c3354af5b354a5dde77c7542f2665c74f1ec3a7eb5e807541e4c8f1a85e7f94950bcef11e3aa179fea85e77a1e3a8bcff58f542f3be538ea85e4abb8e,0xeaccfe64c684f4e4f6193d6963d5eeb8f5af8f5668fd574])
def n45d8_4:=F Wd 537 (Y n45w 553 1024 [0x1bc9f371d50bc9ed71d50bc9e371d51c01e64f61d419aa0f2f2785c75425478ea87f5426e47542f2705c7542f26ddc7542ffd50bccbe2a6a99aa3803aa0a35cef,0x50bca1771d50bca0f71d50bca0971d50bca01715354cd51c01d3c7cc9e9c9ec3b1eb5f1ea0747eaba1faa622c335415eb66a8297779891d63d6bd0bc9fb71d50,0x615b2789e9c9ec3b1eb5f1eb8447eaba0781d5054ac3aa183875414cb0eb5e7f327b0ea0a5dde63aa1288dc7542510b8ea83cbca1f71c4f4f50bca1b71c4f61d,0x389e9ea0240ea86903aa0add875415ab0ea82af61d875334f1ec38f993])
def n45d8_5:=F Wd 537 (Y n45w 553 1024 [0x299b0ea67ad9ab396cd53376cd3d3f5af3f993d87568ecd53136cd53116cd530f6cd52f56cd52d56cd52d36cd1ea968b66a966b66a964b66a963b66a961b179,0x31beb71e01c79f3b8f3e571e7c6e3cf85d3f993d6bcfd7f87eb843f5786cfd63d6bdddb3f5039fab33f56f2cfada59fab6767eb243f56becfac39fab1cfd5c7,0x3aa5bec3aa8bc7d4d53354719aa652c3cfea8e052effab366ac766019fa0db8f993d3c7a09b8f993d871e81ae3d02dc7a04b8f40571e806e3d691ed3])
def n45d8_6:=F Wd 537 (Y n45w 553 1024 [0x1534e7a9b0eb14d6bd054aba074f1ec3a7eb5e99aad1ce0754bed89])
def n45d8:=((n45d8_0 ++ (n45d8_1 ++ n45d8_2)) ++ ((n45d8_3 ++ n45d8_4) ++ (n45d8_5 ++ n45d8_6)))
def n45x8:=(I 192 (I 64 (B n45d8_0) (I 64 (B n45d8_1) (B n45d8_2))) (I 128 (I 64 (B n45d8_3) (B n45d8_4)) (I 64 (B n45d8_5) (B n45d8_6))))
def n45d9:=F Wd 537 (Y n45w 553 1024 [0x45e7247542f235dc7542f3e3c75425f91d50bcdf23aa179102e3aa1793e47542f217dc7542f212dc7542f20c5c7542f209dc7542f2085c7542f206dc7542402b,0x2a6a83aa383fce3d3c7b0e9fabdd67eb5e99aae8cd568e03aa0af587541e075414bbbcc7542f287dc7542f3123aa1793c2e3aa179df1d50991e3aa12871c4ea])
def n45x9:=(B n45d9)
def n45d10:=F Wd 537 ((U 1024 51 [0x839ef6855f4dd12]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 11:=by
  have f2:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 1) rfl rfl
  have q2 : L n45T 2 n45d2:=(f2 n45d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n45d2.length:=by decide +kernel
  have f3:=S n45cfg (nx:=n45x2) q2 e2 rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 512 56 [0x63b1d8e]) (by decide +kernel))
  have e3 : 9 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4 : L n45T 4 n45d4:=(A (f4 n45d4_0 (U 512 56 [0x9f65b2394ca1c8d2b69f1cd6d6bc9e571c6cc9885c24dc8658d88d376432191c8144a251c7a3b1d8e476391d8e10a344221c7638a28e28e54a394c9dae7d69,0x1a72c69]) (by decide +kernel)) (f4 n45d4_1 (U 512 56 [0x64b1f46]) (by decide +kernel)))
  have e4 : 66 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5:=(A (f5 n45d5_0 (U 512 56 [0x70b872ce1cd3872e6b35e50d651289aea150a8144d66b359acd795cae5325909e0244c69e4e44a2091304cdc5128d804821371c0dc51cf147365f2f946c19b,0x28e64a39c28ad8a39dc8efc9b502684ca39acff233449e3e677a7570e637051269472c5128944a2515b14730e1ceee0a39b70b872ae128945c25128944a2e1,0x288844221289451da026944a251d3e94a251d093741a6d0691248ed0688422110e8d1c2110ec442211088743a0cb9473c51cf658a24d9e02401c928934a24d,0xca924dc30d56a4bfa8d5653506b371bb526ea71acdc6e371ba4651288257abd5eaf4a2e85eaf515a2d208443a3450855e4d]) (by decide +kernel)) (A (f5 n45d5_1 (U 512 56 [0x109b8dc211097cbe5f10a03766edd084a66eda084a6241209043b3126cb726dd7ebcbfafd6824a21c5d1a721ac34aead4d2349a4d2691309892ba2f97f69b2,0xd96fb63933217c1226319b8dc6e371b8dc6bd91b7666b121b44c2609898266dda6c8427e3e9d043bb10884e821371b84224dd6cf722112084427d3f97cbe21,0x8c1ba2e3034898d2263a898dc6ee1cf04c096109a7950289444c26130984c6e37540a22628898a3b33a1d0e873391c37c70321b8dc71386d0dc30d0190486e,0x28d46307428c5cbe69daf34d22634898ea26371bb993c130244c266109a78132ff28a26b359446150daea06051288c0a25128ed75a6bd4f2ca3233753ce826,0x4617f42512f97cbe5f2f97cbe5f10884be5f108849a09dbb85c25128e5d6c093c1c0e1963c2d8f07804d40a2518c6c0e85128946a074288984c64a31c8e9ce,0x1a2481b849be1083cbe5f359acbe5f]) (by decide +kernel)) (f5 n45d5_2 (U 512 56 [0x34898ea0004cf04c26000276808006f012512880322b600000002110e8f4821108ec42211209373ba1deecdc72391c8e5be180c35e300783c76603d1e86030,0x288984c26130984c0928e6ca22613000000000000005109e3f8426131a44c26131d44c249d63b82133ad9ce4b6b3d9f35bf28824ea00def24eb995b518a3c5,0xce34012093c2d8e4723904f805128944a2d05b340f0b65b04c125104d182626e2000125104945d05104944a20928824a391e20241269e0cf0d2b6b44f0f150,0xde02678003489b79cfc9718120934f0a78693ada2787804d184c26d58980000000038dac741444c26130984c26049444c26000000000049444c09288242626,0x4d9ce404022d8a2512880d6cb65b04f3c517082f4c6c136fb6baa327375dcb349a679cc04890c66331ad8c66331b434a6c2f9c84dbee471c00e104cf0d226,0xdb144a3a728b40a25168144265109944a25109944a226a89479c72df145c24b709473eb6]) (by decide +kernel))))
  have e5 : 189 = n45d5.length:=by decide +kernel
  have f6:=S n45cfg (nx:=n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6:=(A (A (A (f6 n45d6_0 (Y n45h 398 1024 [0x163c8699ee1bbbbba9df75d77dc376c566ee8d0a292ee898a7bab3dddd33dddf77cef37d074f77774cf777ddf3bcdf41d3ddc38f333ceb56ce189999997798e2,0x1759021869826605ab67b918693ea5f8299c13359982080691a4619902cab8a644bacc759875d9b374a0c360838e050a7781bb15dd266aee467bbbbeeee9eeec6,0x2c6318ebac9ac0c36083814c60d9576489a627450d50d766baed655654d75d75dd29d75d7775a98759129bd209737c29b9d7b1853aee95dd041c3bddc3b7c378,0xf77c8f2cdd151744c53dd3dddddc8b0664ccad5b3dc8c8cb259338266b33041332c964c49c6893b2651224f3c4893c46d4a7a9aa6893e55e764c9b329c6198c,0x33b2c538ca50c0ccca9294d34ca12ddc5a88eb593218e1eaf22156a1b35d60d50d9aed655654d75d75dd29d75d7775a98758ce6f98dcfb199221a67bbbbbbb,0x175dd29b6dde3a5de767ae8665486991a666666666834cdd773234ec566998d4a2b29999e99e18199b0d1a719633ac6fd0c35fa9d9629e79e7a9aa66c8a77f98,0x16ce35b75de1dabbcecde9e751e97f6db19b66ba33bdbadb7c736ec0ed5de766f3325dccd13304cc933450e65c9de66099725acd12315014c29d999765d19dedd,0x252ccf77d36eeeef6333dcb377753beebaefba2d2e1ba61d8f4f4f774badb6e8d56f9876be619c219dedd6dbe1d]) (by decide +kernel)) (f6 n45d6_1 (G 1407 n45g (Y n45j 398 2048 [0x2e77797c6a9858cf42c725bae3ba3cbe5f1e3abebbef32ee3f5f40f6e013003dc0f7eee76bef605d49dabebb5f7bef32ee3f5f40f6e010b7b03dc0f773b5f7b,0x495489a4d1a2591349a4d26895389a4d269349a4d268d0a9a05342bfd23ffe827ae50422831ef4f5fee7ff5df7efde173b9e85dd162f6e7761dc119702ea45a,0x13c0adc09e1e1e1e5c4606e233cb80913c234444f20fd05a048d15c788296e3cc3ed78c58c0163c3cd47a8cf08c0b298f0f0f0f06e0500b205349a9135b74d12a,0x11392a3627d637e8d72d737a348a6eb9ac5de68d4dd73342b3799b1c0856e789a0268953404f0c8281d413c4bedc09b4ba5cf1c027879d810b40c2e1e20b54b81,0x1362e094a631842dc34aa8589f6e6a15c13b869144e68d76e339b7fd35ea6b576fb7739c34eae1a95049a5537ae2713340b5d344ab5b95c9512a25513d75e2713,0x297360b0b89708f42a041724b92f6fda7e5cceaa1d574d6a9925358b085beefc68f54d1adda8dcfe5217c9b75fe8f1751f26a94db354a6a56ba5c9f4e5b06d,0x27879e6c3670186361b386c36703673381c3049e1e33bcd86ce030c6c3670fb61b381c3670367389735eae25dc8c81c92d2ea4c32aa6b944e274ba930c7a9ab5,0x9485a1685dc85a1685a1685dc6c56e0bf433890d747878301322a06e808c482eae80dd5d28ac126894d813c3c6779b0d9c06199f586cebc86ce030d9c4819c09,0x285a166d15cfe5217c9b65486a1519b7508db2c5b9b3536abc9b45704f709ff7ebbf0df9cfdfae7ebbf7efc2736d0acd929b2542ee348a85dc6c550bfc6a950b,0x136ca27368a2729cba710b73ff227fc85fffc85fffd490bcfefe36aa69950bd159a5542c4e85a17a2b13a1685a16859485a1627342a85a1685cdfa42d0b42d0b,0x147fa2323231389ee13919191dd7e9a75ffc89ccb2a17fff7e42d242fefef3fd0bfe90d7f7f0c2713b827139a85704e27704e27b4d4627326a6c544fa8d504db,0x751b87d0e2af27c948dc13dce09ee23232323378a70d5ca323376ba8ee3e827b9cd47711919c253e971191edc4e6e144ee6dcfa386fd4df2edf6fb7372ae1ba5,0x9bc5bbfa376a0fab88cdeac3eae1391919c452323233d8a466e161f427])) (by decide +kernel))) (A (f6 n45d6_2 (G 1407 n45g (Y n45j 398 2048 [0xf3e083cda15c89ed2d1ca3db9f487d09e1f47d0fa09cfa1f43e87014fa1f4382ae5189cfa1191ea3e6d2d1ce6d36e7d34105c3e98ddc13919189f9b4b4739b4,0x1c7a82731400867121809e1e0d0b9757e15d431921ae808c04674606e8f3da723eb8e3c3471efd38ca3c3ce45bb91eed47c9dfd48b3ad6fe4ce4dca9c152323,0x2f9417ca0be44a0be1691a7791def91de47791a48cca888ef7c8d3bc8ea09cb5de46f3791bc396a67d4e4a9c858ffbc3c672940ba7d3ec375277cd746740bb97,0x2478b01141df66b398b22d3398b26f23bc8ef23bc8c9fd1f91ffe8fff4ce477bfbc8ef23bc8ef23bc8cca65bdf234ef2322fa72d71110b4885a442d2321417e4,0x27b56653299268e7aec891357e9a4d1ea591349a4d269349a3b0a7394d0a9cd5fee047354d029ce5aee5bc8e4f93855dc9ca39cc5b0396b61a319dbc4b16223,0xa0b591f627c8256da7e55349a72f2b5b7bc736f78e1f75bc736fb7e7fa22607d17bbc3e6a4ab6fdcc89539db9f9dcf82f7ef373a0a46f0f729b855f6fc89cf5,0x5214a82a34848c60e8ad9f6a3b1b4da0bf22de41e535674543e90520c0a60506a614a614230f3c4ca2b5159e1d153c3a0a93a865508ae1349ac02cdcab96c3e,0x119f19f1868c34183060c183060c1dd037d3d3d3d3d3ee9f060c1832bfafdfdfdaf2febfdbfbb5f3fefed6c9ff66bfa8beaafeb414848d0798bea2fac6752a48,0x3483952a911d653aea7556c75d5ef58e3c4f4f])) (by decide +kernel)) (f6 n45d6_3 (G 1407 n45g (Y n45j 398 2048 [0x910365bd0069a297b6cb7a2cb7a08d96f4596e44956de38f0f1f059bf249538309c7723ef4d268ec2c71e1e73c88f111e738cd8fbefe399b3202e5d2406f12,0x48d1515fd1511102440913c993da06e02789a027a940fde80910b48813b2a04ed281b8eda81fbd1e150244091a00bdb450069a2902457d9952469993da457d,0x9e110244091a22204f2e027944068a8a8809945bf02f691bda769693beb4d145371e05baaccda2a2227bd6fe88899b4545457f4d15101a241aa05228a8a2ed3,0x91a23daa04f2e037514483568a8a89082d1510132eb71e51701995cf6d175246e221691b88d046e2356464646474dc46f81b80d6b505c2410371e3da06e3c3c,0x345da827b948c8c8c8c906e2399017b6e3c3c22048813c221691027975f9e1dd50277d7cb73c4a466ed4de2dcf6dd450f6919db5237e44eca9dd5a0ef2d111a2,0xd1515111ba8a88881330b71e1102468ab02474fe88cfb48dd32a48d3320371de502464749e05a67da46e3c6a67d11b9ed0279701b8ee291b88d6a8b82d23711,0x9e35bb08a2a2a2a2a223a23368a88f7ad15151515c8416888e8aea08efe8a8a8a8a8ae5f6e7cf88be239f391cf7117c46888d111ba6544473cc9f5d4571191e7,0x292452525ce335277dfa499b323caa46f0f729bd55f6fc89e453dab32994c92524f52c89a4d269252534791764489abf4d1e65b97db97d3c2b841e25c2285f6e,0x273d5347696ea3f57fb23bd907a57ef47994eca9e45fbd6c8a3f49a4d01ecf02d0278be815f40d204f1f0278e1e1b3cea168170f5a813cca9292929292e79149,0x3711994c88c8a491de17d11bbcb723f47a552525252525cf229292452525ce335277dfa499a93d9d052b07716e3caaf691bfe5edb1db5bfb9edbf3b0b1cec2c7,0x73d1515111994ca6532992491908dc057d3dca78442d2216910b489ea502440d246ac8d591a2a22204cd3daa057d3364b335cf22669ef50b48d37f4cfb66532,0x75075067da9245248dc9292929292473249de937796f75efa3bca44eeadcbedcf9f11a2234446e22f88be239f391cf711a29967993eba8ae2323a2237515111,0x14bf70345d91a00247bafa69c7ee2e4770f786c0933b73b24cec933bd811edcfec8f7dc8f647bc966985f8b91dc22da49149229293724a4a4a4f64693bd26e6d3,0x52fde8bbb9fdedf6e9785c1d38f8e972074ffe7e7e7e77b023db9fd91efb91ec8f7738d30bf37f786c0f3af6e7725f697ef45d91edcfec881edc02975f7b9fa5,0x1080b87d140f67f17bf7ef69df369df2ff723d9103db804933b24cec0d811a00247bf787bafa6985dd723b87f12fb792dfb070f82f761607a17b73b4bc97d9f15,0x4f7ae1016ede147cb0afa651c3dd723b85cedcb0bc303070f9a9cb53dca6f957d7ec1bff2c07b55212813e6a9a4d1e2fa04fca9e3e04881a409103dcc80f73c,0x5c4d12aecfb2f69a390bdd026935b74d12a7095394a4ea4f82f6e1fe53eab603eaa076e042d5f42d5f40d1515105b4810b42ddbbeb70b57d0b57d0b68a8a882d,0x3d85a16a3f50b52ee05b085ae64ec9c651dfa5c2d02e3e9a3c4d1e3805c3c7c0a680d205354479db878e013c3605cdb9a254d387dd5c4d135354a6a94d26bb,0x14bedd2ee2fa9771f71f02e52e017dc7f6e16f6e77447b5409e3805c4bb8fb9b7492a8f95c03b702be9fb5efeff47d95f0b5f0216d21681d07410b42d0b7b77fa,0x409e38057d7dc7c0b94b8076e7dd5cbc0b7b73b71afa4b9fb5d413dcbb7dbedf6f7ae6dfbafbb75f5f71f02e52e01db813cec0f61685bb7db9946e6df6e6fd5c,0x3b7])) (by decide +kernel)))) (A (A (f6 n45d6_4 (G 1407 n45g (Y n45j 398 2048 [0x4d3708f39efa3c0a67d5c47a091b88e08c8e6417d11232363beb823f473164dbc8fc91e4a63d31e98f24772385b1c2d1ea21ea63c9b792172172984751dc1d47,0x2b903a8fc99bf279b48fcda585e383c3dded23f3df368fe10851201685bb73f8a16afa16afa16bf8405a169ef5c202ddbf63a34e1484b0afa651c3dd723b85c,0x18f5f5c4e3d737accaab9baf1c79351f1808da0be6d2d12fb75f53f6e7f97087f087f080b76e7f542d5f42d5f42da2a20b4f7ae10e42e2495db8e9c4bc2e3e3a,0x9bd6e55c272724d1d85af1f6465475e39d85375e3d7d908014dd87fd759baf1d7c7d911f640f3e7a1638f391dcb0272bd0ac3feb63904e749725d92591c9f27,0x1090128b7259a3573bc8cd3375eb73901299a66a06533501a9417ccd334cd337f7e0b5d7d6e46541595ec72722393e4f1d002d8e4e4119b604655605664f1c8c7,0x1c9c3d93a3e4e8f93a3e4e721e3d7095391c232a0a3b91c787879cbb9f05723b83ce0f0f048116c09c85b0acd7649763911c9f278e119b7a8056cd6da75ec08cd,0x1d681d5cd673575edf5edf6eb097d7a255b7ad687d4d22a055d7ad0f284fd8157b00105c82af63911c9f278ea5593a3842d851f418fa0c71e4bc772ec1011f15,0xc77115292a7238465414789b94dff513acdf9355bb86995c8e1195051e26e5377244cae8f3baf5ebd713d7af5eb39cbaf6f09b734aa85ebd685eb7013af5eb,0xb902028ee42dba3cec5bb83cf69c8fae38f0dd8f7ea3559bf26fdc72a8e8cd6fdc4374377e3a325bf714ab4116e38eb716cdc4d162dfb916ee3da456b7fb7dc8,0x1739cedbede17217217217074e0e9c37aebebae139393926b7ef89afdfbd4ab2747085b0a3eb8fa0c7df1dc81010f64e7216dd1e754ab418e10b6147d71c75bc7,0x1030c130cdb86dc030b949b03db86c4e2bbee54cbb1385fbe7b3d7095383c654e477238f0f0f0f0f3fb77cd42a5f6e97739f739f739cedba055739f739f739ce,0xbe2390223c5880c882940e2c4f88e4088f187d16f80582f172de984f099014e569c1717426576577eef695cf650bf70f6ece3c87481a40c3edc8725f697ec0f7,0x38c60178ad3168dec6309405e2e5bdcda61bd805e2b4b4c6300bc5698b46adf97dcbee5f3e2323e6d027dce1052be9316300bb88c8c166dc58b162])) (by decide +kernel)) (f6 n45d6_5 (G 1407 n45g (Y n45j 398 2048 [0x2068bb62c0d176f879751012323034575344068bbba8a8bb4ba5c7a263c3c3470a38f64f8f187d6c40b382a7d1f6661ab7e751da662085cc2323e6d2d208fb9,0x87a0f5bc6681b795a1b5a1b783591b43de8f06d0f7a3c41ca368a009e1e1e1e1e3efa0f02c813c640b340d027834f0f06811a0578166e0278781e069b8f3ba2,0x4f0f21e81a04f069e43023408da1d646be06e70ee2de20c565d7f3432b45d57732043c087a0f541cace302ca6a06e0530294d58d5158d451795a3aab795a0f3c,0xde0cedd4800a0c5bc180b3451795a3acb781f5a0f41eacde07d03591b795a1a95e0dbc1b73e046740d0fe283952b9f037835cfbefa668a009e07813c3c3c3c,0x162d8bbbbeaefabb4040202343b103e877b98bc6c81332a04f3302787454098e5494a054567878c813a2ae7f4c9e1e1e66043c09e50361833c7c0dd4800a0c5,0x4b47d86ee8f47a302ee5c118fb968fa5ab5385fab539aa573ff29154f2aa4ea19523384a70d48e8234f4fefab5210519abb10081f710b97db97db0b0b062d8b,0xf68a3451f62da5d2fdc22d6fbbe820118cb58d0a2bb972d39d25c97beefc725c3dbb38f2183f020fc0c375c75afd3ad7e9d02ee5e19b0a184e04e0185c07e101,0x133aa8b964bb0586df1efba3cbcbc5b5811632ec7fd6ce4cf272625dc99db96f1fa28fb451f6973eb96e7d424aea135772f9772625fc92ee4c4ba5e4b4ba5e4b,0x1b65f05921d29d482b65e0f529b3c3c878cdc30a1e3f36ea18186943761a4e9e95afb21002a005d908594f42ec8ee85576438eb8ea12542eae79398e4b])) (by decide +kernel))) (A (f6 n45d6_6 (Y n45h 398 1024 [0x34efb6230cb356469acd66152e1bb62b374345b1e9e9eec6ec6d8f637741a68357b9baa768f23c8f23d3d3dddd3dddd267bbefbbb804bbaea4548ab87830a1c5,0x1901288c88c88e88d3446a8cc8e8cf78e17de385a3bee420b44c3c847763778e178e4c300c3410410413827041c37195c65741d3d00ddc1d8dd8d05069f7053bb,0x5ea192e6f9d7714df686679a9eeeefbbba7bbb86c9ab2870a67bbb86eeea77dd75df7631f6c566ee8dca302ee9e9eeeaf98718747591a6b23c8f23c8f23cc809,0xccf7ddf23cb374645d3d3ddddddddddd11ea0421ee371c0f462b9860321e5eb2f59c330c0443dc6e381e8c5730dc6d6bd76c3710bfab60d26d1eb2dbdc55806,0xca3c8f0d0f923c8f772534285dd3b880ab28f23c8f23c7d2ccd693b1df74abb030d0f13b0ec3b0ec0d4a0cec55d8abb1101529231522120fc186ee1e26b0a1f2,0x3282e4b2cb2cb2cbe2faeaad7144a4f810d3333234d66834cdd77335959a6332999999999999e9eee22299748a7beef91e4791e47a7a7bba61ef966ee9eeee95,0x763cb3735e5b1186d8bb030c30d754a5461aaec56aec506a568342c430d0d96c5d8d8c505b17628352312a0cec35eb5ba1b623165965d062fbecb918b18b18b,0x4ba965ca0b918b2cb2cb2f8be2cb2cb1aebb987ba0db1674861a2f2db130f7b1ee282db1b16c0b631d16c7bb6330d7472b35e388ca71c9c7276330accb36c566,0x4689c8691a252188072182e1b86870b631d10ddf63772530ce390c32cc32535646999192986c631b86e84ca3929ecbee831658d74338c45ec4b2f625acdb118b,0x1efb8e0b6c33c4cd947651b13e25b62661ee71c9c725d32c7271c890a61a2efa61efa172e8e4bb63b1d8cf4f0d75d8ddd061861b6230db118619661aefaa8d59,0x11915f6d223c2ee4052e63fc1fff0887fd8cffffffffff1fb91fd5d75cd75ccd73329d27418c31d733325cccccc8e3cca749d4cccad5b335ced8efbdb1b6261,0x22b4a19d0ceb4a777775de1d19e850a6e67b1cf370777ddf71cef4de6fa0e9eee99e3b9b83bbbe9ee99e3b9b83bbeefb8e77a6f37d074f770f71bdc5e4163c2,0x3ddf774f7774cf7ddf71cef23cdf41d3ddddd33cef737d4efb9b7beee39de9bdca35bee83a7bbb9b75b19ea6ba33aaca6f8e067433a9b36b2ab2867433a1433a,0x145d15041df77dc73bda5737d0741dddf41ddddc70f9958c695a5695a53bbbcd9b595594eb531c69504225cdf0a6f815c695d33a54f7ddf71cef23dd36fba0e9e,0x2c670c670c924198db64fd40c6412481b1b6e67beefb8e7791e6fa0e9eeeeeee]) (by decide +kernel)) (A (f6 n45d6_7 (Y n45h 398 1024 [0x787dc86777719ddddddddce9df4ad29d76f1b2013924efc0ce8cf4e7433a3368d312564027d8ab06c5b5d426dbe0536e514d99efbbee391e479be83a7bbbe9ee,0x190627e9b6c9fa81af581b6dedb6e8336dbadf0d8ceb7dcc631b6e0637379be6db7b6dba0cdb6eb7c3633adf73f05a63ab6dc029b9bcdf770cdb6e8cf5575df8,0x30410506827483b1b6dc1048d00d3493e9b6e6099824e3be1b6db6db75be20820e3881de20838e9bdc49270d8cdf0dc8d8dc4107141a0ac9055b6e0e061b81a4,0x16e491be386fb87546f0df1041c41071041c4de3a6f37db6336eb7c37db78e3629b83ba736f4a6db9adc1d8dbec6db6dc1379be430f37d00c340d8cdc0dd1b1a0,0x7b6c66dd6f8edb6f8ee7e49036adb700a6e6f37d594ddd0cdbadc18e37581bedb19b75be1bedb14df3f4df1dca3546a8d6db8146b6dc1379beacae6fa4e3be1b,0x6b2bab2b9be83a7b1c83b81bedbc71b6689b8273827dc1041041d8fb1b6dce0efbbe8390c3c861e6fa0e9e6fb6c66dd6f86f86db9cf4a6db81b826f37d78d6db,0x320136db7cdf56556537594ded86709b6db6e06fa6db78e638de6c6db6dc0df37cda1864e3be1bedb1c35be7e9be146a8d8146f7071041c28d6db83beefb8e,0x3249ad66496b7125adc32dc3138eeef54e3ba739caba9caaa96318c64998c6319248c670c69a99eefa7b9bdb0da7cc36db7ca35b6db6f86dfb28f98c71b0f98,0x1ffff631b32ae442afffe493fd92495c8653d6caebafbad8caeb6318c714bfb5f971c79999999e75ab66670c7d5eed891266516d1990c3e1db220c66c4a052b18,0x1e5ebff7960e2ff28398fc25faff633ed2397201fafff924ff649dc8791dffcf7ff33f229722b6319a6317986318cffff07ffc221ff]) (by decide +kernel)) (f6 n45d6_8 (G 1407 n45g (Y n45j 398 2048 [0x286f7ed4ef721c36aae244573ff291d534bcdebaebe26bebc4fff26dcfdb39b5a3aeb781ea6d15aa19bc6507aa9a1f67b9be45e68206a7a9c29e4429781ea556,0x118e1b7536fc85b44c40ca66a799b7730839b66d9b66d8c2e2e2e10bb8ff308c73fa16348b973ff227fff8dffb6275fbf821a38f0d60ce8202efdc118c0f607b,0x26397f94348b973ff227fff867f5eb42d0b0b5a075d6febd7cc3adf19f])) (by decide +kernel))))))
  have e6 : 531 = n45d6.length:=by decide +kernel
  have f7:=S n45cfg (nx:=n45x6) q6 e6 rfl
  have q7 : L n45T 7 n45d7:=(A (A (A (A (f7 n45d7_0 (Y n45h 398 1024 [0x7a9dc8ee91e79e679d6ad99e79e79cfaaeb9e6799e67ae79eb99999e67999e79c7cab8a1c71dd7471c76c34204e381dd9a2441438a698871c71dde27edd9b917,0x5b6f875b2636dd77876aef3a3f54ebb59775de779d1e7a86ba3baecd75d75d1dd75de71d1dda9d75ad21dd1e6f32c5cdf0a6fb9c775d766ee45fb87679eee3b8,0x3c70fb971c712483c8107e381f8e3809c0fc71c0fc71c0fc71c4de386b8e38e020fc71c0eb1e1912e57735e6ff6f3b24576fa5c273bceb6dbb3d64071dadd9dd,0x7bc6dbe6eb75b6dbac20408d841c76db08d931b6db6dcb6db6d8e1b6db6d841db6db9240920409c70ecdc71c04e1902e38e39ce38e0271c704c7c70d71c71c04,0x2b4c78ad1f94b795ca5be2eb7c5d6f8bad1d6805ab56805bcaa91caad5ab6ab5badd6eb08102046e95b6db6d6db7c36eb6db72d846f9b1f836db6db083b6dd1b,0x1e3bbf6cf57ddf71cef3b3737d3d3ddc8ee9eef3bbba9dc3d67f6f37c594ec524576c73e873e875a3ad1d68eb7943f2871c71c7e52d1f943adfdab7f6adfdab47,0xad1d6845a116f1e2b788eb795c56841cc471c71c7315a3988eb789898845a116b5d68eb675200d75ab5aeb402d5bc56f15ab4c78c9411b6dd9e71d640992299,0x1e3808b731c71dc7703f771dc713f5d5f4f4f774cb6f77d3dddddc8e1c799e795ab4793eabae6666679e7b90c4d26b654a4315cccccccc97239f43841d68eb47,0x51dd3dde777753ba678ee6e7abeefb8e7787e6fa7a7bb91dd3dde777753b87acd6f4ca1737cef3829bc88b1c26cae1249e3babe3be3b9d99b6f89e1de3b8779a,0x5dade9d987aee9932e6f8537c0fc5681aecddd323cf77c3f737dd34afb9b7beee39de1fbb8b7dd3d3ddc8ee997eeeeeeee991e79b9eafbbee39de1f9be9e9eee,0x1e6defbb8e7787e6fa7a7bb91dd3dddddd33ddf3bd34afb9b7beee39de766e6fa7a7bb91dd32fddddddddc703d8c0e38fd4c0eecc38fce738ebb1220ada8871f8,0xf7706df8db7cdd1be6db6f9521db6db76b7aabbce3657e38e739ce739ce739c73ae71d99d99d75922e710a1e739ce739cdc4b9ce1dade9ce9b2bccf3bcdd2be,0xf71dc04dc8b86db6b6dba56db6eb7c7757fb66b735b6db96dee61b6c7e6fbb836fc6dbe6e8df37fb476db6dadb6e95b6dbadf0dd6eb7dd5e98eadb7229b1f9b,0x16dbadbadb75be1badbadb14d84eeaf8b7f1adb735b9ec6df636db6e47e6f87e6f836dbe6f9be6f9be23b75f1df0db6db6dbadf01249e38977808138e1f9ae38,0x2ebbced1de77f6fed75badbadb75be1be1b6ebe3f1adb72dc8fcdf0ed86db7cdf37c476dbadbadb75be2b6dbe3bab40dab6dc8a6c7e6fbb836dbe6fbb9be5887,0xf1ae78f75849093d8fb1b6df19afbbe1f87e1f9be9e9ed9ce3d84e09cdf37d3c7b8cf75cc77771e76776bee6dd6dd99912767fdb35d778fb98778e77bbaa77c,0x33cf3ccf3ce8d1cf5f57ae79e6799e6799e67afca79ebae7b9999ee7b976cb27e67e66666667bb473305dddddf77cef37dfd3ddddddd5f7dd6dd6dd6db1e4d84,0x19e791c8ee9fbbbba95f75d4fdd3f2347ddd5ebee9e9eeeeeee1e7999e75ab6651cf33cf3cf3cf3a34ea7afabd73cff3cfccf33ccf3ce3cf333ccf3ad5b328e79,0xf4de9e9ea76dbcdbdd3a6cd7450a65cbb54267c8574e6bd5938de51aa37850a99efbbe479de4791e9e9eeed9ddd37ba7bbbeefa6f695c2ba7a7a40eeeeee71e7,0x94aeb94e504a52ce3cf3cf23916eeeeeafa7ee6eee9eeea7716cc2bbdba30ddf633384cd93ad093a299d21a4d8ee469875d9152d014f7ddf33c5366cd7546f4d,0x1f1d8c6318291b18c63193ce52b18c616711833fffe0c6306198c6305655e24468c98298c631d74b388b18cf66ffe3814c6327cabcf38d10a59ca56908a5294a5,0xb18c2ce22c579867b37fffb1852cf9579da529e769ca7893ce3426079e79c71e71e71c71e79dfb29e49c79d8c6318c63279d838e38ec9e7630b388b18cf66fff,0xcfd9c31213195788c6322446448912255544885661189ecd1227fb4d446167630ac1e232214a5294a5294a5294a52ff97caccabe55c76319957cabb18c6318ed,0x36eeeee4799dfddd0ee9d93cec65ad6b14a5b16d6aed3dbed6b5a20f1224f11a729e23445107caba38912244891225551598462361b001455da6a21c33d4d0c8,0x16426791c8]) (by decide +kernel)) (f7 n45d7_1 (G 1407 n45g (Y n45j 398 2048 [0x15e91ac51a94f039e9ef3529ebc486a53d89d356b23a33b20c6d434b10dd2d1a6386a9e3c72392609c270665d842777350bdfbcdcc329945eef61838ca653bf7,0x718174a250a86c50bdc577a625265de82bb285fb285e8b42bb2bb2bb2bb2b07934c5f91757ea2fcb95f7e25f262b24b317062ca6504497204a47296e96f4a79c,0xc72a3951ca8e5722fc952386a54ade2e46462fc050b8bea1717b8a17bc2ae285f109d68549cdc5772bb179977dcaeca17175f6d0aecaecaecaecaecae45dbc94,0x149eca36ca08a178e547285e8b42a3951ca8e5722fcc86a57bc1384e0f74949ef9304138c32994efde99838ca652e2878a8e2e9293de82a395d942e2f45a151ca,0x22f0f0fce2562562222b12b1872b1e4e670d12b91c239828ee477238f3902028ee46a95d1e75c8ee47df1e4b8eacd63ab158e3cfc71e1e1e1eb8a1eee5471749,0x27094a77ee5762e2f25a250aee98576563917e7bf79bf787cd3639c3a122287872bbc3c3c395d942f8c3f9f895895888abe30f1872b1e712bbc3c3cca1caeca,0x14b5bad04021530afddbf0a1d683486c86615d6aab20da7581db0240e83f54f5ae9cc5a2ae17ee9e9f1d2f1e3e719e958ca768779040231e3c78cf58e42bbc1,0x1b2bd88395b80aa6058c5324e989bbb3dd3d3d2f1e32d3a63740463c712eab59c55a99209291cf270d1ac891ac54a4350ae767304274f7637b356bd845ad6c9ad,0x61d362563ce298ac4ac4ac7fe23439a45ecaa7a152974b874d886d10f893630e6f10cbcfc70af1879311157c61e34b2d155d7e4e5055ecaf642e55d7f76631d7,0xe69b1a2d5b45e698aec5fbe38082fdd3722fcc89928560c8a7584d8ab68bcf12931520be2c53625630e9b12b1e714c56256222ff88d8c39498a905f1629b12b1,0xf6e557befdfbf7ef885e96f4b7a5be5fae0dfbf809049065feb829e0937f02462e0bce0241e0932994ca62a6c0d2a946b969cf61a5d2d98c9bf2bf9e345ab68b,0x95fe32fe2fc8bf2e4d4a7cad652ffd4b75e6a572fd4f2fdebe13f530909f97c2425e2ffcbff4964967fb24fe6994d6af7b3bee7347f8df77df1e334effb07d8d,0x57fe717954b75ff97ef84d50909f97c239455ff978457ed5639d5b3fd947fb1c08afcbca5e6db91a752bf0bb850b845391428d729b6e15f85c5dcfd285cdb44c,0x1b6318059de5cbb60a138bb827d46e142e27285eca9cd4695117b2173aca50bde8bd95140e15b16da7a7e5dc74bc71900ed2f196b199e0fddc78d53c73d09f8a,0x4abed2b51ea3c588f0e2ce2e4c4fb14261fa93162735cd93143e2c58b1805e2292884df213427225318c7931edb6318059e654276c61f09f00bc452532f18cb,0x38c484ed60836c630e6b9b6c43e017817c61f213c6242764a6318735cdb621f00bc142e27284e2e6cd4a705dc139c595a8dc28e2ca364ae6a317173650b9f55,0x4e2f18b10987d6c39ae6db10f805e05f19767c27b1b41784b18c39aa0836c6017838b38b4276c3e38bc62c705b18a518dfab3bd245b18c02f16547178c3e38b,0x60a41484c84c84c84c735cd84c84c6ade267d96133146b7e8a5f5dc5e51ea5fff26dcdff8a31389df1c5e30fad8b1098c61cd736d89be9f5a260bc6a3d478c3e,0x45e8a0ae541af22fd94698ba1d8bf657652c3517c14943682f096216f619cbb621f00bc3e7db729130d9a948986c14e2d099c589c4e7166c54da29c5a1338b84,0x4a8e57650b8bd1415ca945e45e3950c7174238bc72a3940282f8293201772b55a705f80a17177c5c5ded285ef0a17bc296228ba1317ec5fbf7ee84caeca17eca,0x14262f1c5c787bba13])) (by decide +kernel))) (A (f7 n45d7_2 (Y n45h 398 1024 [0x973418b2ee862cb18bd8acc5975c956845962016596596588059609a72cb9cb9e7992cb99d2af3973cf3d0b9e7f0b9e79e7468e7ae982ae79cb9cb9cb9c409e7,0x7fe67ddffffff8737ffdadffddff531dddea8b98aaa7777abefaaaaa9ddd76aaa15555550aaaa90d4ef55555d0cd810c596b6062c62cb2cb2dd92cbaaa6d4a4b,0x175199aaaa0f32dbdcc8d28ce199dd4a24cccf4cf53a65b667aea704d3cf33ccf3cf3cccf3334ae79f654f3d73ce8d1cf5e6a55cf3ccf4e9d1e227ee9e7bfe4b,0x2edfebb5daed7776bb5daeeed77f9beb40d814aec0ad87f3fcf6ffb7fcf3ffb19ff4affe3a9ffe199498f285cbff6b51bf0fc0fdb614beb6066c486991a66651,0xd73cfcd94f3d6867dbca7893d5fce54eeef55bcc5553aed4ef5555aaaaaa4e5555534c55521a9deaff9e79c3670d76bb79cfbe9dddddddedf46038edabb5daed,0x33d4b6606aa7fbeaa4abd5554355555556aaaaa8e1aaaa90d5b8154d994e9579e71a79e74abce3567ff989e79eb2e35069c3f039e79e73852af387cd1073cf4,0x5d77eb716dc299b72a9d4548a13a2bd0e4a28ca3d1c745368e694db93bd523c2854cd64cccd99999aaa975b62999999f26b33674a91533333333332ebb554957,0x1a1cd1bdfdcd8ba77a76a77f04ae82ec0186c20468d1f9308e1047e4c41b8284118a80a15a382853ba382850a6bf7db5da68410410ac1d0b68bba6cdeb00aa,0x19e451ee451e436b75b8b6e14da38299e938874a45485029b4705368d4e2177aa43c8db8246dc9730a43d00793af2613afeb74543857f76e6e5e9d79313ff5b92,0x83d6b236e8810452114850c01ec1aca5fff8981fe423b8a5ef74aef833d0e15ddf7f22c34b0d64488c14da3453271b724e0a614cea72aabcefbf22446325395,0x7876aef3a8f73aef794bedf138a4082c79216ec90a187e81ec1aca5fff8981fe423b8a5e6f49c027089c4205c62e670490f401e6f09bf29dc3205de605dabb9d,0x3dd555df5d7e9e3671ab5720a5c69e776cf3cf3cf5d7ffe25573cff3d7e672e799d19eb9e7add6db746aafcc3ae8d53ae513924ebae8cef6eb6df0eb70e9b75d,0xf302ed5fce83ce94ae8d5139875d19dad4e8eef6e94b674b84c575db3b0778a5ee75dea8a5aa5e5d0d52f2f54bd5555575d1eaeea296d515b316aaad521ab8a5,0x14352c75061b5507ec075555211535521a915228ff6676fcf3ce1aedad6b597ad7beddaed76fffb1ac6bb5dbeedafc965cca28ca129412f178a5e720a5e7ba05d,0x1b8de4723d5e705d5c8ed5f2497eec8ed4ef23adc5b73aea19ea0c3a86aa7aa1aaa1aa422aaea9ea0c36aa0ceb87554d5486a4548a2a0c3aab556a86a75da9cb2,0x3d6eeb39a5dddd6eb75b8bd6e2f5badddddddc3dc6d7dc37461b0ff1e2e47239e114b33c8e45bbbadd6eb717adc5eb75bbbbbbb8b6eb7179851ee36b9874631c,0x1ef62df6d8a6c53629ce2d8cf70f73986cb9e5229b6e7beefa6f4de15366cd6c574f4f53b6de6dee9c28532e5c28528de9b35b9cd7ab33e142b8a599e4723ad6,0x4df46fa995ab67b99ccba05333325fc8de8cfccfcc8d27d4cccc820ccf23900f77775baddfddd0eeafe7bff99e0cbbff637bffffc1bfffffc67fd70cffcfec7b,0x2e897165f5062cbba6d2cb598b18b44b2cb2cb2cb2cb2cb9937d1bea666773724b958e67f229bd199999f99f99a4a2f3f5cfff3fdfaa63eb4ebdd22fe77aa989,0x1ee730d9748a74a6db9efbbe9bd37a6cde9adf4f4f53b6de6dee9c2b4a660b85695d374d9adce6bd599f0aea74de15cec3b05f7dc3d9684b598b2cb423a7b2d08,0x3328999ee1ee7b854ccf777525b64248a99b33333333333f2edf59bbed666fb6f4a6f4a6f4a7409669ee1]) (by decide +kernel)) (f7 n45d7_3 (G 1407 n45g (Y n45j 398 2048 [0x69cb54b91da5e663c667e3c6ce34c5774f4f45d2f1d2e974b74a5ba52e978f1e3078ffbb3dd3d3f38f19596ee3cbe32d63cb8c771e354f1947a6dd8becb58bec,0xdb28614cc1efdf053c42c75f907e3ad9d78d14770fc24244ec59ef5f6150e8d3ed2ebbbaddd608cc746e5e974ba5d2e974b671a2fcca9eb71c8cd11ff767ba7,0x7f6c42cfd879fdbfe7f6bfffd8ffecff93fefddd9de5e9e095ec92cccb29e9fb825904b2bd8bec92cff639395aceec7291202ef1ff70b194ef0ffbf78fc2c1fc,0xb57502480604c0d231346ab02cfd7b06303a018f5f1e6db7e3eb8e3ade38f0f0dd8f7e9d359bf2617078f5f1e56ab1dc8efc71e1e1ecc1ebafd8fff91efdee1,0x37485ddefc2eedc97b04fb62fb8232e83bdc1f7977c09e8118f467c61a301ab035604f0f21485214a46a40d81ef607b1a046dd7607b816b0b0d356370bfab846,0x1ce35d7efef23dfb1fffef70f3fadb7cfeebffaffa1fbfb1ffc7ff1fffefddff77dff06dfdff61bbbdf85ddba2f6e77fbbee08cb9ebbdff797ef777ef777ff777,0x14261d09e61d3639ba52e5ba73456ba72f90e46e46e461a33e439ef3a1cbeedf770a5d77cf7772c5b1775d77dfba1ca03202019f0cf86babaee1190ec643b1bb,0x6cacacacacacacacae04827f263aaa06601b4c7c953260334c993264d76a3e4d940488f52e77b9a1c5088ac0c11591580c915eb22bd7ac8af1d8c264ddf7efc9,0x1bb12265bb111dfbc889c4f8b111c81f8b102f1d262c58b7ef664dfbecaafb7187d8a3c62c39ae6db12de0178a36c631a2b37645006c13aec8ea281ac136427,0x4c829db5c404388a1f2e5b878787bcc61e1e1e1c4e7616e13ff4bd7404afd92d0a3bf67fdf6497498b16223232393162c1b9315d23e46449189324cb7ef232d,0x4f7ac90d9cce670d86cedf0d9c0d9cceb615e13563b8a9ac1b4db84bedec6d2e0b7d67c781647d89f25f0e5b18c1df685cc23754be0d3c2db8f83a8a7697162,0x3753a3e2b20d757561a76dd5d5aeaeb7dd2dbba049dc57a630cef361b3ad0e4671bef4df4ce3e0b2436733af21b3ad0d9d3b59cce04e31e6c3675a1c8ce37de,0x367bea22de4059dd57d262c6300b23b329b18c619df6c59f8b1620321dd50326a3d472627c4722f7357b2999c58b29f9bf10dc0a48cc833890d758c0d6058c27,0xe31bc4f6c61f45be0160bc5698736d309a613db18c1b562ac5bdb18c3e13e300b05e2d15e8aec039b6984f18c62f2d87d460178b00b234d8f6ecce318df6c338,0xd81788167d0fa597b9abc4ffb8c67ef18c6f13db187da8f00b05e2e5bcbdcd5f309a6c630fb1bf51d84f613db0f84f80582f109d5bc3bd584f613a3d513e318,0x37498aec58b1620321df5038b13e92e23908e423c574827653f0c10ef141fa0b72885d89632dd8b09592b3e13e0160bc5cb7927352a29b18c630f84efad8c3e,0x1c60db823232305dd8bad9c8d9256da4d88a745238d5bed32c1107bb0b216eb1b6e93162c58b1627d25c4609ba423c574827653f0c2113b7c537e521bb12c75,0x4c83224bcb6318d36d8c61bd8c60da6d3682ed1bdcda5a61bd8c20fad820b879c2ca5e718c02f15d6c60164763771182c8ed8c6fb6355b18c2bc02cefabec40b,0xb7b18c250178b96f37b9b4b485bd8c61662f38e718e706d369b41768dee6d2d31a6f38c6318df8596adec3db6c60ee2d93564d60160bc5a2bd15d8dd28ec643e,0x8d37b185787d6c61f1b4db8b1987d0fa3eccb14f324c665b3f78423e318c1df6b9b0b3d732d86f6318369b4da0bb46f73696986f6310beb47b6fb21ce166af38,0x27b54f62a5d2e9785c4bdf9edfddae49725ede39bd3e3dbf7c785c4bc75a0b1cf3ab966f6318369b4da0bb46f73696986f29a5b634dc239f6063ec02c170f38,0xb7b187c3580582f172de49cd4a613c76162ac5bdb18c59ee25cf2ab89771cd724b4b9bbb4dddb5cd829e45ae78d44e27344a7894ec29e1519f1b4ba5d2fb7fd,0x2787899498a4c02783460245811a3288f210423c3cc2c0d204f06013c74f1d07ee9e6410606da6f6318369b4da0be6d31698598adec61652bec2cd57d80582e1,0x532603feeff266326933056993779a64c98b5bffcf594f16287d78c3c90e061eb9baf2630f0e1f5e30f2630ecc3c3ea3d46042b73c3beb7013c3c3baac813c3c,0x3c26993779a64c9bc246cc1321bc50ece30f2630f0cdc393187870f798c3c98c3b30f0e7554f42e30f8f4ae0178b0ce5db10f805e2f318c63ae5f9a6c58b3933,0xbb8818391d3d6a7856ea149897ffc9b84caf47f7ec070a3bf66fb3fb3b5b08cf5aa93351f26ca37c9fd536530b9674b9dc9669b162ce44c37e1bf66326933,0x69199ea9160c606341f8d768d93cd93162c58812978668d64c47bd61e2ba1a07101048d93fc974d3561902bf0b1621b209d94688aec80f78c0f7c845ba333e5,0x8c3619e054b81bb4d8186098787c161870d18f8a8c0468252f0cce299b51a7b9618dba1a067fe86816acb09166efc6e17e459b8461a3618711635204900cf81,0xfe87d49fbf7e93162fc53fdfbf49f813fbf0dfbf62887e0bb4c2fdfa4fdfbf77fb28d8d5dfdbe9dff9dceefedf14dff9d370cdc3bb46363070dea8faa3ea8c8b,0x535c6ee3e6a859b3e8a6d0b3771b299b233609049e85362e09b8d8241209])) (by decide +kernel)))) (A (A (f7 n45d7_4 (G 1407 n45g (Y n45j 398 2048 [0x4a66ebe30ceaffbf5789c4ed5ff5789feaf1389efaf13a6279dd8025dfad8e4d8e0263b1c993264c9933b58e04bd306de86d36f448b6300bc156f6c637e2578,0xbf9723750748c183b9d3aca7d5716204c3ecb202cdb8b2c458b18a8c98b1626744c127d14dfe3c4b5ee3747eaffbf57899e95affabc4e27fabc4f7d789ea89fe,0x27e144ff813fbf0c6d2ffbf61bbf057e17efc6dfefdfbbfd61bee8cf5fb7dfeffce91f0209191dda0987dd751dc09b88df7f379836e90230afc22342b2362ee,0x7165a2b37a2b13824122e859b3fea6d0b365336533609d159da5365336099bf40904824127e9793651be4fe29fe5365327d37c5fdf8fcaddf9cfdfbf5d769b15,0x44e27d4675d4fdae310f978c3889f2005c43c3c3c3c3d1878787f3f457802d83bca05b0fb5e300bc58c631804bd307995e8916c60dbd306d369bc5e5b18c27f8,0x1c615e0138c60dbd0da6d3784fde98ded8c5da6f1e2cde0160be55b13f3d313a42756f956c4fc89c4e995b56c4e271389cd229f25139ea5d462756e2dd506854,0x164fe289cfd289c4fa8c5f0adcdc422c46455012e2c46dc58b14f61fa93163378c2bc0270dec1b7a1b4da6f1769bc27e6f18decdf56d84ff08e378186f00b059b,0xe1bd813d9f09f00bc4e2944f6c613fa718c631bd5b8b7cd5b13f2909d213ab7cab627e44e27b456d5b406aad89c4e271389e2dd5b34aa7cd75189d5b8b7541,0x18e84c9f5fa15025e985766f6306de86d369bc49f05b184dcda1b9ee4df227364a6fff281179ff686ca66f9b8ddc6d5bb4b4b437cb7c5b4b4b84f656c4f6c2b,0xeb89c4f5d789c2644cfc29db5af1389ebaf130aabc4c2a89eb299baf8c33a27aebc4c13227689e2af13d75e2713b5789f9d133fcb5ffa5fff26e132b89ffb915,0x2f9f3e37fdf3e7cf9f3e37769b7cf9f3e7d746995f663e3b2afae67cf8f6fdf3e7cfb31f67edf3e41f3eeef9f777c0fb6744c127fd4deb3c8b5cf1ac4cc83627,0x1ca7e1809c4f239b8812364c58b17ee20231163640320191f4315fdfe2c436472ebde2060f2827653f0c04e97ffc9b84cae27ff5ffbe31f3d8ffa7d0fa3e1041,0x1fdb62bdbfc8bf57fff9cca94ff7c594ff6bfffd43f6dfedffbfffbffe13c9fbf7e04fefd262c5faebf7efffbf7e7e1fdf8f6fff7e93f7efd9fbfdbdfdffbbfe,0xfffd5ff9e94fffeb995fffa87ffdb7fb7ffdfff7e94ebfffd37fff6d8af6ff75fabfffcf94ff4f4a7fb5fffee7fffa87ffdcf6fdf3adfbdfffdfa53affff4dff,0x7ffefffbf4a7feb9bfffb6c7f5f5ee97d7fffbf50fdaffbfa7d17fffd7dfff718ff6bafd6fffbf6dffcefdfdcffbfb6fdfddf5ff7f4a7fa6ffdabdb1feebf57,0xb885f252167955cff76ff710b366a2e7fd50b56f956d01aab7cfebb7f4fcafe42cd3a8b9f4542f9bbf73f84ff8f5aa015fdbb7f5504db42d5b408bc9fe5fe27,0x1d7fc2afdfd8ffbfbbe130a5ffdc5e51ea13bafdfd402bcffaffff7f79366d16ba5ff89fffeaffff43cfeddbcfed7fe87efeb915feffffdfff7f42ff50bbb55b,0x280c20363431a18d7574f9f1907c30806ba2835d7efeab7cfed773ff26c4ffd7d7fff97d7fdfd87f6bffbafdfd56f9febfffe89fff22713ebfe27fffbf7efdfd,0xf2adddcab77734725728457913f28415ce509a9f4e6ee6ee55bb442ebcda43370c6e46e463be86868726c61be61be7d0c65d3ee413cc38a5d0eeba231973e439,0x2e142fc95cf0142e2ea8255168e2145290c289c5d092b82ee1f440eae21553e8e5c2e8396e40aa27b9062a0b5b90429f4b9052b8572572f695b56d5b73956dc,0x191489ed0dd5bceb3bb3e734b303313e686573eadffe6f68656f9cd539cc0cd2cd53313e6a8366a83669935a09c5d09289ca705f6e8596e1741ea819506aa095,0x71834f0847c60efb43ce2f79c0ce2435b18ba7eea7486d641aea172eafc2ba8632435d586b0ce8da33d5d2dbba752012015be55b7b4adf204f01fd5b195bff22,0xc3726bf093639a59a6ef393356ba1e934506cd5b72fce4c589301ff77f933190b935f849b1cd7e69bbce4cd5ae883a981ffcedac6306d3682ed1bdcda5a630de,0xff5ffff73fed8859fb6ff6ff67fdf65b53f0dec61f3f8c543f84fc2c631c16c633f785b71f183bec03f8c63187daf18c5800458c63ae4b393162cc6fc37ecc6,0x38ebdccea2cea9d5b4bbafdfd7f9febffbfff97e1335bffbfa1fdb10b3f61e7f6ff9fdaffd7fffd8ffc2aff67fdf67f7d7ff7dfff6d8c4ea45fae6fd3d827ed7,0xe28f18a1e717e1584495920251cbb269ec73c436d5885867ab5d0ebaf37f22c73bdce6e7596754eadd1dd4839ed6ffb522b698f2d3efaad678ae9d55e6fe4537,0xc9bc8ef23bc8ef2327f47e47ffa3ffd1f23be9de47791de47791de4476d591def91a7791908be45f22f91446a6d11fe8f917ffa11368894949ea3896e5bc3e,0x9190a0bf23e505f282f91df4ef234ef23bdf23bc8ef2356477be469de47791de47791de451129b4477be45fde44da228756c347fddd6bdcfa1a8a1469169a1d5,0xe38dd28b56d16adc683b8cf58e8b876710da21f1010f0f0e2287378865e7e3978c3c98888657877e1e30e87d6c34633b7897e44ebfe45f50fac9bc8ef23bc8ef,0x1d1e8df34dcf887a43c841e48660dcc1a20b047f61616160116b5badd6eb5dcfd823396907503ea0ea0ea0ea1ad43bce86fa0258b3de9e9e978e8ba5e3a5d2d9,0xb9e5b73df285c4bede4b85cb047f60e776160116b7ddf77ddf410082d42a99f747a3])) (by decide +kernel)) (f7 n45d7_5 (Y n45h 398 1024 [0x2db0fa880988ad456a2b515ac23956548e548e556a3345696b4b5a5ad2d6c4453aad5b35b35a5d56d4b5b3456a2986ad456a2b6735a8d56cd15ab7c9ad9ad9ad,0x56fadf5b39ad9cd6cd6ad9ad5bedc36bf56e1b56e1bc56ee57716ceb3f5a8ad456a2b5683a6bcd6b5d6cd698f296a355b3456b24a574b101566272479be77743,0x8eb475ab402d5a016f287e50e8c71c7e50fca5bb9cadc5a03943cd6cd6cd68eb56d56adaad319ad5bca5bca5bca1f94b666e54f94b7d1c425fb8b7716ee2ddc,0x568eb475a3ad1d6ad00b56805bca1f9438e38e3d79447394b47e50eb7f6adfdab7f6ad1d6adaad5b55a63c568fca5bcae52d1d18e8f716ee2ddc5bb8b475a3ad,0x1456d6a635e572ab23cbbbbc40512144248d75cbbce571983b189d30766e2ddc5a8ad456b18c1d8c672b95cae53115a8ad633fe460e7d0e7d78badf175be2eb47,0xaddc5a8ad4568e38e38e38e38e38e38e38e3a2b515aeeef0e943e43c42438e38f02940c43a743a3469d0e3ee2ddc5a8ad4568000c630760e8f95cae572b948ad,0x1239b83ee11c47711dc47711dcdc01b9b80373943f2874638e3f287af288e72b711e523b88ee23b88ee23b9b95dcdcaee18d7711e56e7291dc1d3a63183b07dc,0x77277277251dc47711dc47727b93dcdc88cb8cf719e2f5657c5ebe2f59dcaee4d77119a3b88ee23b88ee23b93dc9ee6e527b939ee235dc9a3b83a31d1ee11cdc,0xee6e11c1d18e8f7006e6e00dc47711dc47711dcaf288e7287e50e708e38fca1f95b88f291dcdcaee6e57711dc47711dc4770c6bb88f2b73948ee30534484cdc9,0x1238472ebbeea471d8259a25259bb47684508a1142282ebdf75238591c2c8e16470b239541752d1dd515ed15e122844c6108a11471d505f88a968239b9b84707,0x3d346bd346bd366ccfa9d37abd10957f3385640761725c9725ca328ca328ccc26612c1f94c1c71c7e5497ca2e6514651946519466673339319ca328c91cefb,0x1e4791e9cf719eeebd3ef91e4791e47a739ef3a7dd5efb657beeac1513932222ace733ee72c964d67339cf7ddf33a6f4de9bd367a6cf53baf4fba74d1af4d138d,0x78f1eef951290f52c319140684354485598a091406843506d8f59465197776e8d7a1ea52bb5efb657beeac6dca2826446559ce67dce592c9ace6739efbbe4791,0xffd73cf5a3c8f17817436fc5fbefc5fc5fbefc5dd92151490aaf8bcd7b9f179f179f179f179efbbe9bd37a6f4dee33d3c7bbaf57befdbdfb7bf6f7edee33d34e,0x177041b5b8106dc5e04a1b6ed15a2c28b4b91d66daedd6ef06b4f3cf23916eeeb75badc5eb717add6eeeeeee64f33feb56ccccf3cf3cff3cfecaeb9fe79f99e67,0x177dddd938bbbb8b49db28b8a2a24168417df73484225a11e2391447568ed0d22a42280d05a0b42116b3bbbb2451713bbbbbc564082eeeeeeeeefcdcdccddd77,0xf9f51897fad456a2b515b1797adf9ad9cd6ce6b6735bf254605e7d494b349446ad4668ad9b6cfd696b4b5a5ad9cca7c56ad9ad9ad9f15a5f15b27916b7c66db,0x64b92e7ca4d0253f1526693492e9342e6b255791a4aaf255799acad923656fc8de55792abcfd656ccfd6cc9f549ee469cd265199a08a66669334014cccd2664b,0xcad5bfe7d7c6c5fe986fadf9fad9ffee59e34685ff34214cccfccfc97b118659ab591a3229acd64aaf234955e4aaf33599236461861b6341a941ab4a4e942e4b,0x2986d027409d028128d0119466813999d028030d403d718f5c69ad89c64528cd19a050281402e805d027c6814414f8cd02733a017c6812811740f8cca8140fff,0x3fe378db11aa30c31725cf8351654290c30c30de3261b40ffa07f8de37fa61bf40f9fd019ff28ff8dfff278c333c27c97f449302318106770a80346a4350130d,0xcc6f1868d48677465191a332880a3121861861861867a18618b92e4618ae351a54310c30c30c30d0390db1186d88c7d6c46a8d5f1a637d46a8c32328cd6302f,0x1a4d382e9c50be1830ccab1164d19a33451622c4668cd19a28cd160c332835069d293a5111916223223794468e29d114688d1146835111861bffc6f3eaa357c6,0x64e3be3bb4a6dbe3f8778ee1dee24e386b8c1099c71c71dc77030dc71ffc4fe7fc4a3c2328cfccff1249c4834837d069c9f28c93c71c705f05f1e526c229d278,0x1e8c4abe33d4725cdf3aee29bc6ca278c37ffffcfe7ffc8f23c8f7f4f78ddff637637d069f7f4eee9df7f17c5f17de5271429d3ba9d4eee9d4efa2f293ffff8ee,0x16f472e0571a57768c533a54f77d3ee6fba7beefb8e7791ee9b7ddfd3ddddda3b452eeeeeeee99e3b9bfeefbbee39de479befe9eeeeed1da21777767c5dddd4e,0x145d15a597ff77cef7f7ddf71cef695cdf7f7f777768ed28bbbbbbbbb8e2332b18451d2b4ad2b4a777775d1563112269242850a15e660570ee95a417c705cdf0a,0x46777719ddddddddce9df4ad29d75dddf9c4ce214334c3bf39a913bf38eeefc0ce8cf4e7556a2533cef37df77dc73bc8f37dfd3ddddda3b4c2eeeeeeeee6dd,0x5b6db6dbf2813562d34a946e8ca36db6f6db7419b6dd6f86c675bee6318db7ec6d1e6fbb9bd31f304db7cdd1be0dbd5498db6d8cdb6e8cf5575dc3d4cb8e2352,0x7be1b6db6db75be3fff8e3dde3ff8e47b8938e38ee39ae3572671c71c49270d8cdf0dc8d8dc7ff141beb27d5b6ff8633864920cc6db27ebd8cfe1be1b928dd24,0x2df23cdf3730b7cdf37cdf06deb2536db6fc61bdb19bf6e8d8dffff41be74fec6db7ff28fa328ca2db73f33fed96d9746e85b6db6db7e5275829d25ba4d1b938,0x66db6db7db6336eb7c76db7c7746c481b56dbf14da3cdf773681adf37ddc1b7ae90a6db6dbedb19b75be1bedbc71b14dff74e6de94db735bfec6df636db6fd1e,0xffffff63ec6db73fefbbefe4791e6fbfa7bbe3d30f7dfc5f37cdf4f8cebe53e3dd3e9f37db6336eb7c37c36dce7a536dfb7e8f37c8b6dbf5dbe6f9b6c36f5e2,0xe39fdfb7db78e36dd937f39fcfb]) (by decide +kernel))) (A (f7 n45d7_6 (Y n45h 398 1024 [0x82ebaee0f3885dd082850bbd8106d6ffb4fc1fb5ad6b0369b4dbed2496901046fa0d393e6d69b71c59ae1ae1aa71e35c4dab5a9c354e28d70db6e8cf5575dc3,0xfa328cfca3e8b6dcfccf97c5b6d2dbf6cb6db6db6fe8df92dce5b99b6df6d8d675bb5ad6b4e7d8db6fdbfb75bad66d0b7cdf36db61a16ed6777777041041041,0xc9fc7ff0b8570b6b85bf44b90be0b47845b6cbf2cbf2db5b6d2dbe1be1b6db6dbf874df85b79f116d97d3375fbaf6d38da71b4e37f39fce7fffffd8d38dcdb,0x19c0e4bce3a29c765384211e1421597979797acbcbcba8d84212f084eb5152f36bc2106bc2108421084211861084d84d8424e24e1b91b14dad30df0b8570fae1,0x7fd1467fdffe3755fea28c0e71feff7fb54ebfbfd900bfb39cffb3ba31feff7fd1467fdff8eca71f97fc2d82915ddebda3a207feb2f2f584210774a1084212f5,0x304518f0b8c210cc75ce72012f5e758338fc81843b1b730e4220e6dc2638f087f94a52d7fbffc6b5fea28cbf1feff7fb54ebfb14c4825fd9ce7fd9d4c7fbfd,0x33354e228d78a71389c9cd381c8841cf8e949c9b5dae9c4e7fcf228c489ffc65e5d388a35e29c4e272734e07211073e3a52726d76ba7139fe8a31227ff146bd7,0xa139bc123f9adddffd8f8bf692ffeeee5ec64e712624d5388a359a71389ce35451d2b8a71389ce3e77df9b2131389cd98b6524e3266244e451ee451effe35,0x7b1e63ec73451518518518518af9b31d6b9fcceb7779bffca56c30db929658cff633fc5236318c4516318caeb63addd84c94bddffcdcdee96deefa724326b6b2,0x19e38097cb1344dfd8f3187d8fb1b72214c36d144b02c210afbeebe00be2689b8f2e2ca26fff297908ee297bfffffffc2663fff458cfe6fe6f07ff31cc104be5f,0x35960504a5294b00cb06eb89a26ae26062689a260671344cd861b71314b137fa38f8bfc52315219228c210877dfbda10b7f94bddddff98ebcc798e412cc73ac1,0x20836f8d2bbc847714bd68318291b196b5ad6b59b7bb5a95da16b58b6b5b8bcd6617bbc45914eb714bd58398c12d65aca09410fb1b798c36c36c36db295b28e5,0x5de5c2318cffffad03fe80cffa84ad59f5ff4ebc7f5bb9b8b56fa2b7fc7faffc8c5cd66fdcd0e778bc107e73079bff8a19a144143307b06b858174a0dade56e5,0x50dd492546690a168692419a1866b6cc2143b6606ac92546318686b6319aaa142356a356a348630d5646840318690b485aaac8c61a318318686f1aa98c343063,0x78bc52f22221a888facff67f762f63192c993318c924e18d35e77db26539122318ce451ee451effffff08afaff633f9b463fbfffffe423bbd1ee6fe6f91a91a,0x2ec94450b964d2acbd6a38eef5f814a52fc8e452ba5f614aecbbbac296a91ca50d571917ebae71bdde7ffffff07c221ff632bfefffc1297fff908ee297b7f277,0x1abd0d5f386bb670df7776ffffbaeff84061ff67b193ceebbfeebbcd5bae62d65db94be082eba52b7e2f14bdf249030f920b99bf7343bfeb5ad65eb2f5ad6e9d,0x6a58d2811752ea5a25a25a25a259752cb93c8b2c62c62c62c6f285d02540150b2e85d0b186186d8d06a5067dad2942d1a225d2835d55623061d4f559686af0c3,0x679e67467f9e7f04d38269e49f8ccf38d8cb9e7b0ca679e68cf3ffb2763279d8c633e79fd95d73fcecf99cb9fe7ae88cf3cf3b279e7afca679e79e7d88c32cd5,0x4791e4791e40480990752e027c9f27cf27c1e67c9accd293e0fe0e8c71c7f0797f3c01e0f74179e7809a79dabcf38d39ce637cf3fa755d73fcf4a4ff499e7f0b,0x65e73825e738208208273827380000820997825e65e67003a9b5e672f2d782904e5f672f3040d797825daf2ed79cbcd06ce5e72f2d7976bc8e8c74759acd6479,0x51ca453960a7289239cb452b14c1d35c0cc35d1b5f471af3074d79cc81d35e5426bcae4d746d746d741bfa62532074d76bcb84d76bc08e552825e09c12f04e0,0xb18c9333cf19e783a31d1d66b3591e4791e4791e404809999a6027c9f27c91e67c9accd2933e4f93e0fe0e8c71c7f0797f3c01e0fe4f83dd05e79e4bbe48e592,0x1820a0921d3a1d1a34e871eb359ad51946400095ca5c0793e4f9518663183b0747e4bf9e79e7974979e3076318c4e983b258c98192a140c4651963193e4b02307,0xccf93599a527c1fc1c71c71db7cf3c91fc1e7c91fcf2474e98c60ec1eb23cbbbba328c8e38e3cb252a90e6548f28c72bd2a438c38e38e38e38fa3471c71c71c7,0x8e7d0e7d566b3591e4791e4791e404809996cb8809f27c9f247]) (by decide +kernel)) (f7 n45d7_7 (G 1407 n45g (Y n45j 398 2048 [0xa4a605492372fb72fafe10fe10f91e1176abb51191eabb56ab92e28cd5a90100808c40207d0b987572170804172e95408d0ba823bf102e85d4811a172172020,0x17b7f6a8fdab2fa97d7047791de477914bab6232b235646ac8d59149229245248a4914e6b4e79952469234e72363352f2d97d3364b335cf23be9de469bfa7391,0x14caa98d4169a16d726c5b24914923623be6494573d246923491b11b11a6654ccaac8d167b68a2c45252665bf791a685efdaa2d9c8a4d09246823be9de469a29,0x70f6d9bdab18c60c7b609584d2b636f9352a67505f29b56cf9332ec8fbd026eb04229925257d881646c47097553584d02e64f6daeb114949995b791b61322be,0x58b62d8b62eeefabbeaedcedcecd3bbbc360ee81a6e5ce5d45c470dcf8eb543731751d386df26b536de4bead762c1961d7d910e95fe38c22f5b26ac9ac105e2,0xbe92ec409936f23e72e72ea2c1ceec18b62d8b62eeefabbeaedcedcecd3bbbc360ef737734cd372e72ea2e2386e7c75aa1b8d386e62ea3a73bb9cba8b073bb0,0x13023233030714b2dce11919191dedc4646468295cb9cba871ed23b072c0e18186ad46060e3e839262ba4ba871f736fb792ec589c92e904eca623030c5bff04e,0xdcf8e98baea86edf0ef86e1d3973975160e776177e7e7e7e77d5df57e7e7e7e7786c1dd034dcb9cba8b88e1b9f8475f909843f90985ce498ae92eb062dcbc30,0x1eec5d169df7efdfb8bd19aec29b89cccd7bcd5ce5d43fbdcdefefbb7ef737eadf76fbb7eadfbf56fdee6f737ddbdcdf0ef7f7efb9b7ef877c3bdcb9cba8b88e1,0x360c5a4b9fd918a769247bb023dc677ee99d45fba28ef98cb9efdcd3ee877dfbd00fd8537fc5c8ec1ed763132ef87b6cdec630704ac47fc905e6ae62fb8bf732,0xa49149229245248dc46e23711ba643b68b511a223a88a635229c548d14114e4b71173e6514994b5f220f703dd45c460f7039149074923a81ee5c85c80707b0b0,0x526fc8a535a2d545ab7a7910707de45342d2a4569a28a6e524b755df99b4d14528a9335fd4bc0ec756c900f403e7220e93da6920e45720883efa778391ba8ba8,0x91a223711b88dc46e2374c92dad16a2344475117c45f11cf9c8e7b88e79967994b73917d703dc46479c1ccd0723703dc4738383d8d7adfd9ed237b7391ce9314,0x3cb99848282d68b68564f460b147c626d5b25134a954464e20de96d761edb5d649229246c477914a8afb102f1823623636e2eb601df038382c1ee5f6e7cf88be,0x246474dd6378b7628bad3249229245248a491de47791de477914acb9c8c8deda2ea48dc46aeea48c8c8c8c8c8e9badb75ab48c553daa2154aaa9bd6cde2af28,0xef2295d68b5516a4d8a46fc8a6454ecb427754bcb1496db7175aea01c1c1c1c1d8ea83d8e42dd6c61248a491de47791dfbc66723237b68ba923abba9230ae23,0x37582b3e4f8ada7e5ba5f524cacf6dd649229246c477919925857d88178236236c1b7175fe13b2be4f0a9c5416a4548d062a0d5b9edba8a1ed2349229247791,0x36c5d6b9248a491de47791234b2ba83711a6e523711ad51725f54f4b72215232323232323241bad87b6eb24914923623bc88c7d88178c60db8b82b239f27c88e,0x2aab82bac6f56eb249149229245248d88ef23bc8ef9925a5cf491a48d246c46c468a6ae654ccaac8dae4eeb62323ce45253caa4914e4a477d3bc8d2a4969b9ed,0x1178f4511f98cb91e1e8638f211c787a8078f04ee6fbfb4e383dd60ad7795c939c2229f542492210b6111f2233ed0bcbc82a3222df911b82f2f2c1185040b3,0x1494f0a93450929e56e494c0a929314494996be920f703dd45c460f767073341d27783ef49ed307077e3bf1df8f7474949ea3d148e923cfc7491e19c9e4a6a5,0x91b11b11ab2356473d246ac8da8a2968a514528b391498a24918a11df4ef234c529ba8ba84933524cd49b924cdde93bd277a4ef49491db45a9268927524a655,0x17e3bf1ee8e323cde6efc7491e8638f211c7935a8bc7a288fcc65c8f0f0f7736c1fca3efbf8e0f65a69e96c9245248a4914923623bc8ef23be643b68a92344469,0x1ed26c93da4e0a4ef49de93bd252476d1529344934a4d926c93569356939e949ab49b51452d14a28a5167ed262893dc51277d3bd2698a5293d4792628923cfc7,0xa4b9f45a9268927524ef49de93bd277a4a70549498a24a4a665494f8a93450929f56e4996be939c1ccd07b81ee36ee2307b81d27783ef49bf0707b2d34f6b649,0x1ec5d192f7dfbc3dd0efbf7efdfb99060ecc0cd17b304dff08fbb1745a77efdfbf717ee65df91734fbd19aec29bf7e599af79ae44e3352524cdb92524cdba8ba8,0x3df06991ff2729cc9ce62d3cc5a7c9e4f27936161616109a764ceec99dd933bb267743bc53bb0778a77735cd9973081a937423d80414880c8323b17ec32ee8b4,0x72816f616f616f74229dbe3e0e84e8542ac8bec325c34dfd2a097b877d3bcd3500bdc2a4d42dec4e6a8fb23d91c652c08f644677df045cdb6982511ec1ec47b,0x52f48ed4f4e6b4a8958545ac297852f0f0e0fa8154feb0a99550eb0c8bea86591aa3904ea682828379a85a0dea1168379d05a0de97edf1112d2f8f89cd697c,0x7f3f3f3ba235aba0a0fcfcfcfcef0e7edf1f040272114922884510a6294c53f2930cff914303c0a9751aa976a8df369442d24d26a62533aaa3141fa5ce72a8a5,0x1b023d9119df7c12928612be7bd308f60f623dfbda771ff258be6ee7be396f114e8b623de09494df6983de98877dcd3c1a647fc9ca7327322d351eb884ea0a0fc,0xbda475a1723241b88c8c8ec53da8396817bac9856cdea1bd759edc5cc5f717ee65dd8b5f6d3befdfbf717ee3fe4e6bb34f96f2bde6b92a4e4aef8bbbf762ed3b,0xf39a6f2905c1c533ba4a4e169d94badb070718c19bda09d82e18a588e38f0bc74949eff23d1691c787878785e8cd47827737cd47e735ce119aa905dfbee2323,0x12383825623fe482f9b6a0f5a05f791f717997783ca51edb4ee9983dfb8bd19aee3fe4e6adce6b9238fc99b8bc749491e1edf1e8b48e3c3c2fdcdbcd7947cd47,0x7b43b43bbbba160ef09a685c85c46477e8083bb9062d0eee1077dc5ed265de09494df6e7ba660f7ef69dc7fc962f9bb9c6316d2362233bf7c61edb37b046c0f6,0x7bb9cba8b073bb0bbf3f3f3f3beaefabf3f3f3f3bc360ee81a6e5ce5c6ddc470dcfc23afc84c21fc84c2e5f6e5f6c2c2c18b62d8b62d8bd5deaee9d573eaed0,0x48d1a2c52dca51edb47b6c195b66fc917d5ab56ae45e1cd18628cd23eb34de57bcd66bbc3335ef359a])) (by decide +kernel))))) (A (A (A (f7 n45d7_8 (G 1407 n45g (Y n45j 398 2048 [0x1336294d119b62928f6da3db6b8740e0f60734f3c7423dff7713756ab81c6516aa2d5cd8420fbf041dbd2d9201e807a41f3f60f1fb4e383f785c8ec1f7d3bc1fb,0x6fefefc8efefccda2bfa2336ed576ab88c8ff7d516aa2a2bb519b73f2dd40f7038383dc0f711918399b70399b7520e0eb91a81c8c1ee07b9f368da23a68afe9,0x1285c5f15a0a3bc7b5ed1746ab78e5e395aad56ab4641917864528ef0c8534c8322f2c5051edf33810929916170c832dba06c2deea2ea288cda2336888ccdbfbf,0x1fcb4ec8c8ed2d2d2d13fb4b46f14de2b9b405f26de50e63da43cf78b7db9ef9ef1626f6b69690da5a496968dee4a7cabcdbe6706032c61349ac146d3682d2894,0x1d36dbca3b98f69da7efb4ec8c8ed2d2d2d13fb4b46f61bc5738c63189be31f86d3682c28edc851e0dbe0a30a30595ce0a6f639059bde459bd1ed26f69dd5efb4,0x1a398f69df3da36552ebbed3be7b2323b4b4b4c6f6968de2b9c50dec73c82dcea6f791cf916e5bd1ed26f69dd5efb4fcb4ec8c8ed2d2d2d29b4b46f14dec6032,0x1c37b18c0be302e6d3682f92b09417174a14dec639059bd88f69dd5efb4fce48c8ed2d2d29b4b46f61bc5738c63137c63f0da6d05f2fe0dbe4f0594dec62dade,0x8b8bb7929cbdbcbda641909484c10d83217a63c39fb4067252752e52e6ffca0ab5ec1802dec64182946604fcc19fb3047184e3983b668bd9837d3bcc18382b9,0x4a6f631e45b9c14948f6982f8f982929bed305f28298f94183ca52d2d13f7b54e7ef9528b1f9506bdf34ef6f60a6f631aad8c605f18292851b4da0be4ac250a,0xd060f3195ad2d298ca9cfdf31947e632ef9a77f2de4a5a5a379ed72bdce7e7b530bcc7e5ca79fce48c8ed89eb729b94ff9ce373ffab7ffc8ccd57be735572de,0x4c11f79906447178e1947a2d238ba5058e3c3d08f211c7878787bb990608e53184e3983b9befb1be56f631e47916e69c4ded1ed305f1f31f96df6982f9414c7c,0x5a820e19d01077088307330fad85a76ccb60c7c60db8b1f98870f90b14ec2090c8321282c71e1e178f0c71e4238f0651e8b48e2fdc78787bbfeb7304736309c7,0x30f7e04da0a0ef562720fc8fa0fa16083e16f66d1b5f94983e5a798f9f76fbb43b43b7ddbeef3f79fb84d37ddd933bb267764cee877cfdd83be7edf351f20d4,0xad352cb21818181865328f8f83afcfcfcfcee87741ddf2804e85f91f85f873fe3e606d1b5f94ef1397d52ab26502dec2dec2db048273e3e3e083b303030307c,0x1db98181a95520b98a3d5122a7b5cc87321cccccccccccc87f9999983a42aa85973169e666662d3cccce4f26db6d4fdb981821147e296c43687310103e80824,0xad3cc937a1be4de86f424df26fa77d3bc75bf7c9be4df4efa77a1bf7d3bf7d3bf7d3be46a49735cc20de86f8691052205a6b4ed85a765a7c9e4a9aa6db6db5a,0x18e66c7335cfb23c4c9efefe39ebe93d4cd8e139e10f3f1df8efc77c7b7c77f271e85c1e3d7c79502c7723a5e4b1e574aad94787878101477273dd1e76fc7a4,0x266b9fe4a914cd3c2b25aa7592c23db0f42b37d9becdf66fb151284655670bf73c2b150aa9f5b1532aa35b14e2c9762a8554ab627d91f3f924f5336399b1ccd,0x18fbe3ef8fbe3ef8fbe3ef1e7f278ee7e4f0b83c7b08f29e58ee474bc963caed52f1c790c9e3c4c9e3f241012805847a18f0c7863c2e508f441e3d471e337c8cd,0xb8aa563bf1df8f0b91cf618ea7563b91d2e978eaa952e3cf8f39f1e18e3a7218ea05474e32b58f0b8cb963c2e25e3c2e25e3c2e3f0c7890c73d86384e7851df,0x3d52ac53c4aab56385d5051e263ce4772723dfc7df1e4b8eadd478deb278ea8d7271e04051dc9922ba3ce8f0f39b7db9ec23a712fb74bc2e431dcf85f863a7c7,0x18f5e3eb8ee392549d1d54a8f2be51e3d7cf1aaae54a0ae0f3546c78deab8f391df8fae3c2e0f1ebe3c6f51e4b8eae1638f0f0f0f0f43ec7a277ff43cca966fc9,0x23ccad47878dd7375f5b540955eae1e45afad582ebaea6d4d99557e17ed51bae6f46f55f5d7d75f7c7371ebc7df5f7c7df1eba2a51e546b5e3e7371d282b95dc,0x14f739522bfb7dbc2e43b71d390b90b880e9962b2551d3908e9c3d712ee0f3546e39bd571eaf0b83c7ae0f391dc8ee0f211ebc76aa3d71e1e1e871c79c8e3d13,0x5f1e1e6a87a0a391c7878787928e3c3c3ce0f3908cb947878f2aa5f6e9773b6fb73d1d27edd57abee727b9d0b83a57ab0bf0b8e76dd562b9ce739ce7383a71ce,0x41bb80ddf71f8ee2b25723eb71582eb55cbbe3ef8ee2ad544aaa9d46736f1dc8ee6dff5982b285736f1cf5c1e85c1e70f5c434b1d2e3c978f25a5dc1e49ce47,0x30c7804185f863a7c7715f2c77e3be3c7b0c785c8ee47891e4b8f25c77c7a20f0e9c863c2e47723b91dc8ee3f0c773e2431dc3d736f0edf6e97dba5dcdbc97b7,0xba56acacb2c05375de6bb2d779e7e581658c38bc82f8a1e1e1e1e970f0f38c3e70e98ac4aa5d39a5179c39e36d7253e55e3999c0e6df6e7b08e9c4bede4b85c,0x2c5a175253ed09b350af72053af64146b0540cb7edd6fdbaf5bf6816564901978d962146b0152cb4807edd6fdbaf5bf680101cf9e966043a602d979a54e68ad,0x284b3b1df0f7c3ee186f90ee64241389bb8db170dd49bed09b361866e1370f1d774389d8be3170f0f66d9bab14269426278ebaf757ed0aef95c7484dc53c6e23,0x26f58f769d736cec6cb18787e41602d8ef77a9d7e7d9b0e47cd95a01cd3690f78059591405e6bb2bc035de1b02b40190a6ebc5cba1c4ec5f2e4261e1d0942509,0x6ba1deb08297a21366d7d6a6d6bc7af1389c786bc4d0af1389ebafcd72a27dd71eaece37ac7afeb9bafaebc4e3c4f5d7e6b955d4dac789c4e189a113898f44fb,0x1aff95f7fe774226f94cc1ae5329d729ebd6d4eeba15f06e6a4a76fcde84d943b3b1ef77a5b112f016861d743bd0f0fe7e284a15f1a61e2848881389bb21043,0xf67996c52c454a0658d36d2b95e0a4a479be0be3e60a4a6ffcc1ef4c7ca0c129286ca369484a937a67eca0148e57651b2abebd71389c4fbafdd7c575ed7684d3,0xc7af1f7d7df1f7c71e1eae3a370d784dd789c4f5d7d75e18e8578ec696bc7af0c737aebeb1eaf138f09b89b546e2713d75f5d78f131eaece89b551ebc4d0af13,0x614efc88f8337c4294183bff307f31de98fb5ddf6bbd4f53d4f53b6a7a9e353d4ed37e4fe181bae6ebeb4b826172bebd75e1723be6e3d78ee577e3eb8fbe39b,0x1b63933d122cf4c60dbd2986d36f40ad848b705b18c18f6c1df6d78e24271630e06b9baf2630eec42c61f5a6c5095f9ab5d28baeef916f22de47912bf22d8c47,0x1c630fb5e3137821166979e9b111259d39a2b5d35d7375e276c57c33bb89c853af04af13d7fb1372af6aebffd95f7d805b1802cfb5e3071600])) (by decide +kernel)) (f7 n45d7_9 (Y n45h 398 1024 [0x1affffff011fd9655ff8409e8ebac27c6e412cf209fec67b2bac7f89898cb20bd963115d963904faf03eb85cabad61afc4aad8d24c7d92412bb388af58f5b2b,0x4c64b312e4c65131467cc47998fb203b192c9848f28ca328ca330984cda25384b27c9f24799f267334a4b07f1838e38f3e0f3f2651467c91fcf27fd57f55ecc2,0x973fe527e7ca28cf8ffffff33f33ffcdf5fffffcfcfcffff25fd618ff80fff25f9725cfca3e8ca33368935e12d7984ffffc21f31fe73f39fe54e7c731f1c71c7,0xce7fe51f46bae7e7333f99ccce7eb7afaebaebfa56f67fc66b7a2eb9ad1afd3857ff92fcb92e7fffd39f3fa527e51f465199f26673f3999ffd3cff29e53c92fc,0x19ce10841384209ce1d6b9427d0835fbedaf6d941085c056f1420ee821084e6c109c118a870ae9ce62a731531537a6f7ff6bfffffcc7fdf9d7ff25f975d73f39,0x19f73820820827df4fbe83a0e842078c77dc2d328216b15a85041084e104ed729f6e86f3a1bdf41c2ba704fa62a7a7d3e5898aee870ae78c77dc2085aa5023473,0x38a14e5fbbb97e97efa522f8c410410411d14104067310741d0416b35e0ee0ee8416e9410410410418c78c704107c6388304283e31074de78c41dc1289239ce0,0x8a8213099b042613660827339820476c9410410412f38273820e83a73e9cf80008206bf7076d7edaf04cd36bb5e7db5e09cbf7074bf4bf4bf4e09f4e5e7a9d3e,0x304104e0eb94a083ad6462a0e9bd04100ae201500a97811c108421042105a24d78420841af041041042109ce09ce082082084209c209b0413820974722a5e609,0x47842104e73823c284e09ce104e73b98a10b5ca13e8714b30cc337a6f4ceb8b86f4e7314dcf59298ab2621041041af0770410420468e08208420820820820820,0x304b05e86c10410410410411d9410410410741d0417395cc5041025325341d37a0820f435d83fa83fa6bf7db5e06fcadf282e37beee3606e0ae1283ba5621e73,0x60841096487954b3383cbc8e5582b3b70a07777842d927262d82eb7cb9ddded52b848a5bbeaefa9bd37b33886605667323214db930b18d90a6bc1dc1dd042df2,0xc12d14cea73827dce08208208f0a704e704fbe9f7d04fae7283ad729ce7383b987a61efa0e5398e99d7170de9c13e9ccea7a7d3ed7ca733aee6bf7db5e10820,0x1af567a9dd37ba4d6eec87beeb64286d2f5997ee6d2cb5650cdbadd6eb75badd36dd69f772fd2fdf5b9ae43c87a6bd59ea774deeb8d83b82e37beee360700ae22,0x4bd34bc59f772fd2fdf21e43d2e1f4b97a6bd59ea774deeaf7dd61df708421097accbf7359acc2613df77d0e87421d0874d9e99f772fd2fdf4bf4bf421d2f0e9,0xc15550560ac1df77d0755d69175c85d360e827ddcbf4bf7d5755d2fd2fd057ab3d4ee9bdc3f7d8e5eca3950950cb8f32fdca19acc2052c24bc5e2f17a65edd7,0xdb8296a1f46d6a436e1062aab5ad6c755ad6b54d4966ad6b716b3bbbbba142850a14286aa9dddddd0a14ce214285dd0a177435415415efbac155504bd6097ee0,0xda1665a5d926976a5e4cd21690b5697685356655aad5a856126b49ad64286de0f6b36f76b5ac84a5b3196632c5a996b5ad62f17ad035259a6ad6f2dd36cd734c,0x2caad6b40d49669a65b842f7d55514a858c62164cb1095936160810d930c42c630221932184bc9ad03926b21b21b4bd592f2664188596632d6935a1643685ad6,0x4bc194a18732b7532a642108294caa15327399ce5955530984a328ca355528c2608cc26667364c23a855931555555542a85533aa735438cd526aaca55562958c,0x86387c5e0ca1d4ad8f6eec5294a5a8b66326d69aacc615cd2b74db17ad03525b9ae6996e0bd9472d45b14728e5a8ac29479c0a595182964bc5e294a52cc31c3e,0x3629479c0a592c978bc5296618e1f178328732b63dbbb14a5296a2d98cb32d532c5e2f5a06a4b735cd32dc17b28e5a8b61ca5b14a3cbdb1a1a94b352978bc597,0x1a94aaaaaa12f2f5a8b6f398aaa772f17a1555084bd52f5755d555555555555d76aeea614a5a8b62958cb5554d525e2f41055186d5d5754c75d2f651cb516c5,0x6aeabaa63aed4ca9838e38ecaaa6783ccfc965554ce4794651946aaa51946404ccce47f2af3caaaaaaabca87aa7caa735529357750f54bd55aaaa8b51615414a,0x1aa1097abbcbd5deb554ef08421084210aaa842108421084bc2b2f54bcbd555555508552f0a9deb556b542b0abba995545a8aca98c658b54d525e2f55304150a,0x2d6084ce38e11c8ea99530a39472d4564c799ce595552a3052c964b25a8b25294b32c967239180c8c5fa0ea0ea0c329439987390f09b8cd52f556108414a52aa,0xfffcfe7ffc8f23c8f7f4f78ddff637637d069f7f4eee9df2391c8e47229de23b1429d3ba9d4e453a88e974a4ffffe3ba4e3be3bb4a6dbe3f8778ee1dee244238,0xf4fa7cdf6d8cdbadf0df6de38d8a6ffba736f4a6db9adff636fb1b6db7e8f37c8f37cdcc28e472391cd87ac94db6db97cabe33d5d45cdf3aee29bc6c83f186ff,0x35f7dac75ff7feefe0a37ae604521e6283f8e7f7edf6de38db824dfce7f3effffffb1f636db9ff7ddf7f23c8f37dfd3c8e3d30a391c8e4723913e9a3b5f29f1e,0x177e72ed277777777777777778439b98105ddddbbbf2417835bd40a5f2bad86eff2317d681b0297e056c37a0beeb2bb0a4badb6bfe08bc6f011ec605449fee4b,0x3cc0ff211dc52f7ffff317fc1ffff2c3706da45ddedcb32898bb09e92bb48b2cb2da6a6508a165a3c4165d2b2fb6decbadaaaa68e10c32d084165a3fdddde492,0x2186d7169a478869af6bda4355224ffefc9fff249ff3ec924fefffffbeedfffffe33feb84bff9f47fca5f984af0264c90c704841050c3f40f60d7674a5e2941e,0xcde1b64a70a366f02a6cde054d9bc4e09bc5609bc4d9b37fffc789fe52d65ecbc574a5294bc5f2d38a8f105ee297a235234d35ffed71c210d449334b1b48444,0x1feeffffe423bbd1efbd4bf9af72fe6fbe4bed83915ddebda4e24e1b6491b78142b89889b606d920e208381500a826c924d678a6cd9b366f1366cd9b04d9b0524,0x7af52e6bec9dc515ff8c2468fffc223ff46cfff65a64118c67fffffffa347fef48ffffc504ff2b84ff67ffffa3843e1fff0ce4be1fffe12f62ffee633463fb,0x51c945f6a1237abdcbafa2]) (by decide +kernel))) (A (f7 n45d7_10 (Y n45h 398 1024 [0x2ef2593bf388ddddd1c20ef085ac5ce4210468ddddde91bbbbdf05cd7e13bc202b9c77772bf38eeef077ff84390277823928bed5246f57b975f45dccee28afe5,0x1814a5e423b8a5efe6be8bfdd2dbddeea70905a108fb2fbedd0d472391da105a3628420ae84211f6843d76845ec48bf4905a108ece1468ce12f67108d1a37777,0x6fd24723bfff91eee633f9afa2ffbecb463bef463f9afa2f463ce63c39be1087f1468e474e68e08f23c59c0b6b97184215f7dd79c97c21c8171850feef89a26,0x3c8e44fa68eefbbefe47bfa7ba7dd3e7aefbfebd7ff5e9ebfffb3fe423b9147b463fbfffffffffff08afa4723bfff91e633f995f5ff675a31fdff77fffffff84,0x67fc8477228f3d7f7e8e73ffffef8cbd773f25ffce673fdcf73f28ffccfcce6672f5df7fd7affebd3d7fff67f2597328a32f5fdfa39cfe7dcfffffd1c79e91c8,0x2844d1e8942be96358d3857f4e15caff2844fa727e845143c63fbf9cfe7dfffffa38f15d1c8e47227d34777ddf7f23dfd3dd3ee9f3c63bed3857f4e15caffe9c,0x143504c08996ef86b18ebfefddb776ffffee633fbff098096004cee4ebebfffffe423bbe7eaffbf57d7ac7e8e325744a251f39fcd63fffffe3394508a3d08a113,0x1924ff9f64927f7ffffdfc1bfffff3e5fcfa3f27c9fffff249ffdcc924feffbbfbfc297fffff211dde8f21e1aadb6b92bb70856a7ca662c63c0c9ac08a4422f62,0xac6d2108430da69086bdaa9a435523ffda91aeee1aee699266bb6bb90861b5ed54d7211dcd55c0fffff83e110fff73195ff7fdc094bfffe5e423b8a5e93e4fff,0x12c26e2b60b0a2c2c9dddef72c38aea2c3ca1d52978e24435093550134d4d65216d358fd210d210d56d76d2108430da2daa9a435522469a6bffdae38421a6499a,0x6bee9ea77779dddddd9898cf733c8eef65777ff3796184eeeeca162251c96205bd7debef5f7af5f7dd7ceeeb7770d2b717cb0e6bdcbf98a5e423b8a5efe05d,0x28420b44ba391d8092274234684757ad082d144211e2108423b31312fbefbee47794c8eebf6c96145d5f4eee8eb18ae3bd56791dd3d2fdddd80174fc8d1f7757,0x7a7347abe47abe1c7aebaebaebaebae75d75d751120b422a5cba391c84168a2108f1084604489d08d1a11d5eb420b4211ddd989897df7da3b6d47752ea222d08,0x3d3efafbfaebaebf9d73eff8f23aba3babf573efbbbe7afffffffd1c8efffe9fbb98cfae7ff9ffe79e79fe7affd1d7fdd5fc6fd602bfcc75e63faebf472391c8,0x1f9fa391c8e47229de23bf91e4791efe9eef3ba7dfe77fdf9df9fe793effce4788ef3bbf3bef708abfffffcc798feb9fa391c8e47227d3477f23c8f57dfd3dd3e,0x28423b908e32d08411bc847788478a62bfa251e8944ffffcfe7f4a4fa1142284508f1089a3d128fa2c7eb1d163a7928f113fe526b1ff8847c451e298affffff3,0x1ee88a7684508a1142282d05a114a774453b40c81903206450bf10591bc7442288a23bace05d97df752d1da105a29da1046f68460648191b159908c58b152420b,0xb7588df948852ba3bd55d776e25aceeeeeeeeeeeee74ef083aebbbbf3899c777777774286ce8ef4e74dc41bbec61b63df741b6230cb3506eebd9752c62ea5d4b,0x1a4c96eec5294a574b664936b4bb6630bc5ee24b771dc32dc5a492c518b62c851ecc65a83c95918a4c14ac2d8b62c851ca5294ac2b2cdf16928dd246db295b894,0x128e574b62d8a51e702964b25e2f14adc46f8bcd95b8856d838cc28c5614728ec964d0799d253a2964b2592c964a5294b25945b45b468dd116db295b9a37396fc,0x2d211a142375c3420b42116b3bbbf3885dd0a1770410418020820bb82082ee0c96c6090f22b6de6aebee18b86f26791c8b7775badd6e2f5b8bc5eb777777717b,0x1476d1723cd8a008a42ed6f5bd7741815b0fb0c0e3ccf2391dddd3f7752beebaefb87e47d5f4f4f777777777685a4351920b420befba88423c42114ad086ded08,0x17a479e1565ca8e08d1fffc21ffe111ffa365bfed6d9046319fffffffffe8d1ffbd49ff0e6ffce481ffb58571ed15dafe19f6ffb18cbf7239131911e7052499d,0x19f738208208054e09ce0eeebaebbe83a6f4de9bd3609f4e6ce28549f73e7d6d9f74ec10a038defea09f2c0a9ce7daf96b2539cfa6cd82b3e3197ee298f239131,0xf4e85dfffc3f91c8eefbbf946f777775bbbac5cbc5eeeee5ceeecc4c7b99984f2391ddf74f4bf77757ddddc5e2f777753bab077057beeb00ac6ca09cc88d9ce0,0xcf1e33dcbf4bf7c13a6f4de9bd3678f719b3dc7be3cdbc7be09c13b8f1ee3c7a6cd9e3d4e589bc7bbb3131ee666b3c8e4777dd3d2fdddd5f7773bdd3ddddd4e,0x3ffff567fdbfed2e118c655abffdd49ff0e6ffe0081ffb7fdad6af1ed4bb5fc33c7adb8452ba52b5fbec235fbedae1056384127526bf16bcf1edaf212424cbf1,0x23fffa931e10c7fcc585ff2cb8463196ffb52bffe1ca4ff46a4c7942e5ff2968df87e07edb3c71ff1f2e44c3c8dc6d730e8c57d30f63971bfe8ebfff0fff095,0x1ee311ff202e44c3c8cb98cc35c261acb8f5fb74abe14a6e601debf17af922b618f5f97aeeb9b8bdcc56c331]) (by decide +kernel)) (f7 n45d7_11 (Y n45h 398 1024 [0x176aef475b5bc53bd6f5f8bd8393aebbc38c276af864a063dcbcfb29b79dec189d47d5ddabfd1d5de5e7badebf17b05275d7787164ed5d98cbcef40f3bc8c176a,0xd52f53bbb0771ebf6f957c496f5dd06fa22b618f5fcce0f8617bb7ddaeef5835eb468f75f99caf0b2ee24b9ddddeb8d27ad1bd98d7e5e77ac24b9de771828757,0x5d75de1cd087205077e684053aef515ea77760eff0475777777abbc21ce55dddeb083bc212fce4210aceeeef755779f08275d778734226e3ca0efcd0855d77,0xfdc255f1a58717179dc183618e3fe425c898791b8dae61d18afa61ec72e37e08d1bbbbbbc984ef087388ddddd1c20ef085c05ce4210473bbbbbd23779f0d2,0x2625a802cbb5c035c052b31baad1942e5c788a5acbf2aa623fffffc3c257feac2ff965c2318cffb5bca172f94bfecf1e4d2fb88abe38b0e27706fa26c3e1e4d2,0x4e10fab878f9255e959898f384639015712272ab3d957f33857d1b88120345484ae18a9e8a5ff33857d1b879707d5212b86d953062f51231cc6a3c3cc4c6b531,0x1e80bb31ef1f2a9487384b465cc38a9075cc270a3421eb2386a63df75214955ac94709c262398d47976b9c2d7384c4c6254e18941aa1f81cb8c8679d09c2957,0x12fbed19730a391c8ed082d18b12108d9c4211d5eb42261ed08428e80908d1a0b4211d98d4e43d4bbbe860eb7ac44901a2a428c3a98a7c24a61aa9d299a422fd2,0x108d7efb6b841591104e2d79e3dc849092d796bcf775d75df04e9bd37a6f4b5f9af3dc7bdb98e7d6de3df04e09dc78f71e3d366cd78f7777909550482d089f4bb,0x1ebcc966eca4b262e9f3ab3d4a7560ac15ad6b00ac8ca09b59acd98266c13666cce704e704104104e09c159cce704e704104104e704e7071d673366c0d7efb,0x48da77dd2846f7de4a547b0966ca0966a00a9246f7359acd66b34eeebaebba771a2d51771a392176c51744bb8d1d8f71cd7ab246f6245db6f4d237bebf8bb272,0x109dc7b8f4d3b8cf79e752eaea94236eaeb2c2a3da5b1cc0b6340952a46d6956d4ab95155d32aec7132a5d11b754bfc9992cbcb192bd0b62e6166259696c78eb5,0x1e4722beebaefb87e47d5f4f4f777777773bdddddd4eeef3bec279df7e041599104e3e4f1ee424849e33c67bbaebaef8274de9bd37a78f719ee3df1e6de3df04e,0x1ef3be09d37a6f4de9e9ef3bf3bcf3be09c13bcef3a69de4f79dddc7ae9ed0c618e66679e695ccecaee6b6af28ebae679e4b994527bc9474ccf4f4cf6181c799,0x3d32f717a7bbbbbba6791c8eecdf5dd32fdddd5f77d6e77a1cddc5ee2f4f7777776f5fae32debf179d0605f3bec279df7e04145709e793c7b90921278cf19efc,0x1ecc4c7b999e4723bbe997eeeeb776caefbadcef737178bd3d4eeef3bbbba79e4723ad6eeeb75badc5eb717add6eeeeeee9984f2391ddf4cbf77757ddf5b8bd6e,0x1aa391c8958d0b1a1a454862034210847a250847733dcccf7fec999979999ee7b9f947d92c9f99f9999ffb70286dc5e28362ccf2391dddbaddd3dddc5eee5cee,0x208a42290a1803d835d9d2f5bfa650412ba0ff211dc52f77775aac905a105f72e8e4723b6918fd2105a1084568ed0d22a41c280d05a0b42112899ee42c6d2188,0x51c8eefbe5fbbba95f736f7dd6e77a1cddc5ee2f7f53bbbceeeeeff90c4c6431924924924d2692dfdb2bb92bb3aef4852f315d93e9d223c449dc52f7fa3cdc81,0x2894211dccf7333d9be8df533332f3333dcf73f2edf9ff66519ff99f999999ecc4c7b999e4723bbe997eeeeafbb6577dd6e77a1cddc5ee2f4f53bbbceeeeeffe,0x7a1c2ce8bfffffffc26765fecf63295ffb6f7ff6ef7616f873794bfc52ffd3bd1e23fb8a5e944cf7216337d2108aa391c8958d0b1a1a45489a71080d0842108f,0xf4d9bc2c0a51aa3546f6c05ad928d51aa37a701c6f28d827c6c28de60a99efbbee391e4791e83a7bbbee6774f75e25df736f7dcce15a57769c42bba7a78d8eee,0xf4de83a7a9c6c74de51bd271df12077d8a7b8b815a096805c28d51b028dee0e2083851b028d83beefa6f0a37af86cd9b37a6f41d3d7915146f6a379f5b546f74,0x28610e6db7271df12077d8a7bcb815a496905c508520412077071041c0a83472829db6f36f74e9b378142ba6ed74b46215d380e37ab04fbbeefa6f1d366f4d,0x1e81d76063a44c355e06320ad59d37aa63aed3bee8c724aac6326673d2b4ad2a74a99d6759b5653d1ca6cd1ab7d35b47452af4e68b736d11539ce75acde9bc861,0xa2cc137d35b474c2d2cb853584e8a77492d20850a6db142a272158d93d0a9bd37850aacaaca0c536dd3bed932cd2aac6318c64b259560d36046aef4d751d28a0,0x19c93e1f5b67253838d38de054e7c6bc539f071a71b056649e27502e2f1b3a794c13304de21e299b33e29df74d2b4a6319a5334aa18806d66b2eeee33d0a1a68a,0x8a99b3454d6b35acd66b359accdaccd99b33666ccd99b3366ccd99b339b32712715924abe05c5e37522d44b8a208409ce09c9380e37838d83fa9c13827058454,0x1d70b4f2914a6d66cd6e6b6fb66ce68a14dec24d8a9b366cd9b366cd9b366cd9b35b15366cd9b366d6b5ad6b5a8a14285526d666cda4cd9adb14cd9aa3666cd,0x19b5ab735b07555814dec24d8a9d6b36d6d6d6da36fadb366cd6f3e629366cd6dc729b35bd68a6b6b6dadb6b6b62856c44d8a9a29ba289b5b5b5b5b6acc5598,0x11a6cd9b366cd76f86cd9b366cd9b366cd9b5ad6b46eb5ab74a9c6b6e5156adff556eadd5f126c536b02a736eb59d6b3aceb3ad6b5acdb1539d6b5a8a6808528d,0x6081d760355dcf2d708d5782b5828eb68d35da0ce8ce8d34d87466d6d1854d9aecd7454d14eba2a8c219b5b5b46acd9aecd76734be61d77502142850a1a6cd,0x2b029bd889b1429c98158d951dac1576903b03b01c69c6ba356a34365055daba2a081d760a8d056b01c69c6c071b01c6bbfd4e0ac15806ad469b055d9aea8d,0xba30a14eb629b1ba6e99be99b14eac0a154690cf4035e86ac9c471add5b9ea64594594ebba916a2429b6c50cf42869a299726e6b7a19684429a1275dd04b402,0x62322326673889c893126b111e4791467138c44791e4516e2061ebcc272231913cefb644889c6318c63259326623c8f3192488f23dc31a6a8db68cdadd06746,0x3e444e448912232251e581b59892eeefa36223c8f4489141447a888f23d122371030fcefb64cc44e446318c6325935623c8f31812a8f23ceb2aaa277df911cb2,0xc4efb]) (by decide +kernel)))) (A (A (f7 n45d7_12 (Y n45h 398 1024 [0x14723b8bddc5e2f178bc5ee6e5ee2f17bbbbbba6791c8e297bb8bc5e2f178bc5e2f17bbceeea77777a2a44cc97325294a592d6574be52964be50cad94bf2edfe6,0x508ee67b99ee7fe59ff33dcf73f28fa32c9f99f997999e333ff3cf23916eee2f5badc5eb717add6eeeeeee9992e64a5294a52c96b2ba5f294b25f28656ca599e,0x4a52978bfc847714bddddc42d05f7dcd21019684788e4511d5a3b4348a908a0341682d0844a267b9a4203476c648ef4444444348a908a03423c47238a3bd128,0x12f7f777777777710b417dc42fb9019684788e4511d5a3b4348a908a0341682d0844cf2391c5ee2f178bc5e2f178bc5eeeeeee9992e64a5294b25acae978a52b7,0x332fdddc5eed95df75b9dee6ee997b8bd3d4eeef3bbbba6791c8e2f717bb8bc5e2f178bddee5ee2f17bbbbbbbfe1fc8e4777dfdf2fdddd5f77c5e77b9bba65ee,0x1e44c44444348a908a1130d0842108f44a108ee7fb33dcccf733999ccccbccccf73dcfcbb7d19f9ce67e67e6666678a84a52f17be05425298f733309e4723bbe,0x659fe8febfffff9f9fafc31f3ff95bc39bbbb885a0bee2172e8e4723b4444203420b42108ad1da1a45484508d9c0d082d05a108944cc49ee44444442034551c8,0x4a5afc31e094bffffed861b73ffb7ff92fffdd766667fa7ebfff9be1ffffeed553aebaeef9178639177175787b181511de00cff5bfeb9fc7ffff92fffe56ad99,0x2ed553aebbeedfef8fff25ffcb3dd76666bf0c7fff37d7ffffeed553aebbf7817d7deb06fbe6418db0b914babbcbabde586fff7fca1892b9ca5ff92ffcbfe599,0xbbbbbb5db214adc31630180c0a45ca5842bac71f9b9aeb2c609d74a5ff92ffca599ffe6fff75df295ba3da4852315b5914b084f75753b78732950e677e65d777,0xcc849eeeef293374db3212454f2c53333333333252ffffc97fe575d2ccd7f21be528252fffffb6186dbaeff8e3d8c58c58c599845121c21cea63a98feff7fbfd,0x4308431df7561210c6d8484e1893cf110861a189110861a1ad0862bbb090d50cf3b4d58c44a40accc44148a312244431224488ee86aa826d45328999903b9ee,0x1e77babeef8bcef03c5efefeeeeeee2966791c8e77babeef8bcef03c5efe9eeeeeee883c48912234d55a5107b1889111462218912ed2435548be855344895321,0xf2c6858d0d22a421406842108f44a108feff7b99ee665dbfd999ee7b9f976fff651ff99f9999990412966791c8e77babeef8bcef03c5efe9eeeeeee297ff91c8,0x1eeee6f06edd1eda42918adb8a0ebade109eeaea76f0e652a1ccefcd57776aa9d75d83799e4723b9deeeafbbe2f73777b91e2f7f17bbbbbba244944cf722a428e,0xa2a42280d05a0b4210c63bbbf3372cadc09ddddddddddddbb7e6e67705ddddd75f52637dbcb90db5d7c8f78376181c799e47239deeafbbe2f3bdcdc5efe9eee,0x32fdddd5f76caefbadcef439bbac5cbdc5efea77779dddddffc8e473bdd5f77c5e77b9b8bc5efeeeeeeeeeef6f27d8b7022d05f7dc8a8b423c472288ead1da1a,0x53880d084211e8f4211dfcf7ff3dffffcbccccf7fdfffffff7f06fffffcfcfcfd7ee42e6eeffe4723bbe77babeef8bcef73717bfbfbbbbbb8c7bfffe4723bbef,0x7bbba9682fb97472391da2a416842115a3b4348a9070a0341682d0844a3ffb90b1a2aaa391c8f58d0b1a1a4548]) (by decide +kernel)) (f7 n45d7_13 (G 1407 n45g (Y n45j 398 2048 [0x1fd67eb2bd8becdf67fb1c9cad67763905de3fefc1de37ef1fc7f4ce0b6fb637c1ef4cefdfbf0706fe0241456b960779734344b1ba1f5d12772dd7433f2f8f1e3,0x70738dcffeadfff2377cf7a7a756ab55aad18ee356ab55aad56ab55aadc78f1e32d7ec9e39f69d7d9fdc9cb9b02b2bd8becdf67fb327c9dcbbb3bcbd3afb3fe3,0x2edcedc46c717fdc0ddb9da2dbb306dd1f756e2bdfb8ced0bbbdf85dd8107b42beeeefdcdf7cbe5eb9befba1deb7bcbb3b9b4eed3be7699f7cc093d6e5337b9,0x1fdfbf42e43faefd0b8ffe72e6fcd53e7e15b9af7eee770dddefc2efbff5d9b7dfeefdcde5f2f0cdf7de1cbdff79789dde4468564646348c1bd831645adc56e23,0x106f61fbb71b9addfb47a3fdf86fda3d1b9fbf4fcafe73f1b66db973971b70dcfeddf36ff7e36e1ba17e1bbf39f8dbfdfbf7efd0dd0febbf1b7f8dbfce7e73f7e,0x34e681e1e1ee8e973765ef77e7edfd9859f39ab71cd326cb74a7344ce8e89b189be1bc159325e7e6e867e29cd3bba3a7ebf0bf050ddfbf39fbf7efdfbf39fae,0x11b146688f348fa32ab9aef35da3ea296b682879cd673d8e5a6cbb0647da734ee2fe5ab56652a79a74f6eccd9f437751b40d6f0bcf9739b2974d996d5b976cb74,0x184642759f79e3bbcf9cd326ec08ed7fce11b1e4de39819e39f39f32d88a1e51c6d1c984522c7fc2343fee9348a119f9d678e78e66f3e734c9a4cf1dedffce1,0x326382026287c37d57a638092d88a1e71769bc720c72a6784cf909e3fc36190b4ea4c74999b417cb98e033c7739f38c43ccae1b6a79813fc8a4508d0ffba4d22,0x30e60366072ae75c3aef8cefba1284f30f9c3ab7b7496e6fdcd0d21dd1d21d509f58534adec43e380835ce13f0b12d88aefac72a6784cf89f58ff7f61bb4ed3a,0x4622c5630a31ff3fbf7ef97de5f73ddf27be5c1183e7d1ad65cf0164f955a3d7ef0acbcbcb7351565cf29afd697bf7890cbc5e95699bc66f2b56e029602dec3f,0x2b09ad56ab55a87bcad0064016565c0029baef35d95e01aef21eb59605959594f29baef35d95e01aef30afcfa2607c32a30f260205390c832cbcb9e30181f4f,0x35aad5680ad1fb5c68d9bf2f37fce2e2171726b37710425285250ac6214a61298c02f13d1e984a27f8c1b7a637c86f0645e569622902978b056f1212383814d,0x1b47c63163f0da6f1f3c2039c52ce1d3006437f54a7b302d641acd0d2c835ba3a6bb20b707072ff05e5ec3fb7070727bc1797b0fe1eb55acba397973ca6b945bc,0x2916b6e306df36f824a66ca66d1c6c63d11c6df7c6d04bf22448906d059b4166c614e47cdbd1e86de98577b6d34de13f0b1848b7059e98c6306de809c67a62db,0x26c0f3f1d36da9fbd2efab01696c455cf619ef7bbddec63e1c7c3c6b9ec33def626f13df3f1bbeb1878793111420d7c4f61a7825f48d35e89fbd122d7a8ed35f,0x1c5326eead024dcd0d3ba64ce8e899bc163a7b1cb56e30678129993d3db58c72b4114ccba4048a1ecacab5960240116ebb2bcd78ef00d7787a01b00f6efa7f4d,0x3648b61f115db1bf10054f3782b2602d802d8c61f6b3434c3a3a6200ace7b36f45bd934f6318c61f6b9d4ead8eec098b2f302259e5db2f3020132f1dde7ce6ad,0x6d7a9045690ef56e0bde0b51a6d38c24597a3e7eef63e0cdedc9e4cae83077fe60fe58c0c2998341ddf013c1677ae0b6129836f4369b54122bc115db0457622b,0x61dd1d21f92b3b4cf92b3024f5b9b413b784f6ffcb9a5e7f73f23756fcce9c13ddce7de7c918bcf3782c74f633d9d10260452d88b3c3e426686987474c5c16e0,0xd9094ea051a38fbda29d1d063923e14813815dc890dbbed8df723177b40582f16e46e40c923cdf3e5316fb1877c50ee90f0f38c3e78d1798bc85632d8b9a1a62,0xc9769bc6fe4f6adc1c16c6e2713bdab70705b1689165e5e5ecef6b93c9e4f26acc0c0c0c2ac5f3292c5a2fce33d8942f962f9941512b3177f9c61b0bb9b529c,0x387dae753ab63bbccda0b04e1deb1bdb1b826f7188509da4de88f56f6ce2971be0dbd0ddda6fc5824a66ca6f4bb4df8b7d8c46d04b685931bc97a6d059bf1653,0x1c60459a56c3e7cd0d30e8e989e8f40b18c6f6e04fecf4c631836f49be31f86d36de6f058e4c980026318c60133a9d5b1dde66d7a051a66f051e3930004c6318,0x730272560acc00226c63189d4e8a4a638a02627d3f7fcadbc1c1604e316935ba7f6de0b27a7f27929e606031f6f058e9ec734b3])) (by decide +kernel))) (A (f7 n45d7_14 (G 1407 n45g (Y n45j 398 2048 [0x41dce283bf642fba80c344f641dd1d03dbc159d12c686716d254e3b022cf0cd9f87d41a1a62891d1d30b955f4989e81630916e048b3d31836f49be2998fc369b,0x22d9a1a1a1a55efdf77ddf69caa4b3c76a79e341cd202258e673c23f55cca0e2de60eee2d085be719ec41fc993faacbbe548b79e583dc0ef91f39c20e0f60f07,0x116ec6e971bdb16890916ab5e482a914cad22d9c5be4f2793c9ab30303030ab07f216ec70d5c4ad85bf216ec6e55c6adb18547cd5a4245aad79202a4532b48b67,0x3696db6a3e5c6e86e86fc9e4f7437d3f46061dc9049073480804cbc716b9ce7b1f20496b3cbcd21b8656b6e6b3468683628ce685dd1d03f5790b76e0e0b637f2,0x1c5cdb39a8aad8e4b3a28ab2eaf2d157204b3c719dfb29e9caa56efbbeade815b06de98dedc0bcf4c6306de937c63f0da6f3480804cbb637f2437b70705bcb18,0x1c67b1b204e616796607f94a1b6b3039e5306bb217dd4061a27b95181d1d063fce21629a1f34cadc7152e4c4cb2b9d53434c59ab68ba5a6939f2e737352e9a2a,0x3e4e556e0e0b63772ac62d122cbd8cee55c9e4d5effcfcdf5600403956365e7b9543c3f34af016c67d7deef53afcfb361f5aa92cf00448c0e559818e2d09cab9,0x1b520c9fae4f269044fd530c3ba4245813877ac6e8e04bf8c423a7d1d836f436f9b7c12533653368e36fbec6236825f9289283682cd8c29c8f9bcd20225602637,0x2a6a79818247070369518ff0582b70631c1c18e04a63187d15bda6f8c7e5b13782b738e4c001136318c3ed73a9d5b1dd8131707949faee91c1bec91c02f6de0,0x6d1f3f6309c7c19bdb93c995d060effcc1fcb18185330683bbe70793fc10feb81fe0e0b63813fe04877ab3bd707059205edbc1687f5c1c1789fc9e4f9fae0e0,0x1c3e6d33434c19fa3c789233f16858c5169639e58101eec08b3c3e07b2133d0b1a61d1d31182c16f6a519914a33229476e0a51f05a1305a4d3fb27f84ff0bd4a3,0x38b83caf782f7bc1dfc091c0902f6de0b77bdbde4f26f61fd30c3bc3fbde0b056e0c638382c94c630f9b4ed37c63f2d83881ec159b4ccfb6921c4ad92fab6318,0x6f1f484f5353d4d7f83814d48535f48bc7d4d7d4dbc487d21f48e0e06daa90909090917891789031f487d4de0b056e0c638382dc164a63187d7b69be31f96c1,0x3ff3d865b769d5b1dd813172567699f2566049eb7368276f09edff973ebcfee7e46eadf99d3827bb9cfbcf923e07f813d21f4877a77ae0e0bd484f4fe0e0bc48,0x8164c05b1802d87daf09b1705b82d8dc4e277b56e0e0b3dad369c61797a3e7eded47c19bdb93c995d060effcc1fcb18185330683bbe256e529eb6380026318b4,0x71738858e7ce7ce60678d3ccac2b4b622d4f302599ddc55653d3d3d3d3d34e347474747474747474a763f30037f404c73782b2602d802d8c61f6b3434c3a3a62,0xd3d34e343e9f4cfd1e8f4667e5e9d8fccde0b18ed4c098c631a0d9f682686987474c4de08cf56b20438cb6c63b1847eb67ce814d0d30639647474c785ceafa4,0x1abc6120ad32b5e0b3f62d858337b727932ba0c18fc2c1fcb18185330683bbe0b760addadfc85bb1c4571cb616eae5612f6309016995af599dd16eca7a7a7a7,0x1fcbecbf1c997e75d362bc2597d9f2fb06b06ba497e766762f939af04af9a64cbf3af6c44ecbebe0dd7bab06b06875f3b33b2bc82dd82b637f216ec71571bda32,0x15f65f6c7fd7ffb62bc2597d9f2f3434c692faeeaf771af93f85fd0febffd7fe17fa41ff5ffb63abfec9fda7fd9212ffa7ffedb3ff343434349168ffbba3feeff,0x42bf0a3f35e12bf208ffc2afe3dfbdc7b27c9e90582b7f0bfd20ffaffdaae5615b18484b4feaf599ddf09b29e9e9e9e9e9a71a1f4fa67e8f47fdd33f2f4ec7e6,0x1d7c8beb7ff22d5fdae26a6ebbcad6bd779af5ebd7af5916ebd709aeb5ae1d4dd7795a02f35d959596b02135d680ee8988983c3d138ffb1e18f93a160f43cc7,0x189ab05d6ab975eb321612febd7af5ebd7af5eb84d6dcd5172eb3fea85ebd685eb306b3002557aeb7f5ebd62ef981f875ebfe87fd7af5ebd7fbae1e75eb73ca60,0x2843101b86ce67210d087dc30d0ee1a1d9bee1f78443c23bc23befde1a1df3c36744d7d736544e270517c4e26e2fae6fbd5e2713828be271389c9ad4dd7af5eb,0x2317eb1bbd56ee4d5002b945562a3c3c3d090c7c9d0b07a1e63857e147e6bc25736ff63b97772c9f27370cdc34012843cccc8620ef39bee1f6fa1e7ef3f681b,0x5992a295644bdff5bfeb7564a3c3c3d09fb0c7c9d0b07a1e63857e147e6bc257e41fb1ff7b8f64f93ddfa321cfd5ee7fe6f5f5faff57e643f7d7eb1bf57e643f,0x31389ebfdaf3b627621644f15f15d9dfd7da278a27257b37d90dfdfc2346be7cf86be1b9999ff310ed0ed4d53733301be6037b0b05354dba07d83ecd6ab6a5cc,0x35df577cf94eb9e94ebebafaebced89f9d134f4714ecc9b6b474ed7d5f15e429c8fc9ae464c8fc4db22beaf8ab9b41653ae5389e15ebae6ebc4e26814e267b04,0x4036066415c64319deef77a3cde31e6fcff3f17e76c3196d18f4cc82c05a76c3afe777b1c439bc5ff3f1cc831195f16ceb0f18787925bd653d6c9aefbe7ebbe])) (by decide +kernel)) (f7 n45d7_15 (Y n45h 398 1024 [0x19153333332d353333070a3666666609825b58dac842106420c9adb3366cb266ccd99b339cce72c964c213384f933366519465194651946669333666ccd999cd9,0x8a935a4d6432642db64286d266d6a6c99ab34d590b485a9ce67269b4b2d39433e353365ab4da6d6b5ad369b526d35a9b69b4e582a649964d7c996daccb274a,0x2d355b5db484210c36abc269169a4646916aa45a691421a4548f1b5b7cd2b4a6319a5334a7a153666c8a154a9606d66b2eeee1868ca322850a6d6050a142b232,0x19f266ccd99b33666ccd9a4cac4d9b33666ccf19b311b625222722448911911ea22328cc4894b100dacc4977776db46519891038912271c34d4885a43469a4788,0x2d061861f1e3fc64ded7fb5c7887c43fa487ec07f12624b5311a8818733bae187c67e67fcad7cf2b5f050a142bcaccd9b33666ccd99b35f26b59acd66b359f3c,0x1ab8e1a6217beaaa830d0f84433ffe87ffc27fa2c607207e5aa0ed6b5adc4340680c30e739861f87ed87645916b07124cd499a0e4c195c3421b41f196d0e43683,0xa280d0840712afabc185394fd2714afa8af57d5c64af54d5555555354ce7f39ffd557a73e7fc61d4a328cfd557a328ccceaaa73f33f549aa694aa9a0c391afff,0xd41b41c8686b10ea0fc30f88680d01861861ce69c0c3f9861fb6da280d08861c87103ba58c30fca061d41b41c262a0d08d3187e0680d1c430d8c6061fb036db,0x50d30358c3a07506d49830da0c3a8618680d01d6b6c686a187f50db6d140680e2499a58da0c30c30ea0da91a69a43486bffda6bea6bff8e1a42286981ac61d03,0x8740ea0da0d630f1c0d087e84710d01a0340680e730d3818730fe4420e61861fb6da280d08a03407124cd2c6d2101861d41b52348690d7fb5fed71c210d22a,0x1422187124cd2c6d06186187506d48d21a435fed7b557b5c70d211434c0d630e81d41b4b1861b4842068680d01861d2e5a662a187f21906db68a0342101c40d63,0xd5fed5557d5eebbe8a91532a58ea428407506d0618a6a91522a14c26610d557baeb48a9084549c0d630e81d41b41b4187c4340680c30e734e061f87edb68a03,0x19cfccfd4b1d54aab556aaaa0ea0fd8a938a554a5555549cad48a91555555556b5a8368de62aa9ddd75145484e5556d6556ca557d5e1861d41b418612a4548aaa,0x3544abeaf4203a83f09522a455555fed5557d5eebad22a4211532afabe9e794faaafabc9f2a9aaaaaaaa6a9f29f3f3feaabe7f3fa52519467eaabd194667caaa,0xa72b555b317389c774e3bd5f57d5507507f5784a91522aaaaff683abeaf75df4548abea654b1d544203a83895442bd48a91555515f46d6aabea975d69152108,0x6519faaaf4430e66618739f99faab556a9caa714a52aaa8ae9caabce56ae72aaaaaaae72a4e56aef5abbd6aa9dd38ef54e56bce272a9caa72aab6e24e271389c,0x651e80d01ce7f358fffffe4429861cff8ce514228f42284501a11342268f44a2afabc390d0d621d41f87c648c0721d41d418618739fce7ff555f30c3fe30ea51,0x258711140684430cb6db0fc4068a06186db5861d2b0c3a836830c30fabd61d41a11599075e98ea1865a30c3888a0342118e7ac7e1ac61e381a10fd1c67671128,0x1183a8635430eb5c9256d0d11a89bae1874891030e244ac4ab6d8684061b6d61874ac30ea0da0c30c30c8c56187cd1561875068430eb420eb231f1a1865e630c3,0x10d140c30db6b0c3a56187506d061861a108875a20034430c32c34430c34514068422b6a4683a524a074ac3683683d8d61d2b0d086d061861d2b92b256d0c3354,0xd61874ac30ea0dabaac30c30da0c3a875d6d8d0d430cba861c44501a38e1a421aadaeda0c391086187506d56a4d17d485b4d1753598d0b5ba1348450db61f88,0x14501a2b423561d283503a561a10d087b1ac3a561a10d0861861d2b2eb4ad09631742c3f032f31861975968d68968965eeb861d0b4430cb2cb2cb6db0d080c36d,0x875a06d430cb461871114068421b6c342030db6b0c3a56187506d0684061cc35861f57ac30d0868508ad883ae610fe3430c0065e630f31861865871114068,0x1f8d0c32c32c3888a034221f1c3484355b5db41872210c30ea0daab5591a3aed5475da6aad211436d8684061b6d61874ac30ea0da0c340dac30c30da422b72,0x6bd2a569e57ca52b5ad694a1c270d6a709c3497f3cad0e16b88e1db08e1a9c35384e1384e1386a70d5b6c342030db6b0c3a56187506d06186d061d7041d6fd7,0x1691aaa45a4548421d76a422aaa7aab0c343387506d0618d54f186b55545d45d43228a914f3ca52b4f2be5295ad6b4f3ca4065fd7387faffd7386a709c35384e1,0x6aab6349cbad27a175795176c76c755475cba9752e72d19cb668aaaa85a35545a25a25965965baed5e22a452aaaa9eaaeaa908ba9c3a83386022a91aa7451aaa,0x87ba9175968d68d5516886196596596ebb52115553d55a1094d387506708d54e94cd5551751750cd22a42115528352aa4f54f54f5555553ec694a4e35550db1,0x861ece168d9c42367115a3b42284508a0341682d1c498c6a830eaaa7aab0c30c30c8c561f3e558750686b922c32301974c156591858d686aa8bcc61865964603,0x3c78f68508435f7dd61a1018730d61f57ac3421a1ae88b46ce20beaf5f730f75a12f1c2f31e63]) (by decide +kernel))))))
  have e7 : 1009 = n45d7.length:=by decide +kernel
  have f8:=S n45cfg (nx:=n45x7) q7 e7 rfl
  have q8 : L n45T 8 n45d8:=(A (A (f8 n45d8_0 (Y n45h 398 2048 [0xcfddf38bcd9b35d3225d37a6f4f4f5276de6d9e9d366ba285757e3624648857719af56498f9c5cc89771f1f6ef3bc2b85749b1c7d4a79c5fbb9c5fbcea779d4e,0xf0a766eafd366b7c66bd59e3c28572315d8ae15cdf37d22b92694f0aeee15de753bcea73b3bb3cfdf7398f231c4e994274519029e4d8ee71a61d7645499329,0x1e32da59296e78b7e36b1c68da5c2e3e3746ebefbadbadbadb7666dd991d73dc3dd7986c996297666db9afbbe1f87e153479ad8ae9e9ea56dbcdb5d3853b3757,0x19e3c6b092127b1f63ec7c5be335c8f58f23c8edb733332f69c6be2dbeb6f1ae8d9b32084c6dff4138b75e2df1e32698a66b73678b781c78846c236db6db73c5b,0x3d337c42131b7509c5b34a43cd6e68fd5dbc0e9a4e1be1be99b6fa66db09d336a948236a4c85363f4cdf8dac74d46d59974de3746eb09755b75b75b629b09c6b,0x16eb6d61ace983a60e98e99b15c60572475257c055c2043325c2c0a6ccd13612b924af831e4638873305c0edb638e65c8708f69d356dadbeb6f4d5d1b142b858,0x337a6f719b33678f53baf57ba77f5fb6bc6dcbf6931f0afdb5e3645fb6bd366cf1e3d5af75eaf57abd59af2e42ad67a5fbbabcb30abe753bce58ad3abe24e161,0x5ed1ed1ed1f5ebd7af68f5ed3ca794f29e53c7da3a62f28e2cbca78fb47afb4e577df2b95df7ca32e428ce90a3385caaf2a6bdf2a6b359ad66a2a7beefa6f4de,0x19b35e3dc7c7b09c13b8f71ee33c7a32171e33d1189c5f8f771ee3de72c71a746b2e3e753b011e023af1af1af1af100640801a12008c02300670aa00d01717b4,0x2690821a0231e2633c7b3190921245719e3c67bbaebaef8274de9bd37a6cf1ee3365ed38f7c79f5b78f74e34641098fbfa09c7960571e3c78dc11b42e3c78f4d,0x79ed0d1176dbcfadb20774e9b378142babf1b5235042bb8c931f5678f38b9912ee3e3ef8ee38570ae9903a5b94f38bf7738bf79d4ef3a9c63df610c7becc420a,0x3c71e278f1c678f3858e34e2a2171f38a71358a789e3c49c77c063bec30660b8146ac8d5170684831320773c484e0549a929efbbe9bc1912e7179b366f4de9e9,0x678c924c7c131cff5c42719e32f69c64e3c3eb6f1929c131931f02b8f1e0db171e3c131931cbdb324f13fb78fdb3fb6666666f0678a66cf1e040e3271c71c71,0x11eb1cc990e6a4a68f56e6b669c877b303b6f661b1c7a8fc6b5ad5bab7e3746fc6e8db6db6df1ab75e2dcbd5b1eadc9c49c3db248f69992e2f1a6bc8d7171c5ed,0x2ed1df1da3aebaebb576ae84abb508ecbd5dad5daeb5ae8dd6bab74ac98db32a55ab7fd55badbaccd13629b5815c78b75af8d6b5d78d78d6b5ad78b62b8f1ac7,0xbb3931931bb3d6b399b209576ae8a0811d742567095ace4c64c61098c2131bbfd71095095093d6b3cd095766ba6b0820475d09f660cb17d98355c256a12b51bc,0x2db62ab1c7ae68fd5db9ad9ad21c73284eba6ac8d510edb638e67487348580b0378dd1bf1ba36eb6eb6db6db657586ea5115db9ae429b1d61ba3b59eaed27767,0x2176e55c96fd596fd4ef3bcea734cdfa8db6d6dadd2b76776b1429d6eb6ebe9ba66fa66c53ab02856056f4035eaba99f22636eadf13604594594eba6bc8d710a,0xf79de753a0e37e7417412d65acae941eaf5c9ba2eeb05d741814b28eafdbae8e472391c8e41b92edd747178bc5e2f178bc5e2f76ebf734dd4adbf36d74e6eddd,0x19e4ba5366e5e7677679fbee763aeb2b3cd7b9d8ebb359aca2bd5472391c8e4722bd5474fddf339de6733a7a7ba5fbabd49dbf567a7376eec18df82ec6fd56f34,0x1b775add692d594b62954ab32df60ecddad0b58a59984ccc9733e52fcc9ef29e64d8ee67b3aeda30ccce1ce9471a27bad6eae59594ac2967e67db0c36ffe65b37,0x6c3c2c52a94dd4c9599646365a259bfbfbda10b0f66f69e7b376f62d98cb3196630c711ca2b37896632c52fbdad6b1ed29ed6363bb5ad676d3665b0e7591c68,0x11d871cb2aec3885029c822b2218f21472ca20f10a58910e190a392511851ca394a529585617e1885f8627c2397e11caddb9585617e1885f86214b34b34a5b37,0x19e736279c645c129410034f3d9d76ddcf339eb29f0e74e8e344fdd6b7573cf594a8e13942e59e758653d676c30db041a16cde7e7a9ed42f1c2228e538c439c52,0x1e674f4f766c71b1df3bcef17c5f71f1c9e427da6c773ede7dbd4edb79b7ba74d9ae8a61b92e60c4c15d39af5661d73ed39e5d4e3638d8ea74e54c4f39c229ca5,0x1f8d8421ccc832228339a75af37639797ec703a450e6b37873282859bf373bdbac1bbec63864c74e893ac39c4349b1dcb1d764549d029efbbe7db35935d39e5cc,0xbb6e423bad6eb4966af6b581b735996fb356e2d69dac71099083119d3284c2452314750a1081d22632108427efb9cf515a0eb77616998c30e423bad6ef8dbaba,0x12e73ac533cccc9c0009d1b3abcee54988e79cd67ac8953d27c9fc9a4f331d729a4e6f0a768853d27b37632d36b0d3075498cf7b5ad6b5a7b776b5a163dc56,0xcfcee4a7b52be38a4c9ced14ec64f3ca393b2525cf3c9725cc9ce293b853333006009ceb94b25933334cccd33334cccd33cf3ce8e7473a0d360d83b05339db2,0x4c814f2774a72e719179e593ce3cf3f7d801a79ecebb684e8e7ee7363a7471a27e3c65d3db8ed3f52b9eea79eea79e95cf3ce8ebae79cf59c69c69c313d2bb37,0x6cebb63a45e0fa0c8971e92472391c8e4720e7971e82474fddf37f7b03c0f7f7f77775badcddbdadd6eb75bbbbb9efbb7e9e79e79d1a39c79e74a60d89cd89e7,0x13c256975bbb3684ccc973283627b8e51de59c9f99b1cd29ee39b74cb25928cb2593f33f0fb379e9c65366ffd3333feed9db03d833fbd9d6eed8eb94fe79cbbf,0x1adad69b4dad66f336b5a4f014f6b1b1ddad6b42c7c0aceda4b9941b16ee3b23ad6b5add6eb5ad369b5ac0da6d36ff3ab5acd5b8b59909999849e229e64d8ee67,0x19e7ae79d95d73fcf3f4fb379faea7b53fa6799ffecde66d63be53dac6c776b5ad6b42c7c4addd25cca0d8b771d91d6b5addd6eb75ad69b4dad69b4b79eb37fe,0x369b4ccdaddd25a391d336b5ad6eb7775ad69b4dad69b4ae5ad66f3cde7ad369b5993cf3cf3334f3d9d76d09d1cf33cf3cca0d89fb8e747796727f99b75ba66b,0x2dfacdf9b82f6b5996659bd9bdad3cf6b59bcf6eedf0daced98c632d2cb0a468e473196b5ad6eb75ad692ca396b581b737c36b5996fb356e2d6b37b4da7b5ad6,0xcf3c39a7afabd73cf4aecde7ea0653da95f4ee29eb38d38d386279e7b59bd9bcf6eedf0dad66f6b5bb98c632d2cb0a468e473196b5addd6eb75ad66f66f6b37,0x1eb32ccb0766ed69e79e79e0718a71e79e79ce615a775bbb3dbb9e7362793e453cf39f829c641b13f71ce8e191784f38f3cf638253f71cf6e80d5bd4f3cf4ae7,0x1285cac84eb55d76c30db041b1b1ddac7b0a7b7c362da6d8b69e72d9bd8bdcc632d69630c911f92e3b2391872dcc658a5b5badddd6b59bdab29616b59b979bb7,0xf16b4fdf73d9d76c7209852b264ec91f32842130932647e891c8e3a047d8812941e38c36eb1e623ca5cc64618c35dd5d5652d1c2a36566e5ea96cdce0173f60c,0x36eb5ad6b59bcfd6a57cdb6b5ad6aed3da7b4f69ed3dad6b4f676d6b5a7b411da765a5969e741b16ee3b2398cb5ad6b75bad6b4f6aed66db5ac0da7b4f6fb356,0x164b266666506cca0d9363bacd7b36267363d30dd14d04263d4ce6b35963678ccbccbcf1941a79ca7bad6b5ad6b77ddad3cfdda7bb4f3a0d8b771d91ddac7dd6e,0x95bbb3bc9bbaddbbaebaebad3376eedefb61b1df66c1c7263b4fa13b586c4cc6c3259274ca4f994f66c49b1dc9725c9725cc9b12966267b9ee506cd9361e729,0x27d0aa1b3b7295bc0a58546509d3f6553ae94aed452bb51d1274fb954e9472cede694b34adca5294a5698ad315a6a8ad33b3bb3bbc6ddbba59a56eec1bb72b7,0x2b1a163471cd93a8f4121886211c68471a25128f163ba45d2c7e2273a8aecdd7455a2615d1c51e23c47144e6a8acfb08e33d0482ce59ca39676ff094ed14f50d,0x80a91a3dd7456d23f248d15148baa2a59d74719e92454b1d4c45d6358d173924ca8fb954c41b13c6894548a912893b848bca59858e595552750a4fb14f1bed9,0x1ecfc14e72c8e51547ecaa467788b471a0b3ba53f66c7739d52aaa2d1967e88b471a11c689d1da38c0000151e9240040041682d144788f11445276d436cf4400,0x405badefd647c02dc02dd63f85dc03b80752cf79eda9c02cdfa6d8437a1647c02d0e016af00b4fa9dc7e00ef3962803a94ee3717eea422aaa7aa719081a7363b,0x199ee1ee6b8393084942e59904115d28e344f714bd62fd2de5d84cb7e747b7761fbec7b231ecf479363b9b4b2d591e50f79ea391c8e4723906c722e8ea5bad4e,0x1ffe2efd4b86af767d1fc0affe3a93fffe19a1e50b97fed6e99bf0e3307edb0a5f5885ff7d7bebcc83320c97326fa37d4ccccf3753fbaefa33f33eed553b328eb,0xc334118f9bd18f994aff7463f46309e8c613d49133d88c7e988918fdbfb7f9e777d99bbadfffedfe8c76fff08820bc204ffff633d8c42853ffad8baffff75dff,0x211049055c27304beb84f0ab8440e413d80ccc04ccbebb39bd8cf620020abb02ae11011026f40640cdeddbb7fb63f5cff0ab84f40c413d9ecf463463f463463f,0x333a33d2b9e77a9e7ae79d1c27285cb3ce08346e70fc0e76d61114b3d0b3b79dd7a9e7a15d3fa57d7e6beba012e63fe409bd02103379fe2e6f40a57d7f04c157,0x3f1b5e687373733232e6e6e69f357b1f3734bf1e6e69f3439994973734fcd3ce7f4a7bebcf3cf505abce0cf38d5971a79fdd77dc0727f9ebfc5d9ead55ea9dd,0x33e7bc3e09534f9c80f012257bc5268a4254e7f8bf9b9be73e6e6e6e6e6fe6fe359cd146739ce7e6aceb9fcceb7779bffd75f99daaa7651466bf1bcdcd755e6,0x1ff9e7f2e4b9f9cce7fe79fd19467e7333f99ccce7e79fc134e09a76356c4f8cce8348b9d0594cf3467a895f808c4a1284af7404e5884a1284af9895fa13504a,0x19d8d9f8bb3d5aabd53ba848a679e68cf3d2b9cfaf3feca9e7a57f3ce8d1cf5ba12ae79ded9e834f3f834f3ce71e710279cff97ce830a7f6aed5fc4af12be7f3,0x2fa89b336685536cd3399b54d96cd571f8d9aa9b51a1b35b355e553fcff3dd5d4e09a79fd6c4f3f9dabcf3cfc67941c539738d39e519e7398dffeebbfcd3826,0x3536699cce5194651aaa9465199cccce65d6c54b625eaaaaaaad55ea0b98aa6754e6ac26e32fc4bc6ccd99b354fadad99b37954bb66a9f4941b33666cd53f42,0x5bbb3e8cfccfbb554ecca31e65ebb99b3a9873496481166664574a0ae89ee297a1d2dcaec9922cb7e76a654c9781c81c974004ca908154c9ce6739b63b636366,0x3ffeebb3333fdd7fff37a152fffff76aa9d75d960418ff903bffff95450ff96c40ffdacbc37bd1c68feeb5ba0e7ff3734cf34ccc973333cd3333cdd4e844be5d,0xcf3cf333cf3ccccf3fbaeff34e09a7f9e7f8bb3d5aabd53bb33d2b9e76d9e7ae79d1c27ae6a9573cf33d3a747889fba79ea74ede775b679e9cefb7ffb7fda4b,0xce3cf3cfeebbcd3fdd7a31ffbaeffdbfedfffffe101354ed4efffca3ec62351cff7a93fffe1cdff3f081ffa025ff6b0ae3da2bb5fc32d6f04d38269e799e67,0x79a79eb3b579e79febf3ce860a71aae33bbaabcf53a3556c4f3ca33cb8d4ae79dea79eb9e78734f5d022ae79e95cede7768294f3d2b75ed9e834f3f834f3cc42,0x78d6a76a7673465194519ceb5aebaebdd5575ebaaebd1a2aaebbf60bae50b9575e008356d75c3970d75db994abaf3cf3cf3f320129f9a79e79d0517ceeb7767f,0x3f3cf571f7570fd4efffca3ec652bff7d9ffffeebfd1a3ffa5e40ffdad4e3daf1afe196b7cf5acf6c7fcceb77575fd0297df5d75fffe73079975c1e6e6e6fe6f,0x19f99f99ccce69392d86358dab1bf4009e98d6358dfa60541898d6358df9b1bea137163658df7878b1b2c6fce58df9cb1beefceebaefffcffcc09bffedff6fff,0x2df99bbb3a49bb76eebaddd766293775bb775dbeedf5b15aad84085eed42c4edf5b0254d8d637d8df637e7f3f2f8cad82e7e4bf2e4b9f9cce7d19467e51f4651,0xbaddbf33baebf354594ea192a9d75d75da9da9da8b29d42e553b3fdf4ef3b775d6fcd7d777e677777777750815551653ade775bceebf5bb775d6eeb7760df99d,0x7d8f62a7dbaf63d8f2aafb1555922bfb1ec7b1556b2ab65ec7b1ec5559ce3ec553f63e73ec5539f62a7677679f9afaf3b74636e830a77742c5f7d4fcdcdcceb7,0x973188b015002cebd557d5f5babaaa072fa90b955f57195b154d5555555354ce7f39fdb1db1ffb157b1f3f9ff187528ca33f555e8ca3333aaa9cfccfd662f3d8,0x4ba965ad8aaa42645ce5a33a35545a25a25965965d7b2a1d7abcab8fc3af552a7b43af39d7a9f5b4ebcf4aaa75eac04675ceb9d7aabe956e23ae75cebd4201d7,0xd29eb149cf9fc7e4e69f399bf3667fc498c6aaaaaaaa7aa71aaa869d6c5d5d21829d0492082a90c9540990791752d8a8b41c5396b62b3db1db1db19d7a8eb975,0x3f47af69e8f03e8f69f37b4fc731fffeff3f9f96f65e973f25f9725cfce673e8ca33f28fa328cfccfcce6672f68f68f7d06bd9bda7fbfb7f6ffb2be139fd670f,0x308311a34687491c202918a43c508410e14213a347382eba0f3020f3420e95ea436550a745410e172bbef94d3418c98567908ee451eaf02dd1766882df9da7bd,0x50cdaa6a1855e5536a9b579558106c5f48809de674173a42e74850b9d4e0bd02082082082ebaed553a8a0818020c80b57041b5bf981fe1a6b806d6e67764082c,0x51a347a351a343554860850c2108410d55218214308421044250148ea142aaaaaaaa821a8521a8515ea142aa80a878861536a1f2a69a1542086686154ba18550,0x1a90d4850c10c14a5290c2a821]) (by decide +kernel)) (A (f8 n45d8_1 (Y n45h 398 2048 [0x18410e1420884854210473a346f48d1194e0bae830e68028b48144a5cd080a7455457a91313b0438463df662d343ffe15fe423b9147a7c0b783b1d8a1f102df9d,0xcd8106c8d1510a4229082ebadd0c27051820820820828888145840bb554ebae83d8218698106d6f6e0ff211dd6b734c083fecd0f468d1a24247080a462913923,0xbb67fd7a76d8106c18d15902ebadd1ce082f4f4082082082082ebb78d4378d4350a05d2b8353a0a1f280286f1a0c80bdb3a48106d6f6e0fcf22041e1a6b806d6,0x6873faf5fd7afebb5da8a8bfbfdfeff7fa874bfa890bfba36873faf5438f4f5576d5e9e9da035e9daf4f5fd9bd55db57a635dbc68725ddb2f439c5db2fcbfb3,0x143ec5530090cea9a12bd4ed7a76bd3d7f5ebfae30e30e30f4ed7afea3468d1013b5da8acbfaf4f5fd2bbd50e3d15e870aeed76d0e7f6872873fa577aa1cd1a57,0x95f4695c5321aaa429c4285382850a4e0a64e0a6435548538850a713857aaa4524574e21e24e2272f10dd557487cab034af515cae878d5e55e55c6a9a1ad55,0x6a861fa04146c50fd0286a0d41aca55c0417e820942e50410600aebb6186d82529c02a90d4850a710a714a529095ea2ba1a8ae572bd429aaaaaaaa435212b8a6,0x17680b775b41a3addbbb06e0b7757171b82ddd5c05bbb505bbb477c77c768ecbc2066bb3416ee835067e604addd2821704a504106b506a0f3020835aa1a9da9d,0x10676e1705d6eeb7051914f546e559f98175bba0f3020f3546549d472553aebaebb53b53b52312751c154ecf7575382eba0f3020f343f55aa352751995552342,0xd66323ec846d723aec88d1a3afabd68f0918e3d1dad5e552eef2abffdf70314663e635fe3c628e3418f4452e31466898f4fa4a18bb1dca1f9494e75d05d041e6,0x5d1e4d2572495c9223aeb911d949591daaa75d76d6efb9010431e1893d786f488e3449dd6b736c9277fdfa331311cc6a3d519898d6a62623d400f2ed700d7014,0x175bd2b92410d924ae4911d75c8ebb249249aaa48ef9254ec88e887924d25ad2492020bdbef6c9f75249c7891a1b1b527136b4f76eed206241c312492492691d,0x20cd41840a584a2bd5472391c8e4722bd547178bc5e2f4cbd32f178bdd2fdd5ea575ead74e5c05bf370573a732c2134ef3bcea7461af49692d23db2377b6491d,0xf2391c8e47227d347178bc5e2f178bc5e2f74fba7cf693af6573eb6ceba77bfb7e6ffefd1842f32c21f87293ef3b8fc9f53a73eac1ec12d65aca0941ad735eeb,0x12f178bc5eedd7eef879ed3deb10de7d6df7ae9d08582fee59fae72e7fbf61ca7bf79dc7e7bf53be1f7eaffbf2d65aca097e75fcfbfffff89a262961e8e3dbae8,0x3cdbdd3856946e4b85695d374d9adce6bd599f0a15d4e15c2ba9d5dbbb16b2d6504b6eaf5fa422efedff6814be8eafdbae8e472391c8e474ddbae8e2f178bc5e,0x10572dcb377daccdf6de94de94de949109669ee1ee730d948a53a536dcf7ddf4de9bc2a6cd9ad8ae9e9eec57770f7c5f17cdf37dc62a52590a15dc2b85753b6d,0x1f2bf2695a34734ad1d68eba569189239032083986a1cc350836b0287ceab07b04104129418380f211dc52f35706406c0836b5bc1aff0d35c73030b0362e0f401,0x1aeb92e4b92ebae652214a492991e47946007015a39947328e651cca39475a3aebaebad06a3468e6b465d68e6b463d68d3aeaf5a34ebabd60005739ad7599d749,0x651d6083dc3d82082082528320c97328140f71828e06d604a90c81e8025e997b41901b020dad6f067e1606c5c1e8020fbdbb869ae241ad3aad3a48c52920a53a,0x335f7dd7325816092092610208320c996249e48e47245249c45e2f53cc3196750720e4f75753c3e0ddde6eec2c5ffbdd77d8cfad7ddaaa76ceace8106641041,0x7b92e4b92e4b99ee19533133dcf73fd9fecb3cc4ffb3febd4ccccca0d9941b3dc3dd66bdf70cd0e2fe9ba29a465fd4845339ff67359acce78ccbccbcf197a7a,0x144a251e2c7748ba58fc455e243bae8ac648775d13987c51e23c47144e6a8accd0572ba3b87befb85ebbeffb837fb837fa8d1a348e52930a7fb38367bee19ee1,0x868cbaa2a5eeba11a3422eb1ac684358c34e06843428ee19e344a251280d01a49245e54cc2c728652714a7030e450a988888888888827989c4986574238d08e3,0x10d0a4a22d1c682d1d7df70f75a12d27916708619684684234568ed11111108c044001a341682d144788f11443da1c35b6a1f5b4e1ae88468775d08d0eeba0000,0x3d01fa03f0f0e84f4a502ee87743a9dbde7bdd3a03b7e6e3fbf407874d1e1d09af4267d4ee3f21de72c521d4a70a15da14210d7df7586840619c358670d61a1,0x16de85a9d0b37e9b6f7e85a1d36cdfa16af42d3ea779de753a10e1fbec71fbec71e03c1e8f3dc3dcd66b3091e50f79ea391c8e4723902b9174753beee9c39c12,0x685996696697dca8eddda1df7085a108591a394a85dcda59684c2502b91a391c8e4723902b92a923ac8fa16e85badefd0b75a1d64a45d0b772532150e8743a96,0x193edff689a262ccbe1f16d2b106dd9b0ecd94ad8736e61b6592d65b16c5294a592f9661966dbda7bd7b28afadbef5d0befef60bfb967eff8729eedf85e3f3ddb,0x3f33e5f16db84b6fdb2db6db6db9f194b053e32dce66db092a4e736df5b673a36c20be1d37fd7cdbacdb9cfe7335b9b336d891719b75da4b16b2d6504b69d7f3,0xce2689a4b2e6514662689be2689bd9217ffc4df089be269f89a7e626f84fbc8289a2689abf75eddd3756c537f39fce7fffffd8fb1f639b73f46519f947d16db9,0xdd49ff6ffb03fff5e3da976bf865adef34bff31fe63fcc798fe798fffffcbec7398cb9f92fffb1cce7d19467e51ff99f951899518989a2689a2689be2689a26f,0xe04f8cd7805d78135cd1adcb97895ee74be7f59d739fbed273e7bc3e4e69f3901e0267ef4cb0275ffffff83ffe110ffb195fd7ffc1297ffdb0c36e4a5fab57ff,0xb1b315f7932659799610999669669665e3f261cd2e1c9b30fc2fa3affffff31e63cc73ae7ff25f975d73f399cffca3e8d75cfce667f33999cfd781f5d75d73,0xf19b7428ec81c614728e542564c799ce592c9828c426584964b2592c94a52ccb259c8edc21b70cb86c0d086194a1ccc39c873e3250df263ccafadb31fc2beb2,0x19828c426584964b2592c94a52964b28f16db8516d16d16db295b99b7396e7c661b15263ccafadb31e8586a4cc262ff4c996b32c21332cd2cd2ccb872936e65e3,0x97fc1fff92ffcbfe599afeebca504a5fffff6c30db9f956418ff903bffb7fd81fffc4c77a38d1fdd6b77bf7cfcb36cbffdf8a3b2e9851ca3960564c799ce592c,0xc4d134cb3f0f8b6dc21b61b61b6d94ad8736e61b6592d6592f94a52964be598659b7380a93ae657d6d9d742e263e65febe65accb39ff1f19b732cd2cd2cca5,0x1294a504bffffffffe0fff84421b61b7fe592fb194208bebfe84949ffcde5ff7b15bffd31207fff131c7b54e09afe196b7d7f75e5acb59412fcebf9cfffffe26,0x12cfc36c36c3e2de006db652b61cdb986d964be592d65294a592f9661966dd082f9968697ccafb813aeb32ce7f380a936fc29437c9b742cca00a00b32d7f75e5,0x2504be52ffffffff83ffe11086d86dff964bec650d29ffe921461bffefffeddd2cfca0fffff4efd54e4aaf759ecffaf03ca097cb596bffff9d7f39fc4d1344d3,0x199610fc3949b7e178fc9b742ccb34b34b32d7f5fff2c4c5fffffffffafff84a86d86dff964bec6567ffbaaffd0b2fff75dfafffd5dfaa5eaf759ecfafeebca5,0x1fbaf2d65aca097e75fce7fffff1344d134cb0f0f8b7801b61b61b6d94ad8736e61b6592d6592f94a52964be598659b6f693af6515f5b675d0befedcadffdcb5,0x62689a659f87c5b6e10db0db0db6ca56c39b730db2c96b2c97ca5294b25f2cc32cdb7b813ae8497ccb490be65ba99673f7de336e657878cdb9966599665996b,0xcfc97e5c973f399cfa328cfca3e8ca33f33f33999ce0604e7428bd8dfa4a5f3face739fbef19ccfde1e3399fce67f399fd7f75e5acb59412fcebf9cfffffe26,0x4a56c39b730db2c96b2c97ca5294b25f2cc32cdb9d659d65a625e5f995ed6659cfe6d966d94b32cca56e1fafbd56af5ef5837f0273ffff7a9ce739f97c65b84b,0x4a52964be598659b650df275ccaf0e534ebf0b4e0be65a725f32cbccb39fe1ce336e6599665996bfaf96b2d6504bf3afe73fffff89a268983e2dd436c36c36db,0x33f03ab85fec07590be61d661e1ce330e73f9ccc39ccc3afe073cb596b2825f9d7f39fffffc4d1344d32cfc3e2db7086d86d86db652b61cdb986d964b5964be5,0x21a3465c9b22c00600bdd70ebf75e1dd0750d087e1f196e10e4390fc30c30e73f9cfffffcaf39cc39ff19ca328cfca3e8861cccc30e73f33e50df273986fb753,0x1ad684ba9798f31e63a868cb2db8430d2d1175968d68968968861965965975cca896c83f03e3f1b843a06f69815b686fadadc35d03ae2484eb875e490a5620eb5,0x1f41af66f69fefedfdbffbfc213facf657d29eb149cf9fc7e4e69f399bf3667fc78f14218686b4375586186187fd7ac3febd61a10d0a5722c36e10cbc0acb6e1,0x5bfc21eb149cf9fc7e4e69f399bf3667f4f7bf47af69f07efd1ed3e6f69fffff087ce1e5bd97a5cfc97e5c973f399cfa328cfca3e8ca33f33f33999cbda3da3d,0xc1fbf07ebf7e73f9cfd18ffffdfe1387ce70f2f8ce0173f25f9725cfce673e8ca33f28fa328cfccfcce6672f6939ecaf7d6d9ce9fefedfdbffbfae42709fd673,0x10cb1d36b0ac35ac20ac256eb0825585612a9a2584ab0b65585b294a52ac35ac255842f595471182172ac4a176ca176ca5294ab095612beac2172951fbd7a3823,0x5956326bcc44ba19dc8a3d5e67ba259a2c5ce2d60ce0ac35c91d495827f4a79d309021ac2dac21b61b61b61c74dc660db2c85aca708a72a60204ab12a5f22c66,0xb132e9ba66e8dac562c8318990876318c626328318c32e499498c633ca5f632b924afdecc629d2632cc296052b71983607d336cffaf299ddd76c6318d33272c,0x1e99b8ea46fa6e1be9b86db6db6e3374c1145928a2e98537d333a66d83953a691b5b7d6de9a4a3628570b1d3373f874dd7e6dafa264d6e6b3a66d629d336b85b,0x15809e9c4827b21f067bf54013f64e24e23a6e46d6052d30b4c2d31d3362b84ce5b1f8ea4fe02affe9a4b85814da6a26fd9249b1e0e193189a0b8636d8af633e4,0x1f58089c8827b24358b1f3884c626d2ff4c64c626c2f626b2bf4c5808b0ac60b15860fdf52a10ccddfafdf0b85d62120b1090632180b1f4de521bf087cfffe26f,0x3809ecab9f895f5f9fbed13c104f3f426f13e104a7b7b2600f00ceafef69815e07bce2c050255d3d63f21bf80b1f4e04b1ff3fc5fe9b8bd62b013016213c204f,0x29e8abff0813d1d7584f4ce4113e904ff38a4c62772f65758fe99098c4ec5ec4e8457627520981f5e0607d6b0d75ac35c7581818012bc0d8d7803d780cad1a3f,0x4507f0f4d10a1be7c23b695f5b7e11fc2c21669be12cd8d98b2ec997e12cd2cd2eeb978fcf8439a5c3937e10fc2faafeabfaae9ecab47fe7fcbfd3c97e023f,0xda331472c661d4a5290fc258593a10ec8cd26659001318a0cac9aca0550845614728e5f86c5f86c5294bf095855044c1e3a0e3a930760dab065286c8cc1aa72,0x3274cdc7523766f8b3652b713a66d541446fe1e9a24342a7c323695f5b7e19285842cd37c259b3098b564cbf096696697e12e1ca7c2da2e5e345fe16e851ed26,0xf7a170a3fa22177fcd1fe9f7fbf963e17ffbf164b4968e8b2156079398843e12c2c9d487923a91960abb18a18acb102a8722b0b21472fc362fc36294a52b0ac,0x11fffffd36143ffc22892ff555d8cf2ff95411046319815ffc7527fd918ffffdedefd87942e5ff297a66fc38cc1fb6cf894463fe46f7fffed37cfffe2d97fff1,0x12b0be5f85a2fc3c49692d0f704bee58594297dbfdedc5b8b7c3ef6f790bef215a6f72f97cbefc17df82fb966966fb94b0b4d2f1fbfbd8a97c94417fb37fa762,0x1ae85f7f7b05fdcbc7fdcb5ff72f1f4deedfc259a59a5f72a6022c8551a43a7721fd47149e9b4a0551e45f68cc170a449ae1a29786934170a409ae0b2147294a5,0x83ee5f7b2782afe3a93ec157fff7b2c0a285cbe1f4cdc741b766c3b3652b61f4cdaaa20db2c85acbf0d8bef6294a52b0be5f8432fc2dcdf2a7bd7ee57d6df7,0xa31fffc2defd87942e5ff29422a22ff0fa6f6e33786db3d9e5617d8c9c2409bfe7111263fffc2ffcde5ff7f2ae7ff19ff5c25ffcfa3f5da4b05cb59562b5294a,0x6ccb7d93315adef6b28326aca18b8f792def25a7497b83efeb965cf7fb42cb965c5cf7b5bdf8b7bf16b5ad60ba952ff66ffffb7fbdbfca172fe057ff1d49ff6,0x530903202a5886713c9063f52e527a6e219cf53040ffbc96f792d0f706dee0c2c8c68c7ed1992e152135c35c35c349a4b85464d716f7e3df8b5a4b063b03619c,0xe057ff1d49ff6463ffff7b7bf61e56e5ffffb7fbdbfca172f94a1153107d37b719bc36ffd9e5617d9ec656bff7575fffe17f9fffae797dfcb509ff2e13fd9ecf,0xc919a4d2571d4922c35c8718a79d4694958e3d63ac4751052466930eb122c35ac35beac31d575a8e42458550156a54ab58d6b125719a4ac7ac7ad62b1ff66ff,0x7cf76e85f84a00a00bee5586b9e3a9eb58561ae752ab6f3d6b0d72475257220129e752c522c35ac2a78961ad61ad61915712c2b125724f3c95ac322c23572658,0x327e023285cbf66c3b07d337801b6d94ad87d336aac836cbf0d8bef62c85aca5294ac2f97e10cbf0b7efef67dc0f7ac2fee59c25fee5affb966f953ddbf0a50d,0x16eefffdad6fb7ff8456041b61b7fe5617d9ec6567ffbabaffa025fffeebbffff577ea97abdd67b3ed5c965294a07dcbef6584b59561aec808bffded815fa9c2,0x6c5f7b14a529585f2fc2197e16ded3deb10d2beb6fbd742c2166edcb3f5c2ae7fb970e53ddbf0bc7e7bb742fc259a59a5f72d7f27a31ffcf3954a754a6ee97dd,0x3ee578729bddbf72fc25f72b697dcb5da4b2c25acab0d6a52940b72c2d815fc7527d918fffdecfd8142e5f0fa66f0036ecd8766ca56c3e99b8cc1b6590b597e1,0x1fff7b26f27a285cbe1f4cdc741b766c3b3652b61f4cdc660db2c85acbf0d8bef6294a52b0be5f8432fc2dbdc0f7afdfdec17f72ce22ff72dd7fb95f5b7ddb,0x54d948c6fbed63a923af7a7af01aa84b06cfd8dfafcfdf78c7522e1f509a5e3349c7e4b1327f362422faed2582e5acb1d56a52940fb97dec9f8abf8ea4fb2032,0xb8c2a12c1af5f818181e810bfd4b97a7027af53e5837e48ea48ea493e493e4d249a4f8ea48cc13d92491d79c726314717b306b1ebd8cf923349991d4941ca3a,0x18ea4f923af8e9ea4923a7a718718]) (by decide +kernel)) (f8 n45d8_2 (Y n45h 398 2048 [0x436c36c36db295b0d35136ab0836ca396b29c82615479794a529585f2a8420caa1c9b0bd650bd657e85fd702e17295b9665985fca17f9942ed942ed94b32cca5,0x4ac2f97e10cbf0b7ef597deb2bd6fee56fef6f2f97ddb2fbb65294a5afe437d612d65586b2b70b82dca17f4f455fa9f258ffa052ff5305e177eac433344dab12,0x3eedfc25f72a2e5f72ac25acab0d6ed9db294a53a9ecabf542527a7326e56e5fb3775df7b07d336ac8836db295bb361d83e99b55a41b6590b594a5295bd8bef6,0x942e5f0fa66e3a0dbb361d9b295b0fa66e3306d9642d65f86c5f7b14a529585f2fc2197e16ca1be7bd7ee578729bdebf0befef60bfb9570ffb965ffdcb873a6,0x19378195caed606aad20eaa97155241f81f1f91983e21cffd80ebf30e4b944987389bae1d7692c172d658cd5a94a503ee5f7b27c2afe3349f640c5ffef64e2457,0x2d07199a0c30c34fa457f8cd26f690397faa326939115c355841ff4dd3048926885768e4932229026a2061c48919830d46144f644f286f8aaca4d741bedd466,0x10e81bda6056da1beb6c755d03468dac056441d3d2544475c3aaa624ac41c98288003011375c39335266a3307260e3315d4a5290aad20caed071d048e83081c66,0x5a4fe5b10e3a0f63815c91d495b482490412b025484d60230d589068e2474186a50a2572495b472c8e51445224d440c389113294451255bca8abc83f03e3f23a,0x367bef3d2d4a5a00fbd9b8221b69fae5973fded4e3cb79c52d254ad36d36def6e9ba691a0c36ab6a46a3a0c30f0035843febd61aae2587faf5a94a52156441a3,0x3f47b3dbde7a5819019ed0041859ecff1d49f64145ffef68783ed3de1eb5c5b8e2cd70d70d2c71199ae2d25a7b1cc2b5bded606d0b32df68ccd596387b47b3bd,0xd02edf85e3f02edd0b2488b34b34b62e5afdbfa31ffcf3b775bb774beebbfffffffffe12a1b61b7fe5617d8cacfff755ff87ffbaefbaeffffd5dfaa5eaf759ec,0x6a5a97c33364dabe20db0db0db6ca56c356e4dabd20db28e5acac2f94a529585f2ab920caae89b7b40bd6da57d6d0bd742c3db95bffb95bb72c3d70ab9f32e1c,0x2df2aa6263e63138bfbee7e6263170aa63fc78c51c6831e8865c628cd131e9f18d0c4af51048c69c5afdbfd4b596b595b82dcbeae0abf57855ff463ff5765f5,0x51c6807bad6ef7e068095e81069c5eca98ecc52f923311cc6a3c2062635a989896a00b2ed700d7014acc4c5e8c48dac19e7051c11942e5582502968dd43f0397,0x104af40834b178f00b4363681e26d6062cc020829808129410c48018432021282095080ac10c0252825282b0081a82d861b73821806c0836041f065417e26381,0x35e7db3acadf29d79f6cebd166010414c24082082f6d41041ad2b0417a7b4104104129419c17b50d5087405bf010db2abf228286af6836041b020f835ff7b034,0x19d7abdf6caf7dd5886c963131629567399f73964b26b399ce7beef91e4791e47a7399ccfbceebd3efce9a35e9a35e9a35e9a35e9ce41d4e7ddd7abdf33abd5e,0x2c14b2098b1cab39ccfb9cb259359cce73df77c8f23c8f23d39b33667d4eebd3ee9d346bd346bd346bd346bd366cce7ddd7abdf23c8f23c8f71ceb2b78a75ee3,0x19ce7beef91e4791e47a73666ccfbbaf57be2f8be2f8be9d656f14ebdd3e9f53baf4fba74d1af4d1875d346bd346bd366cce7d4ee3acfa7cfb693eaf7db2bdf75,0xc210872a10872a108421084210842108426c26c2109d6759d67584210828c4213ad675ac2b09b08438e13842bdf6caf7dd582967931671567399f73964b26b39,0x192ea5cd6519a33346b33444a99a3599a3590002692f0f939f25f69399ce688d6668d26b5ad6108413194210842b5ad6b5ad6b58421084210842108421084210,0xd6665a253e53ed6669f2988d6a932ac9cd5939ace7359ce4b92e4b92e672b38a7595b253acce51946519466602404ad129ce6673339672aacaf2abca9d675,0x33e57699091ad72472f597acbd65ea0266013300460118099a5c04cd55a85ca5ac5ca47ca47ca5a655e52d82af2969100e54cc03953aceb3aceb358a559ac72,0x8fd8fd8fdf603bec077cae50fca1f943c071c7e50fcaed63e52c7df2bbe50f37943f7caedf7955ef94c663be5773ee7dcfb1fbeebdf75ecc6bdf287e577c7ca,0xcfbefe4791e47a739e075c67d3e9f3d9cfb943dd7775df287e50f75ddd77ca1c7463a3e576670b955ed6d172abdf2bb58fb58fb58fb58fbe57603b01df2bb1fb,0x19465194613046613999ccce6139aff7f5efbafa1c25ba5eb44ab39fcfb9fffffd67f39fa38f551c8e472391c89f4d1d3efa7df7f7f4e7d39f4e7f3ee9f7775e,0x3caee51946519467953999ccce4c673565d3210841908316e172a109843952c964c2102c54a32e4b92e4b92e66130994651946519465199b3336666133094651,0xf4d88c2dd6b7057698d0ae19fe3f7db07efb1d88c764cdcae50ec964c0791f953df2a795dc9725c9725ccf2a79533dcf728ca328ca33ca999b332026404f7ca9,0x41814b0295bc0d0d63106b0dac826996e9030c18c64395df6c6320c468d8c6420c63192c9148d1c8e63114a44ce9b11efb5bd8c649228e598cb301079a1646ac,0x1641905ae43ad525c243d5681566b35c052eeef0819d25c648e472cf25c448f23cd334d8f3052add2699a6ade9eab9cf7245b979b951aacb2e9ec40bbbaddd77,0x339cf759af725c9725c9733399cccfb9eeb28ca328ca3339cce67333999ccfbaccfb7b3346b33458d99a3599a3599ce672f0d673397de3399ce795df7ca8418c,0x5142284508a2689a10b7cb8cd139cce668f11aa268f889a3544d1f611346a89a3544d1c7e4d1e21f6f19a27399cd15efb657beeac43a4b849933567364b26b39,0xa29dd515ee88aa448d515e8913ae8468d515c091aa00002f8ea8aac6b1b2ab1ac75621e25c44c4566a8944a2512895b2559ce66b1ce592c9ace6739ace514228,0x3caaa115e55d77dd79499491ae3246b6cab52d15454b5b45caaf2bbaf7ca2ea5d4bad4baa32d12e84551da3b42284508a1145401600baa288e3f2a8f10b34a95,0x791c8e47227d34753beee9c8f23c8f23c027a67dc03b80753b7bcf7ba70045bf3747dfa08dd700461c0267d36765753b8fc01de72c5007529d5af75422bcaefb,0xf4edd3b75a7dd3ee9f52cdbd3b53972cdfa6d973a16b17e9da1cb969f4db37ea771f93ef396293ef7f7e1fbed83f7d8ec463b1e8f33ee592c99c8f287bcf51c8,0x3099f4d99f53b8fc8779cb1487421c8e8addd95f977dae824cc5643e4ba897495a7399f736965a7339419e2e5d648e472391c8e44fa68eb75bbdedd6f7eb2432,0xd288fbed90efb8321064e733ee592c984c2502b91a391c8e4723913e9a3bbeef9139a5d047a08f230e84f4cfba1dd0ea76dbd0ee9d045bf3747dfa08c3a6a30e,0x6abc4a759d67339c535e05348853d8cd6714e6bb4a6bc8a8bcca9b1a6c68fafb55de4bb8a8bd4a745c347da6c69b1a3c2fbc5bc937827d7da3ecdf6947da3432,0x1e9cd95f0549f73e7d6d9f74e5ee5f0ebbfaf9f2c0a9ce7cc3498514e73e9b37e73eef8f11bdf7f17c5f17d3e33108a7c7ba7d3ee39f1e4ce5b15e85b167eab3,0x9cf2eee40e903bee3b8e2f8bee3e398fe4fb640ee7dbcfb7970f53a40ea757fbfaf7dd7c52f92f5da446ce7f3ee7ffffe2a7f39ff775d3efbf91e4791e9bf3,0xf1df12077d8a4d05c0a5fe4bf8b85e05207c81dff1ffc0af5fa5fdf77d37839e5cfb66b19ccefe9ea76dbcdbdd3a6cde050ae9b98592fc215d3f875d5f9f3ed,0x2bd8a93927c3eb6ce4a710ea1d702a73e18614e7c43a875e8cc93c4a3c2328cfccfcde2733667c17c78100be38e38e0be0be27c66b393e3c48329f19e2733e24,0x5b9b62a739ceb56eb56d70b756eadd1bab746eadb756dbad78c86290055ab759d5b938938ac92553497178d6084c0cb85e24204e7f3927f0eb8875ffd4fe7f3f,0x19105204ab576acabb5ad6b46eb5ab74ac3a6d18956adff556eadd53513629b581539b75aceb59d6759d6b5ad66d8a9ce759d66740a6bf4a6ceadcd6d7d95673,0xab72fabb57457fbaefd46fad7e1d43af875f0e9dfea7f5fafb2ac1a6fd5d9aeb002ff75df6245261aafec678d576a33ab85da3b5768eae175dabaed5dabb5a84,0x228e893aeaff25fc429b6c50a59e4297c90cb0d80d19b586e8dac3746d61d6d61d6db6db6f035616244948225814dac0a586e8ed7eaed3ddf77e1d43a746ad46,0x5b6d19b5ba0ce8ce8c2853ad8a6c6e9ba66fa66c53ab02852f4219e806bd0d55d850e9bab7360a4594594ebac1098190a6db1433d0a1a68a3724dcd6d8113012,0x587953de4f7b3eb6fbc94b43a8756140fbd988903ef68750ebed369b5ad6b0369b4dbe6da769b6f7b35c78101ae2dc7166b86b86a7c4dae38fdf8f136ad69f14,0x1ace158790841b61e41f313e52842107e64fc0a108421084bc20f7ca1084d871cd84210f21361361e424b49606406bef6058810369cfe727c3ab43aff79fcfc1f,0x1f9c3908ee451e8c338565e5eb084209aca1084212f59cbd6759d67051884210842108421084210842108421062852f08565e5e5e5eb2f2f2f2f08425e109d6b5,0xfc210fe3598a9f163853e33ac1146159c21097e30842bf1b39dd567f1ac58b999094e1cd0899929427cd0857b1ce72fc67d8e1331efb318905f08456289e50ff,0x58a14bc21084208eb3630575362a5362e538422683272831a28405719b1b2e338560630840c61084210842108421084d84d84230c21fe8eb39b192ace759d670,0x4e91063bec31ef68379644de16ff041e423bad6ef7e8421cd374a521421dcd5babaac210826c284210854571475e2b878cbf18421085d4210842108421084210,0x5ed5cb55bce626f5b7f820d1a29d7869ae26d694da5f087a363c40f83e2918a640503a450831908421f1b7575f1b08439a1064c5063e5cd3e6acfb1ae197ec70,0x35fed6bc7fb1e8bfb3fecffb5fea6e2f19c19cf9cf9b9ab307c1fafc6ce77559fc6f3737344d13785e1cdfcdcdc6b39ceb3ec72f3e3d8d1467384e139cded924,0xf1af1fef1aff675e35e33fed7fb5fe9d32feb1e29ff7fb3feff7fb59ff58c94ffb2f5fed78d6b5fed6af7fb3d0a79956b5fed2d2a4c55ab1bfd9cffb5ad78f1,0x6a6154b2ad6a9cad45594ab5f613939a738f1f139e578a72b5ac7b24e4d3934e55395ad6b5aff6b5fea7027afebd3d7f6b5ad6759bd4e75acffb5af1ad78ae1,0x4ae9cad78d6bc570f1af14e71e35e29cad675aceb3accaf39d6b34e56bc53954e5538750938c80a69c4e4d389c4e56a9c63a5c53959a718e14fcad5395af89c,0xa30417a7a041041f706c0c01b7303c50cd0822814257050836b0338028660c80bdab960419d240836b5be60f85c107869ae01b5a6b5ad6a9caa7139115d3857,0x2257b57ad7ead5ead5d8dad6a11abd6a12b56558d5e6257a31284af730425095f512be813cff0253dbb93007806095f46ae257d5abd3fdec08369cc10419ffa3,0xcbb6663de2f3a6cd69b6e39ad9acd9ade3536d35af2de5f4cb0bdabb57f12bc4afafd7fc204fa84a84f67eab5095095ff633d8918985f5f56319597b25eaca84,0x1ab25e4ccb63b6363666366b5588596935ab6b5ad6436f3a97b32d2ec934bb52f266acd35642d2169956ab56b09ab5f24cd9acdb26f2d36cd68216cd67d848616,0x1fffffffaf84affd596ffb4b84631956afff7527fdbfeccb8b9bfd9a103ff6b578f6a5dafe19e63fdfffc3e2597fff211dde8f41cff935a4d64326435b2143697,0x2cc0b9a79a5ce8be9ce998958106de75e74d5e491abdb99bdad6fe6aff0d35c0208fdf63ccf314bcd675cdc8474712ee62c0bcdd0ee65c2da6e1179a1d665655,0xcf220419d24082094a0baeb6186dc7222941ffffffff07ead5ffeea4ffb7fdb9bffc257fdaaff12fed70cfb32dec66f0dfaffff37f37ffd0b2ff9f2fe7d1f2fa,0x7de98d637e86131ac6fd58dfe3231bf5918df8e64c637e6c637c19016ae0836b581b02cb0999973783eef33a0965216b86b82ca43606ccc89b8284b2ab05e81,0x2d564f918dfac9257d1013332fa89556358df637d8dfafd7e4ac95924f924f93492693eb25427b2492bec67b1239319817b19f24bc999592b231bf591efcd8d,0x36c7fec7fb0d57d0fd61d04649995698c698858cc499569a65e413d8cff24dec3559378d4fd868ae87d86aae921f61ae2d78d78d7b0d57d8f8e84cf61a9b3d8,0x16bc6a8d5243aed564a34201d7691a13aed57224275daa9d73af1d48eb806801d73aed499a9334864c86ad2142d35509568235c5a6bd869a08d04ad7eb26fb63,0x16a46a4690b4d21437524956aed2142d32d2ad6ad55aad6ad5e4ac8d5ed8ed8ed8ceb9d73aed550a1ad65da6ab56af248d5da3aa58fd358fd21425f55ad6b46bc,0x1e38b35c35c3575c5d35c5a4b4f6b5ad606c8eccb7da071ab5d7149ded9ecf4b5296803ef60b830b4fd72cdff655a9c796f38a5a3795a6da6dbded526391a69a,0xb3b25a04ce099b13372ade9eab5c6ecf8a74902cf49d6eeb706052c0a56c30db8d8452acb2a4f69e96064067b020d9ecff7527db1cc7ffbdabe0fb4f787ad716,0xb76ede95f39bcad39a369566f34dad799bdd37af37327326e176fccdf999a93402e62f3372b767c5ccef33acf48a533e4d08a5dbb7aaec26825bd76edd9e137,0x6b5e60bd6b5e6ad6b5ad6addbd79ab5e6ad6b5ad6b5ad77aeddbb3a2e60b85f9ab5ad59c956b2f5ad6b4ad79ab5a732e56adf99fadeadd739a1ccb9ccb9cd0e6,0x40cc788fc2bf93787c74e52fe4ccfa8bb4a2f1a59788fc47e20d7d97692403c998078f0f9e34e2f3c6f56f5af3579939905f99bb3f2e6ad6b5ad79b9b9b99bb7,0xcdf68ea0b8d2667d45dab951ac1511d11d106bed5ab100a4cc028fb4a35b2a513a12369848e5e72f3979cbcc04cc0266008c02399804cd300d209a394cd3787c,0xcf9ef0f939a7ce73e62d8cbd198a331991b3e325b6e22e5af14a3346506cdc714d3a9236b248eb3aceb3acc04cc0266008c02301334c04cd345e88bd117a22f4,0x1f9fa39cfdb314e7ff25f9725ccfd7694f8cb7229f199ffca3e8ca3203d6894e7330132d1cb8ce673396a65e257b9f2f9fe0239ce7ee889cc94e73f0003df693,0xd6627d73ebfeca319d2bf6a853cf3468e75f57ae731c7a0d3f3cf26372a7ffe63140be0628cc7bef8f18a38d063c46f18a3344c79b6663e8db217b2b2f9fb6a2,0xb5f2006333003141ae3c9b0118fdd798dd5d18f198efc8dee6623fd6759d471e65f13196e24625cac646cfb45e6b1f68dd18cccc5191eb3ec00f2ed700d7014,0x145f8a2fc404cc0266008c02300d2081d4cc8bccc0266e2d44a6da0a6d4091cdb6136529b4f2e336e05c67332d129b622316ce4628cc5198b612e262dbc91731,0x3deca31237b31eda9176da4bb468fb6da43f646f7da2fdf7caaf662623988e623c071c7311cc7b58cc563ecc7b311f8e6988fdb69898a76246dac91ae1e28bf1,0x1ecc47311d1f68fb311c7463a331ecd0118f1edb9918a2fd98f6b1f6b1f6b1f6b1f663d91a6203b3101d98f63f63f63f63f7d83a6b80edafd80ecc7b3ebf198,0xc801cde14801dae94801d1c801d1c8097da809013334c04d25e1f004f92fb40134a4bd1de8e8c71c77a391af5ebd92de972f683ccc01e8f4900f47311c8dec8d,0x11d18e8eb359ac8f25c9725c9732bb8a517990039d629003b7429003a39003a39012b48aa02404b5f26bc402692d24bc013e4b562a00]) (by decide +kernel)))) (A (A (f8 n45d8_3 (Y n45h 398 2048 [0xa3c0475416556ea55c0aa3f29e53ca794f177951bb1794006ec8035c2008c0230046d4035f26bc5468c5e78d54a8f68f6980f68f5ed08d7af5ed28f694999ebd,0x1f999a666690003d1a3eafee689bf923f9f895f5f9fd27cff269f331d729f0c3812f4618461841b20480df8a4b70845cb742964ccc96ba5f40c38d26fa54fc0,0x1efb9038308e34063a3497062dc760c77bf062818ae6f14a620c53ab4ee5e8dc193822fffff47ee00bfe4bf2e4b9f5e052e14a7c079d72999803192c9f99a6666,0x431f2078611a30c0e3f7f2077207966848312e188305cc808bb25923cf38fdf600052b0c5d063ee8312052bf1c7475d68e6d5eb31bcf069e7ffb061bda008218,0x196ea528cd19c047808ebc6bc6bc6bc7ca794f29e53c7da3a62f2800ec1006fc40118046016995403612e3469a5e78fb47b47b47b47b47d7af5f5ed1ebda3d7b4,0x673f1284aff92fcb92e7d7894f8cce67fe7bece93a134fc9a7fca3e8ca33f3999f80f9c8099fcce6673ef6b902f0c6f68637b66204e9394dcf14f8c96e8c8b,0x1f27e0c8ca33398f31e739ffd9ed6f619c0417b64916c4dede3c3dad0d8da7b788d452f6da767b653c978637244e44bc4af12bdc994fe7f3f1284af4739fb9c2,0xbd9de849de8d3bd7b3bd64ef6fdd7bdb7574f68630c72788124fdabcf3ce95bda7d73ebfeca7b674afdabb57475d739e72f8bdb2e909ed2e4409c9393ca4c6,0x1f12bc4afafcffe79ffc09e04f5e4411d2904ff3e93f93d3fe79fd88d88fd6a1318d88bc07ae629c04ed74bd8d28bc6357208f693ced29e9ef677b3880f5eced2,0x801eb580adbe10f31eb9d638f598ed98a63cbd47af1ad75aeb5d2bad74aeb5d75aebad6b5e35d6b5d47aea3d781f3e04fe257fd7febf5fa53d1cf81f813a3,0xd1ed1ed106bd7af6947b4a3d7b47af6825568c8ab5adcd9553d1568ebc04739d759d675ad6b59d68e735c3c6bc7cad2bf2ba71ad75f19d78d78cc73b243b802,0x67a4ef693e03d9debd9d6c3d7af469de8d3bd7b3bd7b3e023c0462509559d6759f94f29e53ca78fb4787ca0099804cc0118046026698099a7499bcf266a3da3d,0xd67acee40ab81547e0d49fc9e830d3ce378378378bcc867525e0c0001bc29c04ee1c9c41009e770240118046016b154036726c64334b2f3c6b0434ed27b3ced2,0x2c4904cd7d7d58c6d45ec97ab2a12bf49eb3d3ebf3d67facf59eb5ad424f51a7ad67ab27a5275684ad4b03011cf813e060234781813e04e8eb512a7acf372055,0x3815d60370303006af006af007af007ac4a12bd5c17d67ace8ffe79fc4a12bc4af12bdc994febf5ff3e93f93d3fe79fea12a13ea12a13c07d67013b892ff9e7f,0x6830d3ce323aeb18aebd0867544571800fd5eb015b8a21c73b453cee0c9c110f5d638eb5c96a90edac9b210ed308ae3b5921b02ba57815d2bc09ebc09ebc0aeb,0x5b7151e1f3c6b4547b47b4c07b47af68faf5ebebda3d7b47af688d1ce9ecb02b4f655a39f011a3ab35212abad737284cb090614f3b92272248ebad1f8352bf2b,0xcdd2978ea4bc2bf857f1d3179e3ef9e3ebed5bb122fe3ab29f9808f011d506955d195702a8fca794f29e53c686547df2800ed90070840118046016c154036f2,0x2dcc9b893ebda3da3da7f5ded1ebda3ebd7af5ed1ebda27d22bbaa22bf9c7ce3e71f38d6759d6759bebef199dc29b8529a492995e6f0f9e37a2e335b2539b722,0x1a4cde793351ed1ed1ed1ed106bd7af6947b4a4ccf5ed3cf294f3ca6023c046d0ca9e3ef94aa0e2aba42ae0551d1f7cf1c615001dd200e188023008c02da2a80,0xd1f68d0ca8ecca8ed4a9b1a6c69c7c758ce51989d793ae2a3b72e359a54c047808eb3aceb3acfca794f29e53c5ea547565e5004cc0266008c02301334c04cd3,0x336b4d2eaea947dbaba768544fe5b176c5b1686547dabebebed68cb4aa83caaec89d89552b957634babaa719de2e37605b14945c7b1e35b655abad275854587d,0x107dec25095f6e38b35c35c353e26d71e598797bd387865efe714b5ad6b581b4da6de02d3b00b7bdad36ad3e2d249690105edf9bdb393df7dc40938f0d3c126b8,0xf0f08a46b8924d252493c92492d3699263c92692d6b4925a40417b7ded93db64938f12343636a4e26d69f7b02efc81b095612bfde7f3f07c4a12ac8c1f7b3c02,0x407b8046011809809d1de979e3be2a3da3da3da3da3d7b441af68f6947b4a3da3da49692c0c80bdb20637b7e4f9279e7ef25840924a576924475d724f3b5c64,0x1fb3c926acb1c52410db36c94b4216803ef66e0c2d3f5cb37ff7b538f2de714b4382b4db4db7bdbdd1e07b8942557deb3acfca794f29e53c5ec547885e5001e02,0xbda3da51ed28f68f6925a4b032030b4010616c047ef28a4fb231fffbd9fb0f79640fb4b1c6035c5b8e2cd70d70d2c70f309ae2d2591d8f095adef6b03685996,0x18ca40ea5e6b130752efb1089f41d4dfb07ec2b3ace13ac3ca794f29e53c58a3d22f2903c4507a250842105b85383d029d1e7979e2c51ed1ed1ed1ed1ebda20d,0x1074d1ca5e60ea5c1d4e5e72f362852f3977b0537ae52f307503937ac537b6537aa4f50a6f749ed14f8f8e72e46cb91b2f2e0ea5cd0d51a0ea5f0e4b83a983a97,0x184a328ca328ca328cc26132f60a7099b3099b309974722a5e5922a6130999cce666cf1c3c9a9c509b3e4c38ccbc0e40e4bcbc0e40e4ba8224424f709ec93482,0x2d081266acd35642d216a66d4e5a9b6e39f8d55029cd6bcb4f8ccbb11b210841908327399ce592c98421309c1e797908425f5b610f25e493212fc8990984213,0x65d419590be224369ce672696cd66cd2f8ca6c9ca1977a5e4e4d3b3eb6ce4de59b3366b410cecfb890c2cd99b34da6d36b5ad69b4ced369ccdb4ed36d3b49840,0xc18f9c90b2169b25d90b5a4d685ad6b590da136c94ca10b71c26da16859967b24c9323685499ab34d590b485a9b6f1a9ad796615da1429a80a849ad26b219321,0x96659798f2e1cbcb86843421cd0fc2cd2f81cb865972873a875a875ac4935a4d646864c861085a085f41410f926859b64de5be185a10428d1b346c9996632d0,0x11fc2b68eda5f076cc54664865cafb49094728ea108a84af9c90ce65971e72f51d0cea8610842132c27028e51cb184a878e5e6965cb34af80a5e3096652cca597,0x16ccc6ccc6cd53e329b2acab192ecaf1cbcd64bd536a7c252f0718caaa6320e320e4bb18c976565ea9797aa6d5e5536af2aaaaaaa97aa5ea656aad6aad6a3a197,0x5a61c0686034507343f0b34be0750750781a1950cc1431581a1d512141b4cb113ca9b58db578ca99531b3366aab2f2f55724c8552f5418caaa64bd592f56366,0xc21514728ff0fc25f84b0a9f41410b4c21f46e06e8d1e5d9b13662cb966f9090a102aaa7c4486052c0a39479a5dd72cd2b4c52b4d515a6425294ad315a62bdc2,0x339b2fd8a93ee7cfadb3ee9cfd4be7dfd7cf96054e73e7f24fe0a739f4d9bf39f238f11a8e472391c8e44fa68e88453e3dd3e9f71cf8f7856d1db4be0f521a87,0xbd9bda7fbfb7f6ffeff09cfeb387d29eb149cf9fc7e4e69f399bf367657d7fbfaf7dd7c53f72f69e446ce7f3ee7ffffe2a7f39ff775d3efbf91e4791e9bf3e,0x83fdc686f7a38d1fdd6b72e7fd3defd1ebda7a3c0fa3da7cded3ffffe7f3f2decbd2e7e4bf2e4b9f9cce7d17b2f519f947d19467e7333f99ccce5ed1ed1efa0d,0xb7f9bf09cfc2f387fbfbfac5273e7f1f939a7ae4cdf9b2dffdfe17fdad25fffffcf74cbfb2f44c7ffbfa2f7fc5f94c7f7fbff4fcfcfca520c7fc81dffdbfed0f,0x144c2261fe92852f44450009ff97ce7f39fe531fffeff3f9f97c66009173f25f9725cfce673e8ca33f28fa328cfce667f33999cbda4e7b2bdf5b673a7fbfb7f,0x12fcb2967e7339f2c964b25f294a52ce4b3f2ce4b397b498fb28afadb31e85f7f6e56ffee581665a9669610fc3949cf85e3f27342ccb34b34b32a3b2f44c7ac02,0xa182305182083ee0f030079fd10301081420a1060083d8218f7b020b4c0836eef803fc84775adc170411fdebca39472c0bf31fe73fffff840a58797c6700b9f9,0x2db6b7bdac0d9b6ccb7d9b5ab36f149ded9ecf4b5296803ef60b830b4fd72cb9fef6a71e5bce2966db4db4db086dbb07dec08364700ca008a43dc290820830ee,0xf7df7dcf3f75a4eedd820863c31df9a1bdda38d1df75adcdbdf749ed3d2c0c80cf6041b3d9fdb64fb7fdabe0fb4f787ad716e38b35c35c34dbc65335c5a4b4f6,0xc942c216817dcadcb34b3f5c2ae7fb970e53df8f0bc7e7bf142fc259a59a5f72dadd86241c31d9a22efbbeed63eeee79fbefbf7efbba57d2768ebafb7f65dd7b,0x3c179c24b4962c851cb004b0b600ff018a4fb2112fff7b40a5f69638c06b8b71c59a29786963880e4d70590a397e1b17dec5294a5617cbf0b45f878a4821a56d,0xa3a734704791e84e107a85c6108234739bd239ce0517341129a8c43a0914270e6e8405719ccafc67384cc7becc62017c2115ca28943fbbe1084e6fc3908ee451,0xbd4fb9f40b2f9f4132f9f421eb1c67d3e82e5c67d3e9cf91f7dc20617c207940d2ff84270fe423b9147a30ce0914d1f7dc3e1038bd1a39ce70843e7087f1468e,0x28e08e0fd7ec1fafd84e0fd87180a84210823fefda81239cfe7dcfffffd1c7a0812391c8e44fa68eedd0de9f7dfc8f43e7d384f3d52e33e9f4fb011cfb9f4152,0x1f31feffba1f130bfffff908eef479bffa37a7a47808e70589ea6cb8a7050a68d638e06c78ae1e257e3358e3060b8ce08e08e08fd411fa84e13823f42a08fd71,0x6de714b2e5a6da6d972cd449a917ffffb152f0906cbff18d9dd6ffb3d6208c6320c941a2ff83a527fe531fdfef6e8165028bfe0f903ff6b3f52e3da8404d7f0c,0x20fb468cb88444d716e38b35c35c34bdcb88424d71692de756f3ab5bded606de75665bede74d5bceb8a4821b66d9296f7f7b401f7b05c185a7eb966ff36d4e3c,0xfbf62a4fbce85a5e4fa9d39f798f7fd98f663f334cc4c67d98ff1e44282474262eee7df20d991bdc9692c0c80c1c2b020d9a993542f83c527db298fff7b3162f,0x78d1df11bddf73efbe6defbf4709cbffffd1cfe73f472391c8e44fa68efe4791e47807cfa60279eb9719f4fa7d064be7d0acbe7d808e739f42c2854539cf8000,0xf7d0a4bb4776b1f646f7d3efbeefb01dcbf7df7db198ef88defba57d068a79fb468fbafabd7df63f74efbefcefbefbefbbcc7bfecc7b31f3131efb31fef8f768,0x1f29e53ca794f17c152171794013300998023008c04c04e93379e4cd47b47b47b47b47af68835ed1ed28f6947af68f5ed0c7fbf31efb3131ecc7fb31efeb3471,0x1a5b09b09ad09ced0dca70b6136134da6d36b5ad69b4da6d336d3b4db4ed271e040938b71c591e11e267c4e789d96274e38e7c78a5a7c67011e023aceb3aceb3,0x12cca52ccb38956eb11b88dc46eadd0b52d1bab65a95b8956eb11b97ac492d25ab249550c56bc6c322862569ce6724e135b09a7fa9b2733977c549c93b3eb6ce4,0x175dabb5759576a11d97ad47ad47a16a3d4b41f098a8d0ab52ff5528e51d43916055884e65a8f3ad47aceb38421084cb09c0a39472c612c619a5a96696309665,0x2eb309b099d1ab5195d1320ed5d8318ebaca8ccad5984d84ccc2666133bfd4d956558cab069acabb35d838c63aeb1907190718c6306abb519dabb476aed1d75d,0x175d86450c4a052c0a39479a5698b34ad314ad33a5699a6294a52b4c569a22c360362368bb742a2e5a36eb6eb6d94adc4586ea99446da65889476acabb463ac,0x61ee0fbf53320bfb830e9fbfac53dfbcee3f3dfa9d3f7ea15b476d2d07746747841d28e51fe1f84bf0960eac420d64877a01af43d59b961316a59c3322ca2ca,0x3f39f84e64b77607b061c97bd8187440da73f9f7f6ffb4fc1f471e87648e472391c8e44fa68eb75badd6eb75badd6ee9f74f9ed3dfbd95cfadbefdd3bdfdecfd,0xc3e10f7a0463087c2063fffff0840be328cb9f92fcb92e7e1309f451cc119f947d194666fc261367e5ec17184c261339fce7fffff0843e1387cdf87f1c27ff39,0x131931ee7e4bf2e4b9f319319fecc64c7b9f947d19464c7cc64c66cfc83a6b8096bc80931ecc7cc67dfffffce7f31fcc7cc7f8cc67ff39f9cff2a728fd1fc210,0xa391dfe8d9fc8f5bfecf6482318c46a39fef527fdbfed0e6ff9fa40ffc2df3fea1e5ff0b75ac2b8f68aed7f0cf1ffbf1fbec7f463fccc62623ffffc07f1cc7fb,0x65daf06bc2959898bd1891b5c1c29e787250e6857d5eb8925cd4acc6663d4408c626952be1c7a0d5f3cf25c6e5551c3ffe063fdfffc3d1a3fff843ffffffc223,0x17f04dcc3a7441cdb9ccc48d31efb8288281898f98c522fefb311cc6a3c2062398fd4c47f31318be463547131ee3314756a4698c0c4c514a0463d3314787ac07,0xc592fee6ca43ce63c210f9ce7ec68a13f9ce1fc63012391c8e474e730cd1e4791e478b3995ed1719ce70a8ab9ce8994c33ac19d11206108412284e65e9c38a5,0x11e10843e1fc6a8e474e759a3c8f22896732cbf19ce75ae73baaceb0575e909030841fb09942e59c0a5ab730e5c39b73998f7d98fa2e28aa5eb04bbee2497a252,0x210c51c7f970fa3bfcc59e7f0bfa7e8f5bfed2e118c652bff7d93fedff6a5be7fd4a0bfe96e468fffab83ff6b538f6bc6bf86798f7d98fa352afffffb6621e73,0xc6124723bfd2999fc8f777ffb1ed90463190aca7ffa52494dffefffeddde9ff41328225ff4d0a8897fffff4efd54ecaaf759fffdf98ffffc11f988ffffffff5f,0xffffffd7c2551c8effab3f91efff64b84631959ffeeabffe75ffeebbf050acebfe9a95122ffffabbf54bd5eeb3cc7fbfeef84552f6d04da4bffffffffd8b9784,0x1c0ae1393d00d7a8a655c252848508c9b979b962a94e1e9702ddd77761d102eefd840e2285cb164a052ac36fdc83c0d0e2e936d32dd231feffffe15f6d455fff,0x1e9f3c3c67d3e9cf8c7becc610fff87c1b590ed90a2a10ece499c157eb388e5eeeef081a428c448e472f928bc577d34c8f23cd334c55ba4d315ee16671a6699a6,0x7ffd8c14fe73f471e2351c8e472391c89f4d1dddd74fbefe4791e47a7f3e9ce781d719f4fa7cf48d9f7074be7d4a4be7d0549ea739f5362a26539cfa73f7de33,0x19fce67399075c673399cccc46cfb83c5ec6fd2a2f9fc1627a9ce7f4dca8a14e73f9cfdf78ce67ef0f19ccfe739237fbf237bec8df446514cbe6623673f9f73ff,0x7e7cfd824539ce7efe4b8cfa7d4f0b8cfa7d39f11bfdf91bdf646fa2428a85f3311b39ffffb1929fce7fdf19237b9f92fcb92e7e7339feeb33ee7e51f46519,0xb6d29cfe7dcfffffd8d14fe73f471e8c648e472391c8e44fa68eee61e9f7dfc8f23c8f4fe7d39cf3dd2e33e9f4fa1617579f73ea6c530cfb9f41f2f9f5342,0x14785fdfa3f2efb8b05e8bca2d17b6c2]) (by decide +kernel)) (f8 n45d8_4 (Y n45h 398 2048 [0xf2391c8e47227d34777039d3efbf91e4791e9fcfa739e075c67d3e9f42d2f27dcf9e1ca69f7e74202f9f53b2f9f41722bce73ea7854e8a739f4e7efb78cfa73e,0xcd639a1f6ea6b1f888425fec22b397cd10608af39cd15b0aaf94e7343ede3344e7f39a25ffbf97efb97f44c5174bdb8122f39fcfb9fffffb1b29fce7e8e3dc68,0x10000bad515f58feab1ac75f44e5178bd1c678d128947a2512dc89179cfe6b1cfffffd8e14fe73fe33946e913451e84508a114201d719a2689a27f344e730b8bc,0xa2ebb42284508a114002ea8a802e1815217923c471f9c68a21ed214976da87d6d237ba2211141b23ae8af85184a1d923011c10247bae8afc55d0a3194602468,0xd007529dc78f75422a63df6635422a6246f7dc5f23151248e3112375a5c6eb08b471a38cb6e6462dc48c7b237b312ea5d4b4752ea8cb411b2fc6897471a3bba,0x2f40774e0039e32e003c692e003a3e003a3e0135e01246f5381d7803bce2368039ed1ef6f79e80ee9c0076fcdc7f7e80e8f800f0e9b35e0133ea771f803bce58,0xf947b47b333da0037a4021e1004601180a8023680ebcf08da0fdf638e8fbede8e3a31d1bd1e48dee6b359ac8f287bcf51c8e472391c82379174751ef6f7a66,0x7bdecdfa6dbdfa16b17e0bda1d36cdfab69f53bcef3a9cb8b9d47af694c07af5ed3011e0237b47a46bda55091563515702a8e8f68f694f29e53ca794f08da03a,0xf75b22828e4566ee5598e65dcda596acd651fd74752472391c8e4723fae8e848eb5d75d5bbdedd6f7ef3ab75a38975abd5b773de297f3ae97ef3aea59b79b6d4,0x3c8e4723902ba3d923bbbae877d0e874210e8421d35e84f73df2978743a1d4edb7a1dd3a106fcde1efcfd84210e9b0843a6cd7a133ea779de753a10eadbbb57b,0x66a4b214fb66ac0a7db356f14df6cd884539afadafb35b669be29b1f4a68a9a2a6f1f1bed9b37dab136bdf75877dc2108411d663d177359acc2612815c8d1c8,0xc7e2584825214961f683a90851089f5b5b5f5f5b5b4528a2152088537827d9beb6cffa9c81298a9c8029bed9afadafb66beb6bed9a7909f6bed9b1fc9f6bed,0xf1e345f8a2fc517e28bf145f8cdf6f1e3e33e3e345df5f5f5f5f561f5614592c4892586f24fafafafafbfd7f5220a4192c258290c4b0fafafafb0248df94872,0x32585bb869ae010517ca6ca645d17ca6ca645d461229291a52289bd122f378729a6cbca7230a6c74a722ca7323517e39a2f3e39f1cf8e7c735be53e39cd177d,0x187f7baefb19f5afbb554ec1cb3a19c19c999991c528c7997aee679a798a599992e6502a78af28eb020d8bc5e997b6649f7b4cce726f36b5be67fdec584f4f92,0x17a7a99cffb39acd6673c665e65e78ca0d7a91fbec7992f3179b5f523cb9b9b9a647149aafafa47238d5792245e2f32ceace990720e4f75753c082f2b7779bba5,0xbd3d77dff5ebfaf5fd468d1b302991e53fd97a9edea5ebb92e4b92e4b997a9d1b33dcf73fd9feccffaf52f53feccccce8d997a97aeeb35edea60313d3d4d2b2,0xac72cc4a64894a726248a15311111111111138857415e7110574238d128947912e917513c44072885745682885744e7138a3c4788e289cd51599a38cae87aefb,0x7b807700ea15ef3d2d38015bf372fbf4d2b6f002c38016bc00b3ea771f803bcec39401d4a722eb1ac68bc458e22722272227105792ba25128944a24ae8bce8d,0x1996bd52cfa9dc7e7c3de761ca7c3defefc3f7d8e52a63b2bd1cb02c1e8f2f5dcd66b3029650f79ea391c8e472390f5c8ba3a85e2d38bc5e2a3e005e005e2c432,0x47992c5dcda596814b2834a5d26091c8e472391c85f45d25c91c5e2f7b978befc5b17e0b97be12f16221777c3ddf0f50adbcda5a77b95bf4d2c3a695bf05cb0e,0x28e4723913e9a38bc5e2f178b62fd32f4cbc59f74fba7d42b6f4cb4ef72b7e6e5f7e9a5af4cb0e9967d34b0ea771f93ef3b0e527d39f0f6eec5eca39605b37b2,0x6b10729e52296a5ea94a5285ca5a965c3294a51cb594e011419a52cca5285ca52960599432b6528fdf6c2f651cb02b263ccfb964b261029612834c5d26c91c8e,0x7aa5ee7c052f187a5fa30f50adbcda5a77b95bf372fbf4d9967d1842f184b0e9a58754b3ea779de753ab5e2f651ca8d88b2808b27c8a51eb02c0a52c8f111c8e,0x1ff7fe9f05ff0fe9f9f9f1fbec72f651cb02c1be10f3284bb9acd661029612834e5d28c91c8e472391c85f65d28891c5baeba2f14f3174612f4cb62fc179978b5,0x66bf0c7ffa3fafffffe9ffeffd75ff4fe9f9f9ffe1fffe0fbd120c7fc81dfffbdbfe5997fda1fff25ffa240fee3f477ffccfdbadd33bc37eebfff9be1fffff0f,0xff7f6ffb43c1fffb5bba4b4723bffffe6dd6eee99afdd7ffc042f9f45f3fff5cfef7fe9f9f9ff1fffbf99831f6ffb43c1fff92ffd1207f71fa3bffe67edd6e9,0x65717a10c4b920c21448018ee30c238522f00c0f3ce3dbadd0852b0c061e831205638fcd5d7cd4ac31ee18ea2a41895854af9fe9357ac3921bcf069e7f952418,0x2851c8eee5f8484a0825b75bbb90b4d58281a094b004107dcbdee0f3fe2067d102d861b6d302189001efb054694838f2020fbd830189684dc316efb0c48018f,0x10412dbadcc050c61ac1ba04a580a4082b85ea941f7079fa08250b9410660d416c30db8c2083d82189b6282d3025b760fbd8a5b7737f295a4ca8bc1f63e409a82,0x2dc1ff6fff6b5bede125d12391dff6eb77baeb18c9feebe7ffff675f458bffffddaaa75d741ec10c58106ca3cbca5fff70052bc81803e0f9a92428e472fd2425,0x105b820836b7bd8a0d8170452c499d1783e0b76e09aa2428e470286202bf890dbadc56eeb774a85a6ac17a06008252825282ffc819f640b6186dbae863fbffff,0x1f2e4b9f9024ccc4ff73dccfcf394a0d9b192c9f99f941b32836640ed8dfaf7207ce7ef500c92117d17295a4f5f3f637ebf3fe32b87e5e78fa0d3ce520f608607,0xb4c569a215a688383d4c030803004a58030009fe1032a4a1d102841880b76ede4fefe40efb9014717a2a296a52c4be4099a40ffff63c5f2bcbfb902640ee7e4b,0x1f6115f9a38cf4120a394728e51fdfdcae0c87b1896a56303b3b229653940a584435642a5d9441e214b12214b1222ff2152e0a20a28e51e694b34a5294a52b4c5,0xa1a44a25c2922fe666163f6bfda6405e87f8df6cac6858d1368f41238e6c62188471a11c68f44a3c58ee9174b1f889cda2ba1dd74560242574714788f11c513f,0x78c0000084282d05a288f11e2288a76da86dee880001a468775d15d490a3440122ceba2a5c3b24719e924499a58da42b1ac68ba902690cb8242d22409e344a1a,0x80ef3962803a94ee3717eda421a91aeda428421432077dcb920c2912690cbb242d3b022d1c682dc31063b903b2da2e5d1348cb425a38d08e34768ed001a3d248,0x1ee6496f3591e50f79ea391c8e47239120722e8ea77ddd3a46fcdc7e1f87e013d3114bb807700ea76f79ef74e9b237e6f27bf40747c00787009af0099f53b8fc,0x7902ba60123bbeef816fcddbf421c0c3a7a7ba1dd0ea76dbd0ee9d3416fcdc1f7e8030e9a0c3a135e84cfa9de779d4e6edfa4efb90747df6f4791b8f23d1e640,0x1ee9f53b6de9f74e9a8b7e6e8fbf411b17e9a30e9ccfa6cfbf53b8fc9f79cb149f376fcdc1ec107b06100418020a34732fcbb9065b830041940ae468e472391c8,0x1ff75dfb3afa305ffffeed553aebadfbed8b08bbee621292263798a4dd939ccfb964b26733947f5d31891c8e472391c89f4d1ddf77c8b7e6e8f23c8f4e7a67dd3,0x69db6f36f74e9bedf9bffbf4201158bf05e65143a6fae72e7cfa9de779d4e6edf9bff7fffeddbfffffffff84aa391dff567b7779bbac75dff97a995327fafcdf,0x12c3d228656ca56ffdfd7beebeddbfb892afccb2efffffebf5f41ac2e99a48e472391c8e43002e99848eeeebaebbef6fcdd9cce677d7ab3dcf84a5e0e74bf41ce,0x1874cb5ea967d4ef3bcea7376fc5eca395b94a52b728f34099e114b2de6790f111c8e602510adcbcdca56ee94a5294a528e5ae694a56ee94ad3025294a52acb2,0x1838a21e6689772cc8a5bcc0a5941ad2e9a648e472391c8e43022e9a448e2f178adf9b978b62fc172f178bdcd37734dd42b6f36969d34adf9b97dfa697df82e5,0x17b4318639999e79a5732dbdcd6d5e615d733cf25cca293de4a3ad325a7a7a66d6b4b7b0ce020cfccffbda693cdb334b771e25a1b1b53c4c8fdf6397b28e56e5,0x114e2cbc6d7d6df25ffa979ac52e964a5c578fa01c5e6f935c5e6b8bcd1534538bcd979b1189c5fce3f1c5fcf26f937c9be4df26acc2f2aa14df1c5d626863,0xa371854abed695426559b0554b4554747d01c6028038c071804601180a80e3a38bd38e946da36d1b68db4aacd2a71d69c7c6dbe36b6f9e36b6f8a4c854d72,0x3399ccfe673339de1bf5ffffe6afffffffffffd7eb3ffdd57fde697ffbaefd7ffc257e4bfffaabeecbfd4efca3ecff633d8ca36b6d28fadadb364a8a5091cda2,0x3fdaff7ffaf5e8e73ffff9ff67ef539bd327a9cde517b1bf4b0be7f59ff673f2f8cbd173f25f9725cfce673f3f7d9f197867c667e8ca33f28fa328cfce667f3f,0x339afd7eb5ad7eb5f9cfe73fffff842139fce7ef2cbffe7ef20ab39ce7e5f19a973f25f9725cfce673ff399cfa328cfca3e8ca33f33f3f99cfcce6672f5f5f7a,0x339fd67ef68f68f7d06bd9bda7fbfb7f6ffeff09ecaface1f4a796f65e973f25f9725cfce673fe7ac4e93c73f269e8ca33f28fa328cfce667f37e733667f3399,0xfae2e4f9a1fefefe5f19a7a45cfc97e5c973f399cff9eb13a4f1cfc9a7a328cfca3e8ca33f3999fcdf9ccd99fcce66734f7bf47af69e8debe8f69f37b4fffff,0x61e4d3d19467e51f46519f84cc3e6fc266cc3e61330904de498f0bf305f9bf982ff39fce7fcdfffeff3e69f85e73f7b49cf657beb6ce74ff7f6fedfe1f09f337,0x1b4da475d043c39297aa3f47f08421f087ce7f39fffffc21f087bda421b2bdf5b610a7fbfb7f6ff0f8426fc210f9c3cbe328cb9f92fcb92e7e7339ff3d62149e3,0xbdb69247b6ad5e79eaf6fd7e95bdaf6bd3da2056d5dabf3575f352b7b7ddedb51d27b672152bb4f3a17b6a013da85ae2f6f18987b5ae2b5f2951bc97f06101ed,0x1ff78055820d1f27eb820820c01041f72dbdc1b2eb83c50b5c35c4d086c44816eab1021b7606d36b1665050cded1001924054b1483383392020fbd9ed7b674137,0xcc1f07eb5820dd541041059490208332f9660faeb83c50b5c35c4d087505b970436ec0da5104b32828660c80bdab960419d240836f7b020dad69cc10419cfc1f,0xfd67ffbaaffae7fffd9d7d1e2f75d0956b86b8f92fdafebf8a845ed71557dd97fa9db4dbfe51fb32dfec67b180c80bdab96041a820d94c17820fffce60820cc1,0x104104a505d74d71216b86b8050a105819210d6016d1cc021b7606d20b76e095749141430c49edf93dbfb7ffff6e0ffb76fee4ca7ff9d8527fdacb96f6eefd7c1,0x3658f7a71c7efe714b5a6d36b5ad606d369b7cdb4ed36def6b4dab4f806405ed6e0b704106d6f7b020d817225394abe0f82ddd6eeb7c0ac10406bd020bbb2041,0x5ab4f892d25819017b7dec0ce9206d37b7e727ae59bfb75cf9f83ef69ef26cab3eb6fbc94b2e2e5a00fbd82e0c2cddbfb5c78101ae2dc7166b86b86a7c4dae3c,0x19fcfc1f7a207bc8c6b1b67a07ded47c81f7b31ac6fb5c78101ae2dc7166b86b86a7c4dae3decfbefc78787df8f1ef6b4da6d6b5ac0da6d36ff7b4ed3b7bdad3,0x19cfd8d637cbe3220173f25f9725cfce673f3f7d9f19509a7c667e8cc93f28fa328cfccfcfe73399fcce667325a4b03202207bd819d440da73f9c9ec6d98dff7,0x325f9725cfce673ff399cfa328cfca3e8ca33f33ff33f33999cc9f27881248202972f45653aca729788139b1bec6fcec29fcfe7ef148409c8c6b1bef539fd202,0x10c6ee08333c9dc104671dddddddc15d44eeef0e881777c44850c322e71bfb7fad6b55765edeadfe73f9cfd7173e7f3f9cfe73f5c5c5cf9fcfdbb7f2f8cd4b9f,0xbbd59e903505dc670105dddf906306751136305de13ba20600820c016eddba135e5ce541243ce2104142841050a16085ce53f242ee0b102434f89082ee99c77,0x15cb03606cd7f5c54326b86b86b8b71c59ae1ae2defc7bf16b4969ecedbed6b5ac0da4715ad6b59f19356feb805338086304670119cf7f705c91063779d6499c,0xd3cb7b2f4b9f92fcb92e7e7339ff3d62749e39f934f46649f947d19467e67e6fce66ccfe67333977ddf76ced9bb77419019fdd77ecebb6f79edef25971bae7b7,0xdad25a7b5ad6b03647665be6d97395a6dbded61b1b56feb893e4fa49253dbb7fa3da7ce4a7fb7f6fff3f9fbda3d91efa0d7b3929eb9fb2bdbfae7c273face1f4,0x1b032033fbd81c006cf67f1024f5cb7ae7dabe0fbda3d9ded9efbcf4b5296803ef60b830b37f10db2e7ae59a7bc3d6b8b71c59ae1ae1afeb81b1b5c796a71e714,0x19ecaf7d6d9ce9eb9edfdbfae7c019fd4187b76fe5f19c02e7e4bf2c1067e7339ff3d62749e39f934f46519f947d10419f99f9bf399b33f99ccce68f67b7bcf4,0x335148b9b49762e4b9f9cce7fcb2c4e93c73f2696b4da6d6b5ad369b4e6d3f9b69da6dbded69cda72dfdbf8300610cde0bf41f9cfe73ff6fedffe10f061ef693,0x623915729161e93e428664decdecb0cab0dac367712992b379de4ded39fce7f66fedfed3f9fbda4e7b2acfadb39d2cb969b66f65cb4273b05e70b376fe5f1,0x167c4dcbedcaddbbaddd7729702b7704f4035ea7815756ecf8816eeb77674902ef02960529b02a9045c972c14aa3906b0c389bc0da8c41b68ca32de5392e02,0xae7c27efe179c3dbb7f2f8cd4922e7e4bf2e4b9f9cce7fcf589d278e7e4d3d19467e51f46519f9cccfe6fce66ccfe6733396f7661b8636edfffdbf85dca14f12,0x5bfb7f0b8ce05c673dbb7f9cfe73ff6fedffe73f0bcfded273d95efadb39d3d73dbfb7f]) (by decide +kernel))) (A (f8 n45d8_5 (Y n45h 398 2048 [0xda92b966f69b65cb42c179ada135acd6b366f2dd96acd65bb792eb352e6d25d8b92e7c9a5bcb5266b3599b4da6d6b5ad3699b65cb4db2e5ad59b79d4da5e6d59,0xb70610041841bb76e86b5aa1a8285082841050f88680f80d10a1ad6a86b0ac2a0b76e0c010613615066831b8ab0ac2b0974286b56f66f6ad6b5b376f6a5ab35,0xd64d25249292376f20046011cd015926c91c0aa02a02b24bc9a4d591b82dc10600c219810417e83406b5a834aae02dc16e0ae0300660d418035ad6b5a82ddbb7,0x1a48ddbc947b23d9106bdac94917246f2379172484817ad64855ed1ed24ac94a48ddbb76f256b5ad29491ec8f64924924924d249a4f2458ad24e3af9252493564,0x60b93084266c2135acd6b359acc213084c2b25d66a5c9725c9725cf9349f2693359accc26130984c213084cd984cd984cc26613309984c821b248f64a5d4923d,0x1e3decd70d71e5963de9c71fbf9c52cd2c7152c9ae2d25ab0b1ea2b42def6b03684db2ca2b4db7bdaccb7d9f2935658e2b5ad6108421084290acc2149841bcb7,0x35ac9ef6ba93dec0c80c3ded005fa0c2cf69ef2086d9f5b7de4a5a10b401f7b370616c0afcf3293d72cb9eb9eb968783eb966feb9eb9669638c06b8f7b57897,0x212b0ba86057de7a95d7bc3ddfb0c0ad67a156b07ed60b8b8b8b9558ae056b0acbc3dd62b534a5fdeab15a9855ac2ea158421082c9287bc2b0890507cc52f058,0xd61f5afd6beb9eb9feb8b9f50bfd6beb8b9f5a84ad4278409f509509e7ac568138ebe04a7fd425427b2acafb19ec0bb2cea6fd593591e0bfeac645b2f64bd595,0x1f294f2b4af94a3d7b4007ac804a82008c0239a02b59a023c954056a022e15692fe795a57ebf5ad6bf0cc17f7b4ad6befb5ad69f0f6eb9edfd717173e150bfb7,0x34ba7af5ed14d13d237a7a4747b47af506bdabda5172adeadeab95855eab5ac2af68f68f6af694ad6b5abd56b5ad294a3da3da53ca794f29e53cf162b4a71d7c,0x1f5cb7ae7da7e0fcdb37f5cf5cb35fd715489ae2dc7166b86b8f2cb1ef4e38fdfce2966a7c4dae2d25a769dadef6b0369cdb4ed36def6b236fb4dab4f8a3d7b4,0x192ca59f2685f0b499acd664b2592c966652cca59a5a966963094b592c6192cbc96b325a4b032035f7b033d881b52410db36c94b2e2e5a00fbd82e0c2d39fce4,0x1acd67d92c9f967b259337dbccd9839ff599839f32f33591eb51ca39472c0b0a16b352d2570ade5b9572669665a9605a8f35acd66b30814b098424bacd4b92e4b,0x66cd666cb6ccd665b665b666b35fafd6b5afa2c29f65f4ad7eb5a7cdf6fedfd73e150bfd6b0fad7eb5f5cfff5cfafd7d7173cbacd4b9f92fcb92e7cfa4f934ff,0xe023a3da3d941af6af692b956f2deab930a85e6b584bda3da4d5ed26b359acd669492decbd2e4b92e4b92e7c958ad278ebe4d266b35997b499bd901202404809,0x7fd8cf9346c998f5228e7c9fff3cfeddde66ee83feebade7fbaf5885fffeebbff6b5bedffffffe135f4d70d7153b53bff665bfd8cf6328f5ed28daf5ebda6023,0xb1bf591ebe3a7af7a7afea3468ffffdebfbf3f89ebd8df9fd7e7f23d48f5249f249f26924d22e1fe324bc9c7fdea4d1a13d9248f5ec67b3facfecfd2a1326c7a,0x187cffe7e85602602109e1027a104109e1027fac04aae413d94fd30187d8cf6020c9f29fb26cff633d8f9c90b160249f27bd3d4923d7f5ebdebfb3fc9e9e9ea4,0x1e38b34b1c55826b8b4969eced9bdad6b5ad6b5996fb3e826acb1c030fd3f5ea38083082a380c3edc16e0f830fd3f5e170bfa5e27e83800c3f3f88187ffffe10,0x14736c944ad36def6b32df6d1ad59eb851c76775472776ced9bb7767b4968666fee0b7f7b604ff3fca4f67e4ddd6eefd9d76d6ffb34b1c6035c35c35c5b8e2d6,0xcfef605e81b5277b67b3d2d4a59b8221b67a06167b3fbd49f6ffb57c1f5cb4fd73fdecd3de1eb5c5b8e2cd70d71e5a9c79c52cd3d71a35ae2d25a7b5ad6b036,0x51c219a199bbf5bc3011ce8013d4d71bb75c84dfb046b1c70363c570b76fc61c45426b1c6ac9719c11c11c1bb795450842109c2707d242a0b1c693da7a581901,0x12cd2fc252d8b94bf094ac2b0bf0865f85b6fedfffe79fdbbbccddd6eebb3fd7c2fffeebbeebbfffffffffffffe12be1027d4ed4efffb19fec67b18dde9ba3470,0x16e0b72d9bb72b952ad9410b4c75d98cb55932d4b3632228142e56066c49bada41b766c3b7185fc6e85f0b8702f46db295b0d83137568836ca396b2d8b69a5f7,0x4a172f16c3fe9bab641b651cb595b9419a5b172cd2c9322cca172ccb2408a5996657d44197fa6ebb37b50afada17adb4af6817afdcaded34b0b05cb597abd65,0x105b960085ca462b0b9681156172b705b967e102ddb95cb1573a0c4462b0799b830e6f72d4b3e66465cd3285cb3e60ffa6eb7106d86d86df8dd0be168dff4df1,0xd3dd0a157dded1ed2227b4a85ea8fca794a3da3da53ca794f183950a1be5001ed201ef47af68011804602a0225150a1be790d0a9582dc1a15b6b6d2d2bf72b7,0x1460a3102ccb04433644dd7020db0db0dbe39f8dd0be170e4e8db652b61cdb986d9472d6561419a5996696652cca5994a89512cc32cdb7b47b4f78660bfbd1ebd,0x1b17d5ad6b4db2402b4db7bdac0db9accb7d9f5935686a5c560dd0342beb6ceb995ed275fb95b82dcbee096b2d6504a0cea59d68ce75828b01e39cd199669610,0x20c80f37bd810b8365cb3705701859cb917d7d0a293edcdffef65cb4fdbfc2cc90b9be98903ed1b32e2b8935c5b8e2de5a9c79c52cd70d70d3082e2ae135c5a4,0x1a97983fe9bae441b61b61b7e3742f85a36d94ad87fd37574836ca396b29ee228334b62e59a593445294a52d4b12c8afb0832ff4dc9692d490436cdb252defef6,0xd1ebda0046011809809d0a1be790d8a9583740d0adb5b69695fb95b82dcbee096eabba2d7ee504bee0ae2e15cc1575a1855ac1e6e65c5c06bcd32b72c39abcc5,0xf1692d0b42d685a6da169b685ac0da1665bed06ad0e1ed1ed02e8c2e8e8f5ed2b3acded1ea0d7b4aceb3f29e528f68f694f29e53c61254286f94007bc804ab2,0x432c616e4b496a4821b66d9296f78581901842c0c01b4db370600c2c8d1fd0e293edff685a7eb9f0b43c1f685708dae2dc716f2d4e3ce2966b86b8685715789a,0x67364e5064a509942e584e019b426eba106d86d86df8dd0be168dece37c4a172f16c36144dd5f20db28e5acb184a0cd2d4b34b184b32d8b96658c252ccb32c61,0x25698a5698ad315a60cad337583308342b6d6da5a57ee56e0b72fb82172cc3585cbd5eb0b9516902172cfd206732b992ae7450a61ac19d122061084d2d4bc617,0x345c9036b050a9516206a17996a5985d93140a172c0336a4dd7520db0db0dbf1ba17c2d1b6c2e52f4cd86c2c9bac041b651cb595a628334adcb34ad314b62e5,0x1f06b506a0d415d7a820f83f542d70d701b61b7543606d2808a8f48a0b01435ac140d06856dadb4b4ae695b82dcbee095036b0b96bf72825f707dfdcae68ab40d,0x78e2de5a9c79c52cd70d70d7f5c56126b8b496adad6b4db23e2b4db7bdac0d8672ccb7d9f69356feb806406ab96283504b583504a56e08217f297ffe7e504afd,0xb24e17b20c87b19ec97ab2a124b496a4821b66d92965c5cb032035f7b021706def66e085c1859cd957e8c949eb96f5cfb42cdfd73d72d5f07dafeb8aec4d716,0x1afd7e95afd6b4f5cf6fedfd73eb0ac3e0fdf9fb7856b0fad7eb5f5cfff5cf843e10fac3eb5095a84f0813fcfa04f0253e012a13ea12a13d95657d8cf9bf564d,0x8300bb72d4ab930bcca59cc336c4dd7720db0db0dbf1ba17c2d1b6ca56c36184dd6220db28e5aca7c08a0cd2d8b966964e916652cca52ccb32bee20cb0dc9b,0x1ba7af5ed207c8a12b8a6c2b59b093c558421085615a4bf9e569582fd706856dadb4b4ad70adc16e55c04b596bf72825f707dfdcae70ab9d2027ebd60aebd1e2,0xae55bd5bd572af68f6e9ed14f13f60fd7ec275842b5841ed1ed1ed5ed295ad6b4a5210ad6107b47b4af04f6b4a794f29e78b15a538ebe794a794f29e5695f294,0x10610842132c2700eadd436c36c36fc6e85f0b46db295b0eadd436ca396b2c6128334b52cd2c612cca5994a599665970cb56ded1edd3da51ed1ebd41af6af694,0xd78d78cebc6bc673aceb33e65395e539d6b39ca12ace7836737a9ce739cbd675e358350685ad752d2b5c2b705b957012d65ac2e504afd06732d6b9d6b582baf5,0x820c210841d855541dad6b57b5ad6b5ad58daa372ad6b464ab5ad6b5aa9f2c1af58367f13d4e73ad6b59d675ad6b59cdea73ad78d6bc570f1af1ad78f1ad78f1,0x2ddd9aec01802eb7741473a3a4648e7a82ddd6eeae020bae83004185429d4753be3b477c768ebaebaed4ed4ed429dac6553b3c213cd05bbb35d8020b775d8030,0x5daf2553be3b477c768ebaebaed4ed4ed5fd3b590aa7678c3593cdf6eecd765e97fbaefb0106cebd8cf75f795557f4ed1d6d05bbb405d05d05bb77418033c01,0x82eba0800414602a022713ba36aa9e9da3adbeddda7bbeefb76ee836740ce17f6eeb7761e17f75bbbee74a7fa4a5186fae7b775bbab9feddd7573ecebc1fabfa,0x17a05bbaddd6f005bbd02eb775b82f677af4f67a82ddd6eeae020bae8350414753d75ed4ef8ed1df1da3aebaebb53b53b53d3ba36a7677af679a0b7766bb2f881,0x1778dbf8ed1df1d586f475d75d76a76a76a9bb3a9d9e68cf3516eecd7571145bbaecd88cd19a28a28bb3aaa9bb475e82f5da0347417680d28e82f4f417b3beb7,0xc210856113c9d7e05554b0ed1d6d9dbbb49dd9dd9dbb7767baba9c2eddbbaddd83753a4c75bbac9ce8ce73cd16eecd75711079863addd4668cd1a8db93b5e8aa,0x67ab76eeb77571baebb76eeb7767313783f6b0a961dc0a9df1da3be3b4765dd6eeb776aed4ed4ed4b0ed652a9d9eea13cd6eddd9aecc126f06eddd6eecb226f0,0x1f2947af6801bb79604011804602602747e25e79fd528eb6ceddda4edddba9dbbb59dbb776785d4edfddbb775bbab8de0de199bc33376eeb775bc1be04f5a4c55,0x19debd9e6b76eecd76619376eebadc023008c0540450277557aaa5b0ed1ebda51ebda60376e8ded1ea0d7b45c6edd72b3ace8f68f694f29e53ca794f3faa5662,0x5ebd7b3ab626e176eddd6eebf5bc1be03775bbaddecef56c3d9eaddbbaddd5c6ec6b775bbadeb8154753d75ed4ef8ed1df1da3aebaebb53b53b52d877557a9d,0x1768ef8ed1d75d75da9da9dabfa76b3954ecf07193cdf6eecd760e7fb775d839ec838c839ec67bb072aaa0e3b475e886cef5d7b47b3d1d10d9dda3d9e94767c0,0x4a5295a62b4c569aa2b4ced1d6df6eed3ddf77dbb77674a64a69c2feddd6eec3fdd77dcf94ff4a8929bd73e6baddd5cff6eebab9ec84be9097d5fd3b5f0aa77c,0x6052b774b06f813bd52b27a9eaddb95b9571bb76eebb39c9bc0a5854b0ee054ef8ed0be168ebaebaed452bb52c3b5a0aa74a39679a56e59a5698a56ee95a66e5,0xf8ed1df1da3aebaebb53b53b536bb94d53b3bd7b3cd6eddd9aeb6b76eddd75b5b806d00da02a01b5d6daaa6d76856d9db9693bb3bb3b76ee9472cfee59a56e5,0x1765997b20c87b19eebf22aaa58768ebd9debb49e8eceed27a51d9db5ebd7b385dbb775bbb06eddd75bbd9deb6bd9eaddbbaddd5c6eddd75bd702a8ea7aebda9d,0x3efeddd6eec3fdbbaec3f027fa584f5eb9eddd6eeae7fb775d5cf87bf7ea587702a77c768ef8ed1d75d75da9da9da961dad2553b3a364f37dbbb35d98e5feddd,0x3ffeb9f5fafd1e847b409e7ac568138ebe04a7f8409fe04f027d425427b1eb2937eac9ac9905fec67b11b11fb19ec97f19509475b7dbbb4f77ddf6eddd9e08e7,0x6a7677ac9e6fb7766bb324bfdd77d88d88fd8cf76072aaae9da3da3df41af6af69ef69f74f7dbf886fb7f5cfa3d7b40bfc2b5ac3fd1e07bda3da7d5ed3e94f5c,0x6aaaaed1d7bef5da7d1df769f4a3b3bd7b385fdbbaddd87fbaefbd9fee9efae7eca75bbab9feddd7573ebf5fa9ebaf6a77c768ef8ed1d75d75da9da9daae9dba,0x359c2feddd6eec3fdd77eb3fd6bedd73dbfb775bae7d7ebf555dad4ef8ed1df1da3aebaebb53b53b555dad4ecf564f37dbbb35d839feebbec838cb3af633dd97,0x7d8df637e7614febf5fad4256a1170ff109509c7fc204fa84a84fa84a84f655959fd59364cb2ff633d89309923cbd8cf64bd59509476beddda7bbeefb76eecf5,0xe06d4ecef5ecf35bb7766bb3389bb76eebb2d09bc210842b08a44ee06d552c3af5dac6fd5db5fabb7ddb5f6358dfad6b55785f576d5daf5feed76fd6b56358d,0x17693d28ecef5ecedfddbb775bbafd6f06eddbb775d6f06ef677a035ecf56eddd6eeae376eddd767413783f6b0a9ebaf6a77c768ef8ed1d75d75da9da9da961d,0x20b775d9d240c0a5806b0de006df8dd0be168d86d86db652b61ac3781a1b651cb5cd2b72cd2b4c52b774ad3025294a5698ad315a60cad337475ecef5da4f4767,0x4870fa13b5db2d4a5893d60dc1af4438b8488722a13d606e8dd1a035ea856dadb9695ba0ba0b76ee96b2d6dfdcadcaddd6f00702b7a01af55d5bb72b72ae37,0x19e24ccc90b13b5db3aca7293d60dc1af4f4035e806bd3d4be8de2ed9776f17ad1aed76bd3d3d3d3d68d01af581ba35e8871e9e806ccb0d3744ed9bb66894d02,0x966966a114ae941294a52d4b52cb865ab6035db57aabb40680d01aed7a7680d01af4f4ed7a7a7a7a54251d60d5425835e9db3fc9e9eb030302ad0098d76d5db3,0xcbc162b42d6b6e5a56e82e82ddbba5acb5b70b95b95d2b706b5d6b5adbd5b82ddd76a0d4a5a8756ea1b7e3742f85a361b61b6d94ad8756ea1b651cb5cd2b7,0xcdfa17f53feb8b7ba6f5ac2ea10cd0ccddbbf61815ad2d2ad6addbce6283f6b0aac5702b5976edeb0acbc2ab15ad455ac2ea158376f308a10842158456283f32,0x21723017a5c4176ede7e13a0274253a6044626b8ddbae3232985e7fd7f5c6be97f5c570b76fc7fae217e33feb8d6b2e3399189cd529b76f2d8a6179c9429ce73,0xcd9a14e9a94d9393252985e30cf670dc171afc5b39c570f1d9ce3b39c42fc66c34b8d6c2e339c619f579c619c619d8bce30ce739ce30ece4e30f16e461bd2f2,0xce73f7dba9cfcf7985fec7d692f9fd669c6245c67339fa328cfca3e8ca3333999cfce667f3f9cce67fd5e61987ab85e610bf570ba3020bd3227445d5e74dca61,0x20fbd9638fbf1ec7b1f69b4dad6b581b4da6d5a7c5a6dfef69da76f7b57eebea9cba4e7a70afe5f192b973f25f9725cce7f39fffffcd393f2bce7c672f48bc,0xcda9cce66d49692c0c80cbfbd81a7c40d9ae3c080d716e38b35c35c4e7f393fd8b7b1fef3f9f83f3e1a9b5c3c32f3de4f7b3c394def2796f63d8b15c1f7b5562,0x5a969a69a6a5a99cfe726ff61af63ea114fe7e87f8ce5e21793934da7dba9c9bc6bd8f61a2ba19b558890cdafeb8cdaf63d8f465196a51691946666d3539f99f,0x881251a3ae75da46852b1355dc90a368eb9d72cb101a6a6c116897216d168b489689659659601a5d645802e1d935266a4cd219321aaa32690d3f242d35c6440,0x5a690a1102492a013daa909a4350490b4ec884076245b420342016e909ed2c4090b3aed1d72ea1956b52d096f1ca8f189af1ae3f0406a8d3da3c2291b5a7d6d,0xf9e71f38f9c7ce2e98bc7de2fafafb5f2bc6bc6bc6bc561638f97575e22e7d491796e48ba4d245cafc566179e4682e3c572156b190b8f1e3234d34d48d48d21,0xd66f0d6759d6759d67c7c759adb36b35f6cd7db3454d14fb66bed9b35f64213ed9afb66bed9cd8ca4fb67e5d5d79e5d5d78a948af5288aee98bc7df38df7c,0xd5b5b6b56d6daaa7215544854d7dabecdacd434536a794d153453a72]) (by decide +kernel)) (f8 n45d8_6 (Y n45h 398 2048 [0x585769a914413d8cfadd5d56b757555504b154c962afbc78ebc6bc6bc6bc6bc5d41566fb59d6759d6759f1bede33ba9d67c73e39f1cf8e7c759f1f19f1ce7c73,0xc662bb4572ba168ae10aed0469a69a6823413c6b8b5e35c5a2b8a6fd1b26f6bfda2ba73eab921ff61a9fd7e6d0a141192660a6698c6988589c9b4954993615da,0xcea86b5ad6b30caf39d6bc625625621f628886712a1cc394451271039871225430e4594489389393352668ae864c84ae9c2bb457435608ae87c935d357526f1a,0x59244995aaa918413d8cfaa1aa1f03ad6a1f95f603470486a1d612421d43aaac20d08755c90ce61875e350f88684343e07c43f03e2187c430f8875aceb59a1,0xfb1556b5aabd2fad55a8afff555f554256a09e55c6af2ae3555c6aab8d5504a8256bf5affb1ec7fb1fec55508a7f5fafd6a11956567f5aa754cc2ffaaaf624e2,0x3ec0750e751c90a172aaaa7e484ae1865758585889a36215e71375c3987348a2443ee55552e090c40c3891303430e4694488b88a245e2f2aafd6af3eafabfd8,0x1f03bad1b741f857a90d484ae57a832b865755a5198355a4195eaab045742180d2b80d0cafe07c43f03e218781b50781b5061861baa22be8dc0dd1a57ab412,0x7fae70ff5ffae70bebda3da3da7f5debd76854f1f7ca550c156a011c3fd7a9c2f68f6bc13da51f7cf26c950e13f0470cb92384e1384e1a3d7b4386a70c5f2,0x1ad58906843c0435c00eb50ea1d6b5d6b5ad0d6a86b5ad6b50d1d6b125c30eb12b1e25710fd14442022543001ca3289b39103d9c0e244ac4ad3cf294f3ca2ae2,0x8d3d6b380ad6a0154cd2a878daaa97441e35279078dd7d56b5ad6b54218686b435ae81f81f81d03a06fb5ad750ded2b59d70d1c921a875d89086186187755875,0x7caa9552aacf5aa93d55555553d539d73af50d55434f755ad6757c55ad55a91d55815556beaa3555a86acf5ad673ae75ceb9d73ae75eaa8655ad6b5a8d2f5555,0x1ade806bd575684475c3a87524aa4121432555550490a30c3471006861cda28958f12b011375c3001cd328910fd95554bb2431030e2445c651231156a352af2a,0x2b0b03503f03f03a0740df5b406d6da1bda60575061d554f5568d1d41861861ff5eb0ffaf5ab22c00d591068eac04685db10c180d0c6c0]) (by decide +kernel)))))
  have e8 : 393 = n45d8.length:=by decide +kernel
  have f9:=S n45cfg (nx:=n45x8) q8 e8 rfl
  have q9 : L n45T 9 n45d9:=(f9 n45d9 (G 1407 n45g (Y n45j 398 2048 [0x64f870e126098266614cb287190532ea1d27c1fa49bf431cafd0caabf431eafd039fa19257e86517870e1c03b8070707070770e01cc3178072b55e0fd1fa700e,0xeb7124cd8af0a3c0e693a31225188358a66968ae1535cb114565a9a85336b456729aa589a21c7344a31220751d6cd2aeb727c382f41c3526645438cca871935,0x9cc6a54d12a4e69d4d0a99c535ea6996218e5398daac439a224e7344c8310e6886814e6368b10e689adc4d6f5b891225134abadc4d6e26b7135b89adc4d6e244,0x313131345832ae25898989a2b0962626e121d13131345db891313134557ac4c4d1891312939cd44d8299f5398e635aa6794cead1366b44d5a9a35348a731b25,0xd2098279ce4a8279d6da4f9c13ce09e7a413ce72173d5a4ea4e0ad2939c05a4dbad26fd69abab37ca09d209e75eeb2713131347870898993a2bfd6268adf588,0xc4445159eb111344386c4a3106c45155cacc4a31198849d275138aa6e952724e386a6e54dc2d138eb44e129bc537ab49c6549d4c4c4c4c4d18989376b49c45,0x68398a939d056622219a03868d25c6e624e3591a359cc0e1a7497306b3433432939cf5643c3ce5ab27395939aa3590e1b27444511aa24e8b02588a31110caca5,0x7551a9fd47556176c41c3a8cdc17a8893661a9366590b26ccb4164d9ae121cccccedc4666655ab26cd124d9a8ded1a2866866e2ee2ee2e228c4323545e9d15bd,0x593b0b7d168ab27656fa0733106c467208d8888664c2dd7a5e87434bd330d24f449f538333e939d757c69fa2166666a351a8d46a7085dbb9ba8cda9273acbaa8,0x2789620d883620d6468d6621db51a785620d668668675b675bbe97d1988cc407eb6ceb6ceb6359d6c6c9b3c28e0cc9d0ba159334b7d1792b27696fa4488cabc5,0x695e0a7d555222229e01c7b573c4a5db887d973e41a54f2d31298949d95a68edbedba28668655195464eead1db67817b6e83b8a6dd4efa9de56551519a0c7a8d,0xadbce0feb3c46754cf49e65ce7dd73d5b6dd235499c5a4f62d2a94c45357567a941fd527ad73ae75933dea35c29e1c0f9ab6dc9d2b954f72c4d2bcd4f829e55,0x245c48fb84c4420a45e418f53abedc48f89ed9da58f1a6db6db1a54885488548854883d2a3549f456dba4f42d27c569883ceb107d55522291a320b9cfc2b6de7,0x4ceafb680d63fdb545488f6cfe2fb68097db400be2fdb402a45ae3593412a35c23f870418b76c9c7c44447b02541eaa8aed502ac4c7ad4540ea79563f8072045,0x2a9111e7fd46aed41ab768d479b95370a8295032c79fe5885441caa9103464548b424b769171e45f8b8fc7d2a2a117e2cfea9168457c5917edddbed8d4799e5,0x68d546a7f5216585db1070ea332de593665e8b26cc34bd2ba593665aab26cdc0399999db88cccca7164d9a249b30d47ddb1e7ed5522151042c45c5dc5dc5a0f5,0x34bb7110cabf129e01c8695fd6d102d30af5d4502926bd331fb554a1506a893ea70667cdd2be8615f547e8859999a8d46a351a9c2176ee6ea336a33eba90baea,0x17c63e31f184d436afa2657eacf6926eb74eb74eb74eb70ff5129894a205abd6c653adbf274f07f85326fad65a4cdabebd569897e2293b0afae45a621f891290e,0x3c03b807070707073b7c38296552abc38211c108e01cf9e9ea79e9ebe7f14e5aa245446a87950faa1d526a2557d112d24d26a1c57cda442a6d19257d13aa78c,0xc46623310cf0e1c38700ee01c7f543918a8722b5e1c3870e0098268c15172871e6545ea1c8470423821068150845aa841db54203908436a8422c5e1c03b8700e,0x2cbec9a15651b2c407a546c87a1c57d946aa8d159466a3190e7e4df886469f936569aad258888886582aaf6588888966222195e0b10f873f11988fc432a5159,0x6262626244c4c4a93589898989131312f9e9ea7b27ac9fe58866222191a4f470afa79bb57d1bac41e7588887e2197c39f1a4f18f8c7d97c632f873e8e553d93d,0xc7be323c63e313c137d212be9e7a7afc79a25fed8ffed3b8bfda8f97fb53d1eabe8f1460c04df93898989e1132712b096262622262625732c4c4c4aff589890e,0xc9a575931a931a93e1c382515e1269695db9349ca93564d2ea89726fc79ec7be7a7afc79cc5480b1e8ed53d20aa7c4c4c4c4c4c4c4be7a15f47eaf826fa4354f,0x8d23b5378a96152928d1e954aaa35b09ec26edf01ae0ed8d3b68ad7825b576f809668d44b49ea259dd512c684b43ca87544b496a92544b48eaed896921782545,0x19366d4691752505d546aa3521f57f524c5494b0bb620e1d466592b26ccbe164d9a224d986a4d9b82f5c0399999db88cccca49548aaf4cdadc45e998ffa8d2595,0x188c355db89adf088cdc24f849b3330d498d49b30d5035449e2d93e127c24d99f37aafa5357c69fa198c9ac9f0852e2c9f0ea351a8d46a353842eddcccdc24c4b,0x14d4a99d523abb7c1dbe0eda3c537ca9a55332a3353d4a9a1532ac4d6e26b7135b89adc4d6e26b7adc4d6e22645d6ddbe11387088edc432de23b71320c476ddb,0x8269f953e2871eb54faa1d135b89adc4d6e26b7135b89adc4d6e26b71380770881d103a20744c83103a2700e61cb103b5be111dbe1c1db76f87076d0029cd5,0x5442a805a53b2c427554e8a7656960eaba5546aa85588a6244a780726b5cf12976e228e5ce1d4eb688169e1c3870e01dc03900a8727f50e490bc3870e1c013,0x3133c4cf4a2c5cea3d73d5b9fadeb74eb74eb74eb74eb74eb7129440b4eb712ad3228edd6e26b74eb79d3dac9a7954f4bc29e1c145ab9f274a7854eeb134af95,0x59d6e2193aaae7b9ea1d50b2b9ee7a845404a7395452a835496a931524aa4a5a5462b9ea096947ab4a895a51aaa345a5432a815a621945cea4162675b79e267,0x1cc0e1aa6d7306b3433433adb3adc46621988881fadb3adb3ad8d675b1b274443235449b29cd6222195f4b1110cc488ca6f58888656bac444339046c46620d88,0x536ac4c7ad85546aa0163c38cb7891f1220747eb669575ba2f6f68a19a1988662191aa2f54d2ded08f94dfaa995530acc444334070d1a4b8dcc1b983591a359,0x1c7d44eaa222d5ea955ac4eaa26b7135b891e69575bd6e24489adc4d6e26b7135b89adc489adc4934e4bc23f8755271f12247c427053b4b1eba9552ac447a6e5,0x311999b5b5e8eb2c7f551e85d7aaea9522a0358f39eaaa95542c7a4f54a0bd52a95ea9512c79c0554eb1e8d94f62aa65542b10caaf54ab1627551ebade247c4,0x5fa2166666a351a8d46a7085db43a9d45ea249ead6f56b7aa8d546a7f56b70eb620d6fa8cc9c564d997dac9b34449b30d49b326c593665b2b26cdc0399999db,0xe7a6233c2203b3bb711133c407d0cd0c9a656550ab21e1e885696540ad3119454acc466203d32a8d643b3c2bd0e8697a661aa06a893ea70667ce0abead15f1a,0x235452ae16f6947eb4ab75a621988a6215cac426359388a2219e03511449b29896222595f8b1110cc444327c96229a03b38d25f3adbcf999d9ce359a43b3b085,0xd28b973b0a5cf4c48fe08c943b3dc2584ac4ce1d1f4b554ab458f34eb4c7d277969530b5757123d14ad3129500b1f4a665014a53e2e7a2f6f68a19a198866219,0x189898958eab155602a375a55fad298564d2faa605e11fc382c356aa4e3e262626211d29e558f5dcaaf96223e262625aa32cb9d85ab559e3f380a47e3eb380a67,0xc9c4859ba8cda8d4aea544baa8d546a444b4ea504b4b322859388bd0e9db107084ebac7b551e8615aa6a95eaa0658f3a0ab19560ac7a5254a6b4ac456aa989,0x2a0d594cea3590e1bd466ea330d5035449f517ae1264d269349a95964d99222c9b32fe593668893661a9366e126ccccccd46a351a8d4e10bb7733370930e85db,0xc7c43310b7162198964fd2c42ed588886680e1a34971b1e37323d91a35988c870d8836219cc0e1ac3d7306b34334326ad598f0f0f88c9e4566233101e88d59,0x9ad5655228787b31e35938926cccbeca84585db100743447dec78d50cd110cc447c432b75622224e888646a8936505ac447c444323545eadb5bda23ce12ada5,0x599366426b26ccc0564d9a224d7aea70667ce1abeaf559887d9663f2b26bbd64d99999989ac9870eae6b9ae6b999b8498742edc9c4ea3503a176d01d705e9999,0x2f8c7c627a2f57d882be9e7a7afe2b35eb8ad532c4c567615f88faa0553eb8ae215315aa4462b4f50cafa68518313eabf27d4e127d4ea2f5112682162198888,0x9d35608afaec55d6af9e9ebe83955221516e2c41f553e4aa895553d78abe9e7115f57eb1110fc43e7d5552215cac43e65d5f628a9e31f18fc47f20bf11f0e,0xbf4753a83ab9ae666e1261d0dc264e2751a8d46a7085dbb9ba8cda8d82ea8f6636cb27124d9b551aa8d4fea50eb0bb620e10be7a7afc9bfc1fe0fc9bf12f9d45,0x1562aac1620a4ea9d6209df5882a65620a7a8957d34a8c189f95f93ea2f5c17a66e0bd7519a3e81a8f6688931a5eba9d4e0cd1e7155f8f66394b26bf564d99f1a,0xa0a549d6d2a5854f600a9f1313131313134563aac55580af9f157d5babe6615f62aa9f11f0ea3128873e31277c63e313d182bec455f4f3d3d7e2441336b46251,0x1334b46251566aac970b366a93aaa5550b10a8a91185a245c2d452e169a970df0b4fea1d274783fc28c9bf44f68bf131345f3d3d7d0aaa14588a2c1168c42e05,0xa45589a2c1168acd5598a9014e3aa4eb19560ac42a2a440d19950e62ca0dc3a261be41a3128870723fa49c3a215152230dd18a873125c370ec2c1be1635130b,0x51b9e0546ea6951ba25546ea3151bbb7c11bf0e127478037e1464c6a8837a2351111455221522107aa0b55441eaa911456eac44425951a06ec0d41b8d2465,0x7870e1c3870e1c106a9d15606ab6d782565e09054e32b005588a8e14fa2af15570bc3870e1c382c26b09f0e1c3870e1c387076f87046fc11bf046e6c951baa95,0x1e111db88edc476e23b711db4b6aedf076f83b69094e42b115614a8e54fbab105610bc387089c223b710da2c4556b10f0ac4536b11db89114bac4888996228f5,0x14b8b27c387093486a72558aab0b51a3f0ac5146a27089115b2c493e1124e21b5588ab1621e2588351113ac4520aedf0e0edbb7c383b68454e92b12561eb13870,0x7870e1c2244e127c3849f089106a4f80d0d313593424a34c594692f2f089c2270])) (by decide +kernel))
  have e9 : 33 = n45d9.length:=by decide +kernel
  have f10:=S n45cfg (nx:=n45x9) q9 e9 rfl
  have q10 : L n45T 10 n45d10:=(f10 n45d10 (U 512 56 [0xcde7035ac0d6973590d56933394d468c358e0d6b8341a9b4d8321a0c868321a0ce6035ad0c8682c1a0b6882d8f0b6842d930b6802d970b67c2d9d0c85b3c1a,0xc906835a9cb06835a7cae4757a6]) (by decide +kernel))
  exact hh5 n45B q10 (by decide +kernel)
def U0:=0xf505f0fa151510fa
theorem B0 : baseOK U0 n45R [(0,0,1),(1,12,14),(2,0,4),(3,1,9),(4,0,16),(5,13,45)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n45R U0 11 :=
  hh60 (show hh23 true n45R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xcb8743) n45B n45L (by decide +kernel))

def raw : Nat:=790961202647461637
def wit : Circuit:=⟨[⟨.or,[2,0]⟩,⟨.and,[5,2]⟩,⟨.or,[6,4]⟩,⟨.or,[4,3]⟩,⟨.and,[6,1]⟩,⟨.or,[7,0]⟩,⟨.not,[8]⟩,⟨.and,[7,3]⟩,⟨.or,[11,10]⟩,⟨.and,[14,9]⟩,⟨.not,[13]⟩,⟨.and,[16,15]⟩,⟨.or,[17,12]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh73 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=1) (p2:=9) (p3:=45)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_128270__k13

theorem PEqualNP.Outside.V_meta_128270__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (790961202647461637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (790961202647461637 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128270__k13.upper, PEqualNP.Outside.V_meta_128270__k13.lower⟩
