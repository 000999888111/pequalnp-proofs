import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128310__k13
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
def Wd : Index Nat:=(IB 106 (IB 53 (IB 26 (IB 13 (IB 6 (IL [0xfcfcfc,0xccc0ccc,0xf000f00,0xf0f0000,0x33003300,0xcccccccc]) (IL [0xf0f0f0f0,0xfcccfccc,0xfcfccccc,0xfcfcfcfc,0xff00ff00,0xffcccccc,0xfffcfcfc])) (IB 6 (IL [0xffff0000,0xaaaa0000aaaa,0xeeee0000eeee,0xff000000ff00,0xff00ff00ff00,0xaa00aa00aa00aa]) (IL [0xaaaaaa00aaaaaa,0xcc00cc00cc00cc,0xcccccc00cccccc,0xee00ee00ee00ee,0xf000f000f000f0,0xf0f0f000fcfcfc,0xfa00fa00fa00fa]))) (IB 13 (IB 6 (IL [0xfc00fc00fc00fc,0xfcfcfc00f0f0f0,0xfcfcfc00fcfcfc,0xff00aa00ff00aa,0xffffff00000000,0xffffff00f0f0f0]) (IL [0xffffff00fcfcfc,0x30003000f000f00,0x300ff000f00ff00,0x30300000f0f0000,0xa0a0a0a0a0a0a0a,0xc0c0c0c0c0c0c0c,0xccc0ccc0ccc0ccc])) (IB 7 (IL [0xf000f000f000f00,0xf0303030f000000,0xf0c0c0c0f0c0c0c,0xf0f00000f0f0000,0xf0f0a0a0f0f0a0a,0xf0f0f0f00000000,0xf0f0f0f03000300]) (IL [0xf0f0f0f03030000,0xf0f0f0f0f000000,0xfff0fff00000000,0x1100110011001100,0x2222222222222222,0x3030303030303030,0x30303030f0f0f0f0])))) (IB 26 (IB 13 (IB 6 (IL [0x30303030fcfcfcfc,0x3300330033003300,0x33003300ff00ff00,0x3300ff003300ff00,0x3322332233223322,0x3333000033330000]) (IL [0x3333222233332222,0x3333333300000000,0x3333333330303030,0x3333333333000000,0x33333333fcfcfcfc,0x33333333ffcccccc,0x3f0f33003f0f3300])) (IB 6 (IL [0x4444444444444444,0x5050505050505050,0x5454545454545454,0x5500550055005500,0x8888888888888888,0x88aa88aa88aa88aa]) (IL [0x8a8a8a8a8a8a8a8a,0xa0a0a0a0a0a0a0a0,0xa0f0a0f0a0f0a0f0,0xa2a2a2a2a2a2a2a2,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaaaa8888aaaa8888]))) (IB 13 (IB 6 (IL [0xaaaaaaaaaaaaaaaa,0xaf0faa00af0faa00,0xb0b0b0b0b0b0b0b0,0xbbaabbaabbaabbaa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00]) (IL [0xcc00cc00ff00ff00,0xcc00ff00cc00ff00,0xcccc0000cccc0000,0xcccc4444cccc4444,0xcccccccc00000000,0xcccccccc0c0c0c0c,0xccccccccc000c000])) (IB 7 (IL [0xcccccccccccccccc,0xccccccccfcfcfcfc,0xccccccccffccffcc,0xccccccccffffcccc,0xcccceeeecccceeee,0xcfcfcfcf00000000,0xdcdcdcdcdcdcdcdc]) (IL [0xddccddccddccddcc,0xe0e0e0e0e0e0e0e0,0xeaeaeaeaeaeaeaea,0xee00ee00ee00ee00,0xeeeeeeeeeeeeeeee,0xf000f000f000f000,0xf000f000fc00fc00]))))) (IB 53 (IB 26 (IB 13 (IB 6 (IL [0xf000f000fcccfccc,0xf000f000ff00ff00,0xf000fc00f000fc00,0xf0f00000f0f00000,0xf0f00000fcfc0000,0xf0f00000fcfccccc]) (IL [0xf0f0f0f000000000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0fcfcfcfc,0xf0f0f0f0fff0fff0,0xf0f0f0f0fffcfcfc,0xf0f0f0f0fffff0f0,0xf0f0fafaf0f0fafa])) (IB 6 (IL [0xf0faf0faf0faf0fa,0xf0fcfcfcf0fcfcfc,0xf0fef0fef0fef0fe,0xf0fffffff0f0f0f0,0xf2f2f2f2f2f2f2f2,0xf300f300f300f300]) (IL [0xf3f0f3f0f3f0f3f0,0xf3f3f0f0f3f3f0f0,0xf3f3f3f3f0f0f0f0,0xf5f0f5f0f5f0f5f0,0xf8faf8faf8faf8fa,0xfa00fa00fa00fa00,0xfafafafafafafafa]))) (IB 13 (IB 6 (IL [0xfc00fc00f000f000,0xfc00fc00fc00fc00,0xfc00ff00f000ff00,0xfca8a8a8fca8a8a8,0xfcccfccc00000000,0xfcccfcccf000f000]) (IL [0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0,0xfcfc0000f0f00000,0xfcfc0000fcfc0000,0xfcfcccccf0f00000,0xfcfcccccfcfccccc,0xfcfcf0f0fcfcf0f0])) (IB 7 (IL [0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfc000000,0xfcfcfcfcfcfcfcfc,0xfefefefefefefefe,0xff000000ff000000,0xff000000ffcccccc,0xff000000fffcfcfc]) (IL [0xff005500ff005500,0xff00aa00ff00aa00,0xff00cc00ff00cc00,0xff00ff0000000000,0xff00ff000000ff00,0xff00ff0033003300,0xff00ff00f000f000])))) (IB 26 (IB 13 (IB 6 (IL [0xff00ff00ff00ff00,0xff0c0c0cff0c0c0c,0xff0cff0cff0cff0c,0xff0eff0eff0eff0e,0xff0f0f0fff000000,0xff333333ff000000]) (IL [0xff333333ff303030,0xffa0a0a0ffa0a0a0,0xffaaaaaafca8a8a8,0xffaaaaaaffaaaaaa,0xffaaffaaffaaffaa,0xffccccccff000000,0xffccccccffcccccc])) (IB 6 (IL [0xffccffccffccffcc,0xffeeffeeffeeffee,0xfff03330fff03330,0xfff05550fff05550,0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0]) (IL [0xfff0f0f0fff0f0f0,0xfff0f0f0fffcfcfc,0xfff0fcf0fff0fcf0,0xfff0ff00fff0ff00,0xfff0fff0f0f0f0f0,0xfff0fff0fff0fff0,0xfff3f3f3fff0f0f0]))) (IB 13 (IB 6 (IL [0xfffcfcfcfff0f0f0,0xfffcfcfcfffcfcfc,0xffff000000000000,0xffff0000f0f00000,0xffff0000ffff0000,0xffff2222ffff2222]) (IL [0xffff3300ffff3300,0xffff8888ffff8888,0xffffaa00ffffaa00,0xffffaaaaffffaaaa,0xffffccccffffcccc,0xfffff0f0f0f0f0f0,0xffffffff00000000])) (IB 7 (IL [0xffffffff00fcfcfc,0xffffffff30303030,0xffffffff33003300,0xffffffff33330000,0xffffffffcc00ff00,0xffffffffcccccccc,0xfffffffff000f000]) (IL [0xfffffffff0f00000,0xfffffffff0f0f0f0,0xfffffffffc00fc00,0xfffffffffcfcfcfc,0xffffffffff000000,0xffffffffffcccccc,0xfffffffffff0f0f0]))))))
def n0T:=0x6a6a6a6a6a6a6a6a
def n0R : List Nat:=[0,1,2]
def n0E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n0B : Bp n0T n0R n0E:=by decide +kernel
def n0Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : hh0 n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t : Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X:=hh2 n0B n0tp (hh1 _ _) (by decide +kernel)
def n0w : Code:=(J (J (V 92) (J (V 228) (V 83))) (J (V 79) (J (J (V 37) (V 113)) (J (V 212) (V 214)))))
def n0d1:=F Wd 212 ((U 128 73 [0x29cf]).take 2)
def n0x1:=(B n0d1)
def n0d2:=F Wd 212 (Y n0w 228 256 [0x9f9713])
def n0x2:=(B n0d2)
def n0d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3:=(f3 n0d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact hh4 n0B q3 (by decide +kernel)
def n1T:=0x3e3e3e3e3e3e3e3e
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
def n1t : Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 5 3 n1X:=hh2 n1B n1tp (hh1 _ _) (by decide +kernel)
def n1w : Code:=(J (J (J (V 212) (V 228)) (V 113)) (J (V 92) (J (J (V 36) (V 79)) (J (V 103) (V 123)))))
def n1d1:=F Wd 212 ((U 128 73 [0x3ddc]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 212 (Y n1w 228 256 [0xce893])
def n1x2:=(B n1d2)
def n1d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x39]) (by decide +kernel))
  exact hh4 n1B q3 (by decide +kernel)
def n2T:=0x3eee3eee3eee3eee
def n2R : List Nat:=[0,1,2,3]
def n2E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n2B : Bp n2T n2R n2E:=by decide +kernel
def n2z0 : List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n2Z : List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : hh0 n2R n2T n2Z :=
  (show hh0 n2R n2T n2z0 from zCons (mkMap (m:=0x6142) n1B n1L (by decide +kernel)) (zNil))
def n2C:=(BC (C 65536 3 131072 30 [0x4008a00420000]))
def n2X:=cutIndex n2Z n2C
def n2t : Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 3 11 5 n2X:=hh2 n2B n2tp (hh1 _ _) (by decide +kernel)
def n2w : Code:=(J (J (V 113) (V 159)) (J (V 228) (J (V 79) (V 92))))
def n2d4:=F Wd 212 (Y n2w 228 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4:=(f4 n2d4 (U 4 256 [0x9]) (by decide +kernel))
  exact hh4 n2B q4 (by decide +kernel)
def n3T:=0x7e7e7e7e7e7e7e7e
def n3R : List Nat:=[0,1,2]
def n3E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n3B : Bp n3T n3R n3E:=by decide +kernel
def n3Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : hh0 n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t : Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 0 6 2 n3X:=hh2 n3B n3tp (hh1 _ _) (by decide +kernel)
def n3w : Code:=(J (J (V 92) (V 113)) (J (J (V 212) (J (V 70) (V 103))) (J (J (J (V 36) (V 72)) (J (V 123) (V 228))) (V 79))))
def n3d2:=F Wd 212 (Y n3w 228 256 [0xace6266d5])
def n3x2:=(B n3d2)
def n3d3:=F Wd 212 (Y n3w 228 256 [0x1b4e63a98e3])
def n3x3:=(B n3d3)
def n3d4:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 5:=by
  have f2:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 1) rfl rfl
  have q2 : L n3T 2 n3d2:=(f2 n3d2 (U 2 512 []) (by decide +kernel))
  have e2 : 3 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3 : L n3T 3 n3d3:=(f3 n3d3 (U 16 128 [0xa5]) (by decide +kernel))
  have e3 : 3 = n3d3.length:=by decide +kernel
  have f4:=S n3cfg (nx:=n3x3) q3 e3 rfl
  have q4 : L n3T 4 n3d4:=(f4 n3d4 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact hh4 n3B q4 (by decide +kernel)
def n4T:=0x7eee7eee7eee7eee
def n4R : List Nat:=[0,1,2,3]
def n4E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n4B : Bp n4T n4R n4E:=by decide +kernel
def n4z0 : List SliceD:=[(0xf0f0,5,[0,1,3],false)]
def n4Z : List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : hh0 n4R n4T n4Z :=
  (show hh0 n4R n4T n4z0 from zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zNil))
def n4C:=(BC (C 65536 13 131072 30 [0x10047802340116008900438021401060081002380114008600400000]))
def n4X:=cutIndex n4Z n4C
def n4t : Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,5,6,7,9,10,11,12,13,14],[0,4,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 13 12 4 n4X:=hh2 n4B n4tp (hh1 _ _) (by decide +kernel)
def n4w : Code:=(J (J (V 113) (V 159)) (J (V 228) (J (V 79) (V 92))))
def n4d5:=F Wd 212 (Y n4w 228 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 6:=by
  have f5:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 4) rfl rfl
  have q5 : L n4T 5 n4d5:=(f5 n4d5 (U 16 128 [0xcba90000876500004321]) (by decide +kernel))
  exact hh4 n4B q5 (by decide +kernel)
def n5T:=0x7fe07fe07fe07fe
def n5R : List Nat:=[0,1,2,3]
def n5E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n5B : Bp n5T n5R n5E:=by decide +kernel
def n5z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,5,[0,1,3],false)]
def n5Z : List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : hh0 n5R n5T n5Z :=
  (show hh0 n5R n5T n5z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zNil))))
def n5C:=(BC (C 65536 11 2097152 24 [0x44011e4ca8710041480208401084ca841004188010a000020000000000]))
def n5X:=cutIndex n5Z n5C
def n5t : Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0]],[1,2,3,4,5,6,7,8,9,10],[0,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 11 10 6 n5X:=hh2 n5B n5tp (hh1 _ _) (by decide +kernel)
def n5w : Code:=(J (J (V 159) (J (J (J (J (V 22) (V 49)) (J (V 57) (V 71))) (J (J (V 99) (V 102)) (J (V 121) (V 129)))) (V 79))) (J (J (J (J (J (V 169) (V 172)) (J (V 173) (V 228))) (V 212)) (V 92)) (J (J (J (V 54) (V 214)) (J (V 213) (J (V 82) (V 103)))) (V 113))))
def n5h : Code:=(J (J (V 11) (J (J (J (J (V 5) (V 6)) (V 9)) (V 4)) (J (J (V 3) (V 7)) (J (V 8) (V 10))))) (J (V 0) (J (V 1) (V 2))))
def n5d3:=F Wd 212 (Y n5w 228 256 [0x46ae93aa3])
def n5x3:=(B n5d3)
def n5d4:=F Wd 212 (Y n5w 228 256 [0x1394b44f33d5567ade93dc949eb6b84f33f7967b90e4f74527b82])
def n5x4:=(B n5d4)
def n5d5:=F Wd 212 (Y n5w 228 256 [0x209e67eee93dc3])
def n5x5:=(B n5d5)
def n5d6:=F Wd 212 (Y n5w 228 256 [0x9ee])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 7:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3:=(f3 n5d3 (U 8 170 [0x2c]) (by decide +kernel))
  have e3 : 2 = n5d3.length:=by decide +kernel
  have f4:=S n5cfg (nx:=n5x3) q3 e3 rfl
  have q4 : L n5T 4 n5d4:=(f4 n5d4 (U 16 128 [0x99494700400b474761c02]) (by decide +kernel))
  have e4 : 11 = n5d4.length:=by decide +kernel
  have f5:=S n5cfg (nx:=n5x4) q4 e4 rfl
  have q5 : L n5T 5 n5d5:=(f5 n5d5 (Y n5h 11 64 [0xab9b9a2750ee7342d0aaeb26058a098cc6671f995914ddeabf9e7fef7b9c7efde7cf14d0c2012101]) (by decide +kernel))
  have e5 : 3 = n5d5.length:=by decide +kernel
  have f6:=S n5cfg (nx:=n5x5) q5 e5 rfl
  have q6 : L n5T 6 n5d6:=(f6 n5d6 (Y n5h 11 32 [0x5b6d6781dbedf70b45b5b7ac1]) (by decide +kernel))
  exact hh4 n5B q6 (by decide +kernel)
def n6T:=0x7fefefe07fefefe
def n6R : List Nat:=[0,1,2,3,4]
def n6E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,8,24)]
theorem n6B : Bp n6T n6R n6E:=by decide +kernel
def n6z0 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff00,7,[0,1,2,4],false)]
def n6Z : List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : hh0 n6R n6T n6Z :=
  (show hh0 n6R n6T n6z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86042) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n5B n5L (by decide +kernel)) (zNil)))))
def n6C:=(BC (C 65536 9 2097152 24 [0x190067c8032e4018f200c380000c8010a000020000000000]))
def n6X:=cutIndex n6Z n6C
def n6t : Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26],[0,8,16,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 9 24 8 n6X:=hh2 n6B n6tp (hh1 _ _) (by decide +kernel)
def n6w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n6h : Code:=(J (J (V 0) (V 4)) (J (J (J (J (V 8) (V 9)) (J (J (V 3) (V 5)) (J (V 6) (V 7)))) (V 2)) (V 1)))
def n6d7:=F Wd 212 (Y n6w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 8:=by
  have f7:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 6) rfl rfl
  have q7 : L n6T 7 n6d7:=(f7 n6d7 (Y n6h 9 16 [0x1aaaabfffc379b5afdfac94911e79424]) (by decide +kernel))
  exact hh4 n6B q7 (by decide +kernel)
def n7T:=0x1a1a1a1a1a1a1a1a
def n7R : List Nat:=[0,1,2]
def n7E : List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n7B : Bp n7T n7R n7E:=by decide +kernel
def n7Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : hh0 n7R n7T n7Z :=
  zNil
def n7C:=(BC [])
def n7X:=cutIndex n7Z n7C
def n7t : Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 3 5 n7X:=hh2 n7B n7tp (hh1 _ _) (by decide +kernel)
def n7w : Code:=(J (J (V 79) (J (J (V 103) (V 213)) (V 212))) (J (V 113) (J (J (V 228) (J (V 51) (V 66))) (J (J (V 81) (V 83)) (J (V 92) (V 101))))))
def n7d1:=F Wd 212 (Y n7w 228 256 [0x2ff1c])
def n7x1:=(B n7d1)
def n7d2:=F Wd 212 (Y n7w 228 256 [0xa54dcc9bc8b])
def n7x2:=(B n7d2)
def n7d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 4:=by
  have f1:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 0) rfl rfl
  have q1 : L n7T 1 n7d1:=(f1 n7d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n7d1.length:=by decide +kernel
  have f2:=S n7cfg (nx:=n7x1) q1 e1 rfl
  have q2 : L n7T 2 n7d2:=(f2 n7d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n7d2.length:=by decide +kernel
  have f3:=S n7cfg (nx:=n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3:=(f3 n7d3 (U 4 256 [0x27]) (by decide +kernel))
  exact hh4 n7B q3 (by decide +kernel)
def n8T:=0x2e2e2e2e2e2e2e2e
def n8R : List Nat:=[0,1,2]
def n8E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n8B : Bp n8T n8R n8E:=by decide +kernel
def n8Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : hh0 n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t : Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 4 n8X:=hh2 n8B n8tp (hh1 _ _) (by decide +kernel)
def n8d2:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 3:=by
  have f2:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 1) rfl rfl
  have q2 : L n8T 2 n8d2:=(f2 n8d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n8B q2 (by decide +kernel)
def n9T:=0x25e025e025e025e
def n9R : List Nat:=[0,1,2,3]
def n9E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n9B : Bp n9T n9R n9E:=by decide +kernel
def n9z0 : List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[1,0,2],false)]
def n9Z : List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : hh0 n9R n9T n9Z :=
  (show hh0 n9R n9T n9z0 from zCons (mkMap (m:=0x4602) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x624) n1B n1L (by decide +kernel)) (zNil))))
def n9C:=(BC (C 65536 4 2097152 24 [0x88020c000000000080000]))
def n9X:=cutIndex n9Z n9C
def n9t : Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 4 6 10 n9X:=hh2 n9B n9tp (hh1 _ _) (by decide +kernel)
def n9w : Code:=(J (J (V 159) (J (V 92) (V 147))) (J (J (J (V 36) (V 212)) (J (J (V 26) (V 131)) (J (V 213) (V 228)))) (J (V 79) (V 113))))
def n9d3:=F Wd 212 (Y n9w 228 256 [0x4cc67765])
def n9x3:=(B n9d3)
def n9d4:=F Wd 212 (Y n9w 228 256 [0x137695e9c9d31])
def n9x4:=(B n9d4)
def n9d5:=F Wd 212 (Y n9w 228 256 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 6:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n9d3.length:=by decide +kernel
  have f4:=S n9cfg (nx:=n9x3) q3 e3 rfl
  have q4 : L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x4619145]) (by decide +kernel))
  have e4 : 3 = n9d4.length:=by decide +kernel
  have f5:=S n9cfg (nx:=n9x4) q4 e4 rfl
  have q5 : L n9T 5 n9d5:=(f5 n9d5 (U 8 170 [0x10412481388492128249]) (by decide +kernel))
  exact hh4 n9B q5 (by decide +kernel)
def n10T:=0x776077607760776
def n10R : List Nat:=[0,1,2,3]
def n10E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n10B : Bp n10T n10R n10E:=by decide +kernel
def n10z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[2,0,1],false)]
def n10Z : List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : hh0 n10R n10T n10Z :=
  (show hh0 n10R n10T n10z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x264) n1B n1L (by decide +kernel)) (zNil)))))
def n10C:=(BC (C 65536 10 2097152 24 [0x3200421004148010e00000200842692208010c000010000000000]))
def n10X:=cutIndex n10Z n10C
def n10t : Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[[],[2],[0],[0,2],[1,0,2,1],[1,0,2,1,2]],[1,2,4,5,6,8,9,10],[0,3,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 10 8 8 n10X:=hh2 n10B n10tp (hh1 _ _) (by decide +kernel)
def n10w : Code:=(J (J (V 113) (J (J (J (V 22) (V 25)) (J (V 103) (V 131))) (J (J (V 148) (V 162)) (J (V 169) (V 172))))) (J (J (J (J (V 214) (V 215)) (J (V 228) (V 212))) (V 79)) (J (V 92) (V 159))))
def n10h : Code:=(J (J (J (J (J (V 8) (V 9)) (J (J (V 3) (V 4)) (J (V 5) (V 7)))) (V 6)) (V 10)) (J (J (V 1) (V 2)) (V 0)))
def n10d3:=F Wd 212 ((U 256 64 [0xa2715c4f]).take 4)
def n10x3:=(B n10d3)
def n10d4:=F Wd 212 (Y n10w 228 256 [0x3e74798773c7659e3a2])
def n10x4:=(B n10d4)
def n10d5:=F Wd 212 (Y n10w 228 256 [0xfd01e29d])
def n10x5:=(B n10d5)
def n10d6:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 7:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3 : L n10T 3 n10d3:=(f3 n10d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n10d3.length:=by decide +kernel
  have f4:=S n10cfg (nx:=n10x3) q3 e3 rfl
  have q4 : L n10T 4 n10d4:=(f4 n10d4 (U 16 128 [0x83052b]) (by decide +kernel))
  have e4 : 4 = n10d4.length:=by decide +kernel
  have f5:=S n10cfg (nx:=n10x4) q4 e4 rfl
  have q5 : L n10T 5 n10d5:=(f5 n10d5 (Y n10h 10 64 [0xc2e7290bedc4c8d46e1af7fe38548529d195f39ff]) (by decide +kernel))
  have e5 : 2 = n10d5.length:=by decide +kernel
  have f6:=S n10cfg (nx:=n10x5) q5 e5 rfl
  have q6 : L n10T 6 n10d6:=(f6 n10d6 (U 32 102 [0x30a4230621105e1301a01016008140]) (by decide +kernel))
  exact hh4 n10B q6 (by decide +kernel)
def n11T:=0x2c2c2c2c2c2c2c2c
def n11R : List Nat:=[0,1,2]
def n11E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n11B : Bp n11T n11R n11E:=by decide +kernel
def n11Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : hh0 n11R n11T n11Z :=
  zNil
def n11C:=(BC [])
def n11X:=cutIndex n11Z n11C
def n11t : Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 0 3 5 n11X:=hh2 n11B n11tp (hh1 _ _) (by decide +kernel)
def n11w : Code:=(J (J (J (J (V 98) (V 100)) (J (V 103) (V 228))) (V 92)) (J (V 113) (J (V 212) (J (J (V 50) (V 67)) (J (V 73) (V 79))))))
def n11d1:=F Wd 212 (Y n11w 228 256 [0xa0e2])
def n11x1:=(B n11d1)
def n11d2:=F Wd 212 (Y n11w 228 256 [0x1526cf6d76c7])
def n11x2:=(B n11d2)
def n11d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 4:=by
  have f1:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 0) rfl rfl
  have q1 : L n11T 1 n11d1:=(f1 n11d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n11d1.length:=by decide +kernel
  have f2:=S n11cfg (nx:=n11x1) q1 e1 rfl
  have q2 : L n11T 2 n11d2:=(f2 n11d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 4 = n11d2.length:=by decide +kernel
  have f3:=S n11cfg (nx:=n11x2) q2 e2 rfl
  have q3 : L n11T 3 n11d3:=(f3 n11d3 (U 4 256 [0x63]) (by decide +kernel))
  exact hh4 n11B q3 (by decide +kernel)
def n12T:=0xacacacacacacacac
def n12R : List Nat:=[0,1,2]
def n12E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n12B : Bp n12T n12R n12E:=by decide +kernel
def n12Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : hh0 n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t : Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 0 4 4 n12X:=hh2 n12B n12tp (hh1 _ _) (by decide +kernel)
def n12d2:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 3:=by
  have f2:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 1) rfl rfl
  have q2 : L n12T 2 n12d2:=(f2 n12d2 (U 2 512 []) (by decide +kernel))
  exact hh4 n12B q2 (by decide +kernel)
def n13T:=0xafc0afc0afc0afc
def n13R : List Nat:=[0,1,2,3]
def n13E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n13B : Bp n13T n13R n13E:=by decide +kernel
def n13z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def n13Z : List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : hh0 n13R n13T n13Z :=
  (show hh0 n13R n13T n13z0 from zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil)))
def n13C:=(BC (C 65536 4 1048576 25 [0x10042100410000080000]))
def n13X:=cutIndex n13Z n13C
def n13t : Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 4 8 8 n13X:=hh2 n13B n13tp (hh1 _ _) (by decide +kernel)
def n13d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4 : L n13T 4 n13d4:=(f4 n13d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact hh4 n13B q4 (by decide +kernel)
def n14T:=0xefa0efa0efa0efa
def n14R : List Nat:=[0,1,2,3]
def n14E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n14B : Bp n14T n14R n14E:=by decide +kernel
def n14z0 : List SliceD:=[(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n14Z : List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : hh0 n14R n14T n14Z :=
  (show hh0 n14R n14T n14z0 from zCons (mkMap (m:=0x6402) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zNil)))
def n14C:=(BC (C 65536 4 1048576 25 [0x90022900210000080000]))
def n14X:=cutIndex n14Z n14C
def n14t : Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 4 9 7 n14X:=hh2 n14B n14tp (hh1 _ _) (by decide +kernel)
def n14d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0x14e4]) (by decide +kernel))
  exact hh4 n14B q4 (by decide +kernel)
def n15T:=0xbf80bf80bf80bf8
def n15R : List Nat:=[0,1,2,3]
def n15E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n15B : Bp n15T n15R n15E:=by decide +kernel
def n15z0 : List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
def n15Z : List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : hh0 n15R n15T n15Z :=
  (show hh0 n15R n15T n15z0 from zCons (mkMap (m:=0x6240) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n12B n12L (by decide +kernel)) (zNil)))))
def n15C:=(BC (C 65536 10 2097152 24 [0x120084100444801104008c4d446a6922000002000030000100000]))
def n15X:=cutIndex n15Z n15C
def n15t : Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 10 8 8 n15X:=hh2 n15B n15tp (hh1 _ _) (by decide +kernel)
def n15w : Code:=(J (J (V 113) (J (J (J (V 183) (V 214)) (J (V 228) (V 37))) (V 79))) (J (J (V 92) (V 159)) (J (J (V 212) (J (V 124) (V 161))) (J (J (V 213) (V 215)) (J (J (V 20) (V 39)) (J (V 84) (V 147)))))))
def n15h : Code:=(J (J (V 10) (V 0)) (J (J (J (J (V 8) (V 9)) (V 3)) (J (J (V 4) (V 5)) (J (V 6) (V 7)))) (J (V 1) (V 2))))
def n15d3:=F Wd 212 (Y n15w 228 256 [0x1ddd61c7bbacda])
def n15x3:=(B n15d3)
def n15d4:=F Wd 212 (Y n15w 228 256 [0xdfc38a84f42fe3a1d79d2543b47438f])
def n15x4:=(B n15d4)
def n15d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 6:=by
  have f3:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 2) rfl rfl
  have q3 : L n15T 3 n15d3:=(f3 n15d3 (U 8 170 [0x965]) (by decide +kernel))
  have e3 : 4 = n15d3.length:=by decide +kernel
  have f4:=S n15cfg (nx:=n15x3) q3 e3 rfl
  have q4 : L n15T 4 n15d4:=(f4 n15d4 (U 16 128 [0x10011811ab0076076cd239]) (by decide +kernel))
  have e4 : 7 = n15d4.length:=by decide +kernel
  have f5:=S n15cfg (nx:=n15x4) q4 e4 rfl
  have q5 : L n15T 5 n15d5:=(f5 n15d5 (Y n15h 10 32 [0x5a378e5138982c813fff73ff7fd4f]) (by decide +kernel))
  exact hh4 n15B q5 (by decide +kernel)
def n16T:=0x2e002e002e002e
def n16R : List Nat:=[0,1,2,3]
def n16E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n16B : Bp n16T n16R n16E:=by decide +kernel
def n16Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : hh0 n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t : Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 0 4 12 n16X:=hh2 n16B n16tp (hh1 _ _) (by decide +kernel)
def n16d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3:=(f3 n16d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n16B q3 (by decide +kernel)
def n17T:=0x1af01af01af01af0
def n17R : List Nat:=[0,1,2,3]
def n17E : List (Nat × Nat × Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem n17B : Bp n17T n17R n17E:=by decide +kernel
def n17z0 : List SliceD:=[(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
def n17Z : List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : hh0 n17R n17T n17Z :=
  (show hh0 n17R n17T n17z0 from zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n7B n7L (by decide +kernel)) (zNil))))
def n17C:=(BC (C 65536 6 2097152 24 [0x120044a6821480108000010000100000]))
def n17X:=cutIndex n17Z n17C
def n17t : Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 6 7 9 n17X:=hh2 n17B n17tp (hh1 _ _) (by decide +kernel)
def n17w : Code:=(J (J (V 92) (V 113)) (J (J (J (J (V 36) (V 67)) (J (V 73) (V 130))) (V 159)) (J (J (J (V 131) (V 228)) (V 212)) (V 79))))
def n17d3:=F Wd 212 ((U 256 64 [0x82715c4f]).take 4)
def n17x3:=(B n17d3)
def n17d4:=F Wd 212 (Y n17w 228 256 [0x1a38f763a6ec78dd8e1])
def n17x4:=(B n17d4)
def n17d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3 : L n17T 3 n17d3:=(f3 n17d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4 : L n17T 4 n17d4:=(f4 n17d4 (U 8 170 [0x18a689551]) (by decide +kernel))
  have e4 : 4 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5 : L n17T 5 n17d5:=(f5 n17d5 (U 16 128 [0x1111210000007698211111]) (by decide +kernel))
  exact hh4 n17B q5 (by decide +kernel)
def n18T:=0x2eee2eee2eee2eee
def n18R : List Nat:=[0,1,2,3]
def n18E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem n18B : Bp n18T n18R n18E:=by decide +kernel
def n18z0 : List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n18Z : List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : hh0 n18R n18T n18Z :=
  (show hh0 n18R n18T n18z0 from zCons (mkMap (m:=0x6142) n8B n8L (by decide +kernel)) (zNil))
def n18C:=(BC (C 65536 1 2 512 [0x0]))
def n18X:=cutIndex n18Z n18C
def n18t : Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 10 6 n18X:=hh2 n18B n18tp (hh1 _ _) (by decide +kernel)
def n18d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4:=by
  have f3:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3:=(f3 n18d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n18B q3 (by decide +kernel)
def n19T:=0x3ee03ee03ee03ee
def n19R : List Nat:=[0,1,2,3]
def n19E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n19B : Bp n19T n19R n19E:=by decide +kernel
def n19z0 : List SliceD:=[(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
def n19Z : List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : hh0 n19R n19T n19Z :=
  (show hh0 n19R n19T n19z0 from zCons (mkMap (m:=0x4602) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zNil)))
def n19C:=(BC (C 65536 4 1048576 25 [0x80000900429004100000]))
def n19X:=cutIndex n19Z n19C
def n19t : Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 4 8 8 n19X:=hh2 n19B n19tp (hh1 _ _) (by decide +kernel)
def n19d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4 : L n19T 4 n19d4:=(f4 n19d4 (U 4 256 [0xf090]) (by decide +kernel))
  exact hh4 n19B q4 (by decide +kernel)
def n20T:=0x3eeffaa03eeffaa
def n20R : List Nat:=[0,1,2,3,4]
def n20E : List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,24,28),(3,0,8),(4,2,18)]
theorem n20B : Bp n20T n20R n20E:=by decide +kernel
def n20z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,3,2,4],false),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n20Z : List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : hh0 n20R n20T n20Z :=
  (show hh0 n20R n20T n20z0 from zCons (mkMap (m:=0x86420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n19B n19L (by decide +kernel)) (zNil)))))))
def n20C:=(BC (C 65536 6 4194304 23 [0x800002800000000010000060000080000]))
def n20X:=cutIndex n20Z n20C
def n20t : Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,2,4,6,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 6 20 12 n20X:=hh2 n20B n20tp (hh1 _ _) (by decide +kernel)
def n20w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n20d6:=F Wd 212 (Y n20w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 7:=by
  have f6:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 5) rfl rfl
  have q6 : L n20T 6 n20d6:=(f6 n20d6 (U 8 170 [0x24921249a4926412041024522491b6db249090]) (by decide +kernel))
  exact hh4 n20B q6 (by decide +kernel)
def n21T:=0xeee2eee2eee2eee2
def n21R : List Nat:=[0,1,2,3]
def n21E : List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n21B : Bp n21T n21R n21E:=by decide +kernel
def n21z0 : List SliceD:=[(0xf0f,3,[3,0,1],false)]
def n21Z : List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : hh0 n21R n21T n21Z :=
  (show hh0 n21R n21T n21z0 from zCons (mkMap (m:=0x2064) n12B n12L (by decide +kernel)) (zNil))
def n21C:=(BC (C 65536 1 2 512 [0x0]))
def n21X:=cutIndex n21Z n21C
def n21t : Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 1 10 6 n21X:=hh2 n21B n21tp (hh1 _ _) (by decide +kernel)
def n21d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 4:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3:=(f3 n21d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n21B q3 (by decide +kernel)
def n22T:=0x88a088a088a088a0
def n22R : List Nat:=[0,1,2,3]
def n22E : List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem n22B : Bp n22T n22R n22E:=by decide +kernel
def n22Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : hh0 n22R n22T n22Z :=
  zNil
def n22C:=(BC [])
def n22X:=cutIndex n22Z n22C
def n22t : Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 0 4 12 n22X:=hh2 n22B n22tp (hh1 _ _) (by decide +kernel)
def n22d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 4:=by
  have f3:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3:=(f3 n22d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n22B q3 (by decide +kernel)
def n23T:=0xeac8eac8eac8eac8
def n23R : List Nat:=[0,1,2,3]
def n23E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n23B : Bp n23T n23R n23E:=by decide +kernel
def n23Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : hh0 n23R n23T n23Z :=
  zNil
def n23C:=(BC [])
def n23X:=cutIndex n23Z n23C
def n23t : Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 0 8 8 n23X:=hh2 n23B n23tp (hh1 _ _) (by decide +kernel)
def n23d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 4:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n23B q3 (by decide +kernel)
def n24T:=0xa8c8a8c8a8c8a8c8
def n24R : List Nat:=[0,1,2,3]
def n24E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem n24B : Bp n24T n24R n24E:=by decide +kernel
def n24z0 : List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n24Z : List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : hh0 n24R n24T n24Z :=
  (show hh0 n24R n24T n24z0 from zCons (mkMap (m:=0x6142) n12B n12L (by decide +kernel)) (zNil))
def n24C:=(BC (C 65536 1 2 512 [0x0]))
def n24X:=cutIndex n24Z n24C
def n24t : Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 1 6 10 n24X:=hh2 n24B n24tp (hh1 _ _) (by decide +kernel)
def n24d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4:=(f4 n24d4 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n24B q4 (by decide +kernel)
def n25T:=0xeac8e0c8eac8e0c8
def n25R : List Nat:=[0,1,2,3,4]
def n25E : List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,3,11),(4,9,25)]
theorem n25B : Bp n25T n25R n25E:=by decide +kernel
def n25z0 : List SliceD:=[(0xaaaaaaaa,4,[1,3,2,4],false),(0xf0f0f0f,4,[0,4,1,3],false),(0xff00ff00,4,[0,2,1,4],false)]
def n25Z : List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : hh0 n25R n25T n25Z :=
  (show hh0 n25R n25T n25z0 from zCons (mkMap (m:=0x84621) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x48062) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x81462) n23B n23L (by decide +kernel)) (zNil))))
def n25C:=(BC (C 65536 3 2097152 24 [0x4000010000000000]))
def n25X:=cutIndex n25Z n25C
def n25t : Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[3,6,7,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,4,5,8,9,10,11,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 3 14 18 n25X:=hh2 n25B n25tp (hh1 _ _) (by decide +kernel)
def n25w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n25d5:=F Wd 212 (Y n25w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6:=by
  have f5:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5:=(f5 n25d5 (U 4 256 [0xa500]) (by decide +kernel))
  exact hh4 n25B q5 (by decide +kernel)
def n26T:=0x6e6e6e6e6e6e6e6e
def n26R : List Nat:=[0,1,2]
def n26E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem n26B : Bp n26T n26R n26E:=by decide +kernel
def n26Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : hh0 n26R n26T n26Z :=
  zNil
def n26C:=(BC [])
def n26X:=cutIndex n26Z n26C
def n26t : Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 0 5 3 n26X:=hh2 n26B n26tp (hh1 _ _) (by decide +kernel)
def n26w : Code:=(J (J (J (V 212) (V 228)) (V 79)) (J (V 92) (J (J (V 36) (V 73)) (J (V 75) (V 113)))))
def n26d1:=F Wd 212 ((U 128 73 [0x2e4b]).take 2)
def n26x1:=(B n26d1)
def n26d2:=F Wd 212 (Y n26w 228 256 [0xb5863])
def n26x2:=(B n26d2)
def n26d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 4:=by
  have f1:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 0) rfl rfl
  have q1 : L n26T 1 n26d1:=(f1 n26d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n26d1.length:=by decide +kernel
  have f2:=S n26cfg (nx:=n26x1) q1 e1 rfl
  have q2 : L n26T 2 n26d2:=(f2 n26d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2 : 2 = n26d2.length:=by decide +kernel
  have f3:=S n26cfg (nx:=n26x2) q2 e2 rfl
  have q3 : L n26T 3 n26d3:=(f3 n26d3 (U 4 256 [0xb1]) (by decide +kernel))
  exact hh4 n26B q3 (by decide +kernel)
def n27T:=0x1afa1afa1afa1afa
def n27R : List Nat:=[0,1,2,3]
def n27E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem n27B : Bp n27T n27R n27E:=by decide +kernel
def n27z0 : List SliceD:=[(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
def n27Z : List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : hh0 n27R n27T n27Z :=
  (show hh0 n27R n27T n27z0 from zCons (mkMap (m:=0x6402) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n8B n8L (by decide +kernel)) (zNil)))
def n27C:=(BC (C 65536 4 1048576 25 [0x10046100440000080000]))
def n27X:=cutIndex n27Z n27C
def n27t : Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 4 9 7 n27X:=hh2 n27B n27tp (hh1 _ _) (by decide +kernel)
def n27d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5:=by
  have f4:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4:=(f4 n27d4 (U 4 256 [0xe114]) (by decide +kernel))
  exact hh4 n27B q4 (by decide +kernel)
def n28T:=0x1ffa1ffa1ffa1ffa
def n28R : List Nat:=[0,1,2,3]
def n28E : List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
theorem n28B : Bp n28T n28R n28E:=by decide +kernel
def n28z0 : List SliceD:=[(0x5555,4,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n28Z : List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : hh0 n28R n28T n28Z :=
  (show hh0 n28R n28T n28z0 from zCons (mkMap (m:=0x4260) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zNil))))
def n28C:=(BC (C 65536 7 2097152 24 [0x24011d2008c90045480222000020000000000]))
def n28X:=cutIndex n28Z n28C
def n28t : Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,3,4,5,6,7,8,9,10,11,12],[0,2,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 7 11 5 n28X:=hh2 n28B n28tp (hh1 _ _) (by decide +kernel)
def n28h : Code:=(J (V 0) (J (J (J (V 7) (V 2)) (J (J (V 3) (V 4)) (J (V 5) (V 6)))) (V 1)))
def n28d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 6:=by
  have f5:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 4) rfl rfl
  have q5 : L n28T 5 n28d5:=(f5 n28d5 (Y n28h 7 8 [0x7ada97fe7ff9c000]) (by decide +kernel))
  exact hh4 n28B q5 (by decide +kernel)
def n29T:=0x1bfa1bfa1bfa1bfa
def n29R : List Nat:=[0,1,2,3]
def n29E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n29B : Bp n29T n29R n29E:=by decide +kernel
def n29z0 : List SliceD:=[(0x5555,3,[2,3,1],false),(0x3333,5,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
def n29Z : List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : hh0 n29R n29T n29Z :=
  (show hh0 n29R n29T n29z0 from zCons (mkMap (m:=0x4260) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n12B n12L (by decide +kernel)) (zNil)))))
def n29C:=(BC (C 65536 9 2097152 24 [0x900474802224010d2004690021400004000030000000000]))
def n29X:=cutIndex n29Z n29C
def n29t : Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,3,4,5,6,7,8,9,11,12],[0,2,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 9 10 6 n29X:=hh2 n29B n29tp (hh1 _ _) (by decide +kernel)
def n29h : Code:=(J (J (V 0) (J (J (V 8) (V 9)) (V 1))) (J (V 3) (J (J (J (V 4) (V 5)) (J (V 6) (V 7))) (V 2))))
def n29d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 6:=by
  have f5:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 4) rfl rfl
  have q5 : L n29T 5 n29d5:=(f5 n29d5 (Y n29h 9 16 [0x96db7eebdeacc4c18a3c]) (by decide +kernel))
  exact hh4 n29B q5 (by decide +kernel)
def n30T:=0xacecacecacecacec
def n30R : List Nat:=[0,1,2,3]
def n30E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem n30B : Bp n30T n30R n30E:=by decide +kernel
def n30Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : hh0 n30R n30T n30Z :=
  zNil
def n30C:=(BC [])
def n30X:=cutIndex n30Z n30C
def n30t : Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 0 9 7 n30X:=hh2 n30B n30tp (hh1 _ _) (by decide +kernel)
def n30d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 4:=by
  have f3:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3:=(f3 n30d3 (U 2 512 []) (by decide +kernel))
  exact hh4 n30B q3 (by decide +kernel)
def n31T:=0x3efe3efe3efe3efe
def n31R : List Nat:=[0,1,2,3]
def n31E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem n31B : Bp n31T n31R n31E:=by decide +kernel
def n31z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n31Z : List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : hh0 n31R n31T n31Z :=
  (show hh0 n31R n31T n31z0 from zCons (mkMap (m:=0x6420) n26B n26L (by decide +kernel)) (zNil))
def n31C:=(BC (C 65536 5 131072 30 [0x1004680224010a00800000]))
def n31X:=cutIndex n31Z n31C
def n31t : Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 5 12 4 n31X:=hh2 n31B n31tp (hh1 _ _) (by decide +kernel)
def n31d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4:=(f4 n31d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact hh4 n31B q4 (by decide +kernel)
def n32T:=0x3ce03ce03ce03ce
def n32R : List Nat:=[0,1,2,3]
def n32E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n32B : Bp n32T n32R n32E:=by decide +kernel
def n32z0 : List SliceD:=[(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
def n32Z : List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : hh0 n32R n32T n32Z :=
  (show hh0 n32R n32T n32z0 from zCons (mkMap (m:=0x2461) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zNil)))
def n32C:=(BC (C 65536 4 1048576 25 [0x90042800009002200000]))
def n32X:=cutIndex n32Z n32C
def n32t : Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 4 7 9 n32X:=hh2 n32B n32tp (hh1 _ _) (by decide +kernel)
def n32d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4 : L n32T 4 n32d4:=(f4 n32d4 (U 4 256 [0xac84]) (by decide +kernel))
  exact hh4 n32B q4 (by decide +kernel)
def n33T:=0x2fe02fe02fe02fe
def n33R : List Nat:=[0,1,2,3]
def n33E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n33B : Bp n33T n33R n33E:=by decide +kernel
def n33z0 : List SliceD:=[(0x3333,3,[0,2,3],false)]
def n33Z : List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : hh0 n33R n33T n33Z :=
  (show hh0 n33R n33T n33z0 from zCons (mkMap (m:=0x6402) n8B n8L (by decide +kernel)) (zNil))
def n33C:=(BC (C 65536 1 2 512 [0x0]))
def n33X:=cutIndex n33Z n33C
def n33t : Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 1 8 8 n33X:=hh2 n33B n33tp (hh1 _ _) (by decide +kernel)
def n33d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 4:=by
  have f3:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 2) rfl rfl
  have q3 : L n33T 3 n33d3:=(f3 n33d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n33B q3 (by decide +kernel)
def n34T:=0x3ceffaa03ceffaa
def n34R : List Nat:=[0,1,2,3,4]
def n34E : List (Nat × Nat × Nat):=[(0,0,1),(1,16,18),(2,17,21),(3,0,8),(4,2,18)]
theorem n34B : Bp n34T n34R n34E:=by decide +kernel
def n34z0 : List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,4,[4,3,2,1],true),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,4,[1,0,4,2],false),(0xffff0000,5,[0,1,2,3],false)]
def n34Z : List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : hh0 n34R n34T n34Z :=
  (show hh0 n34R n34T n34z0 from zCons (mkMap (m:=0x86420) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x24681) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x64012) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84062) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86124) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x60824) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n32B n32L (by decide +kernel)) (zNil))))))))
def n34C:=(BC (C 65536 7 4194304 23 [0x200000c000000000040000180000a0000080000]))
def n34X:=cutIndex n34Z n34C
def n34t : Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,3,5,7,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,2,4,6,16,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 7 19 13 n34X:=hh2 n34B n34tp (hh1 _ _) (by decide +kernel)
def n34w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n34d6:=F Wd 212 (Y n34w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 7:=by
  have f6:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 5) rfl rfl
  have q6 : L n34T 6 n34d6:=(f6 n34d6 (U 8 170 [0xa69c9248a46db6d2d94964851449010820c3]) (by decide +kernel))
  exact hh4 n34B q6 (by decide +kernel)
def n35T:=0xeac8e0c0eac8e0c0
def n35R : List Nat:=[0,1,2,3,4]
def n35E : List (Nat × Nat × Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,5,13),(4,3,19)]
theorem n35B : Bp n35T n35R n35E:=by decide +kernel
def n35Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : hh0 n35R n35T n35Z :=
  zNil
def n35C:=(BC [])
def n35X:=cutIndex n35Z n35C
def n35t : Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[6,7,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,11,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 0 13 19 n35X:=hh2 n35B n35tp (hh1 _ _) (by decide +kernel)
def n35w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n35d4:=F Wd 212 (Y n35w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 5:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4 : L n35T 4 n35d4:=(f4 n35d4 (U 2 512 []) (by decide +kernel))
  exact hh4 n35B q4 (by decide +kernel)
def n36T:=0x1e1e1e1e1e1e1e1e
def n36R : List Nat:=[0,1,2]
def n36E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n36B : Bp n36T n36R n36E:=by decide +kernel
def n36Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : hh0 n36R n36T n36Z :=
  zNil
def n36C:=(BC [])
def n36X:=cutIndex n36Z n36C
def n36t : Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 0 4 4 n36X:=hh2 n36B n36tp (hh1 _ _) (by decide +kernel)
def n36w : Code:=(J (J (V 103) (J (V 79) (V 92))) (J (J (V 212) (J (V 50) (V 228))) (V 113)))
def n36d1:=F Wd 212 ((U 128 73 [0x38e7]).take 2)
def n36x1:=(B n36d1)
def n36d2:=F Wd 212 (Y n36w 228 256 [0x70e23e5])
def n36x2:=(B n36d2)
def n36d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 4:=by
  have f1:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 0) rfl rfl
  have q1 : L n36T 1 n36d1:=(f1 n36d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n36d1.length:=by decide +kernel
  have f2:=S n36cfg (nx:=n36x1) q1 e1 rfl
  have q2 : L n36T 2 n36d2:=(f2 n36d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n36d2.length:=by decide +kernel
  have f3:=S n36cfg (nx:=n36x2) q2 e2 rfl
  have q3 : L n36T 3 n36d3:=(f3 n36d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact hh4 n36B q3 (by decide +kernel)
def n37T:=0x7fa07fa07fa07fa
def n37R : List Nat:=[0,1,2,3]
def n37E : List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem n37B : Bp n37T n37R n37E:=by decide +kernel
def n37z0 : List SliceD:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
def n37Z : List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : hh0 n37R n37T n37Z :=
  (show hh0 n37R n37T n37z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n26B n26L (by decide +kernel)) (zNil))))
def n37C:=(BC (C 65536 6 2097152 24 [0x200842654208020a000000000100000]))
def n37X:=cutIndex n37Z n37C
def n37t : Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 6 9 7 n37X:=hh2 n37B n37tp (hh1 _ _) (by decide +kernel)
def n37w : Code:=(J (J (V 92) (V 159)) (J (J (J (J (V 18) (V 69)) (J (V 77) (V 119))) (V 113)) (J (J (J (V 169) (V 228)) (V 212)) (V 79))))
def n37h : Code:=(J (V 0) (J (V 1) (J (V 2) (J (J (V 5) (J (V 3) (V 4))) (V 6)))))
def n37d3:=F Wd 212 ((U 256 64 [0x9f775c4f]).take 4)
def n37x3:=(B n37d3)
def n37d4:=F Wd 212 (Y n37w 228 256 [0x11d4f753a6ea78dd4e1])
def n37x4:=(B n37d4)
def n37d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 6:=by
  have f3:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 2) rfl rfl
  have q3 : L n37T 3 n37d3:=(f3 n37d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n37d3.length:=by decide +kernel
  have f4:=S n37cfg (nx:=n37x3) q3 e3 rfl
  have q4 : L n37T 4 n37d4:=(f4 n37d4 (U 8 170 [0x45a25518a]) (by decide +kernel))
  have e4 : 4 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5 : L n37T 5 n37d5:=(f5 n37d5 (Y n37h 6 16 [0x41aaa03fb7cfc780b55]) (by decide +kernel))
  exact hh4 n37B q5 (by decide +kernel)
def n38T:=0x3ec03ec03ec03ec
def n38R : List Nat:=[0,1,2,3]
def n38E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n38B : Bp n38T n38R n38E:=by decide +kernel
def n38z0 : List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
def n38Z : List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : hh0 n38R n38T n38Z :=
  (show hh0 n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n11B n11L (by decide +kernel)) (zNil))))
def n38C:=(BC (C 65536 6 2097152 24 [0x2008e26144080224000010000000000]))
def n38X:=cutIndex n38Z n38C
def n38t : Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 6 7 9 n38X:=hh2 n38B n38tp (hh1 _ _) (by decide +kernel)
def n38w : Code:=(J (J (V 113) (V 159)) (J (J (V 92) (J (J (V 23) (V 39)) (J (V 104) (V 138)))) (J (V 79) (J (J (V 183) (V 214)) (J (V 228) (V 212))))))
def n38h : Code:=(J (V 0) (J (V 2) (J (V 1) (J (J (V 5) (J (V 3) (V 4))) (V 6)))))
def n38d3:=F Wd 212 ((U 256 64 [0x9f8a714f]).take 4)
def n38x3:=(B n38d3)
def n38d4:=F Wd 212 (Y n38w 228 256 [0x278bc34bfc175fc165])
def n38x4:=(B n38d4)
def n38d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3 : L n38T 3 n38d3:=(f3 n38d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4 : L n38T 4 n38d4:=(f4 n38d4 (U 8 170 [0x21660d048]) (by decide +kernel))
  have e4 : 4 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5 : L n38T 5 n38d5:=(f5 n38d5 (Y n38h 6 16 [0x17f6f9f8f555550c600c]) (by decide +kernel))
  exact hh4 n38B q5 (by decide +kernel)
def n39T:=0x35fecec035fecec
def n39R : List Nat:=[0,1,2,3,4]
def n39E : List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,0,16)]
theorem n39B : Bp n39T n39R n39E:=by decide +kernel
def n39z0 : List SliceD:=[(0x55555555,5,[1,2,4,3],false),(0xaaaaaaaa,6,[1,3,2,4],false),(0x33333333,6,[0,3,4,2],false),(0x5050505,4,[1,4,3],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff00ff,5,[1,4,0,2],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,4,[2,3,1,0],true)]
def n39Z : List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : hh0 n39R n39T n39Z :=
  (show hh0 n39R n39T n39z0 from zCons (mkMap (m:=0x68420) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84621) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x64802) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x46020) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86124) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x40826) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x14268) n23B n23L (by decide +kernel)) (zNil)))))))))
def n39C:=(IC 16 (BC (C 65536 16 4194304 23 [0xc000001006a640112285688401a01006844018310040a401a18000020000090067a0000200000e0000000000])) (BC (C 65536 3 2097152 24 [0x440111200c900000])))
def n39X:=cutIndex n39Z n39C
def n39t : Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[]],[2,3,5,6,7,10,11,13,14,15,16,17,18,19,20,22,24,25],[0,1,4,8,9,12,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 19 18 14 n39X:=hh2 n39B n39tp (hh1 _ _) (by decide +kernel)
def n39w : Code:=(J (J (V 113) (V 189)) (J (J (J (V 228) (V 73)) (J (V 79) (V 149))) (J (J (V 159) (J (V 166) (V 212))) (V 92))))
def n39h : Code:=(J (J (J (J (J (V 12) (V 9)) (V 6)) (J (V 13) (J (V 16) (V 17)))) (J (V 3) (J (V 7) (J (J (V 18) (J (V 4) (V 14))) (V 8))))) (J (J (J (V 11) (J (V 15) (V 19))) (V 2)) (J (J (J (V 1) (V 5)) (V 10)) (V 0))))
def n39d4:=F Wd 212 ((U 256 64 [0xbda6715c]).take 4)
def n39x4:=(B n39d4)
def n39d5:=F Wd 212 (Y n39w 228 256 [0xda79])
def n39x5:=(B n39d5)
def n39d6:=F Wd 212 (Y n39w 228 256 [0xda75dc679])
def n39x6:=(B n39d6)
def n39d7:=F Wd 212 (Y n39w 228 256 [0xc675])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 8:=by
  have f4:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4:=(f4 n39d4 (U 16 128 [0xcdc7dc]) (by decide +kernel))
  have e4 : 1 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5 : L n39T 5 n39d5:=(f5 n39d5 (U 32 102 [0xe3adab3b56a54cea5a94a]) (by decide +kernel))
  have e5 : 1 = n39d5.length:=by decide +kernel
  have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
  have q6 : L n39T 6 n39d6:=(f6 n39d6 (Y n39h 19 32 [0x15c908c682851c319c9248229c18ed2b4af89633cdf2f97ef37a796b6d8b6dad610841bde68b6dbfffffffdffffff]) (by decide +kernel))
  have e6 : 2 = n39d6.length:=by decide +kernel
  have f7:=S n39cfg (nx:=n39x6) q6 e6 rfl
  have q7 : L n39T 7 n39d7:=(f7 n39d7 (U 32 102 [0x7bc6fa0c461184610e108406f78cc2118a028060280a600a60280a0]) (by decide +kernel))
  exact hh4 n39B q7 (by decide +kernel)
def n40T:=0xefe0efe0efe0efe
def n40R : List Nat:=[0,1,2,3]
def n40E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n40B : Bp n40T n40R n40E:=by decide +kernel
def n40z0 : List SliceD:=[(0x5555,3,[1,2,3],false)]
def n40Z : List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : hh0 n40R n40T n40Z :=
  (show hh0 n40R n40T n40z0 from zCons (mkMap (m:=0x6420) n8B n8L (by decide +kernel)) (zNil))
def n40C:=(BC (C 65536 1 2 512 [0x0]))
def n40X:=cutIndex n40Z n40C
def n40t : Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 1 10 6 n40X:=hh2 n40B n40tp (hh1 _ _) (by decide +kernel)
def n40d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 4:=by
  have f3:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 2) rfl rfl
  have q3 : L n40T 3 n40d3:=(f3 n40d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n40B q3 (by decide +kernel)
def n41T:=0x1bf01bf01bf01bf0
def n41R : List Nat:=[0,1,2,3]
def n41E : List (Nat × Nat × Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem n41B : Bp n41T n41R n41E:=by decide +kernel
def n41z0 : List SliceD:=[(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
def n41Z : List SliceD:=n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : hh0 n41R n41T n41Z :=
  (show hh0 n41R n41T n41z0 from zCons (mkMap (m:=0x4260) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x1246) n12B n12L (by decide +kernel)) (zNil)))))
def n41C:=(BC (C 65536 10 2097152 24 [0x12008d100435312349950d2008510021800002000030000000000]))
def n41X:=cutIndex n41Z n41C
def n41t : Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 10 8 8 n41X:=hh2 n41B n41tp (hh1 _ _) (by decide +kernel)
def n41w : Code:=(J (J (V 159) (J (V 212) (V 79))) (J (J (J (J (V 228) (V 69)) (J (V 74) (V 128))) (V 113)) (J (J (J (V 213) (J (V 39) (V 67))) (J (J (V 77) (V 104)) (J (V 131) (V 214)))) (V 92))))
def n41h : Code:=(J (J (V 10) (V 0)) (J (J (J (J (V 4) (V 5)) (V 3)) (J (J (V 6) (V 7)) (J (V 8) (V 9)))) (J (V 1) (V 2))))
def n41d3:=F Wd 212 (Y n41w 228 256 [0x4cfc8f928cf19d31])
def n41x3:=(B n41d3)
def n41d4:=F Wd 212 (Y n41w 228 256 [0x8ddecb5fc8bcb45e32fd145fb345f93])
def n41x4:=(B n41d4)
def n41d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 6:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3:=(f3 n41d3 (U 8 170 [0xdf7]) (by decide +kernel))
  have e3 : 4 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4:=(f4 n41d4 (U 16 128 [0x41110001100ab89098cd325]) (by decide +kernel))
  have e4 : 7 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5:=(f5 n41d5 (Y n41h 10 32 [0x5436f27b7ffffb4613712ca05fd3e]) (by decide +kernel))
  exact hh4 n41B q5 (by decide +kernel)
def n42T:=0x1efe1efe1efe1efe
def n42R : List Nat:=[0,1,2,3]
def n42E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem n42B : Bp n42T n42R n42E:=by decide +kernel
def n42z0 : List SliceD:=[(0x5555,4,[1,2,3],false)]
def n42Z : List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : hh0 n42R n42T n42Z :=
  (show hh0 n42R n42T n42z0 from zCons (mkMap (m:=0x6420) n26B n26L (by decide +kernel)) (zNil))
def n42C:=(BC (C 65536 3 131072 30 [0x4011a00880000]))
def n42X:=cutIndex n42Z n42C
def n42t : Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 3 11 5 n42X:=hh2 n42B n42tp (hh1 _ _) (by decide +kernel)
def n42d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 5:=by
  have f4:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4:=(f4 n42d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact hh4 n42B q4 (by decide +kernel)
def n43T:=0x2fc02fc02fc02fc
def n43R : List Nat:=[0,1,2,3]
def n43E : List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n43B : Bp n43T n43R n43E:=by decide +kernel
def n43z0 : List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n43Z : List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : hh0 n43R n43T n43Z :=
  (show hh0 n43R n43T n43z0 from zCons (mkMap (m:=0x6421) n36B n36L (by decide +kernel)) (zNil))
def n43C:=(BC (C 65536 4 131072 30 [0x8011c008800010021]))
def n43X:=cutIndex n43Z n43C
def n43t : Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 4 7 9 n43X:=hh2 n43B n43tp (hh1 _ _) (by decide +kernel)
def n43d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 5:=by
  have f4:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 3) rfl rfl
  have q4 : L n43T 4 n43d4:=(f4 n43d4 (U 4 256 [0x380555]) (by decide +kernel))
  exact hh4 n43B q4 (by decide +kernel)
def n44T:=0x257fcfc0257fcfc
def n44R : List Nat:=[0,1,2,3,4]
def n44E : List (Nat × Nat × Nat):=[(0,18,19),(1,0,2),(2,0,4),(3,16,24),(4,0,16)]
theorem n44B : Bp n44T n44R n44E:=by decide +kernel
def n44z0 : List SliceD:=[(0x55555555,4,[1,2,4,3],false),(0xaa00aa,4,[1,2,4],false),(0x33333333,6,[0,3,2,4],false),(0xff00ff,5,[1,2,4,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[3,0,1,2],true)]
def n44Z : List SliceD:=n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : hh0 n44R n44T n44Z :=
  (show hh0 n44R n44T n44z0 from zCons (mkMap (m:=0x68420) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x60421) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x84602) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x60428) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x12864) n21B n21L (by decide +kernel)) (zNil)))))))
def n44C:=(BC (C 65536 9 4194304 23 [0x11006b4401a1000004401820000060000080000a0000000000]))
def n44X:=cutIndex n44Z n44C
def n44t : Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,20,22,25],[0,1,8,9,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 9 18 14 n44X:=hh2 n44B n44tp (hh1 _ _) (by decide +kernel)
def n44w : Code:=(J (J (V 189) (V 228)) (J (J (V 79) (V 92)) (J (V 113) (V 159))))
def n44h : Code:=(J (J (V 6) (J (V 2) (J (J (V 8) (V 9)) (J (V 4) (J (V 5) (V 7)))))) (J (V 3) (J (V 1) (V 0))))
def n44d6:=F Wd 212 (Y n44w 228 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 7:=by
  have f6:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 5) rfl rfl
  have q6 : L n44T 6 n44d6:=(f6 n44d6 (Y n44h 9 16 [0x172da99bf9546c55000012edeebdcf5d75d7]) (by decide +kernel))
  exact hh4 n44B q6 (by decide +kernel)
def n45T:=0x606060606060606
def n45R : List Nat:=[0,1,2]
def n45E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n45B : Bp n45T n45R n45E:=by decide +kernel
def n45Z : List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : hh0 n45R n45T n45Z :=
  zNil
def n45C:=(BC [])
def n45X:=cutIndex n45Z n45C
def n45t : Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 0 2 6 n45X:=hh2 n45B n45tp (hh1 _ _) (by decide +kernel)
def n45w : Code:=(J (J (J (V 228) (V 36)) (J (V 79) (V 92))) (J (J (V 147) (V 212)) (J (J (V 37) (V 131)) (V 113))))
def n45d1:=F Wd 212 ((U 256 64 [0x9383d42524]).take 5)
def n45x1:=(B n45d1)
def n45d2:=F Wd 212 (Y n45w 228 256 [0x27abf4])
def n45x2:=(B n45d2)
def n45d3:=F Wd 212 ((U 128 73 [0x1c6e4f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 4:=by
  have f1:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 0) rfl rfl
  have q1 : L n45T 1 n45d1:=(f1 n45d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n45d1.length:=by decide +kernel
  have f2:=S n45cfg (nx:=n45x1) q1 e1 rfl
  have q2 : L n45T 2 n45d2:=(f2 n45d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n45d2.length:=by decide +kernel
  have f3:=S n45cfg (nx:=n45x2) q2 e2 rfl
  have q3 : L n45T 3 n45d3:=(f3 n45d3 (U 4 256 [0x93]) (by decide +kernel))
  exact hh4 n45B q3 (by decide +kernel)
def n46T:=0x3aa03aa03aa03aa
def n46R : List Nat:=[0,1,2,3]
def n46E : List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n46B : Bp n46T n46R n46E:=by decide +kernel
def n46z0 : List SliceD:=[(0x3333,3,[0,3,2],false)]
def n46Z : List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : hh0 n46R n46T n46Z :=
  (show hh0 n46R n46T n46z0 from zCons (mkMap (m:=0x4602) n8B n8L (by decide +kernel)) (zNil))
def n46C:=(BC (C 65536 1 2 512 [0x0]))
def n46X:=cutIndex n46Z n46C
def n46t : Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 1 6 10 n46X:=hh2 n46B n46tp (hh1 _ _) (by decide +kernel)
def n46d3:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 4:=by
  have f3:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 2) rfl rfl
  have q3 : L n46T 3 n46d3:=(f3 n46d3 (U 2 512 [0x0]) (by decide +kernel))
  exact hh4 n46B q3 (by decide +kernel)
def n47T:=0x6fe06fe06fe06fe
def n47R : List Nat:=[0,1,2,3]
def n47E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
theorem n47B : Bp n47T n47R n47E:=by decide +kernel
def n47z0 : List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def n47Z : List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok : hh0 n47R n47T n47Z :=
  (show hh0 n47R n47T n47z0 from zCons (mkMap (m:=0x6420) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n45B n45L (by decide +kernel)) (zNil)))))
def n47C:=(BC (C 65536 4 2097152 24 [0xc00002000000000100000]))
def n47X:=cutIndex n47Z n47C
def n47t : Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp : TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg : Cf n47R n47T n47E n47t 4 9 7 n47X:=hh2 n47B n47tp (hh1 _ _) (by decide +kernel)
def n47w : Code:=(J (J (V 113) (V 159)) (J (J (V 103) (V 228)) (J (V 79) (V 92))))
def n47d4:=F Wd 212 (Y n47w 228 256 [0x307b])
def n47x4:=(B n47d4)
def n47d5:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L : Lo n47R n47T 6:=by
  have f4:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 3) rfl rfl
  have q4 : L n47T 4 n47d4:=(f4 n47d4 (U 2 512 [0x1]) (by decide +kernel))
  have e4 : 1 = n47d4.length:=by decide +kernel
  have f5:=S n47cfg (nx:=n47x4) q4 e4 rfl
  have q5 : L n47T 5 n47d5:=(f5 n47d5 (U 8 170 [0x69a010099640201461]) (by decide +kernel))
  exact hh4 n47B q5 (by decide +kernel)
def n48T:=0x6e006e006e006e
def n48R : List Nat:=[0,1,2,3]
def n48E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem n48B : Bp n48T n48R n48E:=by decide +kernel
def n48z0 : List SliceD:=[(0xff,4,[0,1,2],false)]
def n48Z : List SliceD:=n48z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok : hh0 n48R n48T n48Z :=
  (show hh0 n48R n48T n48z0 from zCons (mkMap (m:=0x642) n26B n26L (by decide +kernel)) (zNil))
def n48C:=(BC (C 65536 5 131072 30 [0x1004680220000200850040]))
def n48X:=cutIndex n48Z n48C
def n48t : Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 5 5 11 n48X:=hh2 n48B n48tp (hh1 _ _) (by decide +kernel)
def n48d4:=F Wd 212 ((U 256 64 [0x9f715c4f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 5:=by
  have f4:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 3) rfl rfl
  have q4 : L n48T 4 n48d4:=(f4 n48d4 (U 8 170 [0x124a3488]) (by decide +kernel))
  exact hh4 n48B q4 (by decide +kernel)
def n49T:=0xf66ee000f66ee
def n49R : List Nat:=[0,1,2,3,4]
def n49E : List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,3,11),(4,0,16)]
theorem n49B : Bp n49T n49R n49E:=by decide +kernel
def n49z0 : List SliceD:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[3,4,2,0],true),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0xf000f00,4,[0,1,4],false)]
def n49z1 : List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n49Z : List SliceD:=(n49z0 ++ n49z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok : hh0 n49R n49T n49Z :=
  (zAppend (show hh0 n49R n49T n49z0 from zCons (mkMap (m:=0x86420) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x42681) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x42618) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x60842) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n45B n45L (by decide +kernel)) (zNil))))))))) (show hh0 n49R n49T n49z1 from zCons (mkMap (m:=0x6042) n26B n26L (by decide +kernel)) (zNil)))
def n49C:=(IC 16 (BC (C 65536 16 8388608 22 [0x8000008a248188010b800004200d2800001080232100454200848401054000030000020000060000000000080000])) (IC 16 (BC (C 65536 16 8388608 22 [0x448284e4010508033a1006022008aa40101480312900655200c28a31060802021002242004284008111090010045])) (BC (C 65536 10 8388608 22 [0x108035a900695200d4e4010a08021228f4145188aa4019a08022390045]))))
def n49X:=cutIndex n49Z n49C
def n49t : Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[[],[0]],[1,2,3,5,6,7,9,10,13,14,16,17,18,19],[0,4,8,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 42 14 18 n49X:=hh2 n49B n49tp (hh1 _ _) (by decide +kernel)
def n49w : Code:=(J (J (J (J (V 183) (J (J (V 42) (V 192)) (V 194))) (V 92)) (J (J (J (J (V 215) (J (V 14) (V 15))) (V 103)) (V 79)) (J (V 213) (J (J (J (V 153) (V 217)) (V 70)) (V 195))))) (J (J (J (V 212) (J (V 214) (J (J (V 50) (V 54)) (J (V 77) (V 193))))) (V 159)) (J (V 189) (J (J (J (J (J (V 16) (V 59)) (J (V 69) (V 84))) (J (J (V 154) (V 174)) (J (V 191) (J (V 29) (V 43))))) (J (J (J (J (V 65) (V 66)) (J (V 78) (V 80))) (J (J (V 88) (V 96)) (J (V 109) (V 118)))) (J (J (J (V 152) (V 175)) (J (V 176) (V 177))) (J (J (V 180) (V 181)) (J (V 190) (V 228)))))) (V 113)))))
def n49h : Code:=(J (J (V 42) (J (J (V 4) (J (J (V 21) (J (J (J (V 29) (V 31)) (J (V 34) (V 40))) (V 33))) (V 16))) (V 1))) (J (J (V 15) (J (J (J (J (V 38) (J (V 35) (V 39))) (V 8)) (V 12)) (J (J (J (V 6) (J (J (V 41) (V 13)) (V 26))) (V 24)) (V 10)))) (J (J (V 0) (V 5)) (J (J (J (J (V 23) (V 30)) (J (V 32) (J (V 27) (V 37)))) (J (J (J (J (V 17) (V 18)) (J (V 19) (V 20))) (J (J (V 22) (V 36)) (J (J (V 9) (V 11)) (J (V 14) (V 28))))) (V 3))) (J (V 2) (J (V 7) (V 25)))))))
def n49d2:=F Wd 212 ((U 256 64 [0xc0b567]).take 3)
def n49x2:=(B n49d2)
def n49d3:=F Wd 212 (Y n49w 228 256 [0x68ad790fbc837a9ed0d17dadc462])
def n49x3:=(B n49d3)
def n49d4:=F Wd 212 (Y n49w 228 256 [0x11f3dbd6f304f99dc9dbde6fb796096b709d3d8ceccbd0e182584a37985391616570bb282e2c77c87163be1917657102efdcd651188700139bd4b3df8cc263a2,0x343bf2])
def n49x4:=(B n49d4)
def n49d5:=F Wd 212 (Y n49w 228 256 [0x132387679c5d94a67653967655ccecab2ceca3240e1fc738b0940e2efcac42c2a5deba7142746fe977e4977eaf19df857677e63b30b299df88ecefc8bb3bf2ca2,0x1f30ade6179d27f6c30a9f33a89ccf39eee84c77a58594a1f3bf4971c3be977e51bcefa584a722efc9bcefa5859570e1df90e3877e591c3bf198594cefc47])
def n49x5:=(B n49d5)
def n49d6:=F Wd 212 (Y n49w 228 256 [0x1f3becc2a70efa5df94a177e539177e55c2efcab22efca322eca205df940e2efc677e522])
def n49x6:=(B n49d6)
def n49d7:=F Wd 212 ((U 256 64 [0xbd9f715c4f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 8:=by
  have f2:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 1) rfl rfl
  have q2 : L n49T 2 n49d2:=(f2 n49d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n49d2.length:=by decide +kernel
  have f3:=S n49cfg (nx:=n49x2) q2 e2 rfl
  have q3 : L n49T 3 n49d3:=(f3 n49d3 (U 64 85 [0xa95]) (by decide +kernel))
  have e3 : 5 = n49d3.length:=by decide +kernel
  have f4:=S n49cfg (nx:=n49x3) q3 e3 rfl
  have q4 : L n49T 4 n49d4:=(f4 n49d4 (U 64 85 [0x36ead882186d5ad41e6ec55056d42aaabab1431]) (by decide +kernel))
  have e4 : 23 = n49d4.length:=by decide +kernel
  have f5:=S n49cfg (nx:=n49x4) q4 e4 rfl
  have q5 : L n49T 5 n49d5:=(f5 n49d5 (Y n49h 42 128 [0x267cf57e7e738f1eaf1e3e29249d5162933b3eb4b879af3b7befc93fbe48554075a2c3fd6bf7c2fe487dfe3333952d0f6cfffb2a1ffd69ad502f5a7ff2ac7ff,0x1a94d1b0d07d5b8343b63350bc25b734a823534dcd3634eccdd33eb5a6005c2ed05e1e805371e3686b4c81a1d89a2a9fe6649871a1c3c75c16066db81816cc3e7,0x1882aad7e5b6936a77c136ca4a76a3f53d3bdfa91515e9247ead49d15f12db6e83525a476e1df5d8f03d52bebaefdcf402fbbbd597ddde78a2b9114514646c43]) (by decide +kernel))
  have e5 : 44 = n49d5.length:=by decide +kernel
  have f6:=S n49cfg (nx:=n49x5) q5 e5 rfl
  have q6 : L n49T 6 n49d6:=(f6 n49d6 (Y n49h 42 256 [0x6c8b77bf7c678924feffefbffbef9a9fbe4924950142970ffffbe34cc26460b9f7f1a1fe2f31818bef96849c661d8b0c173fbfc5663131e2d5ddeed77b6f9fb6,0x4f1c997cba00ae3f2087e6df6c72718b57775e3db124924927456ad012492cc56a78328721e87676eeeeeb77777777777776488893488dc2c5249b5c88bbd22b,0x4891c2cd5a120c946c5b24872898f77bb5dedbe7ed8ec8bc5d10dd14ce26c8c6f8e50316aeeebc7b63a05444b03cb77ee54210d63cbd3c7efbf7af7ddbdef7e3,0x49b0401304436a9d4cd3432b3b33e9f48d1aa43ccf724ccccc38e38e69418731a6821b887a25d2e9819b064ea64767d5d1ef7536310cd24333c8c6f8a23c3d7,0x17bd50530925a8b5ef96536cb6cb2db2caaa5b2b78f7a584924b709d3a412db6cb77766c9b855a95f6cb08b22a8fc1bbbb2ad6ae611350b4811483777655ad51c,0x15f0d72c827]) (by decide +kernel))
  have e6 : 12 = n49d6.length:=by decide +kernel
  have f7:=S n49cfg (nx:=n49x6) q6 e6 rfl
  have q7 : L n49T 7 n49d7:=(f7 n49d7 (U 128 73 [0x1eb060f5a14505142828a14d028a1eddb357e3d78c18f45050a287ab550598f7630631141428a74b9930]) (by decide +kernel))
  exact hh4 n49B q7 (by decide +kernel)
def n50T:=0x37757770ffc54fc
def n50R : List Nat:=[0,1,2,3,4,5]
def n50E : List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,8,24),(5,0,32)]
theorem n50B : Bp n50T n50R n50E:=by decide +kernel
def n50z0 : List SliceD:=[(0x5555555555555555,8,[1,5,2,3,4],false),(0x3333333333333333,7,[5,4,0,2,3],false),(0xcccccccccccccccc,6,[3,0,5,4,2],true),(0xff000000ff,5,[2,1,5,0],false),(0xffffffff,7,[1,4,0,2,3],false),(0xffffffff00000000,5,[3,0,1,4,2],true),(0x1111111111111111,5,[5,2,3,4],false),(0x2222222222222222,5,[5,4,2,3],false)]
def n50z1 : List SliceD:=[(0x505050505050505,6,[1,5,3,4],false),(0xa0a0a0a0a0a0a0a,6,[4,3,5,1],false),(0xaa000000aa,4,[2,1,5],false),(0x5500550055005500,7,[1,5,2,4],false),(0xaa00aa00aa00aa00,4,[4,5,1,2],false),(0xaaaa0000aaaa,6,[5,2,1,3],false),(0x5555000055550000,7,[1,5,2,3],false),(0xaaaa0000aaaa0000,7,[1,5,2,3],false)]
def n50z2 : List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[4,1,2,3],false),(0xc3c3c3c3c3c3c3c3,8,[4,5,3,0,1],false),(0xc0c0c0c0c0c0c0c,5,[5,0,3,4],true),(0xc0c0c0c0c0c0c0c0,4,[0,3,4,5],true),(0xcc33cc33cc33cc33,7,[4,2,5,0,1],false),(0x3300330033003300,5,[5,4,0,2],false),(0xcc00cc00cc00cc00,4,[0,4,2,5],true)]
def n50z3 : List SliceD:=[(0x333300003333,4,[5,2,0,3],false),(0x1111000011110000,4,[5,2,3],false),(0xcccc0000cccc0000,4,[3,5,0,2],true),(0x33333333,6,[4,0,2,3],false),(0xcccccccc,4,[3,2,0,4],true),(0xf00ff00ff00ff00f,8,[1,5,4,0,2],false),(0xf0000000f,4,[1,5,0],false),(0xf000f000f000f00,6,[4,0,5,1],false)]
def n50z4 : List SliceD:=[(0xf0f00000f0f,5,[5,3,1,0],false),(0xf0f00000f0f0000,6,[3,0,1,5],false),(0xf0f0f0f,4,[4,1,3,0],false),(0xf0f0f0f000000000,4,[0,3,4,1],true),(0xff000000ff00,4,[5,1,2,0],false),(0xff000000ff0000,5,[2,1,5,0],false),(0xff00ff00,5,[1,4,0,2],false),(0x55550000,4,[1,2,3],false)]
def n50z5 : List SliceD:=[(0xffff000000000000,4,[1,3,2,0],true)]
def n50Z : List SliceD:=((n50z0 ++ (n50z1 ++ n50z2)) ++ (n50z3 ++ (n50z4 ++ n50z5)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok : hh0 n50R n50T n50Z :=
  (zAppend (zAppend (show hh0 n50R n50T n50z0 from zCons (mkMap (m:=0x4a8620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x24a806) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x682a14) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x600248) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x4a826) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x182a64) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x286400) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x248601) n14B n14L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n50R n50T n50z1 from zCons (mkMap (m:=0x486020) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x624081) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x600241) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x481620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x421861) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x208461) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x418620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x418621) n10B n10L (by decide +kernel)) (zNil))))))))) (show hh0 n50R n50T n50z2 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x28641) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x426aa8) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x286014) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x864112) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x62a4a8) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x241806) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x841612) n21B n21L (by decide +kernel)) (zNil))))))))))) (zAppend (show hh0 n50R n50T n50z3 from zCons (mkMap (m:=0x208406) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x216400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x412816) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x28604) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x82416) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x46aa28) n49B n49L (by decide +kernel)) (zCons (mkMap (m:=0x400026) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x621084) n29B n29L (by decide +kernel)) (zNil))))))))) (zAppend (show hh0 n50R n50T n50z4 from zCons (mkMap (m:=0x204068) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x812064) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x26048) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x164182) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x201648) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x610248) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x41826) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x16420) n1B n1L (by decide +kernel)) (zNil))))))))) (show hh0 n50R n50T n50z5 from zCons (mkMap (m:=0x114628) n23B n23L (by decide +kernel)) (zNil)))))
def n50C:=(IC 128 (IC 64 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x9400002c0000200000108000040000022000006000001800005c00000a00001c00000d000008800002800001800000600000])) (BC (C 65536 16 33554432 20 [0x9800003c0000002008b4000003800001600001b000002100618c000012000007000001000000000000200001f00000200000]))) (IC 16 (BC (C 65536 16 33554432 20 [0x120a2a040084e200825900412d209032400857200d23100212080103e401919000010900440080209000000f00000090061])) (BC (C 65536 16 33554432 20 [0x122a09a40114a200427a41208080352c401ac9200d08900457c8033c24011cb50e824100223922a09691504e4828a5a4145])))) (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x58803080905a21200d0f9006b8480351e4010492004002418c0146209ea1d049200d602a7412800001e915051200c0510041])) (BC (C 65536 16 33554432 20 [0x1880354c401846200d101004484802042401adf200d43221687c8011be400848200d09800004522a13e401a242008a02416b]))) (IC 16 (BC (C 65536 16 33554432 20 [0x6c80303a402143200841900416d303436401a00483173900210120c43a40206520042190021413410969048cd48a84210062])) (BC (C 65536 16 33554432 20 [0x2d449080a85161200d26800006c80204800000056082e8000021342000ab10404828e090063408035364018cf4828a810068]))))) (IC 64 (IC 32 (IC 16 (BC (C 65536 16 33554432 20 [0x988010cc401161200430a88218080343ea3085e200810900432d47a0909a088e50e82f9006900804610885a09200d2728921])) (BC (C 65536 16 33554432 20 [0x6d42b00e40190051884990068008021424010a700001090062008033809059c02011c02418e0152c63e4018e6200445a4162]))) (IC 16 (BC (C 65536 16 33554432 20 [0x2d449022401092000005900632d42b1809158d5000000100630154b1809150c02008602a5431c8033cc40188b20084b10045])) (BC (C 65536 16 16777216 21 [0x5900217900210100215900206900425a452002458c02456b01006b02456802a56802a168010068328168b10021890063])))) (IC 32 (IC 16 (BC (C 65536 16 16777216 21 [0x5a8d23fa816a5a89235900223a81645a4522390041b100625a892299006a5a8f215a8d21028c2102218c690041710021])) (BC (C 65536 16 33554432 20 [0x21341192401a8e5068a5a83450151a280ab114e2008a59004500804580a9620054310010088948020a0a05a0b4c246590023]))) (IC 16 (BC (C 65536 16 33554432 20 [0x8023404008c02008e02a14701592280aad9c055c8a02458e7c802196a3515f200825a65457d10a092a248005188b090063])) (IC 16 (BC (C 65536 16 33554432 20 [0x388030c240105f200c202a18c01544600aae31f482425900650154c6164018405188c5900468530908c400881200c5090061])) (BC (C 65536 13 8388608 22 [0x5900674200cb6a059c154b3d90066e200cb6a2d96d41b2d90069b200c464008ad44b15a8761])))))))
def n50X:=cutIndex n50Z n50C
def n50t : Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[[]],[2,3,4,5,6,7,10,12,14,18,19,20,21,22,23,24,25,26,27,32,33,34,36,37,38,40,41,42,44,46,48,49,50,52,53,54,56,57],[0,1,8,9,11,13,15,16,17,28,29,30,31,35,39,43,45,47,51,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 269 38 26 n50X:=hh2 n50B n50tp (hh1 _ _) (by decide +kernel)
def n50w : Code:=(J (J (J (J (J (J (J (V 219) (J (V 109) (V 47))) (V 89)) (J (J (J (V 61) (V 68)) (J (J (V 9) (V 28)) (J (V 37) (V 42)))) (J (J (J (V 62) (V 135)) (J (V 150) (V 158))) (J (J (V 185) (J (V 27) (V 64))) (V 16))))) (V 79)) (J (V 149) (V 92))) (J (J (J (V 213) (J (J (J (V 104) (V 203)) (J (J (V 5) (V 44)) (J (V 76) (V 127)))) (J (J (J (V 141) (V 205)) (V 60)) (J (V 208) (J (V 210) (V 164)))))) (J (V 214) (V 215))) (V 197))) (J (J (J (V 113) (J (V 147) (J (V 217) (V 218)))) (V 159)) (J (J (J (J (J (J (V 133) (V 138)) (J (V 170) (V 204))) (J (J (J (J (V 31) (V 93)) (J (V 120) (V 137))) (V 171)) (V 145))) (J (V 209) (V 168))) (J (J (V 216) (J (J (J (J (V 163) (V 165)) (V 39)) (V 114)) (J (V 178) (V 211)))) (V 228))) (J (J (V 212) (V 206)) (V 189)))))
def n50h : Code:=(J (J (J (V 8) (J (J (J (V 0) (J (V 95) (V 122))) (V 23)) (V 7))) (J (J (V 13) (J (J (J (J (J (J (J (J (J (J (V 231) (V 233)) (J (V 234) (V 235))) (J (J (V 239) (V 241)) (J (V 244) (V 245)))) (J (J (J (V 249) (V 250)) (J (V 251) (V 253))) (J (J (V 254) (V 255)) (J (V 258) (V 259))))) (V 35)) (J (V 64) (V 86))) (J (J (V 132) (V 159)) (V 191))) (J (V 77) (J (J (V 56) (V 187)) (J (J (V 178) (V 189)) (J (V 194) (V 226)))))) (J (V 18) (J (J (V 62) (V 76)) (V 75)))) (J (V 28) (J (J (J (J (V 29) (V 192)) (J (J (J (J (J (V 260) (V 262)) (J (V 263) (V 264))) (V 57)) (V 82)) (V 44))) (J (V 27) (V 32))) (J (J (J (J (V 240) (J (V 102) (V 107))) (J (J (V 110) (V 126)) (J (V 136) (V 151)))) (V 94)) (V 115)))))) (V 2))) (J (J (J (J (V 9) (V 5)) (J (J (J (V 65) (J (J (J (J (J (V 163) (V 174)) (J (V 219) (V 246))) (V 73)) (J (V 125) (J (J (V 252) (J (J (V 265) (V 266)) (V 39))) (V 33)))) (V 124))) (J (V 93) (J (J (V 153) (J (V 61) (J (V 114) (V 147)))) (V 111)))) (V 3))) (J (J (J (J (V 79) (V 15)) (V 4)) (J (V 11) (J (J (J (V 22) (J (J (V 216) (V 248)) (V 193))) (J (V 40) (J (V 90) (J (V 36) (V 54))))) (J (J (J (J (V 89) (V 156)) (J (V 181) (J (V 45) (V 53)))) (J (J (J (V 68) (V 78)) (J (V 80) (V 85))) (J (J (V 88) (V 104)) (J (V 116) (V 120))))) (J (J (J (J (V 154) (V 179)) (J (V 184) (V 200))) (J (J (V 247) (J (V 43) (V 47))) (J (J (V 51) (V 52)) (J (V 58) (V 59))))) (J (J (J (J (V 69) (V 117)) (J (V 145) (V 146))) (J (J (V 160) (V 166)) (J (V 168) (V 218)))) (J (J (J (V 227) (V 237)) (J (V 238) (V 267))) (V 42)))))))) (V 1))) (J (J (J (J (J (J (V 25) (J (V 34) (V 131))) (V 20)) (V 17)) (J (J (J (J (V 19) (V 84)) (V 41)) (V 112)) (J (V 67) (J (J (J (V 158) (J (V 63) (V 101))) (V 24)) (V 108))))) (J (V 6) (J (J (V 16) (V 10)) (J (J (V 100) (J (J (J (J (V 50) (V 55)) (J (V 92) (J (V 268) (V 38)))) (V 176)) (V 26))) (V 30))))) (J (J (V 14) (V 12)) (J (J (V 31) (J (J (J (J (J (V 71) (V 185)) (J (V 211) (J (V 46) (V 91)))) (J (J (J (V 106) (V 139)) (J (V 142) (V 143))) (J (J (V 149) (V 152)) (J (V 180) (V 182))))) (J (J (J (J (V 183) (J (V 48) (V 81))) (J (J (V 96) (V 97)) (J (V 109) (V 135)))) (J (J (J (V 164) (V 169)) (J (V 173) (V 177))) (J (J (V 195) (V 201)) (J (V 203) (V 206))))) (J (J (J (J (V 212) (V 215)) (J (V 224) (V 225))) (J (J (V 229) (V 236)) (J (V 257) (J (V 60) (V 70))))) (J (J (J (J (V 72) (V 74)) (J (V 83) (V 103))) (J (J (V 105) (V 118)) (J (V 119) (V 127)))) (J (J (J (V 129) (V 137)) (J (V 138) (V 141))) (J (J (V 148) (V 150)) (J (V 162) (V 165)))))))) (J (V 37) (J (J (J (J (J (J (V 170) (V 171)) (J (V 172) (V 175))) (J (J (V 190) (V 196)) (J (V 214) (V 220)))) (J (J (J (V 222) (V 232)) (J (V 242) (V 243))) (J (J (V 256) (V 261)) (J (J (V 49) (V 66)) (J (V 87) (V 98)))))) (J (J (J (J (J (V 99) (V 113)) (J (V 121) (V 123))) (J (J (V 128) (V 130)) (J (V 133) (V 134)))) (J (J (J (V 140) (V 144)) (J (V 155) (V 157))) (J (J (V 161) (V 167)) (J (V 186) (V 188))))) (J (J (J (J (V 197) (V 198)) (J (V 199) (V 202))) (J (J (V 204) (V 205)) (J (V 207) (V 208)))) (J (J (J (V 209) (V 210)) (J (V 213) (V 217))) (J (J (V 221) (V 223)) (J (V 228) (V 230))))))) (V 21))))) (V 269))))))
def n50d4:=F Wd 212 (Y n50w 228 256 [0x3743cea4e9decc30e9e747703e7530601ec118150])
def n50x4:=(B n50d4)
def n50d5:=F Wd 212 (Y n50w 228 256 [0xf5b37d9d56cea7059d1c80551304601f67470a3674e8c102d72302a074ee3c85c0f7a89804f67bd4c121e074f3a382ba01e4140fd79d1c1279d1180b3a398052,0xd56a7dd45279dc6a4f598293ced58e1ef9d4489e49e7549e75222ebce8e407bfa1d55d0ea24574481c107bd44c0d23dea260903a75063703dea0c1fece9dcb,0x390f3d6cfe552274ef9d48932f1c0bcd79dc62bea930163817ae365dd0f3d6ce2b])
def n50x5:=(B n50d5)
def n50d6_0:=F Wd 212 (Y n50w 228 256 [0x1bfd03d2750bc8063902d50724057a9c8f0281eff60e01f674d9cd79dd5f3a8382bfd83575d41c81275060602bd418101541c8c017d66a0e4046523ea839001b,0x14f51c5541c820233a7a8e2b7d2f5418205be97aa0c59540faa63d6a8390b81f7d2f541c818d9ef53040afaa6043c0faa0e4066cf7a839017b3ecea0e0af513a,0x22bea898103ecea24459af3a39647bfd4c1aece9f3b3a3824eecf5f37d535aa2715507208c03a79d1ca91f541c828d9f7dc79045b3efa5ea839041b3a7767af9,0x3aeb6cde8ea693a89d644818abaea0e4107bfd4c0d23df544e0aff52ad51230481eff460ff674f67470607d9d41c])
def n50d6_1:=F Wd 212 (Y n50w 228 256 [0x12ef5609ad524b7a4ea63d6a8e9bd2752ac5591236cdaaff5ab6ac9562d3bc161fd4adec532670feeaecdfea2557fa9192aff60d57fa90353c9365caf50608,0x3a8ea6311277a89526ce1fdd26ce38339aea6355fee46adf71c36d57c9abe4481ab0fed5aafe865ef8aeeaff561ac6de671c19d71b6759ed9ba1b3a2ba5eb2fb,0x76752ad9d4c6ad535aa2660ad9d4e92b6752ac70fb3a891126ce6bceeaf9d41c80f7d475122df4755a8ea6316fa9c8c57fb0711b16f432f7fcaeb21b3be5512a,0x192cd65e43cf5b3f96b6615d5396cea293])
def n50d6_2:=F Wd 212 (Y n50w 228 256 [0x6fb3a8916cea6312772fad9ebe5e49b3d7ca77d9d1c])
def n50d6:=(n50d6_0 ++ (n50d6_1 ++ n50d6_2))
def n50x6:=(I 64 (B n50d6_0) (I 64 (B n50d6_1) (B n50d6_2)))
def n50d7_0:=F Wd 212 (Y n50w 228 256 [0xc78140fbe8e4046cfbec18ab7d1c807d9f6750705bec18a93e665ce1fd2eff7605a7cdf9bff39aea0eaff44b2057fa30202bfdc8958af4723c0a47c3fa39003b,0x148eaf4720815c06a390202d523165e07df4bd507202f67df462355fea757fa5ee77d42f54497be8c8bdf40c75be89640b7d1c690b7d1c9016fb912b16acea91c,0x141c16a3a830d03efb8f208f67df71e410ecfbe97701aa0e40467bd41c81ed9f7d2f542f7d675448e4540faa24605767bea9d6b8f4e5a97ae32f5e917ad58e2b5,0x77dabc56fa9d5fee4102df539202df720405bea62ca567d9d])
def n50d7_1:=F Wd 212 (Y n50w 228 256 [0x7ea460d767df4b4c06a8391807df4720bb67df4720b767d9d41c127f4b4ea0e4548fbee3d6fb578adf53040b7d4c59740faa0e414ecee5beeb7dc7adf7a5912b,0x72083df7d4e0b7d48c0d23df7d4ab5448e0b7d48c12074f7d2d301aa0e40c0f7df52ab80dcefa8390207d9d41c16a3a9adcefa891566ba8391647c83906fb3e,0x4587f4716f62bfd4a9cafe5efa3bad475357fa5ee77d44eb7d8fdeb7d48cb5bec1eb7d4818ab7d4a02b7d489293e665ce1fb3bdae969f37e6ffce6ba83abfd12,0x1df6ad015905af6adf45ab6adf6ac5a76adf71eb7dab12c])
def n50d7_2:=F Wd 212 (Y n50w 228 256 [0x1bea36721b3be4ce0ad9d41ba5eab04d27aa275b9df531eb7d8edeb7dc8f590bc8903d6e77d4e96b547adeb5448f5b9df52ac55be8b7ed5bed58b76d5bee340c8,0x1c709b56a891a93bb37c9db37c8db3d7ce7ef9cadef2f7a197bfe45ef0aee9cb7dd86b7d58693bb3d7cbcb9eb00f24f972e7ac02601caf9972decebadb3259ad9,0x3a8ea255bec1c46c4586cccb9c3de5df7de6eeae037dd86af99befa8956677d4c6abefa9192b7dc719b55f7d8355f7dd5f7d481ab7d])
def n50d7_3:=F Wd 212 (Y n50w 228 256 [0x14f179af3aabf325b3a8ad9d448e1f67507203df7d838])
def n50d7:=((n50d7_0 ++ n50d7_1) ++ (n50d7_2 ++ n50d7_3))
def n50x7:=(I 128 (I 64 (B n50d7_0) (B n50d7_1)) (I 64 (B n50d7_2) (B n50d7_3)))
def n50d8_0:=F Wd 212 (Y n50w 228 256 [0x1df4bdf5239015b3efa5efa91c8281f7d4e4036cf7fa5ee77d41d6fa281adf444b205be8e47405be8e44ac5a8e478148fbe8e4026cf7df47200f67befa39005b,0x116fa391652b3efa304db3ee77d41c8681f541c81ed9f541c815d9f7d1c811d9efcc96a5ea91c56a39040b51c8b216a3915216a390d0f03df7d2f7d48e406ecf7,0x1fa39071b3efa3906fb3df7d1c836d9f7dc834d9efbee419ecff4720c367dcefa8391523efa9d496fa38adf4720816fa39165d03df7dd6fa9d496fa38adf47208,0x77d48aaff4bdcefa83adf45035be8896402df4715b62df47157707df5238d23efa91c903dc06fa390207df522adcefa8391647befa39075b3e])
def n50d8_1:=F Wd 212 (Y n50w 228 256 [0x3adf4bdf5207adf7a5adf5fb7adf5f77adf5f37adf5d77adf5cf7adf6ac55bea5015be8b5ed57df75bea4495f45876adf457f6adf457b6adf4623c16fa2b5b8,0x1fbcd97bedb65ef6b2f7d1dd5c06fbb0d6fb3bbd6fb39bd27cdf992ccdc0496f6735b3a8ea6ae037d2f73bea275bee3d6fb21bd6fb1fbd6fa9196b7d8bdeb7d83,0x1d9d41c3efb0622df462315f7d4ab7dc6ac3671f6ca7cb972e402fcccb9c3e7277ce46f9c7de67626fcbbe])
def n50d8:=(n50d8_0 ++ n50d8_1)
def n50x8:=(I 64 (B n50d8_0) (B n50d8_1))
def n50d9:=F Wd 212 (Y n50w 228 256 [0x8e29ee0fbe8e4591f7d1c83ad9f7d1c836d9f7d1c833d9f7d1c8a91f7d1c8e81f7d1c8959f7d1c8681f51c8f03efa3901bb3efa39015b3efa3900db3efa39052,0x37e64b797beef775becdef599df535bea455be8b86d5be8a02b7d112c16fa3900b7d1c57d8b7d1c54d8b7d])
def n50x9:=(B n50d9)
def n50d10:=F Wd 212 (Y n50w 228 256 [0x77d1c8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 11:=by
  have f4:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 3) rfl rfl
  have q4 : L n50T 4 n50d4:=(f4 n50d4 (U 2 512 []) (by decide +kernel))
  have e4 : 5 = n50d4.length:=by decide +kernel
  have f5:=S n50cfg (nx:=n50x4) q4 e4 rfl
  have q5 : L n50T 5 n50d5:=(f5 n50d5 (U 512 56 [0x22201881b164418844620082b4461f0e14c44522914c3cd86c8743a1b0e86c34af0f]) (by decide +kernel))
  have e5 : 43 = n50d5.length:=by decide +kernel
  have f6:=S n50cfg (nx:=n50x5) q5 e5 rfl
  have q6 : L n50T 6 n50d6:=(A (f6 n50d6_0 (Y n50h 269 512 [0x85887f49c9c47f910fb2bf302f55ab6db69393d18a0ce53abe1bf87fe1dfd757e8d757e8dd94ff761ff87fc8285db6da4e4f462161ffc877e3ff8f7e1bfdc,0x631f8cfe989a62484891200912084eec5fe04c5226a4104089288a44122bf8b7f04ec5bfb8f14fe88b125d6d42c9c9f505897ffaff50a15282a505cc88fca21f,0x85a57cdbe452fff55ab6db69393d18ad4a39f8eff44813f2be50fd7d946ff0dfc67e51afe8502a40a1a7788140a39f8effce39f13ce37f13ce2bf8c7e35f3bd,0x62df8c7e4dfc917f12ee4bffeb21fe8c9c9e8e5aad62250a907e25f907f464e4f472d62653bd641fcf7ab51efaf6cecc3bfa0b65bf]) (by decide +kernel)) (A (f6 n50d6_1 (Y n50h 269 512 [0xe7327274cd2883c854a0b22f8750a164e3930a1647fb50537537589fe51f907e43fd750a951c649f5a994142e8c9c9e8ec838c8bf2727269f58ffe4ff7ebe3df,0x1100591fe5dfd96fe57f10094ff1eb1e8ecececececece778f477028ececececed696d7a93b0a16398e6311028593939393a669441e52b73bb8afa6d29fd74285,0xeee9ca395bb34fe8999ff665f0a164e4e4f3993ce75225db2bfcfce4e4c285f3f3f3f34290af3f33c43f8f522fa14176d055ae4e4e49f13441a229987e5ff,0x651fc2a5df2dbd6f9ec7ddddd3ea953ba73c9e73272793e64eb692957ad19393d1d9071927f3923fcdfe536feef9859afe9baafda6e890a164e4e9eeabf629f,0x33d7a992f92f98fe4be4be4be4bd7af9ebc4356cbff29f88364df947f70a9bfc8e5098cfe4bfd93ff64dfb2b44e81bbbbb34fcaffbbb25f94c3e30a2997e4bf,0xcbbfb30fecdfe244e85226989022ff97ff768a9b7c489d0a44d313a7781208a8a1224b3e2088fc489957d4bc46bf35fc9bf2bfecc3fb32fc97cabe2bbe4bd7af,0x7429dd1baa4489]) (by decide +kernel)) (f6 n50d6_2 (U 512 56 [0x80666010080410e170b89c4080438c3d1d0690482e2069b0d801008366a0d0697506e27102010e30f4701ae2069b0d90f928363801938041b1b008363641,0xcd40331364a0ba410080668410097402b0]) (by decide +kernel))))
  have e6 : 136 = n50d6.length:=by decide +kernel
  have f7:=S n50cfg (nx:=n50x6) q6 e6 rfl
  have q7 : L n50T 7 n50d7:=(A (A (f7 n50d7_0 (Y n50h 269 512 [0x1d8285db6d82edafa9b502ea27ad368f45acf50a15acc682850ad5da6b1a682934d3415afead34d34168b5855ac2d16b696d2c2c2acb2b5da7f45af2b4eab66b,0x10a142d7be4142850a1617856a1ff5ad6d5e4bb37cf89fe2df2db17f42853f3d76ce667058a7fab1642e64285885ac7faa39cf97856a23f5ed95ed96b5ae87fcb,0xe56bb4fe8b5e569d56cd7b05cac8a3f5ad887e27f897f334e51cadd8bff5d5e06e68ddddddad7f761df89fda68fcf50a1623fcc0a1429ba9bae6ef8afc882e05,0x18a7e3a31da32ca23982318ed989e275adadcb5e5af5a0b5ad7ab5ac2d74d5b5b96bcb5ee85ad6bd5af2656b5eaffaada0b96bcb585a05ad6b5ada5b4b0b0ab2,0x318ed98b38b97b56acb5e5ad6bd5cab8ac45c5797ab58cb5c5622d48e7bb17fd15aa74bebb45457fb16f89ddd1cf715a3988268104ddddd2dc17f774e78ed1d1,0x16b3008235f4d1da48d65f1a692082352e4c92e6467f9ed7f3afd24b9f1adcb5e5ad6bd5eae2b11715e5ead632d71588beab54768e8c63f1d18ed196511cc11,0x631a6d1965a473291da918e76ba318d234f6be35fda81f58ed18d05d63b4659691104a476a463bdae8c44a444b55aa9b53aa9b082535f5294ea6ad5d4d66356a,0x1d8b17757159665aa37f8f7f235fe75a7a47c957b2eae55cb1bfe2e3bfa75463915e2d95f9d56aeaeaa533999eaeacc10439f3859d5cebcebb52deb4b7ac76,0x373d1da346ad4bdba9796bd82d6b5ac2e5ad796b5ad57d31cfb4d5aad56ab55eb32f56ae5dfceb1ffe601041b0dfd7ffb4f4e5b7ac2cb56a910452d4562ea1f5,0x222f75ade9907f4bf334cef33bf77300826eeee96d6ffbbb8337548826b56acba752f2d6b5c572ae2bc5c579715c5715c67f1efeda3bfdad5b6db5bd769393d1,0x1be635998dae24ccbb59982098931b5ccc4820992cb92e4b2e35998dadeb330f987cccbe666166637e4b2e4b2cb92b5b96bcb5ad7abd5c5622e2bcbd5ac65ae2b,0x3d5d58d358949523fde928e748933333a8f7239ceed7b7b79ce94949474afafa0a171a6b028591fd282b6a14285b9050a15a6bfa850a941529ac6a45f4815afa,0x292bb4874ac92e49529292929234d7d01041f5f47b6b98142e24c499822411236ada9edae49724bf4d67d01040d3473b4d5e8f8931224482241121fab24b925,0x1489127d251ff476f3b7a537a52439d224aeebb498d098266293999998d633c13046fc492e64b2cb92e34d7d01041f4947fd1ce73a4498d6243a43a41120892bb,0xb69f3f3917d2369497a0b23fde82deaf57bff5feb0bbd15f6eb6eb7bdef1def7fa39febe928ffa39ce7fa48748748748748749f493e9257692bb495da4aed224,0x4d5cafcddd83ef0e7d7de61ab0d5cafc9774f87924179c93ea9f50703dee9749d9deeeea952446a95df7a3e66611c88e7382f3dee76772727f490e79fea33ffa,0x252ec100824bbb838d59ddb436c4350810f2bca59f67a23b3bd22d947e55fcccfafb22a70dfd97f4c1c4cfa88033d666ee9ce6a1b99aa59886a1306a795f986a,0x535e5e7e6450efcb7e0057b22d220041014bffb4c86e66a91045206ea6bca9d3f3f3dd2e9a74c888828523c8828585e7933d33d169169d9dca7f2bfe6456b88d,0x1dddb6db0931d4dbad9fc7db6db043b5bb7b1cf4c7db6d1d4db92b676db6c1d6f6729af2ce7cf30ffe756b88dccabc88045cbbb6776d088264a5ff987f488a5df,0x1cca6db6da9b65f6d95d76a075d9b6da3d948e7b4529d2faee9515a39ee97d774b7744ed15a3988268104ddddd2ddd7ebf74fba7d2d53aa54eee97eee8dddcc6f,0x88bd8e7d4a6a536cca1e945753d29bb9cd36948cf4d8285db6c14285d44f50bb676db461766530984da99b6cb4ad3b522ef66f7ec26db6cca6db6bd30826d9b6,0x4e7a61309b5365af71f076]) (by decide +kernel)) (f7 n50d7_1 (Y n50h 269 512 [0x1d8c0addd8ebb99a057bdda7b1d740826eeeee66e66a9104dd4c209b336da9b63ec26cc73d30984db47536e4ad9c1db6136db075bc79f4c26136db47672bb09b6,0xec24c7536e4ac7c1db6db6d83adeeadddb6ddb7a96bddd583b65ec95bb5376dc57d3753afa51bf769ba95b4dddbeecb4afdb64ebe5db76c57ecdfb525cdaedb6,0x2240122614209034489c4fc84e909d13456d291a07a2ce68a77d14ef122694dd145af769e7ad3a61e888b3d73d69d3a74c494d7e4248803cf1ba47eea56eedb6,0x1a65a539fee66a9104531a7512d715af6e970104cb5edb044131ceb5c56bdba5c04132d7b6c1104c2448952fa6244899afc4953a75d909212248a8a1224489104,0x189463b664631896631087a25af6d883d456bdba5c04132d7b6c1104c539fcebf3cf96903c3d114e3e4510fcdbe537f96bfd914efe509d53d14c00f421c42d78d,0x7658bccad77f91f27df2cb1ff00d03699e7d3d0369e9f7468dd3e9f69a9a6a7400344a912a754a9d000d000d000d03548000eab54768e8cf7f1d4eaa754691,0x707f138a13a5f99987c963ae64eef1ddf656e0ccccccdcccc8eb92deb3333251fcbd5eb3295e1d70f80bbfe77cfff987ccccbafcb3330b33017e4b29fea57875,0x1a0ff7308b330413372c1fcdc3f331488264bbac89227796e45cdd67fe122698912269d3aecd3654fbe2744ed95655153ffee891041204100d122715fb284e909,0xd9591d732cefb3becadcc03330413370fc2c8eb998a441334767664e4e45fa07f6da91db6b9c76daf5b317ee9c88fe81fd0a54cb25cce9ccce9c0eb997bbf8ef,0xe3bd7289fcc35666667bd7249c924d5cbbc0ebc17e3b5f44fe8c73bd63a345fc7524ea92751a6d9918fb5a46318d22189958b5af757d3912fd0bfba325e9ccc,0xd36931a6d9918bb5a46318d2210c7472d39699393b9df46fed6f6da3b215b6db517f1d177b68d36bd539ec97235fc1391762608cf330d59ef58bba37f31698bb,0xdffe142e73b66739b350fe767390b9cdb7f9c85cf97e7471bd705dc9c985d85dec1db68ec73bf22bf6db6a3fe3b977b6a476bd7317b7abd7461c768d1ff1d46f,0x2152a9d30a1702d37f81697f0a16a7fa74143a850a1630a142d87e44142850a14dd4dd5d77dfbf0bc2a5672d754bf1e6d1f25adba748fed33e5b64fe88caddf,0x1db2d7b39aa7f21739196b23217259ce6e3fce72b5e53ab3cedbb12db4b53dd57ecdbf48fe6d3bf9bbb4afd95a06eeeeeedc3f5cfeee9ca395bb80fe8996fe91f,0x16f6fd39f339cce6a9fce776993e73333ab39cdebf9cc9d6d265d734f755fbb65af6d2caddd1bbb72fd356bd1295bb65af6ed57f9dceeeee42ceeead7fd74285,0x3ba59ddd6fd965a8ff7748e7cb5ed1a87e3b63b096588cc8c62598e557e8c6318b97b38d27f9994ffd373999c5e95b2cbbb55fe77769d6b7ecbbb8afeaddd93a,0x13a565eaf587a4fe55fa67ef57aa9fef54e8e7ddddcc3e47873ddbf6a3911ce752a55eb81fd13eaf505e74a8d257f8d4bfbbbb1c6f1f2099495b96bdb6c76ddcc,0x56bce5af6e9f76d8edbbba3775f3fb7374bf37774fba5f4bfed33f99ba06eeeeeedeff74fea953ba954eb2d7b6d9d9d9d9db6731ec96ceda3b676ca73cdea95f,0x1db6c95aa3fc1753ff13b9e6e714a885b9c630b19efee71ced93296a652d4ca5a994b5a2fccada8ff5ac539ad56b738ad72ad796a9bf257af2f6cd0febcaf39cb,0xe7555f9db90dbc9cfd58209d4bb4fd7d5bbb1cf9ce604fbd5a142e7395ac2e7356fe42e7232d64642e4b39cdc7f9ce56bca75679ced9ced90b23fa505a9fea5f,0xd3a6000009a626985200026989a673c6358fc7a8462b5c63b2cbb9620117b318c63a3a23b448881abff6d1a08b3871cf9c8822b1ce6e3fce63b94addb39ccc1,0xf56eead7b5ab5adceeeee800014cf5fa9e7d3000000000000000a679f4c0017ebefdafd40029d3]) (by decide +kernel))) (A (f7 n50d7_2 (Y n50h 269 512 [0x273eeeede8f9b9bbaa54a6efc17c452229ea8d362c5dc83497fb777687dfd5b15af72f762209b2af6c776ed12226eda55ea56eec773bb53ad3ee77776edd0dbd,0xd3a672a7d3d34c1c4388033d6966f497491d9ce77a45bbbd27cdcd3e9f54a922666a11489836d7a925239a9e9ad7cfd54ed594c1c4388055ffb24fd8bfb6ae9,0x748a981041b1d6c7fda74cf3f30285e98eb9b9b994e9d6efc1fc4522296d762c5dd9dbbacadb4d7969100208348b69d3f3f322a74fa4fcdcd2e9a74c88452229,0x70f800c18306661f0ecd9b366000005398025dfbf69767cc3e46ff98f59ef04b87ccf76af9d9de1f33293ff799999989779efdb3c67999d6375f8a71baf6d5b5,0x3ba04137776ca1ddb97b7744089a73ecac2f31d965dc2099ce6dbfce727d91039d9ce727d958cedce6f5fc9c40899000c18300183dfb4bbb5ffda5d8000cc187,0x7b49f5cf9d2b08a981041b26fd93fb4cf3e99ce73ed3ab77f774f74fe6e69f4faa54e1df86f88a44522548952959a6c58bbb3b769d37eeced0e0db4adcb5eed,0x18eba2013774fba3374a3aee6e6ee88a44d52a7746e68104dde93eeef4d7bfa562fee97ee6e6eea9522291377721bfcaefe39f3cf12cf89bfcae7fc3d2bf87fb3,0x114e9e61e699a7cac7f2f57fabf77373733a6ebf11488a69d312dbbf15fb284d3d14c401e81cf1053a74e987a2205a45d27e6e6f4908a44534e9892c4fc84d3d,0x38592e6e66ee533f98cf04c13078a73d9174e61633f9b9b20f9f9b4bfdf7f9a3441a0fa26d3ddd3e9f61fe9593fb9b9bbbb76f88a44d52a77717fd13ba298804,0xe666665eb19e098260f14e52efeebf11fd297fca71fc77f4884bbe0f9c7c8fc6ff6d47fbe9ce9a6fe4985f17337209665f5af59b7d3d0f5f921fe533e09820cc,0x39b13fd23e22911496bfd91647e5fbbf344c1330377e4b1d730b33334bf04c114e51df477e6a452efce7e590feef4e74d3bf8ffe5a8f8260833263fccdc9708a,0x56bd117ba3765589b1b37f476c77776ed12226e900414280794c3fa5ad353af9111e5e7e6142ee95cff0be1796bfd9164be4fbbc88402097fc9a6a73f2f3f3cd,0x11369d3d5ae226c9469e79e24a20f57fabf676777336af7a6eff122440881a74e2b5c44d4e51a41e884944045b2bde93c3d16dda24488110275eccb3efaec4fb1,0x57ab6845af1799996bcd1796bc5e5b588b585615aceb956b5e88b5e2f3332d79a2f2d796d622d615869ee5af44ddd1ba7d125134fb47f676eee5eddbc7f44881,0x69e6b5aaf4a8b5a934b585ad7b8b0ab689796b5ede796bdb2d6ab585ae55ac656d055e5ad7b79e5af6cb5aad6b956b0bd116b0d12f6f3cb5e5e116b0934b5cab,0x13be9e9e9e93b39cf59f9de9a8d5bd27d39f4ef4fbbbba7d3e8e6a4735276a549d49deb6bd49a873d350e6a4736d7a9d52a756b0b5ad6b5af72b586896b5e574,0x31d8285de7e7b79dfcf21485693b57cf1df897ed8ee4e4e9ffd7ac8505de7273e73b27cac739b8ff398ee52b76ce7277839d557e76e436f273b39d9ab4d5a76f,0x772dfbb774773bb4cffa7dceeeeddba1b7ba3272778f6da3b79edb68a7e3b543f1d917ef3d7ade7b20e3b215b20f8bd95fb49d23a49f9f9daffe7e79cab19393,0x74fb4d4d352254a912a54ee1dea727f13a2548953aa54ed3d3f75bf4fa7563bb72fd37774fbadedfbb3b777770776f9fddbaa44ea953a1d0dbdb7bb76d47e6f5,0x216f57ae9befc8b5d75d63d750bbca7e8df457ebaebaeedf6c69be752feeb2731ad339e99f4f6e1f3f4ede7a679f4ce739f64ffb7ff69e9f4fa7dd3edeffba7,0x73b39ce775a4e94933b3b93a5e877bbb1cef393b3b09de9dee72b4a2bd695a488ecee4e4f77a6e7fbde9e9cf3d38f7e9f4f9c76bff9dabf40fef4ede82d4ff7a,0x13b8e978e94a533b9dced57f9d8e3ce69fd694b75b75a537739d28778ee4e9267778e9493a49d33b9d89e64e92754fe42deaf59cad34a20e9441a0f6e773a9274,0x64ee772719dc9d24e9279ce4cee4e4e4e4e2727493ab7c2c985933b938e4e3939322935a694419de73ce67677272676355a64e4d06830a8393934185dddbbb4,0xe5eb330f92e697e60cccc19999b857dfe661666ee6e02fcf64598957ad18ed84b2c4664631d1bcfe3b31c51caabe3a318c5cbd9c739d2877274933b]) (by decide +kernel)) (f7 n50d7_3 (Y n50h 269 512 [0x77748b7727fc37f77748b39db31f345f1ced98e3e71dea3e77f3f38fcf6db463f1d79fc722fde7af5bcf3b6628341a14838f9a2f45fe7e77abd798d50ad90683,0x1c27c6142614201ef48b4b29f9248ececd5a45bbb3ffe07f24c93efd91111696a913bb80f89d53b5de89bf7f6fffdd13bbbb81f89d12209a06898509ba377717f,0x37ef9653fba266a266b9ae6a20103cacd735dcd7735a28d5e6afc5475451623e59ae33e24489d13b9ae6b857b2c3fc1796f5e4263ffc47c4c92cc49244c2fe49,0x9013efc5bf8cfdffe444524b367248f7ec11111109248924c932488041efde15ec816e47f8ef969164bf8df966bcb7af2122449092924bcfcc8a83fdc47f62bf,0x89f9424490252f142fd158ffd14262ffa2a8ac07c4e489139214bd4bc151587f9111647e44ce496724960c888bd8f60802030af63dfb04444009248888802,0x4002707da44e0e9a89c9122724489014bc012029781da54bc09c913bfcf3e591fe43e535f892c97f1bf]) (by decide +kernel))))
  have e7 : 199 = n50d7.length:=by decide +kernel
  have f8:=S n50cfg (nx:=n50x7) q7 e7 rfl
  have q8 : L n50T 8 n50d8:=(A (f8 n50d8_0 (Y n50h 269 512 [0x9a57805135156bbad795fb59eb34e5e5e5874aad635b6b5ad6d2d6d46b3d6163dadaf6bcb5af6f3cb5e5ed99ad68052e00a3ad71ad6d2da5e567e5e5e5aabb6b,0xe0196b8e970d9865ae3a5d2ecd9b6d15ae225940cc1ef6f67d8e70b12858942c0c2c17ef059e30405db016b5dd6d2c2f722d63dada25e5ad7b79e5af2f6ccd6b,0xb4d243a43a4ea48092912244891a69a68ede7ea6ba9a48d1da48d024b58a3b40e768e70d5ce76a69f39da39d237a43b4cd21da0d1da6f68352ad71c5ae3825,0x1a529b50f48ad71da35a7a529b18e8696e9b0a45a0a1e97a53533fa943d02be8ce8344345c7488cb3b4d1db49ed43bed751ce739e739da3a43a43a43a43a4049,0x1c3ffa8f919884ebc57faa232bce63d4eccfd5bb6d3769b6eeef5456bdddead3ed3777743b6f76dddd1b934a9baa7fdbbbadfacf46d0eaefba32ce7d487fe98f4,0x1dd1b934b3bb8cff56e8dd0eaf1ffdd1abdd6fd67a73f575447e25fd5439e86e3d4b8bfd7d51d69ada50e7c9cf939e213ec6bfd51db61b61524e0f14039c164e7,0x77777548e7aa54e8743efdb7b8ad1ba7dd8bba3746e4d1ba1d5ebffba3565b90feeeb7eb3deadeaeaddda1b8eae31f5eeeedab4fad6e7777777777436f549ddd,0x637f1cf4735239a9d52a771473839f4e71a34fb9dfe8d239f723f39f4e7dc1a93eb3527d3f5bf75bf4fa7371d5c67ebdddd6b7a627fdb537eef5534fddddddd,0x18d7185596ea8bdd6259b36b50e96ab5aee96739cfd27ec57fd3a76f3f49f6a8a7fa4f39ce7db544bfa79ce739f4fa7ddddd3e9f4735239a93a952752a74b77a9,0x2161df69a8a7e27f366f66b7543ff82e88ffaa21f87970d7bad9acb5cb5cb5dd6dbadad5eb5ad6d5ed34b5b57ad42ad7ab65aad765adefba5ae1ac96d2da585,0x3efddce318dce31bc4a31c71c7d914634a44af72f71c7ec6a838c5071f57758fac631f577503bd2e542bd23bd2f7a44ef4541bde3788697a5e8d2d6d055ae2df,0x18ea44e9138d21c768daa318c6348c8bf10fac6323fc45d622ebb4659691cca2b18c43a3af48dce31d7d18c691a46948c694895ef78c958c62ac637897b8c71,0x45d79d6d56a175eaa53a9dd631775870d6231571621622759e216ac42b5512586e7125def2cfc42b0c6daedc42b8ffe4ff871d0d7a316a326fc6d5192ff4657f,0xd11eb535e94541a687a940d3df48ad718ad71b5483ed3529fca3e0715cabeb8d1aa75487f4eaa493fd5738715c35dce316a2eeb1b545dd6348f5456b8b2ef69a,0x56d2da5e577cad67e5acf5e5aabb6b8e647dfba2d74a354143cf4a014a5287743ba5294bd5ea965f4a50ece96e94e7aa2b7d7df5f9852cb48c4fa50659fa828b,0xc63ef32869a5065c3d4145d0d5b75e9aa834d0f5290506941afbe945ada5ada3d675ac2c2cf5ada3d745ad74a7981ad6759fee96d6b5567dd6b0b59d6b0b5c6b,0x375ac2d7156b0b5ad795fb59ebbe56b34e5acd2bcb0e955ac6b6d6b8cb2c6e545ae9b76a941b4a64a0a5376877bb4a7bf742a6d34aece96e9434d15b75b75965,0x521ce125ce739d237a43a46690e92f7bdcf73def7b9d21ee74892f7487480f73848b5dd6d2d617ab696bc8b58f6b689745ad74a7981ad7ab3654b6b5aab376da,0x37fa3ef7bdef7bdef7faaeebbfabfd0bdee3e8e739ef7bdce739db49d21ce90e74873a4b9ce739d2024a40494874874974974891bd2243a43ce748da4e7480e7,0x1b9f7bfd5ef7bfd3693cf3fe8f3cf3ef7bdfe8d3f5f47fd577f55dfd577f55dfd577f55dfd5eff40f3fd1cf1f573ee73cffa6d279fe9bfe8ffa67f47fd5feaf7,0x3f55de67d577f55dfd57799f473fd0c3e1f065db53f26bf3ef98a3f1bfe8fc67f47e1ff529a4f94f349edacadacb2e64bf52d7729f82534ca30ffa3cf3feaf7,0xa4aed2576912244890e91bd23348749f4947fd1dbce9494949490e7487480ede709125775da4c3f3ebe9b53fe8fcc6d4f39cfc3fd666663693cbff87fafafa,0x112def2def2de5cbe4b796f2fd1cff47fd254cbe7fd1ce739fe8e90f39ce90e90e74933f9d21e7fa073a439c24bdce73a49c7e6df39ce90e749f493e9257692bb,0x1c197bde73fbde3be65ee739e5ffc3e4cfe7c8f23ccbdf2f873dce7ce9bf3a6ff799efa4c75ecf3a6fc67865f9d37b7def7b9cfafcc3ebcf796f2c77bde5197c,0x13e66661f0ecf14df8cf1bdbcf69a3f1598dea4b7e29493e61e3a9464758258e9a963a6a5c54758a52655265973256f95be5cf79ecfc907e3ff9bff0f6d230f87,0x16a4ef3fd9e7fbbdef726a6926a69bb41abb41abb4d5da6a3bdeed5dabb576aed5da39da3e0c3e0cc6b0f6d31bbef937fe5d493da694922b31493cfc3f0ed1e7,0x4341c81ab790357bb473c347687b8cf6a368f3ef73ef76af7bc77bdef7987e63f3b537fb476d27c3bed3532f9fecf3fddef79cfef7664d5bda66d379a4f93bda,0x1c83264c90322ad34ae469ac832640ab4d2b91a6b20c99017bf64ab4d2b91a6b20c9905b56dab6d5b6aab90347c81a192e0641900c80642c81a3f2068390347e4,0xe8d39f675f3e8e6a4735214a93a91be0529c91cf4948e6a754a9d3ce7de939f403e9ce37124fb191ce7ddd7f25f39cfa06e0d49f59a93eb432456b22b91ac800,0x10313aa7922409a626989a626980003d339e05353cf223e9e4fe795339e7d3e93cf4f074cfa6ce99f4ce0e3277274ede3a4ba481ce348b7a4fa73e81a71a0fa7,0x3adfa7ef4e8dd3eec5dd1ba37268dd0ee89ee8dc5bbadfacf698078078079e01e6907d329ffcfa608f008853e93cf3e983cf032724174f4953a74e98a74c4d3,0xa9527d3ce7de939f41cfa738d1a7dcf7f46c6739cfb83527d66a4fb7dbeedf4fa7257ed3774fba45b8b6f4eeeeee9f077627bb4b77754df54a9d0e87dfbef,0x1541018a004e2e415570842109ce73f4ef4e9ee78ca3239ce7d22de93e9cfa73e9cfba7da2ff748e739cfa39a91cd49d4a93a953a6bbd4d1be39e9291cd4eeaef,0x84f3cfd9b6a6db6a3ff63e1a2e18fafb6a6ff6db057e67a38fc1d74bb3b6db60eb795d86d1ec368a228383817023172b902200e71ef0fbc20314009c106e1541,0xaf435e1b456bc45697293b6db60eb78e7c7d2be7e3e4f9d4a63d297fa1f6078a01ce2e47d4efe39e943857b33c4f3e3a9495b9c9cfb18e874e0fa33c63706ddb,0x39cf399d9de61dd27eb4ed9d2ba9d5d765753d11eb474d19de3b356bdcee38e3d8f83831ed1e0e8f47b522ec0fb02288ad7da9ffdb5366db6da9b667b057c7b0,0x4d9b8f63e572b1d34745779ef3d7bf9e27ad1ed1e8f673a50ef29877919de4677a43fa53ffa9b39e3bc78f0f91eb28ffd4d4bf9f1f1de8f23d97be5a6945753b,0x761b5ef445fb79a2fa53ce339f8f89ebce33e91d3cfce3f3f38fce91fda9ffdb43ff4d4af9f917ef3c7ef342b64f53d3d6944f53fcd17a2ff3f33cff342b64f5,0x1dd54feddddd849d6f67b1d4addd4ad3ea56eeee87746ebee8dc1db7adad952eda9b6daa3fda12612776e8b86c9b6db66fccf4736bb39b5d9b6db60eb795d86d7,0x1d7bdf68b83837daf83afafb6c5db726c149cd76da5db6db536ccf66f8e949bec17aebc368ad7949ca4ecdb6db075bc95bb6e7776d36ed4bf4ddb77746e4d22,0x19765d8e943bdbcb29ab7535345bcb171ab7478eea3fdbaa5fddbb747b1ed22cb4d28decebb2de5d3b8e33b352d3b33ab7e975fb175fb4356bd35efb73bc766a,0x25756254ab7e85122b9111e44445b3b3d2795ee5a80ac4693c4d3134e9d3b6a92b6cadaa4434a29538a571b4c03f24790f034952db1f91e3711fa7f4eb79eccf,0xf0154e99f4c4d3a6269d312c0553abfc4d3134c4d3134c4d322a78bf83cf3d38ce79e29823e9e7fe78a719e79cf3e9f49e7a783a67d3674cfa74caf4cf3cae57,0x37b9056d80adb16d5b6adb56daa158a02a78b92a6eea9b54daaaaaaaa7d33cf3e99f4caabf3e9def73c88f3ca99e479111153e93cf3e99e79e7974f491471953,0x638e257bde32c1d83b6ea3b751d7c5a3def3b6635f5afaa0ebeb12bdcbdc71fbdd6dba03be36ade3af157162d1df5ef80efafaf85c08c02200ae0458a01e782,0x1d89eb6d7db6575bca95d554f3aa7bdcf192a136120dc2709c2a8550db0db0db0db084210dd52bdd52222b9ce57095ee10dbb6122ce4b62cc4af1cfbdbde638fb,0x102d816c36c210842a800e00000000001c00700040070004016c0183d65d866c0285f7ef6da3b79edb6c7edb6f7ec103bc0ef3ec178ebc36379cbdbfd7b166b7b,0x4107de10cb2855c8253e412896e04a250250321f2094f904a1944a7944a1c825b7904a000a800000015ef80153cf54000001509c200002000709c2a85508000,0x1d82f37af0d8de72f71f5ec5bde3f6db6c1d2bb0d6ded2e4972641900c82597240c9ecbd964965c8326412865089653cb2ca1c928128650fbc3ef0e4965c83264,0x226989a74e9db54d21b7655b0ee8d3e2c5c8b14f1b83264034f54fdb2fd9478dc47e53e58a3dbcf667e2976dcd87bf772db68ede7b6db35b6dbdfb07faff56f,0xd313994ce7a630f87c180f3f341f3c611e7e657e796628fcc1d33f19d33f299e7d3c34ca7cb913cf8e64b2d941d4d21d76764fd3f70f87caaca0c3b2b07a6c1f,0x76b9e2d05317e62fb9ec3f29d33cfa679a4fa679f4cfcc3eca0eb5ff8753ce73f0f4f33333a4f62fe1f3a4f61fe1e9d3a74c4d3cca74c4f6efa763f89a626989,0x1b07f5ce1c6e7ae71d2e9766cd73cdcf46a3fd2e89e68ffd9a279864afd1a522654b2b1799598c5f0ccada1b17e76cdcee71974bb2e7a3cd7bdcf6b9e2c573,0x63a5d2ecd9a27a1ed144913be27bbe5951278efcc449ced987b430c3896bde1c55c258ba2ca30c3e3e0c1cae378b4387830edeb70c3a5a4b1ca64725ff972c3f,0x1db68ed9035e86bda21f5e5edacffdb3b6512721d8de72eebd8b35bde3f6576d7d96b575bd281cb1c03c8e4c3f2e597f64fece8e976691fd9a279c070e30f43,0x1c35f6b49fecc35f6beff7e87a3ad7f8e974ba2ef21ecf6bed77b5defded7dfa34a446b2cbef1ae67bc270e0a87ed76f6b057bf43defd9976ce6d9c87598fecdf,0x1ced7073b50e8d2916f9650c159811ac382a1bb5d82176bb41419692c72991c8ebe5cb67cd56f48bf187adc61ef6b2fb5cce587a2ef21e67986b4b6ff44d5a5,0xe5bc025a4b1ca64733a9733ace95d23fc61e5630f3b595dae675961ee5de43d9d6641d2dffd1675d2e41bb5ceb6641bb508743d1d6efc74ba5dcbbc87b1dabb5,0xe602f7ec8f98700396f0000057060180600a9e7aa0000fcc030f8ae0c0330fccc3e1d5c00f800c006000616007e001c187e0c5555550001982dab6d5b798a801,0x1ce4674f9c86de731eacf2320c98300c1933240c9ecbd9640320cc187c3e1c60c83321e661f0eae01b4fe0032e06418064030b00f78007065f063366cd9e40320,0x3ba3743bb99fee8ddddd0dbdd6f67a73e7370fe739c9f2ac739bb7f398ee52b4f9ce739c9f39bcff278873b7cfe63b9c8cc5c8c9f259ce711fce723390e7731f,0x11ba1ddd9ff746e916ef07f9afeeeeea913aa54e87436f6deeb7b3d4adce77772ac776effceeeed3ad3ee77773bbb7afe7743bb7efeeee7777746e4d2ceee37f9,0x2a79df13a2548953aa54e9f706a59a93ed3d3f75bf4fa7563bb78f9fbbba7d3ee5fda74dfbb9baff774fdddddd0eee0ffbbbb7ff9fa374fbb17746e81bb1e4dd,0x373f9f4ce739f69d5c7fa7a67d3ce73e9f74fb82fee9cfb80f9f4f3d3af7c1ce7d8ce738d1a7dd0ff46c64739f785fcdfce73e9cfb4d4d352254a912a54efaef,0x396b96bbadbad85fe07fbada266f26f29590a6f3185cdc8de71bc59dd1b5ae76cdb5adb5adb5adb5ae76cad765ae43a5aad4de699cf4cfa7b74f9fa76f39f4cf,0x3738dcae798dcf2518d29132826504ca09941b5fcca8c6ddf0e694cc60a086e71ced9ced90b32fa505b9fee5f555db3b34afeceb87f30f6eb613f0f6cb5cb5,0x18d2918d2913ccfe947c07efffb9c6e71b9c38c62951befe278deff738dcf385fdcf03fcc6a5fa6697afe697fa66979fe421a5cee71b9c52a27b9c633c6bbf]) (by decide +kernel)) (f8 n50d8_1 (Y n50h 269 512 [0x6252ca5ef33d96c56e1875bc18683870f43d5af8772b91fd9fd9ef73c657b95ee44445739c895e154120dc2709c3720aab87de1f7848370fbc270906e108421,0x704f667d0f1e529639ef239797232c5a3a5c51ecd725701c61e0c468b2c5c2518f87c315c1d7c5ae780e30f5ce25af2df14bef4790f7bc2d7d7c588b46b5e83,0x875bc1dddb6512c706470f970f18fd1d2e1b30571f13e0c468b2c5c2518387c30b44f1f8b63e27e8e8b2c5d28d986689e87b01a279f112ca0660f7b7bb67875b,0x155555556dab6d59765dc191c34cb993b8b474bb7660aebec5c1d183b170d18f87c30b44f43c5b1a761ed1b70dd5a4e43d9a27a1ec068b7b38ecb2e8cc05b15bd,0xad32ea779cf399d9de61d8d569cc41cba9ddee767975cc975395ef78c8888ae572256ea9ea9eadc9537754af72f679fecaf7bdc95366d5b6adb56dab6d5b6adb,0x2779ccef0ef0ef2e77919de493f1389e44f339e1de1f0f997bdcef95fe47ef73bb9d9d9ddcee3b9d9ce789e1f2f3f3e1f0ef23c8f308b3155c27be04ed69975,0xf9e7cf31dfce27912f89c4f3988fc4be2770fe7cd17a2ff3f33cff3be6f7e6fefbefdf39f2f42b39f2ff2f42bcbf3e68bd17f9f99e7f9e6f7ca15e5e85797e73,0x9e7aa0000f000b2ff7eecbc0083c00aaaaaa00000b605b56daa0045b005b56daa459cf9a2fce7cd17e4f9f339f98f3e719f9f3bf9f9c7e67df26d5be737cab9,0x19748a5d0ee875696f5a5bf65974ee38cec6ab4cb2a0dbf6f7ddcebe5973afd0005400000000317f002a7d979e7aa000003c0baa0007000000000001c0078015,0x10e8d291f787a83ef09c36fde1d6f043d5b043b065d97633b8cef6f2cb1ecb139627b1658b2ecb1ca777bef27f7dbdf633bd3bbeb7def139765bd7f7777658f63,0x167b16931a5231a52279a7fa8f91fe43eae038c3cac468bd5170c77c639cf8627f80e807a353feead8cff5533f8fb0ffea0875cf475ce383838382583af83b076,0x3b1a62d280f3e87d003c03c2b8fa1f2b41a2c58b8018f65e7c063e87ea68b80d65f80036a63f45c31f87bc1c7e0edb63e943c458a01e78b67875bc13ecbf6b2f,0x43d43ef08421095283dd2805c020ae2a45cad06222c00c723e03150d3a83160316006d4dbf5c586f78160e8783b6db7eb4a6fd4815c80f7ec5b20eb78245b133,0x4e716ce1d6f04e1ebb07a9f6380000000000a800e00000000007b0f5f61ea0000038001c1c00709c20000040000170100e0039c27387de1f784000000008b600,0xd28de0880f7ec5b20eb78245b133d9be2d280f4a00700e15dee87cad068a73e00639cf80d4d4d17018f80036a63e3e18e73e07c1c7c1c7d8fb33a52d7788b140,0x70743da1ed9a5336d5b6adb56dab6f21d6f0739db36f654a941ee9402e01057151bf2b41888b0031c8f80d4d418b018b0036a66fc586f78160e8b838b687b33,0xe33c67999d6575fefcc0e575f9a5339a5327cd7edab6b95fe53e1c59be572345cc5c3231f27c32aece573b3b34dfece89e55576dd531bce6d76eb1fb750f0743,0x2cd98000cc00072de01c5fefdf179f30f4ccccb7fde6497f825f91700cd90f36532392e16c7ccf7bcf9d9da3d66d9870e6cd7c2cbdff643cd99a3ccbe6ccce2f,0xe09c30c32d8999e1e879cbce001804780601997f8015c036bfc00600300033dfbe2fdeffdf17800019ef0007cf78061f0f8300c1821e60c01cb8be0cc3e1d9b3,0x65c8c2ba39f8c3cac468b2c5c2518387c335cb7dfd1d2e1b300e3ebe2d0f46bf187af9f88d1658b84a34abf21e18062d7d7c5a2e5ece225940cc035876e1875b,0x3ec67b0aef7403cad068b162e0063e1f0cdee807a8345c00d980036a60e0e1bde7bd8583af83b0760ef7d281018a0660b7ef0eb7821e2fd821d8328963832397,0x3b49652964df971778dd2de5d2e4944b4963b4b98516594b81f356eda7677ba1dd2ebe94b7dfedee5965d2e965d2d672b396567595bca59432a2ef8b4a0ca60c,0x7065d97706472f2e47aae8f7f61e57460ec5c3463e1f0cc5a3a5dbb300e2d7c5a1edd7efe8db86e8f21ec0316d8b45bd9c765974660b7a1d6f074b62d87b2eef,0x43ade0e43b065a4a0f4a01796520ae2a01e568314a584a31ce7c062a01ea0d2e0063e000da983a5d2e0e0583af83b0760ef7d28112ca004e2d9075bc1096c10e,0x2ae2cdf2b91a2e62e1918f93e19571bc9bcae6a9fcdf96fd8dfe69dfc7c9f623f90876a6ce0e0e0e0960ebe0e55839560ecd299b61b61b61b61b790eb7839b79,0x9170fe6ad2228f48ececd5b8b5f4b76c1fbfff0f87f7ef2a20c32c1222d2d2bdca3f65051046a5ef0b335336f6783ce9bc1782fcd299cd2993cdbe947cdff35f,0xfb2ce817f3ff9d164db3ecf3ac1e33cc1e75830ebca38c8e0bf30179ee572cbcb797234a4732594f947f4bf3c6e452bc52c1a423c91e403d8dd3ef94f3f0cb0d,0x387f48c8cf1e1f32ff196fe0c9efe77fd27f014719713f1947ef323235111464739ec3fc3e603e7c8f23ccc9d7cfccfe1c8b0b0e7239f3a05f9d02ff71e602f,0x6f403d1be975ca3d9ae410eb9e8eb9c74ba5d1e43d8458b071074694894b287df9811ac3b7ef0eb78270c212d82187b2a0e7bcf7d259cf95ef73f253f93ff53f,0xacde766b163f7bdb5e9a3b5f5f5f5f687b6cab6db03fce8f6d7db6defd8344e635d6f60eb2b7daf939cb496394c8e5e5c8c95c071879588d1658b84a31f0f866,0x48b6c5fcdcc17f40c19983061f41f728bfde67f3599a4b334967b83c67983d069398692371259e4b3d2349665b99ba92ec59b7b8e978d5d82bd0d78deda55f5e,0x902222665eaccbd48b064cc88847efdfb0408ba5f204e881111332f5665ea7e4b7fbacfe1fb8301f061f0664ee4e9cfb8936050e92d17caa1fd2cd27f0b4660d,0x13e1f07059b7b36fc53cac53ca6f6fb772b14123bf35b613c88b5bf222f63d839007200810222b902222000044000440857ff12fe8ff71f911cb49f2390f7ec02,0x4af728fddb0e8951a95b57762c751466c5c8a335d3f358e8fc8320c8ea5c54b806079a85ec35e6a335d8ad71cc965e92d2fcb3522a3a22b2939493cf3f4fdc,0x902d8b7205b72b9641907bf6576aed5e85fc905eedbeb219d37925ee7eb2c9134d1e47911111179f9ececd93fba5fec4ff72f95ee5b7588b87f66decdbe17c2f,0xe11147915d27915984566a4568fe451e7e1f8739e73e66661f0f87c3b3c560f19e60de51ef2b147e29e5663ca7958ac51abfa1fc51abc8a7958a228f987228b7,0x24d7070bd9935c1c2f3e17c2f26b0bcff719e7c2ff644d735fd1f935228e3226b0bc9ac2f39ce7c187c1987e1fd3d23359fc19a9f9af49f8a8eb15d31d4b353f,0x9f19e7d03f41f82d6ff51f053ff9e5aefe9fe57bdcf3cf3cf223c8a3f647c64444565fd9be7e9d4ff4df3f49f14ff4f4dcfe7fb3cff65d3a2f94651f13f1933,0x1d67f55f3f49f15ff4f4dd3e783cf032724174e73e4cd9e0fb4b36783ed27f696678ed279fda453514d59f4ff934d5982ed2cc99f6967da4888e78f673c7b8cf,0x48f66ccf1904519064c8000e4b79002f7ec99b366cc0073c039e01e01e01e79e79e01e053544e856bf5bf916b7fabf91557e796bbfa7f9023c022168fda7e7e9,0x2116c08fbc3ef086310c51900c990034e40320c993240c8ae402f900192e0641900c80643cbd9640320c99000593de400f349a4fc806419320003921e400bdfb,0x59e40000006422d819cfbf7966cd9b388118807110000158889e2220088022008fbf71000000113838118c6318888884440110c4f11188621887df100000011,0x3b75b39e37f3df5679efae72adbce40c8c8118190000151919bdc64640190064019ce723232067d8c8c9f3ef233912f12fc8000000c8443033ef3ef8bff79cb3,0x1cc3344f43da2dece3b2cbb6f43ade0e8cc05b16edb9ce445ce42c46b3f2b8d7efdfb3e726f395dd79c965acad79ce739c93d79ed9573b3af9ce44bf61fcc5bf9,0xd285ea40ae42d9075bc121efd82d899ec5eb2ecbaae977f61e574609f62e8c43dc191cc4997312743831f0cc5a3a5db13c5a1e2db3087b760ffa31f703e8186,0xfbd80f6cd2990adb16f21d6f07215b633b66deca952815c54db7f2b418888b46087ba500b8040e431f01a9a831160400c31603535d7f8b02c1d0f076f786db33,0x39cedb3b3e79ceb5ad6735b39e3ff2d3596b3969ace694cab8b37cae468b98b867de69ee991ec0f60f918f8655d9cae767640c3670cea6ce8b87bc1d0f0763f0,0x2415d9cae40c3670c8d9c33a9b2583a1e0ecd618fc0b603db34a66de43ade0e434d00adb19db36f65739c85edd6d2d71739cad795af2d64ce5a68b2d359ce739,0x10ae1ac31871dd2e1af7518b5128c71f71a4736e215db58628388abd68358abe24d345ee38fde694ceea31dd2b8b37cae734a64b231619cd2993e463e191769a,0x446913db88576d618c56b8869a00e71ee94f678c4e44b8b10b8ab11bc49775944f10b3ac4638fb5c6bf712bb4d464ac42bbaca37892eeb28d334cc74cd2f9871,0xc62b5c434d00cd982a5099c62de02e2c42ceb118b15c55c558859d62310b58883b4d1c563f13aceb2881c57b7fae346a8287a03c42b3ac313c5675c62d4444f1,0xa75016ac42e2ac46216b113c42ceb1183be2b83bd710ded35922b3f892dbd651038af71f5c68d5050a82f10ae2ac318715c35c62d4445be2234895b88576d61,0x6ed351857275dd659be4977596699a6699a661e42b86b0e62798bfd7135ddbf90d3401e78be69c8fd336f215db5872cf29d56cd69d721a6803cf19a532cd3ab3,0x390ae1ac39cc63eb5ddff90d3404718be69c9fd336f215db5873963bd6b63bf21a6808e319a532ccd2ccd202e2e42e2ac662e42e2ac655c859d6331e42e358c8,0xb58b1fbddf603dade42bb6b0e721d2d66f36da695b6adb573b66deca80b572171563390b58c9f216758cc795c6bc8bb4d4615c92eeb2ce496b2cd334cd334cc3,0x1cb035e5af09f5ed86abb6b5874b547af5ae9e974f444b8b90b8ab19cad793e42ceb193795c6bc95da6a32555cae25aa59d9d98f675f30f0570d61db74b59bce,0xe9766cdb61ac3b70c2bb6b09c30c38ad7125df2cb4f5dd7e653d293b2930f68615ae55f5ad6b696b6a55ada3d6bf78b5ec3e452dad37c0d79796b5ed135e86b,0x2693d6b3e9a86a9ab401e782a50999a599a6181ae2ca1715625956b89f02ceb198b5c726ff97353fd2fe1c4f65ae3a5ca4d3ffb344d49870f5cf435aee70e3a5,0x18e9a868f682d6786953c2ceb00f0b58029ab4d53515cfd097b6faca956fd17b9fae946a8285410ed5f0ae1ac3d27c67eb5de3e7869a00f3c152856d98576d61,0x4458a047182bdc99a75669d6e5728fdc7ecaf7bc6572b911114772bdca1eea1ee8af72f71c3f657b920c55e8315795ee5ee38fd95ee5ba870f7402cf55a0b8ab,0x687f39f77f5426c2de16f09c270aa0aa0aa15436c36c36c36c36c36c21084314451188c0b8118b95c811005711386fe2786f88b1408e3172bf2bf72669d59a75,0xdcf751d7dbad1c71edd5ef86bb2738a73a5139c4deb7ba730bb8e34e76df8d76b7ff5ebba4e7b273dd2a6cdaaa9e754f38fb79f85fe0fd5366d5a27dbdbf7ff,0x30e1d6bef7a5cd5b1ab8ff8d2918d1eb6e2ff8df8e348e918e73fbdf89fe1fd5c1d8d9b5595d2bfc72a071d7dc0f93d68f6f7fbcfd9ff83b01875cf6ea3b0bf,0x4ae4cdcbd9b9788b1408e3035670e1a0dcbcaf72b95cae7ee3f657bde32b95c8888a3b95ee573967e1dccaf72f71c3f657b95ceb5e83b995ee5ee38fd95ee483,0x8abfcba3f292499902f6324174be42c7f8dffa1fe77f259b3c9185614064e482a37f9ff28a2288c4605c08c438efe1f2fe22c50255f0c5ee5cdfdc811005717,0x59e4b3c9c28614307850c2b2464e48e9ff2460f06cf76ba]) (by decide +kernel)))
  have e8 : 124 = n50d8.length:=by decide +kernel
  have f9:=S n50cfg (nx:=n50x8) q8 e8 rfl
  have q9 : L n50T 9 n50d9:=(f9 n50d9 (Y n50h 269 512 [0xc4fe6d51b54a8d85bc2de1384e1541541f787de1f787de1f784e1f787de1084210354ab25bee1bb7aa0dc7e78c319d506ea9506adf55709b36109855046a1541,0x141cfd6fdfbdee572b95ca3bdca3bdcaf72a6fd55ef72c37e9dfbdee413bdc9077b91b036f3670339b3c43ede78b7e2bf03360717f819b897dbdbe29f88fce7,0x370a8f87fc53fe7aa0133f76376784c5cae46fdc7ecaf7bc646ef7bdee444451dcaf723607133657b97b8e3f772bc63f72373f5419b2bdcbdc71fb2bdc9073f5,0x41b8cf8cf3606ec0dd83fdc73e788b1403cf0781819e22c500f3c7b038dffd9fcf4ccf11628079e3df3d33f6cf9e99f3d4719f922e2e3241b362e7fba8abfcf,0x117b80cbb65d82038efc8d9a599b5d0baeae0336608d2cc999a599a6f7b9b362e1f1188c648b9648ac7cae151a724543e6954026135d335d0e92bac9661311445,0xeeef1ffc8ff7dd997eeccbf771c665f732fdddf7665fbb32f5d5d757ddaeb777bdeebabaeae65f7dddcddef7b9b06c32ec05d01920d947be408802f60d81819b,0x87de1386e1f7842abbc2154136a95040d51b0e4b7dc37baa0d67e78c319d506cff54aaf7084c2a82350aa0c7bb8f7720fde4bfbc778ef21fc43f24fc8bfbb8e3,0x22e3245ee238fdc71fba88e354238f76238c262e077033819c0cf1ffdcf2afca7e07703bdef7bc673dc0d50552a0b786e13c618ce1baabaa5570fbc3ef0fbc37,0x213114451188c08c08c471de61f8ee22c511def1fbb8967e23f977e5bf1162811c623bc72ffc776615ecc2bc458a04718bc71dd9857b30af371fba88e3362317,0x2572bdcae5700ae263f897e67f997c5ee04718b95e69fb9338d7b38d7ae85ef70238c15ee4ce35ece35f7be48bdcd8bdc5c462e3245ee57be48bdd50bdd742f7,0x20770303baa4052aa9b56dab6d5b6adb56dab6d5b6adb56f75724ddd5bdcdab54f9e6d58cf36adfbe6cdaa366d503366d509aa6d51aaa6d5b8b88c4605c0c917,0xdee582fde7f7bdcae572b95ca3bdca3bdcaf72b3fef709dee483bdc9537754daa7c67aa7c83f7bcdbf35f9bbdcd9bbab7bdef1dcfbaa066cd9b540ef703033cf,0x111c67099f763767098b95ca3f71fb2bdef195ee538fdcae445728ee57b943550d515ee5ee387eeeaaf7bdc907fd7a0ffaf2bdcbdc71fb2bdc954386aaa3f377,0x1037600fdcebfec458a01ce219e19c1e28957cabcf19d50f6786766df566df5116280738f6df567ecf0e19cd9e1ff17af9cd8c91717192152a173fba8ad7cf7,0x6f7baa01be1826f864cdbd9b78bdc066cc137b32670e1b79b6fc917bfb79b0a950a37c46231922e5922b7f2b8bdee1309ae99ae87495d64b30988a22838381bb,0xdb56dab6d5b6adb54d9b5724ddd5b9b36ad17e79b5633cdab7366d5ae7cddd503366c26a9b546aa9b56e2e10ef087780ba03240194f7e408802f621b7c36fbaa,0x6e108421b842614186e154d9b5553cf54f90fcd27cfff3efaa6cdab31f9a4d313967cf3e266d51b366cdab0cd30d5433cf550c0d5503f0d52aaaaadb56dab6d5,0x1540261dd8550b95c8fecfecf7b9e32b95c8888ae7392a0aa0906e1384e1b95c37557377b840ef70dcae1b95c319ee18cf70dee4aae1f787de120dc3ef09c241,0x62838381bb037600fd81fb116280738541541018a1508c31aa3fb0aa09b54a801aa363245c5c2a1bb542fed50b07fddc47187de1f78406280138f787de108421,0x15d019200c80c81100738541541542e1baab809c105504daa5400d51b0ba54279f1188c2a172542c7f2b8bdc3ef0fbc20370027041f7842108550098574154228,0x42709c2a950699f541366d5c93770dcd9b0cefe73618ce6c339fdcd9b361c27ec9f366ee1546c2a8550db0db0db0db0db0db0842109b084c23509b0dc5c1c1c0,0x1affef70ce3d59c7a88b1408e3057b95c04ee83bdc338f5671eaa9b36aaa79d53c8bede7a57e93f36a9ba5fcdab32fb7b7d23f2df9cf47f9b54d84daa36de16f,0x10cc35ecc35f14451188c0b8118bdcaa7fb9022171728ef79bfcddef7183fdf3f7bdc5c5c5c5c47717b944e27f89d1fe22c50238c5caf52fdcae257fbaabe1ff7,0x6311817023172b95c5caf7205706ef717dfdee2f7118b88c5c5ee5138a7e2748f8bdc08e3172bd57f72b8557b17ef70cc35ecc35e2f70238c15ee57013ba0ef7,0xdc8ddee444572b91bbab72bab72bab1deeac77bab7b92a6cdaa57b97b3cff657b95d555703bdd5555555b6adb56dab6d5b6adb56ea84d541ab756dab6d5b8b8,0xaa877baa871c71c3557bdef754aaeaae358286b0533adef056751c705749a1fc6a3509c31ac309d13e1382af0520eeaa0a870e0a54a95d554f3d52bdef195d5,0xc6071c8ff7bd9bf65f9b871afc67f80fc33607930ef7bdf26c3ff75871c71c3af7ebbf038c7ef85fda3f79a7ef7bd57f797fe3bc752fdd52a5540fc3550e99f,0x349fe485d455d45c90238c648559374fe4aa0529fd97e4cf06cf07bb1838bbb8b8303071c7831bb013dd84d9f49c9ddb30982c1b3267836783bc77f7038e37f,0xeef0788feef071e0f771eef07bbc1aea2e485d45c91188c461757dd8bc60de4e48c0ff24d88e317b89afcad9f2c91192e8a300bd8c9172bafcae27df8afed7f,0xab6d5b6adb563ddc7bb947f26dffc9ddaeb7736fc76efc71c71c7931dabf1cfff16fdb7f4afeee38f779327fda7f931cabf66fc7bbc1eef07bbc1c71e0f07bb,0x1360dc678dd81bb06cdab922e2e0d8dd9b0afb36a88b1403cf06c5fdddbfeee15366d511628079e0d8546c0cd9b1ec0c0fdaaaaaa856d80adb06c04d5ddaa6c5b,0x9e02e80c906c49be2306c2a46d50440d8b95e3e57008f0a9b36a8bdc1b0a8d819b3601e782030325555550adb06c04d55d2a6c056d8b6adb56dab6d5544506d5,0xe2a266cd9b366d52a36a8dc3550d543550d543550d50d40c270c6b0c27728ddca03371d5ca8eae562ae562ae544ee511df72954386aaea9b06ef7bdd55d1b0a8,0x370e90771a874350e952a5578eb261de1e4819b038e8dc78a87fe1c70c0c0cd81e28de2a49f8eb156dfdafe0713bc3c07e1de266e26066e67f8ea3a89cbbf8a,0x31de3a9fef41fd0bea80f01fbffd5019b8bfc0c0e97f373dfdee073afc7181ce3f703c2fed1fb8d46a130e86a35098746c3a0e86a1d1bdddf7b8744d638c3a,0x1bdef7be4c3bf7be4ddff78f7ee6e38fdd61bf8e3b97ee7f8cdc73f1c66e392fef7b77ed9f366cd9b377b9bbdef7bde61f]) (by decide +kernel))
  have e9 : 27 = n50d9.length:=by decide +kernel
  have f10:=S n50cfg (nx:=n50x9) q9 e9 rfl
  have q10 : L n50T 10 n50d10:=(f10 n50d10 (U 512 56 [0xd49035110d86a47228ac3a4f208a06c371f89868351e8cc364d1d8c06c371c8b868351b8b44a431a1084c42130d84c36130d04c34131084c42131084c4213,0x37100dc94350f]) (by decide +kernel))
  exact hh4 n50B q10 (by decide +kernel)

def raw : Nat:=18196979600486279939
def wit : Circuit:=⟨[⟨.and,[5,1]⟩,⟨.and,[4,3]⟩,⟨.or,[2,6]⟩,⟨.or,[7,0]⟩,⟨.or,[6,3]⟩,⟨.or,[7,5]⟩,⟨.and,[10,9]⟩,⟨.not,[11]⟩,⟨.or,[2,1]⟩,⟨.or,[13,8]⟩,⟨.not,[14]⟩,⟨.or,[16,12]⟩,⟨.and,[17,15]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,hh72 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t:=by
  by_contra! hlt
  exact hh3d (T:=raw) (Tp:=n50T) (V:=13) (p0:=0) (p1:=2) (p2:=11) (p3:=27)
    (by decide +kernel) (by decide +kernel) n50B n50L h hlt
end PEqualNP.Outside.V_meta_128310__k13

theorem PEqualNP.Outside.V_meta_128310__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18196979600486279939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18196979600486279939 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128310__k13.upper, PEqualNP.Outside.V_meta_128310__k13.lower⟩
